/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
Virtqueue Driver State Machines (§2.7.13–§2.7.14 Split & §2.8.21–§2.8.22 Packed):
Executable operational specifications of a VirtIO Driver operating strictly over `(ring, drv)`
with zero imports from `LeanVirtio.Spec.Device` and zero calls to Device chain walkers:
1. Split Virtqueue Driver (`SplitDriverState`, `splitDrvPublishDirectBuffer`,
   `splitDrvPublishIndirect`, `splitDrvCheckAvailNotify`, `splitDrvConsumeUsed`,
   `splitDrvSetUsedNotifyHints`, `splitDrvDrainAllUsed`, `splitDrvDrainUsedWithRecheck`,
   `splitDrvConsumeUsedInOrder`).
2. Packed Virtqueue Driver (`PackedDriverState`, `packedDrvPublishDirect`,
   `packedDrvPublishIndirect`, `packedDrvCheckAvailNotify`, `packedDrvConsumeUsed`,
   `packedDrvSetEventSuppression`, `packedDrvDrainAllUsed`, `packedDrvDrainUsedWithRecheck`,
   `packedDrvConsumeUsedInOrder`).
-/

module

public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed

@[expose] public section

namespace LeanVirtio

/-! ## 1. Split Virtqueue Driver State Machine (§2.7.12–§2.7.14) -/

/-- Driver-side tracking record for an active (exposed and not yet reclaimed) Split request. -/
structure SplitDrvActiveReq where
  headIdx            : BitVec 16
  slots              : List Nat
  readable           : List GuestRange
  writable           : List GuestRange
  writableCap        : Nat
  indirectTableRange : Option GuestRange := none
  deriving DecidableEq, Repr

/-- Driver-local cross-request buffer non-aliasing check against all currently active Split
    requests (`AMB-07`, §2.7.5.1), operating purely over Driver-supplied ranges. -/
def splitDrvCrossActiveNoAlias
    (active : List SplitDrvActiveReq)
    (effRead effWrite : List GuestRange)
    (indRegOpt : Option GuestRange) : Bool :=
  indirectTableWritableDisjoint effRead indRegOpt &&
  active.all (fun r =>
    effWrite.all (fun w =>
      allDisjointFrom (r.readable ++ r.writable) w &&
      indirectTableWritableDisjoint [w] r.indirectTableRange) &&
    r.writable.all (fun w =>
      allDisjointFrom (effRead ++ effWrite) w &&
      indirectTableWritableDisjoint [w] indRegOpt))

/-- Pure Driver-local buffer, length, and aliasing validation for a Split Virtqueue request
    (`readable` before `writable`, optional indirect table `indRegOpt`), with zero reference
    to Device state or Device chain walkers. -/
def splitDrvBufferPolicyOk
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (active : List SplitDrvActiveReq) (descCount : Nat)
    (readable writable : List GuestRange) (indRegOpt : Option GuestRange) : Bool :=
  let effRead := readable.filter (fun r => r.len > 0)
  let effWrite := writable.filter (fun w => w.len > 0)
  let totalBytes := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
  let writableCap := (effWrite.map GuestRange.len).sum
  effRead.all ram.validRange &&
  effWrite.all ram.validRange &&
  readable.all (fun r => decide (r.addr < U64_MOD) && decide (r.len < U32_MOD)) &&
  writable.all (fun w => decide (w.addr < U64_MOD) && decide (w.len < U32_MOD)) &&
  decide (totalBytes ≤ U32_MOD) &&
  decide (writableCap < U32_MOD) &&
  deviceChainLimitOk pol.maxChainDescriptors descCount &&
  (!pol.forbidBufferRingAliasing ||
    (allDisjointFrom (effRead ++ effWrite) cfg.splitDescArea &&
     allDisjointFrom (effRead ++ effWrite) cfg.splitAvailArea &&
     allDisjointFrom (effRead ++ effWrite) cfg.splitUsedArea &&
     splitIndirectTableRingDisjoint cfg indRegOpt)) &&
  (!pol.forbidBufferSelfAliasing ||
    (chainWritableNoSelfAlias effRead effWrite &&
     indirectTableWritableDisjoint effWrite indRegOpt &&
     splitDrvCrossActiveNoAlias active effRead effWrite indRegOpt))

/-- Stateful Driver for a Split Virtqueue (§2.7.12, §2.7.13, §2.7.14). -/
structure SplitDriverState where
  cfg                  : VqConfig
  availIdxShadow       : BitVec 16
  lastNotifiedAvail    : BitVec 16
  publishedSinceNotify : Nat
  lastSeenUsed         : BitVec 16
  freeSlots            : List Nat
  activeReqs           : List SplitDrvActiveReq
  deriving DecidableEq, Repr

/-- Initial Split Virtqueue Driver state after queue reset (§2.7). -/
def initSplitDriverState (cfg : VqConfig) : SplitDriverState :=
  { cfg                  := cfg
    availIdxShadow       := 0
    lastNotifiedAvail    := 0
    publishedSinceNotify := 0
    lastSeenUsed         := 0
    freeSlots            := List.range cfg.size
    activeReqs           := [] }

/-- Build a chained sequence of `(slotIndex, SplitDesc)` pairs from allocated descriptor indices
    `slots` and tagged `(range, isWrite)` buffer elements following the algorithm of §2.7.13.1:
    for each element, sets `addr`, `len`, `VIRTQ_DESC_F_WRITE` if writable, and if another
    element follows, sets `next` to the next allocated slot and sets `VIRTQ_DESC_F_NEXT`.
    Used for both direct Split descriptor chains (`slots ⊆ 0 .. size - 1`) and 1-level Split
    indirect descriptor tables (`slots = List.range N`, §2.7.5.3.1). -/
def splitDrvBuildDirectChainAux : List Nat → List (GuestRange × Bool) → List (Nat × SplitDesc)
  | [], _ => []
  | _, [] => []
  | [s], [(reg, isW)] =>
    [(s, { addr := BitVec.ofNat 64 reg.addr, len := BitVec.ofNat 32 reg.len,
           flags := if isW then VIRTQ_DESC_F_WRITE else 0, next := 0 })]
  | s :: nextSlot :: restSlots, (reg, isW) :: restSegs =>
    let baseFlags : BitVec 16 := if isW then VIRTQ_DESC_F_WRITE else 0
    (s, { addr := BitVec.ofNat 64 reg.addr, len := BitVec.ofNat 32 reg.len,
          flags := baseFlags ||| VIRTQ_DESC_F_NEXT, next := BitVec.ofNat 16 nextSlot }) ::
      splitDrvBuildDirectChainAux (nextSlot :: restSlots) restSegs
  | _, _ => []

/-- High-level Split Driver direct scatter-gather submission (§2.7.4.2, §2.7.5.2, §2.7.6.1, §2.7.13.1–§2.7.13.3):
    1. Allocates `needed = readable.length + writable.length` free descriptors from `drv.freeSlots`
       (using cyclically consecutive slots when `drv.cfg.features.inOrder` is negotiated per §2.7.5.2).
    2. Checks pure Driver-local bounds and buffer non-aliasing (`splitDrvBufferPolicyOk`).
    3. Formats the direct chain placing readable elements before writable elements
       (`splitDrvBuildDirectChainAux`), writes `ring.descTable`, writes `headIdx` into
       `avail.ring[avail.idx % cfg.size]`, and increments `avail.idx` by `1`. -/
@[oasis "split.avail.monotonic_idx" decision]
def splitDrvPublishDirectBuffer
    (pol : QueuePolicy)
    (ram : RamLayout)
    (ring : SplitSharedRing)
    (drv : SplitDriverState)
    (readable writable : List GuestRange) : Option (SplitSharedRing × SplitDriverState × SplitDrvActiveReq) :=
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  let needed := segs.length
  if drv.cfg.size == 0 || drv.cfg.size > MAX_QUEUE_SIZE || needed == 0 || needed > drv.cfg.size ||
      drv.activeReqs.length >= drv.cfg.size then
    none
  else
    let chosenSlotsOpt : Option (List Nat) :=
      if drv.cfg.features.inOrder then
        match drv.freeSlots.find? (fun s0 =>
          decide (s0 < drv.cfg.size) &&
          (packedChainSlots drv.cfg.size s0 needed).all (fun s => drv.freeSlots.contains s)) with
        | none => none
        | some s0 => some (packedChainSlots drv.cfg.size s0 needed)
      else if drv.freeSlots.length < needed ||
          !(drv.freeSlots.take needed).all (fun s => decide (s < drv.cfg.size)) then
        none
      else
        some (drv.freeSlots.take needed)
    match chosenSlotsOpt with
    | none => none
    | some [] => none
    | some (headSlot :: tlSlots) =>
      if !splitDrvBufferPolicyOk pol ram drv.cfg drv.activeReqs needed readable writable none then
        none
      else
        let slots := headSlot :: tlSlots
        let chainDescs := splitDrvBuildDirectChainAux slots segs
        let effRead := readable.filter (fun r => r.len > 0)
        let effWrite := writable.filter (fun w => w.len > 0)
        let writableCap := (effWrite.map GuestRange.len).sum
        let headU16 := BitVec.ofNat 16 headSlot
        let availSlot := drv.availIdxShadow.toNat % drv.cfg.size
        let nextAvailIdx := drv.availIdxShadow + 1
        let ring' : SplitSharedRing := {
          ring with
          descTable := writeIndexedEntries ring.descTable chainDescs
          indTables := setIndTable ring.indTables headSlot []
          availRing := ring.availRing.set availSlot headU16
          availIdx  := nextAvailIdx
        }
        let req : SplitDrvActiveReq := {
          headIdx            := headU16
          slots              := slots
          readable           := effRead
          writable           := effWrite
          writableCap        := writableCap
          indirectTableRange := none
        }
        let drv' : SplitDriverState := {
          drv with
          availIdxShadow       := nextAvailIdx
          publishedSinceNotify := drv.publishedSinceNotify + 1
          freeSlots            := drv.freeSlots.filter (fun s => !slots.contains s)
          activeReqs           := drv.activeReqs ++ [req]
        }
        some (ring', drv', req)

/-- High-level Split Driver 1-level `VIRTIO_F_INDIRECT_DESC` submission (§2.7.5.3.1, §2.7.13.1):
    1. Allocates `1` direct descriptor slot `headSlot` from `drv.freeSlots` and verifies
       `VIRTIO_F_INDIRECT_DESC` negotiation, table bounds (`1 ≤ entryCount ≤ cfg.size`), RAM
       coverage of the indirect table `⟨indTableAddr, 16 * entryCount⟩`, and `splitDrvBufferPolicyOk`.
    2. Formats a sequential 0-indexed indirect table `0 .. entryCount - 1` placing readable
       segments before writable segments (`splitDrvBuildDirectChainAux (List.range entryCount) segs`),
       writes the `VIRTQ_DESC_F_INDIRECT` pointer descriptor at `headSlot`, and exposes `headSlot`
       in `avail.ring` and `avail.idx`. -/
def splitDrvPublishIndirect
    (pol : QueuePolicy)
    (ram : RamLayout)
    (ring : SplitSharedRing)
    (drv : SplitDriverState)
    (indTableAddr : Addr)
    (readable writable : List GuestRange) : Option (SplitSharedRing × SplitDriverState × SplitDrvActiveReq) :=
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  let entryCount := segs.length
  let indReg : GuestRange := ⟨indTableAddr, splitDescStride * entryCount⟩
  if !drv.cfg.features.indirectDesc || drv.cfg.size == 0 || drv.cfg.size > MAX_QUEUE_SIZE ||
      entryCount == 0 || entryCount > drv.cfg.size || drv.activeReqs.length >= drv.cfg.size then
    none
  else
    match drv.freeSlots with
    | [] => none
    | headSlot :: _ =>
      if headSlot >= drv.cfg.size || drv.activeReqs.any (fun r => r.headIdx.toNat == headSlot) then
        none
      else if !ram.validRange indReg ||
          !splitDrvBufferPolicyOk pol ram drv.cfg drv.activeReqs entryCount readable writable (some indReg) then
        none
      else
        let ptrDesc : SplitDesc := {
          addr  := BitVec.ofNat 64 indTableAddr
          len   := BitVec.ofNat 32 (splitDescStride * entryCount)
          flags := VIRTQ_DESC_F_INDIRECT
          next  := 0
        }
        let indDescs := splitDrvBuildDirectChainAux (List.range entryCount) segs
        let effRead := readable.filter (fun r => r.len > 0)
        let effWrite := writable.filter (fun w => w.len > 0)
        let writableCap := (effWrite.map GuestRange.len).sum
        let headU16 := BitVec.ofNat 16 headSlot
        let availSlot := drv.availIdxShadow.toNat % drv.cfg.size
        let nextAvailIdx := drv.availIdxShadow + 1
        let ring' : SplitSharedRing := {
          ring with
          descTable := writeIndexedEntries ring.descTable [(headSlot, ptrDesc)]
          indTables := setIndTable ring.indTables headSlot indDescs
          availRing := ring.availRing.set availSlot headU16
          availIdx  := nextAvailIdx
        }
        let req : SplitDrvActiveReq := {
          headIdx            := headU16
          slots              := [headSlot]
          readable           := effRead
          writable           := effWrite
          writableCap        := writableCap
          indirectTableRange := some indReg
        }
        let drv' : SplitDriverState := {
          drv with
          availIdxShadow       := nextAvailIdx
          publishedSinceNotify := drv.publishedSinceNotify + 1
          freeSlots            := drv.freeSlots.filter (fun s => s != headSlot)
          activeReqs           := drv.activeReqs ++ [req]
        }
        some (ring', drv', req)

/-- Multi-lap stateful Split Driver available-buffer notification decision (§2.7.10.1, §2.7.13.4):
    - If `publishedSinceNotify == 0`, no new buffers were exposed since the last check (`false`).
    - Under `VIRTIO_F_EVENT_IDX`: notifies iff `publishedSinceNotify >= U16_MOD` (full `2^16`
      wraparound guard) OR `virtqNeedEvent availEvent drv.availIdxShadow drv.lastNotifiedAvail`.
    - Without `VIRTIO_F_EVENT_IDX`: notifies iff `(usedFlags &&& VIRTQ_USED_F_NO_NOTIFY) == 0`. -/
def splitDrvStatefulShouldNotify
    (drv : SplitDriverState) (usedFlags availEvent : BitVec 16) : Bool :=
  if drv.publishedSinceNotify == 0 then
    false
  else if drv.cfg.features.eventIdx then
    decide (drv.publishedSinceNotify >= U16_MOD) ||
    virtqNeedEvent availEvent drv.availIdxShadow drv.lastNotifiedAvail
  else
    (usedFlags &&& VIRTQ_USED_F_NO_NOTIFY) == 0

/-- Evaluate Split Driver available-buffer notification suppression after exposing descriptors
    (§2.7.13.4) and synchronize `lastNotifiedAvail := availIdxShadow`. -/
def splitDrvCheckAvailNotify
    (ring : SplitSharedRing) (drv : SplitDriverState) : SplitDriverState × Bool :=
  let shouldKick := splitDrvStatefulShouldNotify drv ring.usedFlags ring.availEvent
  let drv' : SplitDriverState := {
    drv with
    lastNotifiedAvail    := drv.availIdxShadow
    publishedSinceNotify := 0
  }
  (drv', shouldKick)

/-- Consume the oldest unconsumed Used Ring entry from `SplitSharedRing` (§2.7.14, §2.7.8.3):
    returns `none` when `ring.usedIdx == drv.lastSeenUsed` (handling spurious notifications as a
    no-op per §2.7.7.1), otherwise reclaims the completed request's descriptor slots and advances
    `lastSeenUsed` by `1`. -/
def splitDrvConsumeUsed
    (ring : SplitSharedRing) (drv : SplitDriverState) :
    Option (SplitDriverState × UsedElem × SplitDrvActiveReq) :=
  if drv.cfg.size == 0 || (ring.usedIdx - drv.lastSeenUsed).toNat == 0 then
    none
  else
    let usedSlot := drv.lastSeenUsed.toNat % drv.cfg.size
    match ring.usedRing[usedSlot]? with
    | none => none
    | some elem =>
      match drv.activeReqs.find? (fun r => r.headIdx.toNat == elem.id.toNat) with
      | none => none
      | some req =>
        let drv' : SplitDriverState := {
          drv with
          lastSeenUsed := drv.lastSeenUsed + 1
          freeSlots    := drv.freeSlots ++ req.slots
          activeReqs   := drv.activeReqs.erase req
        }
        some (drv', elem, req)

/-- Update Split Driver used-buffer notification hints (`avail.flags` and `used_event`, §2.7.7.1),
    enforcing `splitDriverAvailFlagsCheck`. -/
def splitDrvSetUsedNotifyHints
    (ring : SplitSharedRing) (drv : SplitDriverState)
    (newAvailFlags newUsedEvent : BitVec 16) : Option SplitSharedRing :=
  if !splitDriverAvailFlagsCheck drv.cfg.features newAvailFlags then
    none
  else
    some { ring with availFlags := newAvailFlags, usedEvent := newUsedEvent }

/-- Fuel-bounded Split Driver used-ring drain loop (§2.7.14). -/
def splitDrvDrainAllUsed (fuel : Nat) (ring : SplitSharedRing) (drv : SplitDriverState) :
    SplitDriverState × List UsedElem :=
  match fuel with
  | 0 => (drv, [])
  | fuel' + 1 =>
    match splitDrvConsumeUsed ring drv with
    | none => (drv, [])
    | some (drv1, elem, _) =>
      let (drvFinal, rest) := splitDrvDrainAllUsed fuel' ring drv1
      (drvFinal, elem :: rest)

/-- Corrected Split Driver disable-drain-enable-recheck polling routine (§2.7.14):
    1. Disables used-buffer notifications while draining `used.ring` up to `ring.usedIdx`.
    2. Re-enables notifications (`avail.flags := 0`, `used_event := drv1.lastSeenUsed`).
    3. Re-reads a concurrent `ringAfterEnable` snapshot; if new completions arrived between
       step 1 and step 2 (`lastSeenUsed != ringAfterEnable.usedIdx`), drains them as well and
       updates `used_event := drv2.lastSeenUsed` so no wakeup can be lost. -/
def splitDrvDrainUsedWithRecheck
    (ring : SplitSharedRing)
    (ringAfterEnable : SplitSharedRing)
    (drv : SplitDriverState) : SplitSharedRing × SplitDriverState × List UsedElem :=
  let (drv1, batch1) := splitDrvDrainAllUsed drv.cfg.size ring drv
  let reenabledRing : SplitSharedRing := {
    ringAfterEnable with
    availFlags := 0
    usedEvent  := drv1.lastSeenUsed
  }
  if drv1.lastSeenUsed == reenabledRing.usedIdx then
    (reenabledRing, drv1, batch1)
  else
    let (drv2, batch2) := splitDrvDrainAllUsed drv1.cfg.size reenabledRing drv1
    let finalRing : SplitSharedRing := {
      reenabledRing with
      availFlags := 0
      usedEvent  := drv2.lastSeenUsed
    }
    (finalRing, drv2, batch1 ++ batch2)

/-- Consume one `VIRTIO_F_IN_ORDER` batched Used Ring entry from `SplitSharedRing` (§2.7.9):
    looks up `elem.id` (the head index of the last buffer in the completed batch) in the FIFO
    `drv.activeReqs` list, computes `batchSize = idx + 1`, reclaims all descriptor slots across
    the entire batch (treating skipped prefix buffers as completely used per §2.7.9), and advances
    `drv.lastSeenUsed` by `batchSize` across the skipped `used.ring` slots. -/
def splitDrvConsumeUsedInOrder
    (ring : SplitSharedRing) (drv : SplitDriverState) :
    Option (SplitDriverState × UsedElem × List SplitDrvActiveReq) :=
  let pending := (ring.usedIdx - drv.lastSeenUsed).toNat
  if !drv.cfg.features.inOrder || drv.cfg.size == 0 || pending == 0 then
    none
  else
    let usedSlot := drv.lastSeenUsed.toNat % drv.cfg.size
    match ring.usedRing[usedSlot]? with
    | none => none
    | some elem =>
      match drv.activeReqs.findIdx? (fun r => r.headIdx.toNat == elem.id.toNat) with
      | none => none
      | some idx =>
        let batchSize := idx + 1
        if batchSize > pending then
          none
        else
          let batch := drv.activeReqs.take batchSize
          let restActive := drv.activeReqs.drop batchSize
          let reclaimedSlots := batch.foldr (fun r acc => r.slots ++ acc) []
          let drv' : SplitDriverState := {
            drv with
            lastSeenUsed := drv.lastSeenUsed + BitVec.ofNat 16 batchSize
            freeSlots    := drv.freeSlots ++ reclaimedSlots
            activeReqs   := restActive
          }
          some (drv', elem, batch)

/-! ## 2. Packed Virtqueue Driver State Machine (§2.8.20–§2.8.22) -/

/-- Driver-side tracking entry (`sgs[id]` in §2.8.21.3 / §2.8.22) for an active Packed request. -/
structure PackedDrvActiveReq where
  bufferId           : Nat
  slotCount          : Nat
  readable           : List GuestRange
  writable           : List GuestRange
  writableCap        : Nat
  indirectTableRange : Option GuestRange := none
  deriving DecidableEq, Repr

/-- Driver-local cross-request buffer non-aliasing check against all active Packed requests (`AMB-07`),
    operating purely over Driver-supplied ranges. -/
def packedDrvCrossActiveNoAlias
    (active : List PackedDrvActiveReq)
    (effRead effWrite : List GuestRange)
    (indRegOpt : Option GuestRange) : Bool :=
  indirectTableWritableDisjoint effRead indRegOpt &&
  active.all (fun r =>
    effWrite.all (fun w =>
      allDisjointFrom (r.readable ++ r.writable) w &&
      indirectTableWritableDisjoint [w] r.indirectTableRange) &&
    r.writable.all (fun w =>
      allDisjointFrom (effRead ++ effWrite) w &&
      indirectTableWritableDisjoint [w] indRegOpt))

/-- Pure Driver-local buffer, length, and aliasing validation for a Packed Virtqueue request
    (`readable` before `writable`, optional indirect table `indRegOpt`), with zero reference
    to Device state or Device chain walkers. -/
def packedDrvBufferPolicyOk
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (active : List PackedDrvActiveReq) (descCount : Nat)
    (readable writable : List GuestRange) (indRegOpt : Option GuestRange) : Bool :=
  let effRead := readable.filter (fun r => r.len > 0)
  let effWrite := writable.filter (fun w => w.len > 0)
  let writableCap := (effWrite.map GuestRange.len).sum
  effRead.all ram.validRange &&
  effWrite.all ram.validRange &&
  readable.all (fun r => decide (r.addr < U64_MOD) && decide (r.len < U32_MOD)) &&
  writable.all (fun w => decide (w.addr < U64_MOD)) &&
  decide (writableCap < U32_MOD) &&
  deviceChainLimitOk pol.maxChainDescriptors descCount &&
  (!pol.forbidBufferRingAliasing ||
    (allDisjointFrom (effRead ++ effWrite) cfg.packedDescArea &&
     allDisjointFrom (effRead ++ effWrite) cfg.packedDriverArea &&
     allDisjointFrom (effRead ++ effWrite) cfg.packedDeviceArea &&
     packedIndirectTableRingDisjoint cfg indRegOpt)) &&
  (!pol.forbidBufferSelfAliasing ||
    (chainWritableNoSelfAlias effRead effWrite &&
     indirectTableWritableDisjoint effWrite indRegOpt &&
     packedDrvCrossActiveNoAlias active effRead effWrite indRegOpt))

/-- Stateful Driver for a Packed Virtqueue (§2.8.1, §2.8.20, §2.8.21, §2.8.22). -/
structure PackedDriverState where
  cfg                       : VqConfig
  availCursor               : PackedIndex
  lastNotifiedAvail         : PackedIndex
  publishedSlotsSinceNotify : Nat
  usedCursor                : PackedIndex
  usedSlotsInRing           : Nat
  activeReqs                : List PackedDrvActiveReq
  deriving DecidableEq, Repr

/-- Initial Packed Virtqueue Driver state with both `availCursor` and `usedCursor`
    wrap counters initialized to `true` (`1`) and `index = 0` (§2.8.1). -/
@[oasis "packed.init.wrap_counter_and_zero_ring" decision]
def initPackedDriverState (cfg : VqConfig) : PackedDriverState :=
  { cfg                       := cfg
    availCursor               := { index := 0, wrapCounter := true }
    lastNotifiedAvail         := { index := 0, wrapCounter := true }
    publishedSlotsSinceNotify := 0
    usedCursor                := { index := 0, wrapCounter := true }
    usedSlotsInRing           := 0
    activeReqs                := [] }

/-- Build the sequence of `(slotIndex, PackedDesc)` writes for a direct Packed scatter-gather list
    starting at `cur` (§2.8.6, §2.8.21.1, §2.8.21.3):
    sets `VIRTQ_DESC_F_NEXT` on all but the last descriptor, places `bufferId` in the last
    descriptor, and sets `AVAIL = cur_j.wrapCounter`, `USED = !cur_j.wrapCounter` at each step. -/
def packedDrvBuildDirectListAux (ringSize bufferId : Nat) :
    PackedIndex → List (GuestRange × Bool) → List (Nat × PackedDesc)
  | _, [] => []
  | cur, [(reg, isW)] =>
    let baseFlags : BitVec 16 := if isW then VIRTQ_DESC_F_WRITE else 0#16
    [(cur.index,
      { addr  := BitVec.ofNat 64 reg.addr
        len   := BitVec.ofNat 32 reg.len
        id    := BitVec.ofNat 16 bufferId
        flags := packedEncodeAvailFlags baseFlags cur.wrapCounter })]
  | cur, (reg, isW) :: nextSeg :: rest =>
    let baseFlags : BitVec 16 :=
      (if isW then VIRTQ_DESC_F_WRITE else 0#16) ||| VIRTQ_DESC_F_NEXT
    let headPair :=
      (cur.index,
       { addr  := BitVec.ofNat 64 reg.addr
         len   := BitVec.ofNat 32 reg.len
         id    := 0#16
         flags := packedEncodeAvailFlags baseFlags cur.wrapCounter })
    headPair :: packedDrvBuildDirectListAux ringSize bufferId (cur.stepOne ringSize) (nextSeg :: rest)

/-- Format a sequential 0-indexed Packed 1-level indirect descriptor table placing readable
    segments before writable segments with only `VIRTQ_DESC_F_WRITE` set where applicable
    (§2.8.7, §2.8.19). -/
def packedDrvBuildIndirectEntries (readable writable : List GuestRange) : List PackedDesc :=
  readable.map (fun r => { addr := BitVec.ofNat 64 r.addr, len := BitVec.ofNat 32 r.len, id := 0#16, flags := 0#16 }) ++
  writable.map (fun w => { addr := BitVec.ofNat 64 w.addr, len := BitVec.ofNat 32 w.len, id := 0#16, flags := VIRTQ_DESC_F_WRITE })

/-- Stage tail descriptors `[1 .. n-1]` into `descRing` first and write head descriptor `0` last,
    enforcing §2.8.17 & §2.8.21.3 ("Don't mark the 1st descriptor available until all of them
    are ready"). -/
def packedDrvWriteTailThenHead (descRing : List PackedDesc) : List (Nat × PackedDesc) → List PackedDesc
  | [] => descRing
  | [single] => writeIndexedEntries descRing [single]
  | headPair :: tailPairs =>
    let afterTail := writeIndexedEntries descRing tailPairs
    writeIndexedEntries afterTail [headPair]

/-- Publish a direct Packed scatter-gather buffer `(readable, writable)` with `bufferId` into
    `PackedSharedRing` (§2.8.16, §2.8.17, §2.8.21.1, §2.8.21.3):
    1. Checks upfront ring space (`packedDrvSpaceBeforePublishOk`: `usedSlotsInRing + slotCount ≤ size`),
       distinct active `bufferId` (`< U16_MOD`), and pure Driver-local `packedDrvBufferPolicyOk`.
    2. Formats all descriptors with readable segments before writable segments and stages tail slots
       prior to the head descriptor (`packedDrvWriteTailThenHead`).
    3. Advances `drv.availCursor` by `slotCount` and records `(bufferId, slotCount)` in `activeReqs`. -/
@[oasis "packed.sg.ring_space_before_publish" decision]
def packedDrvPublishDirect
    (pol : QueuePolicy)
    (ram : RamLayout)
    (ring : PackedSharedRing)
    (drv : PackedDriverState)
    (bufferId : Nat)
    (readable writable : List GuestRange) :
    Option (PackedSharedRing × PackedDriverState × PackedDrvActiveReq) :=
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  let slotCount := segs.length
  if drv.cfg.size == 0 || drv.cfg.size > MAX_QUEUE_SIZE || drv.availCursor.index >= drv.cfg.size ||
      bufferId >= U16_MOD then
    none
  else if !packedDrvSpaceBeforePublishOk drv.cfg.size drv.usedSlotsInRing slotCount then
    none
  else if drv.activeReqs.length >= drv.cfg.size || drv.activeReqs.any (fun r => r.bufferId == bufferId) then
    none
  else if !packedDrvBufferPolicyOk pol ram drv.cfg drv.activeReqs slotCount readable writable none then
    none
  else
    let pairs := packedDrvBuildDirectListAux drv.cfg.size bufferId drv.availCursor segs
    let effRead := readable.filter (fun r => r.len > 0)
    let effWrite := writable.filter (fun w => w.len > 0)
    let writableCap := (effWrite.map GuestRange.len).sum
    let ring' : PackedSharedRing := {
      ring with
      descRing  := packedDrvWriteTailThenHead ring.descRing pairs
      indTables := setIndTable ring.indTables drv.availCursor.index []
    }
    let req : PackedDrvActiveReq := {
      bufferId           := bufferId
      slotCount          := slotCount
      readable           := effRead
      writable           := effWrite
      writableCap        := writableCap
      indirectTableRange := none
    }
    let drv' : PackedDriverState := {
      drv with
      availCursor               := drv.availCursor.advance drv.cfg.size slotCount
      publishedSlotsSinceNotify := drv.publishedSlotsSinceNotify + slotCount
      usedSlotsInRing           := drv.usedSlotsInRing + slotCount
      activeReqs                := drv.activeReqs ++ [req]
    }
    some (ring', drv', req)

/-- Publish a 1-level `VIRTIO_F_INDIRECT_DESC` Packed request occupying `1` direct ring slot at
    `drv.availCursor` referencing indirect table `⟨indTableAddr, 16 * entryCount⟩` formatted from
    `(readable, writable)` (§2.8.7, §2.8.19). -/
def packedDrvPublishIndirect
    (pol : QueuePolicy)
    (ram : RamLayout)
    (ring : PackedSharedRing)
    (drv : PackedDriverState)
    (bufferId : Nat)
    (indTableAddr : Addr)
    (readable writable : List GuestRange) :
    Option (PackedSharedRing × PackedDriverState × PackedDrvActiveReq) :=
  let indEntries := packedDrvBuildIndirectEntries readable writable
  let entryCount := indEntries.length
  let indReg : GuestRange := ⟨indTableAddr, packedDescStride * entryCount⟩
  if !drv.cfg.features.indirectDesc || drv.cfg.size == 0 || drv.cfg.size > MAX_QUEUE_SIZE ||
      drv.availCursor.index >= drv.cfg.size then
    none
  else if bufferId >= U16_MOD || entryCount == 0 || entryCount > drv.cfg.size then
    none
  else if !packedDrvSpaceBeforePublishOk drv.cfg.size drv.usedSlotsInRing 1 then
    none
  else if drv.activeReqs.length >= drv.cfg.size || drv.activeReqs.any (fun r => r.bufferId == bufferId) then
    none
  else if !ram.validRange indReg ||
      !packedDrvBufferPolicyOk pol ram drv.cfg drv.activeReqs entryCount readable writable (some indReg) then
    none
  else
    let ptrDesc : PackedDesc := {
      addr  := BitVec.ofNat 64 indTableAddr
      len   := BitVec.ofNat 32 (packedDescStride * entryCount)
      id    := BitVec.ofNat 16 bufferId
      flags := packedEncodeAvailFlags VIRTQ_DESC_F_INDIRECT drv.availCursor.wrapCounter
    }
    let effRead := readable.filter (fun r => r.len > 0)
    let effWrite := writable.filter (fun w => w.len > 0)
    let writableCap := (effWrite.map GuestRange.len).sum
    let ring' : PackedSharedRing := {
      ring with
      descRing  := ring.descRing.set drv.availCursor.index ptrDesc
      indTables := setIndTable ring.indTables drv.availCursor.index (indexedDescs indEntries)
    }
    let req : PackedDrvActiveReq := {
      bufferId           := bufferId
      slotCount          := 1
      readable           := effRead
      writable           := effWrite
      writableCap        := writableCap
      indirectTableRange := some indReg
    }
    let drv' : PackedDriverState := {
      drv with
      availCursor               := drv.availCursor.stepOne drv.cfg.size
      publishedSlotsSinceNotify := drv.publishedSlotsSinceNotify + 1
      usedSlotsInRing           := drv.usedSlotsInRing + 1
      activeReqs                := drv.activeReqs ++ [req]
    }
    some (ring', drv', req)

/-- Multi-lap stateful Packed Driver available-buffer notification decision (§2.8.10, §2.8.21.2):
    consults Device Event Suppression (`deviceEventMode`, `deviceEventOff`) across
    `[drv.lastNotifiedAvail .. drv.availCursor)` with a `>= 2 * cfg.size` full-cycle guard. -/
def packedDrvStatefulShouldNotify
    (drv : PackedDriverState) (mode : RingEventMode) (eventOff : PackedIndex) : Bool :=
  if drv.publishedSlotsSinceNotify == 0 then
    false
  else
    match mode with
    | .Disable  => false
    | .Reserved => false
    | .Enable   => true
    | .Desc     =>
      if drv.cfg.features.eventIdx then
        decide (drv.publishedSlotsSinceNotify >= 2 * drv.cfg.size) ||
        packedShouldSendNotify .Desc drv.cfg.size eventOff drv.lastNotifiedAvail drv.availCursor
      else
        true

/-- Evaluate Packed Driver available-buffer notification suppression and construct the normative
    `(next_off, next_wrap)` notification payload matching `drv.availCursor` (§2.8.16). -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" decision]
def packedDrvCheckAvailNotify
    (ring : PackedSharedRing) (drv : PackedDriverState) :
    PackedDriverState × Bool × Nat × Bool :=
  let shouldKick := packedDrvStatefulShouldNotify drv ring.deviceEventMode ring.deviceEventOff
  let drv' : PackedDriverState := {
    drv with
    lastNotifiedAvail         := drv.availCursor
    publishedSlotsSinceNotify := 0
  }
  (drv', shouldKick, drv.availCursor.index, drv.availCursor.wrapCounter)

/-- Poll `ring.descRing[drv.usedCursor.index]` for a completed Packed descriptor (§2.8.22):
    - Tests `AVAIL == usedWrap && USED == usedWrap` while ignoring `VIRTQ_DESC_F_NEXT`
      (`packedDrvConsumeUsedDesc`, §2.8.6) and reading `len` iff `VIRTQ_DESC_F_WRITE` is set (§2.8.4).
    - Looks up `req` by `id` (`sgs[id] = req.slotCount`), advances `drv.usedCursor` by
      `req.slotCount` slots, and returns those `req.slotCount` slots to free ring capacity. -/
def packedDrvConsumeUsed
    (ring : PackedSharedRing) (drv : PackedDriverState) :
    Option (PackedDriverState × Nat × Nat × PackedDrvActiveReq) :=
  if drv.cfg.size == 0 then
    none
  else
    match ring.descRing[drv.usedCursor.index]? with
    | none => none
    | some d =>
      match packedDrvConsumeUsedDesc drv.usedCursor.wrapCounter d with
      | none => none
      | some (bid, writtenLen) =>
        match drv.activeReqs.find? (fun r => r.bufferId == bid) with
        | none => none
        | some req =>
          let drv' : PackedDriverState := {
            drv with
            usedCursor      := drv.usedCursor.advance drv.cfg.size req.slotCount
            usedSlotsInRing := drv.usedSlotsInRing - req.slotCount
            activeReqs      := drv.activeReqs.erase req
          }
          some (drv', bid, writtenLen, req)

/-- Update Packed Driver Event Suppression structure (`driverEventMode`, `driverEventOff`, §2.8.10). -/
def packedDrvSetEventSuppression
    (ring : PackedSharedRing) (drv : PackedDriverState)
    (mode : RingEventMode) (eventOff : PackedIndex) : Option PackedSharedRing :=
  if !packedDevCheckEventParamsOk drv.cfg.features drv.cfg.size mode eventOff then
    none
  else
    some { ring with driverEventMode := mode, driverEventOff := eventOff }

/-- Fuel-bounded Packed Driver used-descriptor drain loop (§2.8.22). -/
def packedDrvDrainAllUsed (fuel : Nat) (ring : PackedSharedRing) (drv : PackedDriverState) :
    PackedDriverState × List (Nat × Nat) :=
  match fuel with
  | 0 => (drv, [])
  | fuel' + 1 =>
    match packedDrvConsumeUsed ring drv with
    | none => (drv, [])
    | some (drv1, bid, writtenLen, _) =>
      let (drvFinal, rest) := packedDrvDrainAllUsed fuel' ring drv1
      (drvFinal, (bid, writtenLen) :: rest)

/-- Packed Driver disable-drain-enable-recheck polling routine (§2.8.22):
    1. Drains all used descriptors currently visible in `ring`.
    2. Re-arms `DriverEventSuppression` (`.Desc` at `drv1.usedCursor` under `VIRTIO_F_EVENT_IDX`,
       or `.Enable` otherwise).
    3. Re-tests `ringAfterEnable` at `drv1.usedCursor`; if the device marked additional buffers
       used before step 2 became visible, drains them and re-arms at `drv2.usedCursor`. -/
def packedDrvDrainUsedWithRecheck
    (ring : PackedSharedRing)
    (ringAfterEnable : PackedSharedRing)
    (drv : PackedDriverState) : PackedSharedRing × PackedDriverState × List (Nat × Nat) :=
  let rearmMode : RingEventMode := if drv.cfg.features.eventIdx then .Desc else .Enable
  let (drv1, batch1) := packedDrvDrainAllUsed drv.cfg.size ring drv
  let reenabledRing : PackedSharedRing := {
    ringAfterEnable with
    driverEventMode := rearmMode
    driverEventOff  := drv1.usedCursor
  }
  if (packedDrvConsumeUsed reenabledRing drv1).isNone then
    (reenabledRing, drv1, batch1)
  else
    let (drv2, batch2) := packedDrvDrainAllUsed drv1.cfg.size reenabledRing drv1
    let finalRing : PackedSharedRing := {
      reenabledRing with
      driverEventMode := rearmMode
      driverEventOff  := drv2.usedCursor
    }
    (finalRing, drv2, batch1 ++ batch2)

/-- Consume one `VIRTIO_F_IN_ORDER` batched Packed used descriptor at `drv.usedCursor` (§2.8.8):
    tests `AVAIL == usedWrap && USED == usedWrap` (`packedDrvConsumeUsedDesc`), looks up `bid`
    (the Buffer ID of the last buffer in the completed batch) in the FIFO `drv.activeReqs` list,
    sums `batchSlots` across all buffers in the batch, and skips `drv.usedCursor` forward by
    `batchSlots` to where the next used descriptor will be written by the device. -/
def packedDrvConsumeUsedInOrder
    (ring : PackedSharedRing) (drv : PackedDriverState) :
    Option (PackedDriverState × Nat × Nat × List PackedDrvActiveReq) :=
  if !drv.cfg.features.inOrder || drv.cfg.size == 0 then
    none
  else
    match ring.descRing[drv.usedCursor.index]? with
    | none => none
    | some d =>
      match packedDrvConsumeUsedDesc drv.usedCursor.wrapCounter d with
      | none => none
      | some (bid, writtenLen) =>
        match drv.activeReqs.findIdx? (fun r => r.bufferId == bid) with
        | none => none
        | some idx =>
          let batchSize := idx + 1
          let batch := drv.activeReqs.take batchSize
          let restActive := drv.activeReqs.drop batchSize
          let batchSlots := (batch.map PackedDrvActiveReq.slotCount).sum
          if batchSlots > drv.usedSlotsInRing then
            none
          else
            let drv' : PackedDriverState := {
              drv with
              usedCursor      := drv.usedCursor.advance drv.cfg.size batchSlots
              usedSlotsInRing := drv.usedSlotsInRing - batchSlots
              activeReqs      := restActive
            }
            some (drv', bid, writtenLen, batch)

/-! ## 3. Byte-Coupled Concurrent Split Virtqueue Driver State Machine (§2.7) -/

/-- Address of `avail.flags` (`availRingAddr`, §2.7.6). -/
def availFlagsAddr (cfg : VqConfig) : Nat :=
  cfg.availRingAddr + splitRingHeaderLayout.offsetOf .flags (by decide)

/-- Address of `avail.idx` (`availRingAddr + 2`, §2.7.6). -/
def availIdxAddr (cfg : VqConfig) : Nat :=
  cfg.availRingAddr + splitRingHeaderLayout.offsetOf .idx (by decide)

/-- Address of `avail.ring[i]` (`availRingAddr + 4 + 2 * i`, §2.7.6). -/
def availSlotAddr (cfg : VqConfig) (i : Nat) : Nat :=
  cfg.availRingAddr + splitRingHeaderLayout.size + splitAvailEntryStride * i

/-- Address of `used_event` (`availRingAddr + 4 + 2 * size`, §2.7.6). -/
def usedEventAddr (cfg : VqConfig) : Nat :=
  availSlotAddr cfg cfg.size

/-- Address of `used.idx` (`usedRingAddr + 2`, §2.7.8). -/
def usedIdxAddr (cfg : VqConfig) : Nat :=
  cfg.usedRingAddr + splitRingHeaderLayout.offsetOf .idx (by decide)

/-- Address of `used.ring[slot]` (`usedRingAddr + 4 + 8 * slot`, §2.7.8). -/
def usedElemAddr (cfg : VqConfig) (slot : Nat) : Nat :=
  cfg.usedRingAddr + splitRingHeaderLayout.size + splitUsedElemStride * slot

/-- Address of `avail_event` (`usedRingAddr + 4 + 8 * size`, §2.7.8). -/
def availEventAddr (cfg : VqConfig) : Nat :=
  usedElemAddr cfg cfg.size

/-- Pairwise disjointness of the three split virtqueue areas (`desc`, `avail`, `used`). -/
def AreasDisjoint (cfg : VqConfig) : Prop :=
  cfg.splitDescArea.disjoint cfg.splitAvailArea ∧
  cfg.splitDescArea.disjoint cfg.splitUsedArea ∧
  cfg.splitAvailArea.disjoint cfg.splitUsedArea

/-- Overwrite `vals.length` contiguous bytes starting at `base` in `mem`. -/
def writeSpan (mem : GuestByteMem) (base : Nat) (vals : List UInt8) :
    GuestByteMem :=
  fun a =>
    if h : base ≤ a ∧ a < base + vals.length then
      vals[a - base]'(Nat.sub_lt_left_of_lt_add h.1 h.2)
    else mem a

/-- Helper for 2-byte little-endian fields read from `GuestByteMem`. -/
def readU16At (mem : GuestByteMem) (addr : Nat) : BitVec 16 :=
  decodeLE16 (mem addr) (mem (addr + 1))

/-- One active descriptor chain owned by the driver until reclaimed from the used ring. -/
structure ActiveChain where
  headIdx : BitVec 16
  trace   : List (Nat × SplitDesc)
  deriving DecidableEq, Repr

/-- Project an `ActiveChain` to its canonical `SplitDrvActiveReq` record. -/
def ActiveChain.toDrvActiveReq (ac : ActiveChain) : SplitDrvActiveReq :=
  let ds := ac.trace.map Prod.snd
  let effRead := (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange
  let effWrite := (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange
  { headIdx := ac.headIdx
    slots := ac.trace.map Prod.fst
    readable := effRead
    writable := effWrite
    writableCap := (effWrite.map GuestRange.len).sum
    indirectTableRange := none }

@[simp, oasis_helper]
theorem ActiveChain.toDrvActiveReq_headIdx (ac : ActiveChain) :
    ac.toDrvActiveReq.headIdx = ac.headIdx := rfl

@[simp, oasis_helper]
theorem ActiveChain.toDrvActiveReq_slots (ac : ActiveChain) :
    ac.toDrvActiveReq.slots = ac.trace.map Prod.fst := rfl

/-- Symmetric descriptor-slot disjointness between two `ActiveChain`s. -/
def DisjointChainSlots (a b : ActiveChain) : Prop :=
  ∀ p ∈ a.trace, p.1 ∉ b.trace.map Prod.fst

/-- Coupled shared-memory (`mem` and abstract `SplitSharedRing`) and canonical Split guest-driver
    state (`SplitDriverState`) for a split virtqueue.
    All currently exposed/live chains are partitioned into three disjoint lists:
    `unpopped` (exposed in `avail.ring[devNextAvail .. drv.availIdxShadow)`),
    `inFlight` (popped by the device, awaiting completion), and
    `completed` (completed in `used.ring`, awaiting driver `splitDrvConsumeUsed`). -/
structure DriverWorld where
  mem          : GuestByteMem
  ring         : SplitSharedRing
  drv          : SplitDriverState
  unpopped     : List ActiveChain
  inFlight     : List ActiveChain
  completed    : List ActiveChain
  devNextAvail : BitVec 16
  /-- Decision at the most recent available-buffer check, or `none` before the first check. -/
  lastAvailKick : Option Bool := none

/-- All currently active chains in `w`. -/
def DriverWorld.allActive (w : DriverWorld) : List ActiveChain :=
  w.unpopped ++ w.inFlight ++ w.completed

/-- Allocate the split used ring before activation. The driver zeroes `used.flags` in
    guest memory here (§2.7.10.1); subsequent updates belong to the device. -/
@[oasis "split.notify.drv_used_ring_flags_init" definition]
def DriverWorld.init (mem : GuestByteMem) (cfg : VqConfig) : DriverWorld :=
  let ring := initSplitSharedRing cfg
  { mem          := writeSpan mem cfg.usedRingAddr (encodeLE16 ring.usedFlags)
    ring         := ring
    drv          := initSplitDriverState cfg
    unpopped     := []
    inFlight     := []
    completed    := []
    devNextAvail := 0 }

/-- Global invariant of `DriverWorld` relative to `ram` and queue config `cfg`,
    coupling concrete byte memory `w.mem`, `SplitSharedRing`, and `SplitDriverState`. -/
structure DriverWorld.Inv (ram : RamLayout) (cfg : VqConfig) (w : DriverWorld) : Prop where
  cfg_eq             : w.drv.cfg = cfg
  wf                 : cfg.splitWF ram = true
  disjoint           : AreasDisjoint cfg
  cap                : w.allActive.length ≤ cfg.size
  pairwise_disjoint  : w.allActive.Pairwise DisjointChainSlots
  nodup_heads        : (w.allActive.map (·.headIdx)).Nodup
  activeReqs_perm    : w.drv.activeReqs.Perm (w.allActive.map ActiveChain.toDrvActiveReq)
  freeSlots_nodup    : w.drv.freeSlots.Nodup
  freeSlots_bounds   : ∀ s ∈ w.drv.freeSlots, s < cfg.size
  freeSlots_disjoint : ∀ ac ∈ w.allActive, ∀ p ∈ ac.trace, p.1 ∉ w.drv.freeSlots
  availFlags_ok      : splitDriverAvailFlagsCheck cfg.features w.ring.availFlags = true
  ring_availIdx_eq   : w.ring.availIdx = w.drv.availIdxShadow
  ring_descTable_len : w.ring.descTable.length = cfg.size
  ring_availRing_len : w.ring.availRing.length = cfg.size
  usedRing_len       : w.ring.usedRing.length = cfg.size
  usedIdx_eq         : w.ring.usedIdx = w.drv.lastSeenUsed + BitVec.ofNat 16 w.completed.length
  usedSlots_ok       : ∀ (j : Nat) (hj : j < w.completed.length),
    ∃ elem : UsedElem,
      w.ring.usedRing[(w.drv.lastSeenUsed.toNat + j) % cfg.size]? = some elem ∧
      elem.id = (w.completed[j]'hj).headIdx.zeroExtend 32
  unpopped_len       : w.unpopped.length =
    (w.drv.availIdxShadow - w.devNextAvail).toNat
  availIdx_eq        : readU16At w.mem (availIdxAddr cfg) = w.drv.availIdxShadow
  availFlags_eq      : readU16At w.mem (availFlagsAddr cfg) = w.ring.availFlags
  usedEvent_eq       : readU16At w.mem (usedEventAddr cfg) = w.ring.usedEvent
  slots_ok           : ∀ (j : Nat) (hj : j < w.unpopped.length),
    readU16At w.mem (availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size)) =
      (w.unpopped[j]'hj).headIdx
  chains_trace       : ∀ ac ∈ w.allActive,
    SplitChainTrace cfg
      (fun _ idx => readSplitDescAt w.mem cfg.descTableAddr idx)
      ac.headIdx.toNat ac.trace
  chains_oasis       : ∀ ac ∈ w.allActive,
    SplitChainAccepted (ChainPolicy.oasis true) ram
      (ac.trace.map Prod.snd)

/-- One cooperative guest-driver transition on `DriverWorld` (OASIS VIRTIO 1.4 §2.7),
    coupled to `SplitSharedRing` and `SplitDriverState`. -/
inductive DriverStep (ram : RamLayout) :
    DriverWorld → DriverWorld → Prop where
  /-- Stage one descriptor into an inactive descriptor-table slot (`idx < size`) in both
      `w.ring.descTable` and `w.mem`. -/
  | stageDesc {w : DriverWorld} (idx : Nat) (d : SplitDesc) :
      idx < w.drv.cfg.size →
      (∀ ac ∈ w.allActive, idx ∉ ac.trace.map Prod.fst) →
      DriverStep ram w
        { w with
          mem := writeSpan w.mem (w.drv.cfg.descTableAddr + splitDescStride * idx)
            (encodeSplitDescLE d)
          ring := { w.ring with descTable := w.ring.descTable.set idx d } }
  /-- Stage a head index into the driver's next unexposed `avail.ring` slot
      (`w.drv.availIdxShadow.toNat % w.drv.cfg.size`) in both `w.ring` and `w.mem`
      under the driver-local capacity condition `w.drv.activeReqs.length < w.drv.cfg.size`. -/
  | stageAvailSlot {w : DriverWorld} (headIdx : BitVec 16) :
      w.drv.activeReqs.length < w.drv.cfg.size →
      DriverStep ram w
        { w with
          mem := writeSpan w.mem
            (availSlotAddr w.drv.cfg (w.drv.availIdxShadow.toNat % w.drv.cfg.size))
            (encodeLE16 headIdx)
          ring :=
            { w.ring with
              availRing := w.ring.availRing.set
                (w.drv.availIdxShadow.toNat % w.drv.cfg.size) headIdx } }
  /-- Expose a fresh, slot-disjoint, OASIS-valid descriptor chain by advancing `avail.idx` by `1`
      mod `2^16` within queue capacity (§2.7.6.1 monotonic progress; never un-exposes), updating
      the ring, counting the publication for the next kick check, and reserving its slots. -/
  | publishAvail {w : DriverWorld} (ac : ActiveChain) :
      w.allActive.length < w.drv.cfg.size →
      ac.headIdx ∉ w.allActive.map (·.headIdx) →
      (∀ old ∈ w.allActive, DisjointChainSlots ac old) →
      readU16At w.mem (availSlotAddr w.drv.cfg (w.drv.availIdxShadow.toNat % w.drv.cfg.size)) =
        ac.headIdx →
      SplitChainTrace w.drv.cfg
        (fun _ idx => readSplitDescAt w.mem w.drv.cfg.descTableAddr idx)
        ac.headIdx.toNat ac.trace →
      SplitChainAccepted (ChainPolicy.oasis true) ram
        (ac.trace.map Prod.snd) →
      DriverStep ram w
        { w with
          mem := writeSpan w.mem (availIdxAddr w.drv.cfg)
            (encodeLE16 (w.drv.availIdxShadow + 1))
          ring := { w.ring with availIdx := w.drv.availIdxShadow + 1 }
          drv := { w.drv with
            availIdxShadow := w.drv.availIdxShadow + 1
            publishedSinceNotify := w.drv.publishedSinceNotify + 1
            freeSlots := w.drv.freeSlots.filter (fun s => !(ac.trace.map Prod.fst).contains s)
            activeReqs := w.drv.activeReqs ++ [ac.toDrvActiveReq] }
          unpopped := w.unpopped ++ [ac] }
  /-- Reclaim the oldest completed chain from `w.ring` and `w.completed` via
      `splitDrvConsumeUsed` (§2.7.8), freeing its descriptor slots back into `w.drv.freeSlots`
      without modifying `avail.idx`. -/
  | consumeUsed {w : DriverWorld} {ac : ActiveChain} {rest : List ActiveChain}
      {drv' : SplitDriverState} {elem : UsedElem} :
      w.completed = ac :: rest →
      splitDrvConsumeUsed w.ring w.drv = some (drv', elem, ac.toDrvActiveReq) →
      DriverStep ram w
        { w with
          drv := drv'
          completed := rest }
  /-- Update notification-suppression fields (`avail.flags`, `used_event`) via
      `splitDrvSetUsedNotifyHints` (§2.7.6, §2.7.10), enforcing `splitDriverAvailFlagsCheck`
      and leaving `avail.idx`, `avail.ring`, and `desc_table` untouched. -/
  | updateHints {w : DriverWorld} (flags usedEvent : BitVec 16)
      {ring' : SplitSharedRing} :
      splitDrvSetUsedNotifyHints w.ring w.drv flags usedEvent = some ring' →
      DriverStep ram w
        { w with
          mem := writeSpan
            (writeSpan w.mem (availFlagsAddr w.drv.cfg) (encodeLE16 flags))
            (usedEventAddr w.drv.cfg) (encodeLE16 usedEvent)
          ring := ring' }
  /-- Record the kick decision and advance the check boundary without writing the ring (§2.7.10.1). -/
  | checkAvailNotify {w : DriverWorld} :
      DriverStep ram w (let result := splitDrvCheckAvailNotify w.ring w.drv;
        { w with drv := result.1, lastAvailKick := some result.2 })
  /-- Stage payload bytes in guest memory at `addr` outside `splitDescArea`, `splitAvailArea`,
      and `splitUsedArea`. -/
  | stageBuffer {w : DriverWorld} (addr : Nat) (bytes : List UInt8) :
      GuestRange.disjoint ⟨addr, bytes.length⟩ w.drv.cfg.splitDescArea →
      GuestRange.disjoint ⟨addr, bytes.length⟩ w.drv.cfg.splitAvailArea →
      GuestRange.disjoint ⟨addr, bytes.length⟩ w.drv.cfg.splitUsedArea →
      DriverStep ram w
        { w with mem := writeSpan w.mem addr bytes }

/-- Reflexive-transitive closure of `DriverStep` (zero or more cooperative guest-driver steps). -/
inductive DriverStar (ram : RamLayout) (w₁ : DriverWorld) :
    DriverWorld → Prop where
  | refl : DriverStar ram w₁ w₁
  | tail {w₂ w₃ : DriverWorld} :
      DriverStar ram w₁ w₂ → DriverStep ram w₂ w₃ → DriverStar ram w₁ w₃

@[oasis_helper] theorem DriverStar.single {ram : RamLayout}
    {w₁ w₂ : DriverWorld}
    (h : DriverStep ram w₁ w₂) : DriverStar ram w₁ w₂ :=
  DriverStar.tail DriverStar.refl h

@[oasis_helper] theorem DriverStar.trans {ram : RamLayout}
    {w₁ w₂ w₃ : DriverWorld}
    (h₁ : DriverStar ram w₁ w₂) (h₂ : DriverStar ram w₂ w₃) :
    DriverStar ram w₁ w₃ := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hStep ih => exact DriverStar.tail ih hStep

@[oasis_helper] theorem DriverStar.head {ram : RamLayout}
    {w₁ w₂ w₃ : DriverWorld}
    (h₁ : DriverStep ram w₁ w₂) (h₂ : DriverStar ram w₂ w₃) :
    DriverStar ram w₁ w₃ :=
  DriverStar.trans (DriverStar.single h₁) h₂

/-- Device-side world update when popping the head of `w.unpopped` into `w.inFlight`. -/
def DriverWorld.devPop (w : DriverWorld) : DriverWorld :=
  match w.unpopped with
  | [] => w
  | ac :: rest =>
    { w with
      unpopped := rest
      inFlight := w.inFlight ++ [ac]
      devNextAvail := w.devNextAvail + 1 }

/-- Remove from `pend` all elements whose 0-based position appears in `positions`, preserving
    the relative order of all remaining elements. -/
def dropPositions {α : Type _} (pend : List α) (positions : List Nat) : List α :=
  (pend.zipIdx.filter (fun p => !positions.contains p.2)).map Prod.fst

/-- Return elements at 0-based positions `positions` in order. -/
def takeByPositions {α : Type _} (xs : List α) (positions : List Nat) : List α :=
  positions.filterMap (fun p => xs[p]?)

/-- Write `UsedElem` entries for `cs` into `usedRing` starting at free-running index `startIdx`
    mod `size`. -/
def writeUsedEntries (size : Nat) (usedRing : List UsedElem)
    (startIdx : Nat) (cs : List (ActiveChain × BitVec 32)) : List UsedElem :=
  match cs with
  | [] => usedRing
  | (ac, writtenLen) :: rest =>
    writeUsedEntries size
      (usedRing.set (startIdx % size) { id := ac.headIdx.zeroExtend 32, len := writtenLen })
      (startIdx + 1) rest

/-- Device-side world update when batch completion completes `completions`
    (`(inFlightPos, bytesWritten)` pairs) from `w.inFlight`, updating both `w.ring`
    (`usedRing` and `usedIdx`) and `w.inFlight`/`w.completed`. -/
def DriverWorld.devComplete (w : DriverWorld) (completions : List (Nat × BitVec 32)) : DriverWorld :=
  let takenWithLen := completions.filterMap (fun (p, len) => w.inFlight[p]?.map (·, len))
  let taken := takenWithLen.map Prod.fst
  let startIdx := w.drv.lastSeenUsed.toNat + w.completed.length
  { w with
    ring :=
      { w.ring with
        usedIdx := w.ring.usedIdx + BitVec.ofNat 16 taken.length
        usedRing := writeUsedEntries w.drv.cfg.size w.ring.usedRing startIdx takenWithLen }
    inFlight := dropPositions w.inFlight (completions.map Prod.fst)
    completed := w.completed ++ taken }

end LeanVirtio
