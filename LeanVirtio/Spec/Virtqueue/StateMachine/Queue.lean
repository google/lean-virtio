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
# Stateful Virtqueue Transition Machine & Shared Ring State (§2.7, §2.8)

Unified stateful Split & Packed device/driver transitions, aliasing invariants,
fault taxonomy (`DEVICE_NEEDS_RESET`), clause checkers, and shared ring models.
-/
module

public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio

/-- Feature-gated Virtqueue layout well-formedness (§2.7, §2.8):
    dispatches between `cfg.packedWF ram` when `VIRTIO_F_RING_PACKED` is negotiated
    (`cfg.features.ringPacked = true`) and `cfg.splitWF ram` otherwise. -/
@[oasis "packed.feature.ring_packed" decision]
def VqConfig.layoutWF (cfg : VqConfig) (ram : RamLayout) : Bool :=
  if cfg.features.ringPacked then cfg.packedWF ram else cfg.splitWF ram

/-- Feature-gated layout characterization (§2.8): `cfg.layoutWF ram = true` holds iff either
    `PackedRingFeatureNegotiated cfg` and `cfg.packedWF ram = true`, or
    `¬ PackedRingFeatureNegotiated cfg` and `cfg.splitWF ram = true`. -/
@[oasis "packed.feature.ring_packed" refinement]
theorem layoutWF_iff_feature_dispatch (cfg : VqConfig) (ram : RamLayout) :
    cfg.layoutWF ram = true ↔
      (PackedRingFeatureNegotiated cfg ∧ cfg.packedWF ram = true) ∨
      (¬ PackedRingFeatureNegotiated cfg ∧ cfg.splitWF ram = true) := by
  unfold VqConfig.layoutWF PackedRingFeatureNegotiated
  cases cfg.features.ringPacked <;> simp

/-! ## Parameterized Policy (`QueuePolicy`) -/

/-- Parameterized Virtqueue policy capturing OASIS VIRTIO 1.4 implementation degrees of freedom:
    - `chainPolicy`: descriptor-chain policy (`AMB-01` zero-len read-after-write).
    - `maxChainDescriptors`: optional device sub-`size` descriptor limit per chain
      (§2.7.4.1 `split.framing.device_chain_limit`, §2.8.17 `packed.sg.device_list_limit`).
    - `checkAvailIdxBounds`: whether out-of-bounds `avail.idx` jumps (`(availIdx - nextAvail).toNat > cfg.size`)
      or out-of-range Packed notification offsets (`>= cfg.size`) trigger a fault (§2.7.6.1, §2.8.16).
    - `checkDriverEventParams`: whether `.checkUsedNotify` validates `splitDevCheckAvailFlagsOk` (§2.7.7.1)
      and `packedDevCheckEventParamsOk` (§2.8.10.1).
    - `checkPackedNotifyPayload`: whether Packed `.kick` validates that `(notifOff, notifWrap)`
      is reachable within `0 .. cfg.size` slots from `st.usedCursor` (§2.8.16).
    - `forbidBufferRingAliasing`: whether buffer ranges overlapping virtqueue areas are rejected
      as a protocol violation (`AMB-07`).
    - `forbidBufferSelfAliasing`: whether writable buffer ranges overlapping another buffer range
      within the same chain are rejected (`AMB-07`).
    - `forbidInFlightCollision`: whether duplicate in-flight IDs, capacity overflow, or device-owned
      slot collisions are rejected. -/
structure QueuePolicy where
  chainPolicy              : ChainPolicy := ChainPolicy.oasis true
  maxChainDescriptors      : Option Nat := none
  checkAvailIdxBounds      : Bool := true
  checkDriverEventParams   : Bool := true
  checkPackedNotifyPayload : Bool := true
  forbidBufferRingAliasing : Bool := true
  forbidBufferSelfAliasing : Bool := true
  forbidInFlightCollision  : Bool := true
  deriving DecidableEq, Repr, Inhabited

namespace QueuePolicy

/-- Strict OASIS conformance policy (`DEVICE_NEEDS_RESET` on any violation, full aliasing, flag, & kick checks). -/
def oasisStrict : QueuePolicy := {}

end QueuePolicy

/-! ## Buffer-Ring and Intra-Chain Aliasing Predicates (`AMB-07`) -/

/-- Check that every range in `regs` is disjoint from `target`. -/
def allDisjointFrom (regs : List GuestRange) (target : GuestRange) : Bool :=
  regs.all (fun r => GuestRange.disjointBool r target)

/-- Check that a list of guest physical address ranges is pairwise disjoint. -/
def pairwiseDisjointBool : List GuestRange → Bool
  | [] => true
  | r :: rs => allDisjointFrom rs r && pairwiseDisjointBool rs

/-- Check that all buffer ranges of a Split request are disjoint from the Split Virtqueue's
    Descriptor Table, Available Ring, and Used Ring (`AMB-07`). -/
def splitChainRingDisjoint (cfg : VqConfig) (vc : ValidatedChain) : Bool :=
  let allBufs := vc.readable ++ vc.writable
  allDisjointFrom allBufs cfg.splitDescArea &&
  allDisjointFrom allBufs cfg.splitAvailArea &&
  allDisjointFrom allBufs cfg.splitUsedArea

/-- Check that all buffer ranges of a Packed request are disjoint from the Packed Virtqueue's
    Descriptor Ring, Driver Event Suppression structure, and Device Event Suppression structure (`AMB-07`). -/
def packedChainRingDisjoint (cfg : VqConfig) (vc : ValidatedPackedChain) : Bool :=
  let allBufs := vc.readable ++ vc.writable
  allDisjointFrom allBufs cfg.packedDescArea &&
  allDisjointFrom allBufs cfg.packedDriverArea &&
  allDisjointFrom allBufs cfg.packedDeviceArea

/-- Check that writable buffer ranges are pairwise disjoint and disjoint from all readable ranges
    within the same descriptor chain (`AMB-07`). -/
def chainWritableNoSelfAlias (readable writable : List GuestRange) : Bool :=
  pairwiseDisjointBool writable &&
  writable.all (fun w => allDisjointFrom readable w)

/-- Check that an optional Split indirect descriptor table range is disjoint from the Split
    Descriptor Table, Available Ring, and Used Ring (`AMB-07`). -/
def splitIndirectTableRingDisjoint (cfg : VqConfig) : Option GuestRange → Bool
  | none => true
  | some indReg =>
    GuestRange.disjointBool indReg cfg.splitDescArea &&
    GuestRange.disjointBool indReg cfg.splitAvailArea &&
    GuestRange.disjointBool indReg cfg.splitUsedArea

/-- Check that an optional Packed indirect descriptor table range is disjoint from the Packed
    Descriptor Ring, Driver Event Suppression, and Device Event Suppression structures (`AMB-07`). -/
def packedIndirectTableRingDisjoint (cfg : VqConfig) : Option GuestRange → Bool
  | none => true
  | some indReg =>
    GuestRange.disjointBool indReg cfg.packedDescArea &&
    GuestRange.disjointBool indReg cfg.packedDriverArea &&
    GuestRange.disjointBool indReg cfg.packedDeviceArea

/-- Check that all writable buffer ranges are disjoint from an optional indirect descriptor
    table range so device payload writes cannot overwrite the indirect table (`AMB-07`). -/
def indirectTableWritableDisjoint (writable : List GuestRange) : Option GuestRange → Bool
  | none => true
  | some indReg => allDisjointFrom writable indReg

/-! ## Totalized Fault Taxonomy (`DEVICE_NEEDS_RESET`) -/

/-- Explicit protocol fault reasons that trigger `DEVICE_NEEDS_RESET` (§2.7.5, §2.8.15). -/
inductive QueueFaultReason where
  | availJumpBeyondQueueSize (availIdx : BitVec 16) (nextAvail : BitVec 16) (size : Nat)
  | availHeadOutOfBounds (headIdx : Nat) (size : Nat)
  | duplicateInFlightId (id : Nat)
  | inFlightCapacityExceeded (inFlightCount : Nat) (size : Nat)
  | slotAlreadyDeviceOwned (slot : Nat)
  | invalidNotificationPayload (notifOff : Nat) (size : Nat)
  | invalidNotificationWrap (notifOff : Nat) (notifWrap : Bool) (availCur : PackedIndex)
  | splitChainError (err : SplitIndirectError)
  | packedChainError (err : PackedIndirectError)
  | chainLimitExceeded (steps : Nat) (limit : Nat)
  | bufferAliasesRing
  | bufferSelfAliasing
  | invalidCompletionId (id : Nat)
  | inOrderCompletionViolation (expectedId : Nat) (actualId : Nat)
  | writeExceedsWritableCapacity (bytesWritten : Nat) (writableCap : Nat)
  | writeLengthOverflow32 (bytesWritten : Nat)
  | usedFlagsNonZeroWithEventIdx (usedFlags : BitVec 16)
  | invalidUsedFlags (usedFlags : BitVec 16)
  | invalidAvailFlags (availFlags : BitVec 16)
  deriving DecidableEq, Repr

/-! ## Stateful Split Virtqueue Transition Machine (§2.7) -/

/-- An in-flight Split Virtqueue request popped from the Available Ring and awaiting completion. -/
structure SplitInFlightReq where
  headIdx      : BitVec 16
  readable     : List GuestRange
  writable     : List GuestRange
  writableCap  : Nat
  stepsVisited : Nat
  deriving DecidableEq, Repr

/-- Check that a Split request's buffers and indirect table do not alias any in-flight request's
    writable buffers (nor vice versa), and that its indirect table does not overlap its own readable
    buffers (`AMB-07`). -/
def splitCrossReqNoAlias (inFlight : List SplitInFlightReq) (vc : ValidatedChain) : Bool :=
  indirectTableWritableDisjoint vc.readable vc.indirectTableRange &&
  inFlight.all (fun r =>
    vc.writable.all (fun w => allDisjointFrom (r.readable ++ r.writable) w) &&
    r.writable.all (fun w =>
      allDisjointFrom (vc.readable ++ vc.writable) w &&
      indirectTableWritableDisjoint [w] vc.indirectTableRange))

/-- Stateful Split Virtqueue device state (§2.7).
    `lastCheckedUsed` records `nextUsed` at the most recent `.checkUsedNotify` evaluation, and
    `completedSinceCheck` counts completions since that check. -/
structure SplitDevState where
  cfg                 : VqConfig
  nextAvail           : BitVec 16
  nextUsed            : BitVec 16
  lastCheckedUsed     : BitVec 16
  completedSinceCheck : Nat
  inFlight            : List SplitInFlightReq
  usedFlags           : BitVec 16
  availEvent          : BitVec 16
  usedRing            : List (Nat × UsedElem)
  needsReset          : Bool
  faultReason         : Option QueueFaultReason
  deriving DecidableEq, Repr

/-- Initial Split Virtqueue device state after queue reset (§2.7). -/
def initSplitDevState (cfg : VqConfig) : SplitDevState :=
  { cfg                 := cfg
    nextAvail           := 0
    nextUsed            := 0
    lastCheckedUsed     := 0
    completedSinceCheck := 0
    inFlight            := []
    usedFlags           := 0
    availEvent          := 0
    usedRing            := []
    needsReset          := false
    faultReason         := none }

/-- Stateful Split Virtqueue driver state (§2.7). -/
structure SplitDrvState where
  cfg              : VqConfig
  availIdx         : BitVec 16
  lastConsumedUsed : BitVec 16
  availFlags       : BitVec 16
  usedEvent        : BitVec 16
  activeHeads      : List (BitVec 16)
  deriving DecidableEq, Repr

/-- Initial Split Virtqueue driver state (§2.7). -/
def initSplitDrvState (cfg : VqConfig) : SplitDrvState :=
  { cfg              := cfg
    availIdx         := 0
    lastConsumedUsed := 0
    availFlags       := 0
    usedEvent        := 0
    activeHeads      := [] }

/-- §2.7.6.1 (`split.avail.monotonic_idx`): A driver `avail.idx` update from `oldAvailIdx` to
    `newAvailIdx` is valid iff `size ≤ MAX_QUEUE_SIZE` and the modular delta
    `(newAvailIdx - oldAvailIdx).toNat` does not exceed remaining queue capacity
    `size - inFlightCount` (the driver MUST NOT decrement `avail.idx`). -/
@[oasis "split.avail.monotonic_idx" decision]
def splitAvailMonotonicOk (size : Nat) (inFlightCount : Nat) (oldAvailIdx newAvailIdx : BitVec 16) : Bool :=
  let delta := (newAvailIdx - oldAvailIdx).toNat
  decide (size ≤ MAX_QUEUE_SIZE) && decide (inFlightCount + delta ≤ size)

/-- §2.7.7.1 (`split.notify.drv_handle_spurious`): When the driver receives a device notification
    and `devUsedIdx == st.lastConsumedUsed`, the driver handles the spurious notification as an
    idempotent no-op. -/
@[oasis "split.notify.drv_handle_spurious" decision]
def splitDrvHandleNotification (st : SplitDrvState) (devUsedIdx : BitVec 16) : SplitDrvState × Nat :=
  if devUsedIdx == st.lastConsumedUsed then
    (st, 0)
  else
    ({ st with lastConsumedUsed := devUsedIdx }, (devUsedIdx - st.lastConsumedUsed).toNat)

/-- §2.7.8.3 (`split.used.drv_ignore_beyond_len`): When consuming a Used Ring element `elem` for a
    request with writable buffer byte stream `writableBytes : List UInt8`, the driver MUST only trust
    the first `elem.len.toNat` bytes and ignore any trailing bytes beyond `elem.len.toNat`. -/
@[oasis "split.used.drv_ignore_beyond_len" decision]
def splitDrvConsumeUsedBytes (elem : UsedElem) (writableBytes : List UInt8) : List UInt8 :=
  writableBytes.take elem.len.toNat

/-- Multi-lap stateful Split used-buffer notification decision (§2.7.7.2):
    - If `completedSinceCheck == 0`, no Used descriptors were produced since the most recent
      `.checkUsedNotify` evaluation (`false`).
    - Under `VIRTIO_F_EVENT_IDX`: notifies iff `completedSinceCheck >= U16_MOD` (a full `2^16` modular
      wraparound occurred since `lastCheckedUsed`, the `nextUsed` cursor recorded at the most recent
      `.checkUsedNotify` evaluation, preventing silent notification loss) OR
      `virtqNeedEvent usedEvent st.nextUsed st.lastCheckedUsed == true`.
    - Without `VIRTIO_F_EVENT_IDX`: notifies iff `(availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0`. -/
def splitStatefulShouldNotify
    (st : SplitDevState) (availFlags usedEvent : BitVec 16) : Bool :=
  if st.completedSinceCheck == 0 then
    false
  else if st.cfg.features.eventIdx then
    decide (st.completedSinceCheck >= U16_MOD) ||
    virtqNeedEvent usedEvent st.nextUsed st.lastCheckedUsed
  else
    (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0

/-- Helper to record a protocol fault on `SplitDevState` (`DEVICE_NEEDS_RESET`). -/
def applySplitFault (st : SplitDevState) (reason : QueueFaultReason) : SplitDevState :=
  { st with needsReset := true, faultReason := some reason }

/-- Result of a single Split Virtqueue device step. -/
inductive SplitStepOutcome where
  | haltedNeedsReset
  | spuriousKick
  | popped (req : SplitInFlightReq)
  | completed (elem : UsedElem) (lenWrittenPriorToIdx : Bool)
  | notified (sent : Bool)
  | eventIdxUpdated
  | resetDone
  | faultTriggered (reason : QueueFaultReason)
  deriving DecidableEq, Repr

/-- Input actions for the stateful Split Virtqueue device transition system (§2.7). -/
inductive SplitQueueAction where
  | kick (availIdx : BitVec 16)
  | popAvail (availIdx : BitVec 16) (availHead : BitVec 16)
      (directDescs : List (Nat × SplitDesc)) (indDescs : List (Nat × SplitDesc))
  | completeUsed (headIdx : BitVec 16) (bytesWritten : Nat)
  | checkUsedNotify (availFlags : BitVec 16) (usedEvent : BitVec 16)
  | updateAvailEvent (newUsedFlags : BitVec 16) (newAvailEvent : BitVec 16)
  | resetQueue
  deriving DecidableEq, Repr

/-- Build a finite lookup oracle from an association list of `(idx, desc)` pairs. -/
def oracleOfSplitList (entries : List (Nat × SplitDesc)) : StepIdx → Nat → Option SplitDesc :=
  fun _ idx => (entries.find? (fun p => p.1 == idx)).map Prod.snd

/-- Execute a single deterministic step of the Split Virtqueue device state machine (§2.7.4.1, §2.7.7.1, §2.7.10.2). -/
@[oasis "split.notify.dev_handle_spurious" decision,
  oasis "split.notify.drv_used_flags_no_event_idx" decision,
  oasis "split.notify.drv_used_flags_event_idx" decision,
  oasis "split.notify.dev_used_event_idx" decision,
  oasis "split.notify.dev_avail_flags_no_event_idx" decision,
  oasis "split.notify.dev_avail_flags_event_idx" decision]
def stepSplitQueue
    (pol : QueuePolicy)
    (ram : RamLayout)
    (st : SplitDevState)
    (act : SplitQueueAction) : SplitDevState × SplitStepOutcome :=
  if act != .resetQueue && st.needsReset then
    (st, .haltedNeedsReset)
  else
    match act with
    | .resetQueue => (initSplitDevState st.cfg, .resetDone)
    | .kick availIdx =>
      -- §2.7.10.2 (`split.notify.dev_handle_spurious`):
      -- Spurious notifications when `availIdx == st.nextAvail` are handled cleanly as no-ops;
      -- if `availIdx` jumped ahead by more than `cfg.size`, reject under `pol.checkAvailIdxBounds`.
      let pending := (availIdx - st.nextAvail).toNat
      if pol.checkAvailIdxBounds && pending > st.cfg.size then
        let reason := QueueFaultReason.availJumpBeyondQueueSize availIdx st.nextAvail st.cfg.size
        (applySplitFault st reason, .faultTriggered reason)
      else
        (st, .spuriousKick)
    | .popAvail availIdx availHead directDescs indDescs =>
      let pending := (availIdx - st.nextAvail).toNat
      if pol.checkAvailIdxBounds && pending > st.cfg.size then
        let reason := QueueFaultReason.availJumpBeyondQueueSize availIdx st.nextAvail st.cfg.size
        (applySplitFault st reason, .faultTriggered reason)
      else if pending == 0 then
        (st, .spuriousKick)
      else if availHead.toNat >= st.cfg.size then
        let reason := QueueFaultReason.availHeadOutOfBounds availHead.toNat st.cfg.size
        (applySplitFault st reason, .faultTriggered reason)
      else if pol.forbidInFlightCollision && st.inFlight.length >= st.cfg.size then
        let reason := QueueFaultReason.inFlightCapacityExceeded st.inFlight.length st.cfg.size
        (applySplitFault st reason, .faultTriggered reason)
      else if pol.forbidInFlightCollision && st.inFlight.any (fun r => r.headIdx == availHead) then
        let reason := QueueFaultReason.duplicateInFlightId availHead.toNat
        (applySplitFault st reason, .faultTriggered reason)
      else
        let directRd := oracleOfSplitList directDescs
        let indRd    := oracleOfSplitList indDescs
        match chainSpecWithIndirect pol.chainPolicy st.cfg ram directRd indRd availHead.toNat with
        | .error err =>
          let reason := QueueFaultReason.splitChainError err
          (applySplitFault st reason, .faultTriggered reason)
        | .ok vc =>
          let indRegOpt := vc.indirectTableRange
          if !deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited then
            let lim := pol.maxChainDescriptors.getD st.cfg.size
            let reason := QueueFaultReason.chainLimitExceeded vc.stepsVisited lim
            (applySplitFault st reason, .faultTriggered reason)
          else if pol.forbidBufferRingAliasing &&
              (!splitChainRingDisjoint st.cfg vc || !splitIndirectTableRingDisjoint st.cfg indRegOpt) then
            let reason := QueueFaultReason.bufferAliasesRing
            (applySplitFault st reason, .faultTriggered reason)
          else if pol.forbidBufferSelfAliasing &&
              (!chainWritableNoSelfAlias vc.readable vc.writable ||
               !indirectTableWritableDisjoint vc.writable indRegOpt ||
               !splitCrossReqNoAlias st.inFlight vc) then
            let reason := QueueFaultReason.bufferSelfAliasing
            (applySplitFault st reason, .faultTriggered reason)
          else
            let writableCap := (vc.writable.map GuestRange.len).sum
            let req : SplitInFlightReq := {
              headIdx      := availHead
              readable     := vc.readable
              writable     := vc.writable
              writableCap  := writableCap
              stepsVisited := vc.stepsVisited
            }
            let st' : SplitDevState := {
              st with
              nextAvail := st.nextAvail + 1
              inFlight  := st.inFlight ++ [req]
            }
            (st', .popped req)
    | .completeUsed headIdx bytesWritten =>
      match st.inFlight.find? (fun r => r.headIdx == headIdx) with
      | none =>
        let reason := QueueFaultReason.invalidCompletionId headIdx.toNat
        (applySplitFault st reason, .faultTriggered reason)
      | some req =>
        if st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some headIdx) then
          let expected := (st.inFlight.head?.map SplitInFlightReq.headIdx).getD 0
          let reason := QueueFaultReason.inOrderCompletionViolation expected.toNat headIdx.toNat
          (applySplitFault st reason, .faultTriggered reason)
        else if bytesWritten > req.writableCap then
          let reason := QueueFaultReason.writeExceedsWritableCapacity bytesWritten req.writableCap
          (applySplitFault st reason, .faultTriggered reason)
        else if bytesWritten >= U32_MOD then
          let reason := QueueFaultReason.writeLengthOverflow32 bytesWritten
          (applySplitFault st reason, .faultTriggered reason)
        else
          -- §2.7.8.2 (`split.used.len_prior_to_idx`):
          -- Construct `UsedElem` with `len := bytesWritten < U32_MOD` and commit to `usedRing` slot
          -- prior to advancing `nextUsed`.
          let elem : UsedElem := { id := headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten }
          let slot := st.nextUsed.toNat % st.cfg.size
          let usedRing' := (slot, elem) :: st.usedRing.filter (fun p => p.1 != slot)
          let st' : SplitDevState := {
            st with
            nextUsed            := st.nextUsed + 1
            completedSinceCheck := st.completedSinceCheck + 1
            inFlight            := st.inFlight.erase req
            usedRing            := usedRing'
          }
          (st', .completed elem true)
    | .checkUsedNotify availFlags usedEvent =>
      if pol.checkDriverEventParams && !splitDevCheckAvailFlagsOk availFlags then
        let reason := QueueFaultReason.invalidAvailFlags availFlags
        (applySplitFault st reason, .faultTriggered reason)
      else
        let sent := splitStatefulShouldNotify st availFlags usedEvent
        let st' : SplitDevState := {
          st with
          lastCheckedUsed     := st.nextUsed
          completedSinceCheck := 0
        }
        (st', .notified sent)
    | .updateAvailEvent newUsedFlags newAvailEvent =>
      if !splitDeviceUsedFlagsCheck st.cfg.features newUsedFlags then
        let reason :=
          if st.cfg.features.eventIdx then
            QueueFaultReason.usedFlagsNonZeroWithEventIdx newUsedFlags
          else
            QueueFaultReason.invalidUsedFlags newUsedFlags
        (applySplitFault st reason, .faultTriggered reason)
      else
        let st' : SplitDevState := {
          st with
          usedFlags  := newUsedFlags
          availEvent := newAvailEvent
        }
        (st', .eventIdxUpdated)

/-- Execute a multi-step trace of Split Virtqueue actions, returning the final state and outcome log. -/
def runSplitQueueTrace
    (pol : QueuePolicy)
    (ram : RamLayout)
    (st : SplitDevState) : List SplitQueueAction → SplitDevState × List SplitStepOutcome
  | [] => (st, [])
  | act :: rest =>
    let (st', out) := stepSplitQueue pol ram st act
    let (stFinal, outs) := runSplitQueueTrace pol ram st' rest
    (stFinal, out :: outs)

/-! ## Declarative & Executable Split Virtqueue Clause Specifications (§2.7.4.1, §2.7.5.2, §2.7.5.3.1, §2.7.6.1, §2.7.7.1, §2.7.8.2, §2.7.8.3, §2.7.10.2) -/

/-- §2.7.4.1 (`split.framing.device_chain_limit`): Declarative specification for the optional
    per-chain descriptor limit enforced by a Split Virtqueue device (`pol.maxChainDescriptors`). -/
@[oasis "split.framing.device_chain_limit" definition]
def SplitDeviceChainLimitOk (pol : QueuePolicy) (stepsVisited : Nat) : Prop :=
  ∀ lim, pol.maxChainDescriptors = some lim → stepsVisited ≤ lim

/-- §2.7.4.1 (`split.framing.device_chain_limit`): Executable check that a Split descriptor chain's
    visited descriptor count respects `pol.maxChainDescriptors`. -/
@[oasis "split.framing.device_chain_limit" decision]
def splitDeviceChainLimitCheck (pol : QueuePolicy) (stepsVisited : Nat) : Bool :=
  deviceChainLimitOk pol.maxChainDescriptors stepsVisited

/-- §2.7.5.2 (`split.desc.in_order_next_offsets`): Under `VIRTIO_F_IN_ORDER` (`cfg.features.inOrder = true`),
    every Split descriptor at table offset `x < cfg.size` with `VRING_DESC_F_NEXT` (`hasNext`) set
    MUST set `next = 0` when `x + 1 = cfg.size` (i.e. `x = cfg.size - 1`) and `next = x + 1`
    otherwise. -/
@[oasis "split.desc.in_order_next_offsets" definition]
def SplitChainInOrderNextOffsetsOk (cfg : VqConfig)
    (tr : List (Nat × SplitDesc)) : Prop :=
  cfg.features.inOrder = true →
    ∀ p ∈ tr, p.1 < cfg.size ∧
      (p.2.hasNext = true →
        p.2.next.toNat = (if p.1 + 1 = cfg.size then 0 else p.1 + 1))

/-- §2.7.5.2 (`split.desc.in_order_next_offsets`): Executable check for `VIRTIO_F_IN_ORDER`
    sequential `next` offsets across a Split descriptor table trace. -/
@[oasis "split.desc.in_order_next_offsets" decision]
def splitChainInOrderNextOffsetsCheck (cfg : VqConfig)
    (tr : List (Nat × SplitDesc)) : Bool :=
  !cfg.features.inOrder ||
  tr.all (fun p => decide (p.1 < cfg.size) && splitRingInOrderNextOk cfg.size p.1 p.2)

/-- Recursive helper checking `isIndirect = false` and sequential `next = idx + 1` under `inOrder`
    starting from 0-based table entry `idx` (§2.7.5.3.1). -/
def splitIndirectEntriesSeqOk (inOrder : Bool) : Nat → List SplitDesc → Bool
  | _, [] => true
  | idx, d :: rest =>
    !d.isIndirect &&
    (!inOrder || splitIndirectInOrderNextOk idx d) &&
    splitIndirectEntriesSeqOk inOrder (idx + 1) rest

/-- §2.7.5.3.1 (`split.indirect.driver_table_rules`): Driver-side well-formedness rules for a Split
    indirect descriptor pointer `ptr` and its 0-indexed indirect descriptor table `indTable`:
    1. `indirect_negotiated`: `VIRTQ_DESC_F_INDIRECT` requires `VIRTIO_F_INDIRECT_DESC`.
    2. `no_indirect_with_next`: `ptr` MUST NOT set both `VIRTQ_DESC_F_INDIRECT` and `VIRTQ_DESC_F_NEXT`.
    3. `indirect_len_valid`: When `ptr` sets `VIRTQ_DESC_F_INDIRECT`, `ptr.len > 0`, `ptr.len % 16 = 0`,
       and `indTable.length = ptr.len / 16` (§2.7.5.3.1: `ptr.len` specifies the byte length of the
       indirect descriptor table).
    4. `no_nested_indirect`: No entry in `indTable` sets `VIRTQ_DESC_F_INDIRECT` (1-level only).
    5. `in_order_sequential_next`: Under `VIRTIO_F_IN_ORDER` (`cfg.features.inOrder = true`), entry `i`
       (0-indexed: `i = 0` is 1st descriptor with `next = 1`, `i = 1` is 2nd with `next = 2`, etc.)
       has `next = i + 1` whenever `hasNext = true`. -/
@[oasis "split.indirect.driver_table_rules" definition]
structure SplitIndirectDriverRulesOk (cfg : VqConfig)
    (ptr : SplitDesc) (indTable : List SplitDesc) : Prop where
  indirect_negotiated : ptr.isIndirect = true → cfg.features.indirectDesc = true
  no_indirect_with_next : ¬ (ptr.isIndirect = true ∧ ptr.hasNext = true)
  indirect_len_valid :
    ptr.isIndirect = true →
      (ptr.len.toNat > 0 ∧ ptr.len.toNat % 16 = 0 ∧ indTable.length = ptr.len.toNat / 16)
  no_nested_indirect : ∀ d ∈ indTable, d.isIndirect = false
  in_order_sequential_next :
    cfg.features.inOrder = true →
      ∀ (i : Nat) (hi : i < indTable.length),
        indTable[i].hasNext = true → indTable[i].next.toNat = i + 1

/-- §2.7.5.3.1 (`split.indirect.driver_table_rules`): Executable checker for Split indirect
    descriptor driver table rules. -/
@[oasis "split.indirect.driver_table_rules" decision]
def splitIndirectDriverRulesCheck (cfg : VqConfig)
    (ptr : SplitDesc) (indTable : List SplitDesc) : Bool :=
  (!ptr.isIndirect || cfg.features.indirectDesc) &&
  !(ptr.isIndirect && ptr.hasNext) &&
  (!ptr.isIndirect || (decide (ptr.len.toNat > 0) && decide (ptr.len.toNat % 16 = 0) && decide (indTable.length = ptr.len.toNat / 16))) &&
  splitIndirectEntriesSeqOk cfg.features.inOrder 0 indTable

/-- §2.7.6.1 (`split.avail.monotonic_idx`): Declarative non-decrement invariant on driver `avail.idx`
    updates: `size ≤ MAX_QUEUE_SIZE` and the 16-bit forward modular advance
    `(newAvailIdx - oldAvailIdx).toNat` fits within remaining unexposed queue slots
    `size - inFlightCount` (forbidding any backward step that would unexpose buffers). -/
@[oasis "split.avail.monotonic_idx" definition]
def SplitAvailMonotonicStep (size inFlightCount : Nat) (oldAvailIdx newAvailIdx : BitVec 16) : Prop :=
  size ≤ MAX_QUEUE_SIZE ∧
  inFlightCount + (newAvailIdx - oldAvailIdx).toNat ≤ size

/-- §2.7.7.1 (`split.notify.drv_handle_spurious`): Declarative specification of guest driver
    used-ring notification handling:
    - `spurious_noop`: When `devUsedIdx = st.lastConsumedUsed`, `st' = st` and `consumed = 0`.
    - `genuine_advance`: When `devUsedIdx ≠ st.lastConsumedUsed`, `lastConsumedUsed` advances to
      `devUsedIdx` and `consumed = (devUsedIdx - st.lastConsumedUsed).toNat`. -/
@[oasis "split.notify.drv_handle_spurious" definition]
structure SplitDrvNotificationHandled (st : SplitDrvState) (devUsedIdx : BitVec 16)
    (st' : SplitDrvState) (consumed : Nat) : Prop where
  spurious_noop :
    devUsedIdx = st.lastConsumedUsed → st' = st ∧ consumed = 0
  genuine_advance :
    devUsedIdx ≠ st.lastConsumedUsed →
      st' = { st with lastConsumedUsed := devUsedIdx } ∧
      consumed = (devUsedIdx - st.lastConsumedUsed).toNat

/-- Shared-memory store event emitted when the device commits an entry to the Split Used Ring
    (§2.7.8, §2.7.8.2 `split.used.len_prior_to_idx`). -/
inductive SplitUsedCommitEvent where
  | writeUsedId (slot : Nat) (id : BitVec 32)
  | writeUsedLen (slot : Nat) (len : BitVec 32)
  | writeUsedIdx (newIdx : BitVec 16)
  deriving DecidableEq, Repr

/-- Test whether a Split Used Ring store event updates `used.idx` (§2.7.8.2). -/
def SplitUsedCommitEvent.isIdxWrite : SplitUsedCommitEvent → Bool
  | .writeUsedIdx _ => true
  | _ => false

/-- Test whether a Split Used Ring store event writes `used.ring[slot].len` (§2.7.8.2). -/
def SplitUsedCommitEvent.isSlotLenWrite (slot : Nat) : SplitUsedCommitEvent → Bool
  | .writeUsedLen s _ => s == slot
  | _ => false

/-- Canonical shared-memory store sequence for committing `elem` at `slot` and advancing `used.idx`
    to `newIdx` (§2.7.8.2): writes `id`, then `len`, and only then updates `used.idx`. -/
def emitSplitUsedCommit (slot : Nat) (elem : UsedElem) (newIdx : BitVec 16) : List SplitUsedCommitEvent :=
  [.writeUsedId slot elem.id, .writeUsedLen slot elem.len, .writeUsedIdx newIdx]

/-- Split a store trace at its first `writeUsedIdx` event into `(priorStores, idxVal, postStores)` (§2.7.8.2). -/
def splitAtFirstIdxWrite :
    List SplitUsedCommitEvent →
      Option (List SplitUsedCommitEvent × BitVec 16 × List SplitUsedCommitEvent)
  | [] => none
  | .writeUsedIdx idxVal :: post => some ([], idxVal, post)
  | ev :: rest =>
    match splitAtFirstIdxWrite rest with
    | none => none
    | some (pre, idxVal, post) => some (ev :: pre, idxVal, post)

/-- Return the final `used.ring[slot].len` value written in a store sequence, if any (§2.7.8.2). -/
def lastSlotLenWrite (slot : Nat) : List SplitUsedCommitEvent → Option (BitVec 32)
  | [] => none
  | ev :: rest =>
    match lastSlotLenWrite slot rest with
    | some v => some v
    | none =>
      match ev with
      | .writeUsedLen s v => if s == slot then some v else none
      | _ => none

/-- §2.7.8.2 (`split.used.len_prior_to_idx`): Declarative store-ordering predicate on a Split Used
    Ring commit trace `evs`: `evs` splits at the `writeUsedIdx newIdx` commit into `pre` (strictly
    prior to updating `used.idx`) and `post` (after updating `used.idx`), the final store to
    `used.ring[slot].len` in `pre` sets `elem.len` (`lastSlotLenWrite slot pre = some elem.len`,
    preventing any pre-`idx` overwrite with another length), no `used.idx` write precedes it, and
    `used.ring[slot].len` is not written in `post`. -/
@[oasis "split.used.len_prior_to_idx" definition]
def SplitUsedLenPriorToIdx (slot : Nat) (elem : UsedElem) (newIdx : BitVec 16)
    (evs : List SplitUsedCommitEvent) : Prop :=
  ∃ pre post,
    evs = pre ++ (.writeUsedIdx newIdx :: post) ∧
    lastSlotLenWrite slot pre = some elem.len ∧
    (∀ e ∈ pre, e.isIdxWrite = false) ∧
    (∀ e ∈ post, e.isSlotLenWrite slot = false)

/-- §2.7.8.2 (`split.used.len_prior_to_idx`): Executable store-ordering checker verifying that
    the final store to `used.ring[slot].len` prior to updating `used.idx` to `newIdx` sets `elem.len`
    and no subsequent store mutates `used.ring[slot].len`. -/
@[oasis "split.used.len_prior_to_idx" decision]
def splitUsedLenPriorToIdxCheck (slot : Nat) (elem : UsedElem) (newIdx : BitVec 16)
    (evs : List SplitUsedCommitEvent) : Bool :=
  match splitAtFirstIdxWrite evs with
  | none => false
  | some (pre, idxVal, post) =>
    (idxVal == newIdx) &&
    (lastSlotLenWrite slot pre == some elem.len) &&
    post.all (fun e => !e.isSlotLenWrite slot)

/-- §2.7.8.3 (`split.used.drv_ignore_beyond_len`): Declarative driver post-completion read
    specification: `consumedBytes` equals the prefix of at most `elem.len.toNat` bytes of
    `writableBytes` and ignores all trailing data beyond `elem.len.toNat`. -/
@[oasis "split.used.drv_ignore_beyond_len" definition]
structure SplitDrvUsedSliceValid (elem : UsedElem)
    (writableBytes consumedBytes : List UInt8) : Prop where
  eq_prefix_up_to_len : consumedBytes = writableBytes.take elem.len.toNat

/-- Derived trailing-byte insensitivity from `SplitDrvUsedSliceValid.eq_prefix_up_to_len`. -/
theorem SplitDrvUsedSliceValid.ignores_beyond_len
    {elem : UsedElem} {writableBytes consumedBytes : List UInt8}
    (h : SplitDrvUsedSliceValid elem writableBytes consumedBytes)
    (otherBytes : List UInt8)
    (hpre : otherBytes.take elem.len.toNat = writableBytes.take elem.len.toNat) :
    otherBytes.take elem.len.toNat = consumedBytes := by
  rw [hpre, h.eq_prefix_up_to_len]

/-- Derived length bound on `consumedBytes` from `SplitDrvUsedSliceValid.eq_prefix_up_to_len`. -/
theorem SplitDrvUsedSliceValid.len_bounded
    {elem : UsedElem} {writableBytes consumedBytes : List UInt8}
    (h : SplitDrvUsedSliceValid elem writableBytes consumedBytes) :
    consumedBytes.length ≤ elem.len.toNat := by
  rw [h.eq_prefix_up_to_len, List.length_take]
  omega

/-- §2.7.8.3 (`split.used.drv_ignore_beyond_len`): Executable check that `consumedBytes` matches
    `splitDrvConsumeUsedBytes elem writableBytes`. -/
@[oasis "split.used.drv_ignore_beyond_len" decision]
def splitDrvUsedSliceCheck (elem : UsedElem)
    (writableBytes consumedBytes : List UInt8) : Bool :=
  decide (consumedBytes = splitDrvConsumeUsedBytes elem writableBytes)

/-- §2.7.10.2 (`split.notify.dev_handle_spurious`): Declarative specification for device handling
    of driver notifications (`.kick availIdx`) on a Split Virtqueue, including idempotent no-op
    handling of spurious kicks when `availIdx = st.nextAvail`. -/
@[oasis "split.notify.dev_handle_spurious" definition]
def SplitDevSpuriousKickHandled (pol : QueuePolicy) (st : SplitDevState) (availIdx : BitVec 16)
    (st' : SplitDevState) (out : SplitStepOutcome) : Prop :=
  if st.needsReset = true then
    st' = st ∧ out = .haltedNeedsReset
  else
    let pending := (availIdx - st.nextAvail).toNat
    if pol.checkAvailIdxBounds = true ∧ pending > st.cfg.size then
      let reason := QueueFaultReason.availJumpBeyondQueueSize availIdx st.nextAvail st.cfg.size
      st' = applySplitFault st reason ∧
      out = .faultTriggered reason
    else
      st' = st ∧ out = .spuriousKick

/-- §2.7.10.2 (`split.notify.dev_handle_spurious`): Executable check for a Split device `.kick`
    transition without delegating to `stepSplitQueue`. -/
@[oasis "split.notify.dev_handle_spurious" decision]
def splitDevKickStepCheck (pol : QueuePolicy) (_ram : RamLayout) (st : SplitDevState)
    (availIdx : BitVec 16) (st' : SplitDevState) (out : SplitStepOutcome) : Bool :=
  if st.needsReset then
    decide (st' = st) && decide (out = .haltedNeedsReset)
  else
    let pending := (availIdx - st.nextAvail).toNat
    if pol.checkAvailIdxBounds && decide (pending > st.cfg.size) then
      let reason := QueueFaultReason.availJumpBeyondQueueSize availIdx st.nextAvail st.cfg.size
      decide (st' = applySplitFault st reason) &&
      decide (out = .faultTriggered reason)
    else
      decide (st' = st) && decide (out = .spuriousKick)

/-! ## Stateful Packed Virtqueue Transition Machine (§2.8) -/

/-- Explicit ownership state of a Packed Virtqueue descriptor slot (§2.8.15, §2.8.16
    `packed.desc.ownership_transitions`). -/
@[oasis "packed.desc.ownership_transitions" definition]
inductive PackedSlotOwner where
  | driverOwned
  | deviceOwned
  deriving DecidableEq, Repr, Inhabited

/-- An in-flight Packed Virtqueue request popped from the Descriptor Ring and awaiting completion. -/
structure PackedInFlightReq where
  wireId      : BitVec 16
  headSlot    : Nat
  slotCount   : Nat
  readable    : List GuestRange
  writable    : List GuestRange
  writableCap : Nat
  deriving DecidableEq, Repr

/-- Numeric view of the in-flight Packed buffer identifier (§2.8.6). -/
@[inline] def PackedInFlightReq.bufferId (r : PackedInFlightReq) : Nat :=
  r.wireId.toNat

/-- Check that a Packed request's buffers and indirect table do not alias any in-flight request's
    writable buffers (nor vice versa), and that its indirect table does not overlap its own readable
    buffers (`AMB-07`). -/
def packedCrossReqNoAlias (inFlight : List PackedInFlightReq) (vc : ValidatedPackedChain) : Bool :=
  indirectTableWritableDisjoint vc.readable vc.indirectTableRange &&
  inFlight.all (fun r =>
    vc.writable.all (fun w => allDisjointFrom (r.readable ++ r.writable) w) &&
    r.writable.all (fun w =>
      allDisjointFrom (vc.readable ++ vc.writable) w &&
      indirectTableWritableDisjoint [w] vc.indirectTableRange))

/-- Stateful Packed Virtqueue device state (§2.8).
    `lastCheckedUsed` records `usedCursor` at the most recent `.checkUsedNotify` evaluation, and
    `completedSinceCheck` counts descriptor slots marked used since that check. -/
structure PackedDevState where
  cfg                 : VqConfig
  availCursor         : PackedIndex
  usedCursor          : PackedIndex
  lastCheckedUsed     : PackedIndex
  completedSinceCheck : Nat
  inFlight            : List PackedInFlightReq
  deviceOwnedSlots    : List Nat
  needsReset          : Bool
  faultReason         : Option QueueFaultReason
  deriving DecidableEq, Repr

/-- §2.8.1, §2.8.13 (`packed.init.wrap_counter_and_zero_ring`):
    Initial Packed Virtqueue device state with both `availCursor` and `usedCursor` wrap counters
    initialized to `true` (`1`) and `index = 0`. -/
@[oasis "packed.init.wrap_counter_and_zero_ring" decision]
def initPackedDevState (cfg : VqConfig) : PackedDevState :=
  { cfg                 := cfg
    availCursor         := { index := 0, wrapCounter := true }
    usedCursor          := { index := 0, wrapCounter := true }
    lastCheckedUsed     := { index := 0, wrapCounter := true }
    completedSinceCheck := 0
    inFlight            := []
    deviceOwnedSlots    := []
    needsReset          := false
    faultReason         := none }

/-- §2.8.17 (`packed.sg.ring_space_before_publish`):
    Driver MUST ensure there is enough free space in the ring (`freeSlots >= chainSlotCount`)
    for the whole scatter-gather list before making the first descriptor available. -/
@[oasis "packed.sg.ring_space_before_publish" decision]
def packedDrvSpaceBeforePublishOk (ringSize usedSlots chainSlotCount : Nat) : Bool :=
  decide (usedSlots + chainSlotCount ≤ ringSize) && decide (chainSlotCount > 0)

/-- §2.8.6 (`packed.chaining.used_next_ignored`):
    `VIRTQ_DESC_F_NEXT` is reserved in used descriptors and MUST be ignored by drivers when
    consuming a completed Packed descriptor. -/
@[oasis "packed.chaining.used_next_ignored" decision]
def packedDrvIgnoreUsedNextFlag (d : PackedDesc) : BitVec 16 :=
  d.flags &&& ~~~(VIRTQ_DESC_F_NEXT)

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`):
    When the driver sends an available-buffer notification with payload `(notifOff, notifWrap)`,
    the payload matches the driver's next unavailable descriptor position `drvNextAvail`, and
    the driver MAY send multiple repeated notifications without making any new descriptors available. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" decision]
def packedDrvNotificationPayloadOk (drvNextAvail : PackedIndex) (notifOff : Nat) (notifWrap : Bool) : Bool :=
  decide (notifOff == drvNextAvail.index) && decide (notifWrap == drvNextAvail.wrapCounter)

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`):
    Closed-form check that a Packed driver notification payload `(notifOff, notifWrap)` is a valid
    ring offset (`notifOff < ringSize`) and has a wrap bit reachable within `0 .. ringSize` slots
    from `baseCur` without overcommitting the ring. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" decision]
def packedKickPayloadReachable
    (ringSize : Nat) (baseCur : PackedIndex) (notifOff : Nat) (notifWrap : Bool) : Bool :=
  decide (notifOff < ringSize) &&
  decide (packedRingDistance ringSize baseCur ⟨notifOff, notifWrap⟩ ≤ ringSize)

/-- Multi-lap stateful Packed used-buffer notification decision (§2.8.10):
    - If `completedSinceCheck == 0`, no descriptors were marked used since the most recent
      `.checkUsedNotify` evaluation (`false`).
    - Under `.Disable` or `.Reserved`: `false`.
    - Under `.Enable`: `true` (since `completedSinceCheck > 0`).
    - Under `.Desc`: if `st.cfg.features.eventIdx` is negotiated, notifies iff either
      `st.completedSinceCheck >= 2 * st.cfg.size` (a full `2 * size` wrap-counter cycle elapsed since
      `lastCheckedUsed`, the `usedCursor` baseline recorded at the most recent `.checkUsedNotify`
      evaluation, preventing multi-lap silent notification loss when a driver re-arms `.Desc`)
      OR `packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor == true`;
      if `eventIdx` is NOT negotiated (a driver protocol violation of §2.8.10.1, where
      `packedNotifyObligation` returns `.mayNotify`), conservatively notifies (`true`) so completions
      are never silently dropped. -/
def packedStatefulShouldNotify
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) : Bool :=
  if st.completedSinceCheck == 0 then
    false
  else
    match mode with
    | .Disable  => false
    | .Reserved => false
    | .Enable   => true
    | .Desc     =>
      if st.cfg.features.eventIdx then
        decide (st.completedSinceCheck >= 2 * st.cfg.size) ||
        packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor
      else
        true

/-- Apply a protocol fault to `PackedDevState` (`DEVICE_NEEDS_RESET`). -/
def applyPackedFault (st : PackedDevState) (reason : QueueFaultReason) : PackedDevState :=
  { st with needsReset := true, faultReason := some reason }

/-- Result of a single Packed Virtqueue device step. -/
inductive PackedStepOutcome where
  | haltedNeedsReset
  | spuriousKick
  | noAvail
  | popped (req : PackedInFlightReq)
  | completed (bufferId : Nat) (bytesWritten : Nat) (usedIdx : PackedIndex)
  | notified (sent : Bool)
  | resetDone
  | faultTriggered (reason : QueueFaultReason)
  deriving DecidableEq, Repr

/-- Input actions for the stateful Packed Virtqueue device transition system (§2.8). -/
inductive PackedQueueAction where
  | kick (notifOff : Nat) (notifWrap : Bool)
  | popAvail (directDescs : List (Nat × PackedDesc)) (indDescs : List (Nat × PackedDesc))
  | completeUsed (bufferId : Nat) (bytesWritten : Nat)
  | checkUsedNotify (mode : RingEventMode) (eventOff : PackedIndex)
  | resetQueue
  deriving DecidableEq, Repr

/-- Build a finite lookup oracle from an association list of `(idx, desc)` pairs for Packed rings. -/
def oracleOfPackedList (entries : List (Nat × PackedDesc)) : StepIdx → Nat → Option PackedDesc :=
  fun _ idx => (entries.find? (fun p => p.1 == idx)).map Prod.snd

/-- Compute the list of ring slot indices occupied by a direct Packed chain of `count` slots starting
    at `startOff` in a ring of size `ringSize`. -/
def packedChainSlots (ringSize startOff count : Nat) : List Nat :=
  if ringSize == 0 then []
  else (List.range count).map (fun i => (startOff + i) % ringSize)

/-- Validate Packed driver event suppression parameters (`mode` and `eventOff`) at device
    notification check time (§2.8.10.1). -/
def packedDevCheckEventParamsOk (f : VqFeatures) (ringSize : Nat) (mode : RingEventMode)
    (eventOff : PackedIndex) : Bool :=
  packedEventModeCheck f mode &&
  (!(mode == .Desc) || decide (eventOff.index < ringSize))

/-- Execute a single deterministic step of the Packed Virtqueue device state machine (§2.8, §2.8.16). -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" decision,
  oasis "packed.ring.processing_and_completion_order" decision,
  oasis "packed.desc.ownership_transitions" decision]
def stepPackedQueue
    (pol : QueuePolicy)
    (ram : RamLayout)
    (st : PackedDevState)
    (act : PackedQueueAction) : PackedDevState × PackedStepOutcome :=
  if act != .resetQueue && st.needsReset then
    (st, .haltedNeedsReset)
  else
    match act with
    | .resetQueue => (initPackedDevState st.cfg, .resetDone)
    | .kick notifOff notifWrap =>
      -- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`):
      -- Out-of-range notification offsets (`>= cfg.size`) fault under `pol.checkAvailIdxBounds`,
      -- and unreachable `(notifOff, notifWrap)` payloads fault under `pol.checkPackedNotifyPayload`.
      if pol.checkAvailIdxBounds && notifOff >= st.cfg.size then
        let reason := QueueFaultReason.invalidNotificationPayload notifOff st.cfg.size
        (applyPackedFault st reason, .faultTriggered reason)
      else if pol.checkPackedNotifyPayload &&
          !packedKickPayloadReachable st.cfg.size st.usedCursor notifOff notifWrap then
        let reason := QueueFaultReason.invalidNotificationWrap notifOff notifWrap st.usedCursor
        (applyPackedFault st reason, .faultTriggered reason)
      else
        (st, .spuriousKick)
    | .popAvail directDescs indDescs =>
      let directRd := oracleOfPackedList directDescs
      let indRd    := oracleOfPackedList indDescs
      match packedChainSpecWithIndirect pol.chainPolicy st.cfg ram directRd indRd st.availCursor with
      | .error err =>
        let reason := QueueFaultReason.packedChainError err
        (applyPackedFault st reason, .faultTriggered reason)
      | .ok none =>
        (st, .noAvail)
      | .ok (some vc) =>
        let slotCount := packedRingDistance st.cfg.size st.availCursor vc.nextAvail
        let newSlots := packedChainSlots st.cfg.size st.availCursor.index slotCount
        let totalDescs := vc.stepsVisited
        let indRegOpt := vc.indirectTableRange
        if !deviceChainLimitOk pol.maxChainDescriptors totalDescs then
          let lim := pol.maxChainDescriptors.getD st.cfg.size
          let reason := QueueFaultReason.chainLimitExceeded totalDescs lim
          (applyPackedFault st reason, .faultTriggered reason)
        else if pol.forbidInFlightCollision && st.inFlight.length >= st.cfg.size then
          let reason := QueueFaultReason.inFlightCapacityExceeded st.inFlight.length st.cfg.size
          (applyPackedFault st reason, .faultTriggered reason)
        else if pol.forbidInFlightCollision && st.inFlight.any (fun r => r.bufferId == vc.bufferId) then
          let reason := QueueFaultReason.duplicateInFlightId vc.bufferId
          (applyPackedFault st reason, .faultTriggered reason)
        else
          match if pol.forbidInFlightCollision then
                  newSlots.find? (fun s => st.deviceOwnedSlots.contains s)
                else none with
          | some badSlot =>
            let reason := QueueFaultReason.slotAlreadyDeviceOwned badSlot
            (applyPackedFault st reason, .faultTriggered reason)
          | none =>
            if pol.forbidBufferRingAliasing &&
                (!packedChainRingDisjoint st.cfg vc || !packedIndirectTableRingDisjoint st.cfg indRegOpt) then
              let reason := QueueFaultReason.bufferAliasesRing
              (applyPackedFault st reason, .faultTriggered reason)
            else if pol.forbidBufferSelfAliasing &&
                (!chainWritableNoSelfAlias vc.readable vc.writable ||
                 !indirectTableWritableDisjoint vc.writable indRegOpt ||
                 !packedCrossReqNoAlias st.inFlight vc) then
              let reason := QueueFaultReason.bufferSelfAliasing
              (applyPackedFault st reason, .faultTriggered reason)
            else
              let writableCap := (vc.writable.map GuestRange.len).sum
              let req : PackedInFlightReq := {
                wireId      := vc.wireId
                headSlot    := st.availCursor.index
                slotCount   := slotCount
                readable    := vc.readable
                writable    := vc.writable
                writableCap := writableCap
              }
              let st' : PackedDevState := {
                st with
                availCursor      := vc.nextAvail
                inFlight         := st.inFlight ++ [req]
                deviceOwnedSlots := st.deviceOwnedSlots ++ newSlots
              }
              (st', .popped req)
    | .completeUsed bufferId bytesWritten =>
      match st.inFlight.find? (fun r => r.bufferId == bufferId) with
      | none =>
        let reason := QueueFaultReason.invalidCompletionId bufferId
        (applyPackedFault st reason, .faultTriggered reason)
      | some req =>
        if st.cfg.features.inOrder && (st.inFlight.head?.map PackedInFlightReq.bufferId != some bufferId) then
          let expected := (st.inFlight.head?.map PackedInFlightReq.bufferId).getD 0
          let reason := QueueFaultReason.inOrderCompletionViolation expected bufferId
          (applyPackedFault st reason, .faultTriggered reason)
        else if bytesWritten > req.writableCap then
          let reason := QueueFaultReason.writeExceedsWritableCapacity bytesWritten req.writableCap
          (applyPackedFault st reason, .faultTriggered reason)
        else if bytesWritten >= U32_MOD then
          let reason := QueueFaultReason.writeLengthOverflow32 bytesWritten
          (applyPackedFault st reason, .faultTriggered reason)
        else
          -- §2.8.12 (`packed.ring.processing_and_completion_order`) &
          -- §2.8.15 (`packed.desc.ownership_transitions`):
          -- Write used descriptor at `st.usedCursor`, advance `usedCursor` by `req.slotCount`,
          -- and return ownership of the `req.slotCount` ring slots starting at `st.usedCursor`
          -- from device to driver (handling out-of-order completions per §2.8.12).
          let usedAt := st.usedCursor
          let nextUsed := st.usedCursor.advance st.cfg.size req.slotCount
          let releasedSlots := packedChainSlots st.cfg.size st.usedCursor.index req.slotCount
          let st' : PackedDevState := {
            st with
            usedCursor          := nextUsed
            completedSinceCheck := st.completedSinceCheck + req.slotCount
            inFlight            := st.inFlight.erase req
            deviceOwnedSlots    := st.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
          }
          (st', .completed bufferId bytesWritten usedAt)
    | .checkUsedNotify mode eventOff =>
      if pol.checkDriverEventParams &&
          !packedDevCheckEventParamsOk st.cfg.features st.cfg.size mode eventOff then
        let reason := QueueFaultReason.invalidAvailFlags ((ringEventModeCode mode).zeroExtend 16)
        (applyPackedFault st reason, .faultTriggered reason)
      else
        let sent := packedStatefulShouldNotify st mode eventOff
        let st' : PackedDevState := {
          st with
          lastCheckedUsed     := st.usedCursor
          completedSinceCheck := 0
        }
        (st', .notified sent)

/-- Execute a multi-step trace of Packed Virtqueue actions, returning the final state and outcome log. -/
def runPackedQueueTrace
    (pol : QueuePolicy)
    (ram : RamLayout)
    (st : PackedDevState) : List PackedQueueAction → PackedDevState × List PackedStepOutcome
  | [] => (st, [])
  | act :: rest =>
    let (st', out) := stepPackedQueue pol ram st act
    let (stFinal, outs) := runPackedQueueTrace pol ram st' rest
    (stFinal, out :: outs)

/-! ## Declarative & Executable Packed Virtqueue Clause Specifications (§2.8.1, §2.8.6, §2.8.12, §2.8.13, §2.8.15, §2.8.16, §2.8.17, §2.8.18, §2.8.19) -/

/-- §2.8.1, §2.8.13 (`packed.init.wrap_counter_and_zero_ring`): Declarative initial-state invariant
    for a Packed Virtqueue:
    1. `drv_wrap_init_one`: Driver internal 1-bit ring wrap counter is initialized to `1` (`true`).
    2. `dev_wrap_init_one`: Device internal 1-bit ring wrap counter is initialized to `1` (`true`).
    3. `ring_size_eq`: Descriptor ring length equals `cfg.size`.
    4. `ring_zero_initialized`: Every descriptor in the ring equals `zeroPackedDesc` (`addr = 0`,
       `len = 0`, `id = 0`, `flags = 0`), ensuring `AVAIL = 0` and `USED = 0` so no initial slot is
       available or used under wrap counter `1`. -/
@[oasis "packed.init.wrap_counter_and_zero_ring" definition]
structure PackedQueueInitOk (cfg : VqConfig) (drvWrap devWrap : Bool)
    (ring : List PackedDesc) : Prop where
  drv_wrap_init_one : drvWrap = true
  dev_wrap_init_one : devWrap = true
  ring_size_eq : ring.length = cfg.size
  ring_zero_initialized : ∀ d ∈ ring, d = zeroPackedDesc

/-- §2.8.1, §2.8.13 (`packed.init.wrap_counter_and_zero_ring`): Executable check for Packed
    Virtqueue wrap-counter initialization (`1`) and complete descriptor-ring zero-initialization. -/
@[oasis "packed.init.wrap_counter_and_zero_ring" decision]
def packedQueueInitCheck (cfg : VqConfig) (drvWrap devWrap : Bool)
    (ring : List PackedDesc) : Bool :=
  drvWrap && devWrap && decide (ring.length = cfg.size) && ring.all (fun d => decide (d = zeroPackedDesc))

/-- §2.8.4, §2.8.6: Test whether a Packed descriptor is marked used at driver wrap counter `usedWrap`
    (`availBit == usedWrap && usedBit == usedWrap`). -/
def packedDescIsUsed (d : PackedDesc) (usedWrap : Bool) : Bool :=
  d.availBit == usedWrap && d.usedBit == usedWrap

/-- §2.8.6 (`packed.chaining.used_next_ignored`): Executable driver consumption of a Packed
    descriptor at `usedWrap`, stripping the reserved `VIRTQ_DESC_F_NEXT` bit via
    `packedDrvIgnoreUsedNextFlag` before checking used status and extracting `(id, writtenLen)`. -/
@[oasis "packed.chaining.used_next_ignored" decision]
def packedDrvConsumeUsedDesc (usedWrap : Bool) (d : PackedDesc) : Option (Nat × Nat) :=
  let sanitized : PackedDesc := { d with flags := packedDrvIgnoreUsedNextFlag d }
  if packedDescIsUsed sanitized usedWrap then
    some (sanitized.id.toNat, if sanitized.isWrite then sanitized.len.toNat else 0)
  else
    none

/-- §2.8.6 (`packed.chaining.used_next_ignored`): Declarative specification of driver used-descriptor
    consumption: `res` depends solely on `packedDescIsUsed d usedWrap`, `d.id`, `d.isWrite`, and
    `d.len`, completely independent of `VIRTQ_DESC_F_NEXT`. -/
@[oasis "packed.chaining.used_next_ignored" definition]
def PackedDrvUsedNextIgnoredSpec (usedWrap : Bool) (d : PackedDesc)
    (res : Option (Nat × Nat)) : Prop :=
  (packedDescIsUsed d usedWrap = true ∧
    res = some (d.id.toNat, if d.isWrite = true then d.len.toNat else 0)) ∨
  (packedDescIsUsed d usedWrap = false ∧ res = none)

/-- §2.8.6 (`packed.chaining.used_next_ignored`): Executable boolean check for
    `packedDrvConsumeUsedDesc`. -/
@[oasis "packed.chaining.used_next_ignored" decision]
def packedDrvUsedNextIgnoredCheck (usedWrap : Bool) (d : PackedDesc)
    (res : Option (Nat × Nat)) : Bool :=
  decide (packedDrvConsumeUsedDesc usedWrap d = res)

/-- Events in a multi-request Packed Virtqueue processing and completion-write trace (§2.8.12
    `packed.ring.processing_and_completion_order`):
    - `startProcess reqId headCursor slotCount`: device begins processing driver request `reqId`
      occupying `slotCount > 0` ring slots at `headCursor`.
    - `startWriteUsed reqId usedCursor slotCount`: request `reqId` completes and device starts writing
      its used descriptor into the ring at `usedCursor`.
    - `finishWriteUsed reqId usedSlot`: device finishes a previously started used-descriptor write at
      `usedSlot` (which MAY reorder relative to other started writes). -/
inductive PackedOrderEvent where
  | startProcess (reqId : Nat) (headCursor : PackedIndex) (slotCount : Nat)
  | startWriteUsed (reqId : Nat) (usedCursor : PackedIndex) (slotCount : Nat)
  | finishWriteUsed (reqId : Nat) (usedSlot : Nat)
  deriving DecidableEq, Repr

/-- §2.8.12 (`packed.ring.processing_and_completion_order`): Declarative multi-request ordering
    relation for a Packed Virtqueue:
    - `start_process_in_ring_order`: device starts processing driver descriptors strictly in ring
      order (`headCursor = availCur`, advancing `availCur` by `slotCount`).
    - `start_write_in_completion_order`: device starts writing used descriptors into the ring strictly
      in request completion order (`uCur = usedCur`, advancing `usedCur` by `slotCount`, even when
      completions occur out of start order).
    - `finish_write_may_reorder`: once started, in-progress descriptor writes `(reqId, uSlot)` MAY
      complete in any order. -/
@[oasis "packed.ring.processing_and_completion_order" definition]
inductive PackedOrderTraceOk (ringSize : Nat) :
    PackedIndex → PackedIndex → List (Nat × Nat) → List (Nat × Nat) → List PackedOrderEvent → Prop where
  | nil (availCur usedCur : PackedIndex)
      (processing startedWrites : List (Nat × Nat)) :
      PackedOrderTraceOk ringSize availCur usedCur processing startedWrites []
  | start_process_in_ring_order {availCur usedCur : PackedIndex}
      {processing startedWrites : List (Nat × Nat)}
      {reqId : Nat} {headCur : PackedIndex} {slotCount : Nat} {rest : List PackedOrderEvent}
      (hpos : slotCount > 0)
      (hcur : headCur = availCur)
      (hfresh : ∀ p ∈ processing, p.1 ≠ reqId)
      (hfresh_writes : ∀ w ∈ startedWrites, w.1 ≠ reqId)
      (htail : PackedOrderTraceOk ringSize (availCur.advance ringSize slotCount) usedCur
        (processing ++ [(reqId, slotCount)]) startedWrites rest) :
      PackedOrderTraceOk ringSize availCur usedCur processing startedWrites
        (.startProcess reqId headCur slotCount :: rest)
  | start_write_in_completion_order {availCur usedCur : PackedIndex}
      {processing startedWrites : List (Nat × Nat)}
      {reqId : Nat} {uCur : PackedIndex} {slotCount : Nat} {rest : List PackedOrderEvent}
      (hcur : uCur = usedCur)
      (hproc : (reqId, slotCount) ∈ processing)
      (htail : PackedOrderTraceOk ringSize availCur (usedCur.advance ringSize slotCount)
        (processing.erase (reqId, slotCount)) (startedWrites ++ [(reqId, uCur.index)]) rest) :
      PackedOrderTraceOk ringSize availCur usedCur processing startedWrites
        (.startWriteUsed reqId uCur slotCount :: rest)
  | finish_write_may_reorder {availCur usedCur : PackedIndex}
      {processing startedWrites : List (Nat × Nat)}
      {reqId uSlot : Nat} {rest : List PackedOrderEvent}
      (hstarted : (reqId, uSlot) ∈ startedWrites)
      (htail : PackedOrderTraceOk ringSize availCur usedCur
        processing (startedWrites.erase (reqId, uSlot)) rest) :
      PackedOrderTraceOk ringSize availCur usedCur processing startedWrites
        (.finishWriteUsed reqId uSlot :: rest)

/-- §2.8.12 (`packed.ring.processing_and_completion_order`): Executable checker for Packed Virtqueue
    processing-start order, completion-start order, and permitted post-start write reordering. -/
@[oasis "packed.ring.processing_and_completion_order" decision]
def packedOrderTraceCheck (ringSize : Nat) (availCur usedCur : PackedIndex)
    (processing : List (Nat × Nat)) (startedWrites : List (Nat × Nat)) :
    List PackedOrderEvent → Bool
  | [] => true
  | .startProcess reqId headCur slotCount :: rest =>
    decide (slotCount > 0) &&
    decide (headCur = availCur) &&
    !(processing.any (fun p => p.1 == reqId)) &&
    !(startedWrites.any (fun w => w.1 == reqId)) &&
    packedOrderTraceCheck ringSize (availCur.advance ringSize slotCount) usedCur
      (processing ++ [(reqId, slotCount)]) startedWrites rest
  | .startWriteUsed reqId uCur slotCount :: rest =>
    decide (uCur = usedCur) &&
    decide ((reqId, slotCount) ∈ processing) &&
    packedOrderTraceCheck ringSize availCur (usedCur.advance ringSize slotCount)
      (processing.erase (reqId, slotCount)) (startedWrites ++ [(reqId, uCur.index)]) rest
  | .finishWriteUsed reqId uSlot :: rest =>
    decide ((reqId, uSlot) ∈ startedWrites) &&
    packedOrderTraceCheck ringSize availCur usedCur
      processing (startedWrites.erase (reqId, uSlot)) rest

/-- Atomic operations on a single Packed Virtqueue descriptor slot (§2.8.15, §2.8.16
    `packed.desc.ownership_transitions`). -/
inductive PackedSlotEvent where
  | driverWriteFields
  | driverFlipAvail
  | deviceWriteFields
  | deviceFlipUsed
  deriving DecidableEq, Repr

/-- §2.8.15, §2.8.16 (`packed.desc.ownership_transitions`): Declarative ownership transition system
    for a single Packed descriptor slot:
    - `driver_write_when_driver_owned`: driver may modify a descriptor only while `driverOwned`
      (initially or after observing `VIRTQ_DESC_F_USED` change, §2.8.16).
    - `driver_flip_avail_hands_to_device`: flipping `VIRTQ_DESC_F_AVAIL` transfers slot ownership to
      `deviceOwned`, forbidding any further driver change until `deviceFlipUsed` (§2.8.16).
    - `device_write_when_device_owned`: device may modify a descriptor only while `deviceOwned`.
    - `device_flip_used_hands_to_driver`: flipping `VIRTQ_DESC_F_USED` returns slot ownership to
      `driverOwned`, forbidding any further device change afterward (§2.8.15) and allowing the driver
      to modify the descriptor again upon observing `VIRTQ_DESC_F_USED` change (§2.8.16). -/
@[oasis "packed.desc.ownership_transitions" definition]
inductive PackedSlotOwnershipTraceOk : PackedSlotOwner → List PackedSlotEvent → Prop where
  | nil (own : PackedSlotOwner) :
      PackedSlotOwnershipTraceOk own []
  | driver_write_when_driver_owned {rest : List PackedSlotEvent}
      (htail : PackedSlotOwnershipTraceOk .driverOwned rest) :
      PackedSlotOwnershipTraceOk .driverOwned (.driverWriteFields :: rest)
  | driver_flip_avail_hands_to_device {rest : List PackedSlotEvent}
      (htail : PackedSlotOwnershipTraceOk .deviceOwned rest) :
      PackedSlotOwnershipTraceOk .driverOwned (.driverFlipAvail :: rest)
  | device_write_when_device_owned {rest : List PackedSlotEvent}
      (htail : PackedSlotOwnershipTraceOk .deviceOwned rest) :
      PackedSlotOwnershipTraceOk .deviceOwned (.deviceWriteFields :: rest)
  | device_flip_used_hands_to_driver {rest : List PackedSlotEvent}
      (htail : PackedSlotOwnershipTraceOk .driverOwned rest) :
      PackedSlotOwnershipTraceOk .deviceOwned (.deviceFlipUsed :: rest)

/-- §2.8.15, §2.8.16 (`packed.desc.ownership_transitions`): Executable checker for Packed descriptor
    slot ownership transitions. -/
@[oasis "packed.desc.ownership_transitions" decision]
def packedSlotOwnershipTraceCheck : PackedSlotOwner → List PackedSlotEvent → Bool
  | _, [] => true
  | .driverOwned, .driverWriteFields :: rest => packedSlotOwnershipTraceCheck .driverOwned rest
  | .driverOwned, .driverFlipAvail :: rest   => packedSlotOwnershipTraceCheck .deviceOwned rest
  | .driverOwned, .deviceWriteFields :: _    => false
  | .driverOwned, .deviceFlipUsed :: _       => false
  | .deviceOwned, .driverWriteFields :: _    => false
  | .deviceOwned, .driverFlipAvail :: _      => false
  | .deviceOwned, .deviceWriteFields :: rest => packedSlotOwnershipTraceCheck .deviceOwned rest
  | .deviceOwned, .deviceFlipUsed :: rest    => packedSlotOwnershipTraceCheck .driverOwned rest

/-- Events in a Packed driver available-buffer publication and notification stream (§2.8.16
    `packed.notify.drv_notification_payload_and_repeats`). -/
inductive PackedDrvNotifyEvent where
  | publishAvail (slotCount : Nat)
  | notifyDevice (nextOff : Nat) (nextWrap : Bool)
  deriving DecidableEq, Repr

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`): Declarative trace relation for
    Packed driver notifications:
    - `publish_avail`: publishing `slotCount > 0` descriptors advances `drvNextAvail` by `slotCount`.
    - `notify_matching_cursor`: each notification carries `nextOff = cur.index` and
      `nextWrap = cur.wrapCounter` matching the next unavailable descriptor, and leaves `cur`
      unchanged so multiple notifications may be sent without making new descriptors available. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" definition]
inductive PackedDrvNotifyTraceOk (ringSize : Nat) :
    PackedIndex → List PackedDrvNotifyEvent → Prop where
  | nil (cur : PackedIndex) :
      PackedDrvNotifyTraceOk ringSize cur []
  | publish_avail {cur : PackedIndex} {slotCount : Nat} {rest : List PackedDrvNotifyEvent}
      (hpos : slotCount > 0)
      (htail : PackedDrvNotifyTraceOk ringSize (cur.advance ringSize slotCount) rest) :
      PackedDrvNotifyTraceOk ringSize cur (.publishAvail slotCount :: rest)
  | notify_matching_cursor {cur : PackedIndex} {nextOff : Nat} {nextWrap : Bool}
      {rest : List PackedDrvNotifyEvent}
      (hoff : nextOff = cur.index)
      (hwrap : nextWrap = cur.wrapCounter)
      (htail : PackedDrvNotifyTraceOk ringSize cur rest) :
      PackedDrvNotifyTraceOk ringSize cur (.notifyDevice nextOff nextWrap :: rest)

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`): Executable checker for Packed
    driver notification payload accuracy and permitted repeated notifications. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" decision]
def packedDrvNotifyTraceCheck (ringSize : Nat) :
    PackedIndex → List PackedDrvNotifyEvent → Bool
  | _, [] => true
  | cur, .publishAvail slotCount :: rest =>
    decide (slotCount > 0) &&
    packedDrvNotifyTraceCheck ringSize (cur.advance ringSize slotCount) rest
  | cur, .notifyDevice nextOff nextWrap :: rest =>
    packedDrvNotificationPayloadOk cur nextOff nextWrap &&
    packedDrvNotifyTraceCheck ringSize cur rest

/-- §2.8.17, §2.8.18, §2.8.19 (`packed.sg.device_list_limit`): Declarative specification for
    device-configured descriptor list and indirect chain length limits in Packed Virtqueues. -/
@[oasis "packed.sg.device_list_limit" definition]
structure PackedSgDeviceListLimitOk (cfg : VqConfig) (pol : QueuePolicy)
    (directListLen indChainLen : Nat) : Prop where
  direct_within_ring : directListLen ≤ cfg.size
  direct_within_device_limit :
    ∀ lim, pol.maxChainDescriptors = some lim → directListLen ≤ lim
  indirect_within_ring : indChainLen ≤ cfg.size
  indirect_within_device_limit :
    ∀ lim, pol.maxChainDescriptors = some lim → indChainLen ≤ lim

/-- §2.8.17, §2.8.18, §2.8.19 (`packed.sg.device_list_limit`): Executable check for Packed
    scatter-gather descriptor list and indirect descriptor chain length bounds. -/
@[oasis "packed.sg.device_list_limit" decision]
def packedSgDeviceListLimitCheck (cfg : VqConfig) (pol : QueuePolicy)
    (directListLen indChainLen : Nat) : Bool :=
  decide (directListLen ≤ cfg.size) &&
  deviceChainLimitOk pol.maxChainDescriptors directListLen &&
  decide (indChainLen ≤ cfg.size) &&
  deviceChainLimitOk pol.maxChainDescriptors indChainLen

/-- Events during staging and publication of Packed scatter-gather descriptor lists (§2.8.17
    `packed.sg.ring_space_before_publish`). -/
inductive PackedRingSpaceEvent where
  | beginList (listSlotCount : Nat)
  | writeTailSlot
  | publishHead
  | deviceMarkUsed (consumedSlots : Nat)
  deriving DecidableEq, Repr

/-- §2.8.17 (`packed.sg.ring_space_before_publish`): Declarative multi-step ring-space invariant
    separating already-published ring slots `inFlight : Nat` from an in-progress staged list
    `staged : Option (Nat × Nat)` (`some (listSlotCount, remTail)`):
    - `begin_publish_whole_list_fits`: requires `staged = none`, `listSlotCount > 0`, and upfront
      ring capacity `inFlight + listSlotCount ≤ ringSize`, setting
      `staged = some (listSlotCount, listSlotCount - 1)` while leaving `inFlight` unchanged.
    - `write_remaining_no_device_dependency`: steps `some (tot, rem + 1) → some (tot, rem)` without
      requiring any intervening `deviceMarkUsed` completions.
    - `publish_head`: once all tail descriptors are written (`staged = some (tot, 0)`), makes the
      first descriptor available, advancing `inFlight` to `inFlight + tot` and clearing `staged`.
    - `device_reclaim_used`: device completions satisfy `consumed ≤ inFlight`, so unpublished slots
      in `staged` can never be marked used prior to `publishHead`. -/
@[oasis "packed.sg.ring_space_before_publish" definition]
inductive PackedRingSpaceTraceOk (ringSize : Nat) :
    Nat → Option (Nat × Nat) → List PackedRingSpaceEvent → Prop where
  | nil {inFlight : Nat} (hle : inFlight ≤ ringSize) :
      PackedRingSpaceTraceOk ringSize inFlight none []
  | begin_publish_whole_list_fits {inFlight listSlotCount : Nat} {rest : List PackedRingSpaceEvent}
      (hpos : listSlotCount > 0)
      (hfits : inFlight + listSlotCount ≤ ringSize)
      (htail : PackedRingSpaceTraceOk ringSize inFlight
        (some (listSlotCount, listSlotCount - 1)) rest) :
      PackedRingSpaceTraceOk ringSize inFlight none (.beginList listSlotCount :: rest)
  | write_remaining_no_device_dependency {inFlight tot rem : Nat} {rest : List PackedRingSpaceEvent}
      (htail : PackedRingSpaceTraceOk ringSize inFlight (some (tot, rem)) rest) :
      PackedRingSpaceTraceOk ringSize inFlight (some (tot, rem + 1)) (.writeTailSlot :: rest)
  | publish_head {inFlight tot : Nat} {rest : List PackedRingSpaceEvent}
      (htail : PackedRingSpaceTraceOk ringSize (inFlight + tot) none rest) :
      PackedRingSpaceTraceOk ringSize inFlight (some (tot, 0)) (.publishHead :: rest)
  | device_reclaim_used {inFlight : Nat} {staged : Option (Nat × Nat)} {consumed : Nat}
      {rest : List PackedRingSpaceEvent}
      (hcons : consumed ≤ inFlight)
      (htail : PackedRingSpaceTraceOk ringSize (inFlight - consumed) staged rest) :
      PackedRingSpaceTraceOk ringSize inFlight staged (.deviceMarkUsed consumed :: rest)

/-- §2.8.17 (`packed.sg.ring_space_before_publish`): Executable multi-step ring-space checker
    enforcing upfront whole-list space availability before staging and prohibiting device
    reclamation of unpublished `staged` slots prior to `publishHead`. -/
@[oasis "packed.sg.ring_space_before_publish" decision]
def packedRingSpaceTraceCheck (ringSize : Nat) :
    Nat → Option (Nat × Nat) → List PackedRingSpaceEvent → Bool
  | inFlight, none, [] =>
    decide (inFlight ≤ ringSize)
  | _, some _, [] => false
  | inFlight, none, .beginList listSlotCount :: rest =>
    packedDrvSpaceBeforePublishOk ringSize inFlight listSlotCount &&
    packedRingSpaceTraceCheck ringSize inFlight (some (listSlotCount, listSlotCount - 1)) rest
  | _, some _, .beginList _ :: _ => false
  | inFlight, some (tot, rem + 1), .writeTailSlot :: rest =>
    packedRingSpaceTraceCheck ringSize inFlight (some (tot, rem)) rest
  | _, _, .writeTailSlot :: _ => false
  | inFlight, some (tot, 0), .publishHead :: rest =>
    packedRingSpaceTraceCheck ringSize (inFlight + tot) none rest
  | _, _, .publishHead :: _ => false
  | inFlight, staged, .deviceMarkUsed consumed :: rest =>
    decide (consumed ≤ inFlight) &&
    packedRingSpaceTraceCheck ringSize (inFlight - consumed) staged rest

/-! ## 1. Zero-Based Ring & Indirect-Table Helpers -/

/-- Pair each element of `xs` with its sequential index starting at `k`. -/
def indexedFrom {α : Type} : Nat → List α → List (Nat × α)
  | _, [] => []
  | k, x :: xs => (k, x) :: indexedFrom (k + 1) xs

/-- Convert a 0-indexed ring/table `xs` into an association list `[(0, x₀), (1, x₁), ...]`
    compatible with `oracleOfSplitList` and `oracleOfPackedList`. -/
def indexedDescs {α : Type} (xs : List α) : List (Nat × α) :=
  indexedFrom 0 xs

/-- Write a list of `(slot, val)` updates sequentially into a 0-indexed table `tbl`. -/
def writeIndexedEntries {α : Type} (tbl : List α) : List (Nat × α) → List α
  | [] => tbl
  | (idx, v) :: rest => writeIndexedEntries (tbl.set idx v) rest

/-- Look up the 1-level indirect descriptor table associated with direct slot/head index `key`. -/
def lookupIndTable {α : Type} (indTables : List (Nat × List (Nat × α))) (key : Nat) :
    List (Nat × α) :=
  match indTables.find? (fun p => p.1 == key) with
  | none => []
  | some (_, tbl) => tbl

/-- Update the 1-level indirect descriptor table binding for direct slot/head index `key`. -/
def setIndTable {α : Type} (indTables : List (Nat × List (Nat × α))) (key : Nat)
    (tbl : List (Nat × α)) : List (Nat × List (Nat × α)) :=
  (key, tbl) :: indTables.filter (fun p => p.1 != key)

/-! ## 2. Split Virtqueue Shared Ring (§2.7, §2.7.6, §2.7.8) -/

/-- Shared Virtqueue memory separating the three architectural areas of a Split Virtqueue (§2.7):
    - Descriptor Area (`descTable` + optional 1-level `indTables`): written by Driver, read by Device.
    - Driver Area (`availFlags`, `availIdx`, `availRing`, `usedEvent`): written by Driver, read by Device.
    - Device Area (`usedFlags`, `usedIdx`, `usedRing`, `availEvent`): written by Device, read by Driver. -/
structure SplitSharedRing where
  descTable  : List SplitDesc
  indTables  : List (Nat × List (Nat × SplitDesc))
  availFlags : BitVec 16
  availIdx   : BitVec 16
  availRing  : List (BitVec 16)
  usedEvent  : BitVec 16
  usedFlags  : BitVec 16
  usedIdx    : BitVec 16
  usedRing   : List UsedElem
  availEvent : BitVec 16
  deriving DecidableEq, Repr

/-- Allocate and zero-initialize a Split Virtqueue shared ring of `cfg.size` entries
    (§2.7.6, §2.7.8, §2.7.10.1: `used.flags` initialized to `0`). -/
@[oasis "split.notify.drv_used_ring_flags_init" decision]
def initSplitSharedRing (cfg : VqConfig) : SplitSharedRing :=
  { descTable  := List.replicate cfg.size { addr := 0, len := 0, flags := 0, next := 0 }
    indTables  := []
    availFlags := 0
    availIdx   := 0
    availRing  := List.replicate cfg.size 0
    usedEvent  := 0
    usedFlags  := 0
    usedIdx    := 0
    usedRing   := List.replicate cfg.size { id := 0, len := 0 }
    availEvent := 0 }

/-- Apply a single Split Used Ring store event to `ring` (§2.7.8.2):
    `.writeUsedId` updates `usedRing[slot].id`, `.writeUsedLen` updates `usedRing[slot].len`,
    and `.writeUsedIdx` advances `usedIdx`. -/
def applySplitUsedCommitEvent (ring : SplitSharedRing) : SplitUsedCommitEvent → SplitSharedRing
  | .writeUsedId slot id =>
    match ring.usedRing[slot]? with
    | some e => { ring with usedRing := ring.usedRing.set slot { e with id := id } }
    | none   => ring
  | .writeUsedLen slot len =>
    match ring.usedRing[slot]? with
    | some e => { ring with usedRing := ring.usedRing.set slot { e with len := len } }
    | none   => ring
  | .writeUsedIdx newIdx =>
    { ring with usedIdx := newIdx }

/-- Execute a sequence of `SplitUsedCommitEvent`s in program order against `ring` (§2.7.8.2). -/
def applySplitUsedCommit (ring : SplitSharedRing) (evs : List SplitUsedCommitEvent) : SplitSharedRing :=
  evs.foldl applySplitUsedCommitEvent ring

/-! ## 3. Packed Virtqueue Flag Encoders & Shared Ring (§2.8, §2.8.1, §2.8.13, §2.8.14) -/

/-- Clear `VIRTQ_DESC_F_AVAIL` (bit 7) and `VIRTQ_DESC_F_USED` (bit 15) from `flags`. -/
def packedClearAvailUsedFlags (flags : BitVec 16) : BitVec 16 :=
  flags &&& ~~~(VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_USED)

/-- Encode `flags` as available under wrap counter `wrap` (`AVAIL = wrap`, `USED = !wrap`, §2.8.1). -/
def packedEncodeAvailFlags (baseFlags : BitVec 16) (wrap : Bool) : BitVec 16 :=
  packedClearAvailUsedFlags baseFlags |||
    (if wrap then VIRTQ_DESC_F_AVAIL else VIRTQ_DESC_F_USED)

/-- Encode `flags` as used under wrap counter `wrap` (`AVAIL = wrap`, `USED = wrap`, §2.8.1). -/
def packedEncodeUsedFlags (baseFlags : BitVec 16) (wrap : Bool) : BitVec 16 :=
  packedClearAvailUsedFlags baseFlags |||
    (if wrap then VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_USED else 0#16)

/-- Shared memory of a Packed Virtqueue (§2.8, §2.8.10, §2.8.13, §2.8.14):
    - `descRing`: circular descriptor ring read and written by both Driver and Device according to
      `AVAIL`/`USED` slot ownership transitions (§2.8.15, §2.8.16).
    - `indTables`: optional read-only 1-level indirect descriptor tables in guest memory (§2.8.7).
    - `driverEventMode`, `driverEventOff`: Driver Event Suppression (written by Driver, read by Device).
    - `deviceEventMode`, `deviceEventOff`: Device Event Suppression (written by Device, read by Driver). -/
structure PackedSharedRing where
  descRing        : List PackedDesc
  indTables       : List (Nat × List (Nat × PackedDesc))
  driverEventMode : RingEventMode
  driverEventOff  : PackedIndex
  deviceEventMode : RingEventMode
  deviceEventOff  : PackedIndex
  deriving DecidableEq, Repr

/-- Zero-initialize a Packed Virtqueue shared ring of `cfg.size` descriptors (§2.8.13:
    `descRing` zero-initialized; Event Suppression structures initialized to `.Enable` = `0x0`). -/
@[oasis "packed.init.wrap_counter_and_zero_ring" decision]
def initPackedSharedRing (cfg : VqConfig) : PackedSharedRing :=
  { descRing        := List.replicate cfg.size zeroPackedDesc
    indTables       := []
    driverEventMode := .Enable
    driverEventOff  := { index := 0, wrapCounter := true }
    deviceEventMode := .Enable
    deviceEventOff  := { index := 0, wrapCounter := true } }

/-- Encode a Packed Virtqueue Event Suppression structure (`struct pvirtq_event_suppress`, §2.8.14)
    into 4 little-endian bytes:
    - Bytes `0..1` (`desc`): `desc_event_off : 15` (`off.index % MAX_QUEUE_SIZE`) | `desc_event_wrap : 1` (bit 15).
    - Bytes `2..3` (`flags`): `desc_event_flags : 2` (`ringEventModeCode mode`) | `reserved : 14 = 0`. -/
def encodePackedEventSuppressLE (mode : RingEventMode) (off : PackedIndex) : List UInt8 :=
  let descWord : BitVec 16 :=
    (if off.wrapCounter then 1#1 else 0#1) ++ BitVec.ofNat 15 off.index
  let flagsWord : BitVec 16 :=
    0#14 ++ ringEventModeCode mode
  encodeLE16 descWord ++ encodeLE16 flagsWord

/-- Decode the architectural bitfields of a 4-byte little-endian `struct pvirtq_event_suppress`
    (§2.8.14):
    - Bytes `0..1` (`desc`): `desc_event_off : 15` and `desc_event_wrap : 1` (bit 15).
    - Bytes `2..3` (`flags`): low 2-bit `desc_event_flags : 2`, without imposing reader-side
      rejection on the upper 14 `reserved` bits. -/
def decodePackedEventSuppressLE : List UInt8 → Option (RingEventMode × PackedIndex)
  | [b0, b1, b2, b3] =>
    let descWord := decodeLE16 b0 b1
    let flagsWord := decodeLE16 b2 b3
    let mode : RingEventMode :=
      match flagsWord.extractLsb' 0 2 with
      | 0#2 => .Enable
      | 1#2 => .Disable
      | 2#2 => .Desc
      | _ => .Reserved
    let off : PackedIndex := {
      index       := (descWord.extractLsb' 0 15).toNat
      wrapCounter := descWord.getLsbD 15
    }
    some (mode, off)
  | _ => none

/-- Writer-side check that the upper 14 `reserved` bits of `struct pvirtq_event_suppress.flags`
    are zero (`reserved : 14; /* Reserved, set to 0 */`, §2.8.14). -/
def packedEventSuppressReservedZeroCheck : List UInt8 → Bool
  | [_, _, b2, b3] => (decodeLE16 b2 b3).extractLsb' 2 14 == 0#14
  | _ => false

/-- Read and decode a 4-byte Packed Event Suppression structure at physical address `addr` (§2.8.14). -/
def readPackedEventSuppressAt (mem : GuestByteMem) (addr : Addr) : Option (RingEventMode × PackedIndex) :=
  decodePackedEventSuppressLE (readBytesAt mem addr 4)

/-- Byte-level guest-memory realization of a `PackedSharedRing` across the three Packed Virtqueue
    areas (`cfg.descAddr`, `cfg.driverEventAddr`, `cfg.deviceEventAddr`, §2.8.11, §2.8.13, §2.8.14). -/
structure PackedByteMemMatches (cfg : VqConfig) (mem : GuestByteMem) (ring : PackedSharedRing) : Prop where
  descRing_len   : ring.descRing.length = cfg.size
  descs_match    : ∀ (i : Nat) (hi : i < cfg.size),
    readPackedDescAt mem cfg.descAddr i = some (ring.descRing[i]'(by omega))
  drvEvent_match :
    readPackedEventSuppressAt mem cfg.driverEventAddr =
      some (ring.driverEventMode, ring.driverEventOff)
  devEvent_match :
    readPackedEventSuppressAt mem cfg.deviceEventAddr =
      some (ring.deviceEventMode, ring.deviceEventOff)

end LeanVirtio
