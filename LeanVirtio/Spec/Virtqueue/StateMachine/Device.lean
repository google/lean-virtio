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
Virtqueue Device Shared-Ring State Machines (§2.7 Split & §2.8 Packed):
Couples `stepSplitQueue` and `stepPackedQueue` (`LeanVirtio.Spec.QueueState`) to shared ring
memory (`SplitSharedRing`, `PackedSharedRing`) with zero imports from `LeanVirtio.Spec.Driver`
and zero access to driver-private state:
1. Split Virtqueue Device (`SplitDeviceAction`, `stepSplitDevice`,
   `stepSplitDeviceCompleteInOrderBatch`).
2. Packed Virtqueue Device (`PackedDeviceAction`, `stepPackedDevice`,
   `stepPackedDeviceCompleteInOrderBatch`, `packedBuildMultiBufferUsedList`,
   `packedMultiBufferWrites`, `PackedMultiBufferStep`).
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

/-! ## 1. Split Virtqueue Device Shared-Ring State Machine (§2.7, §2.7.12) -/

/-- Device-side actions executed against `SplitSharedRing` via `stepSplitQueue` (§2.7).
    Notice that none of these actions access `SplitDriverState`. -/
inductive SplitDeviceAction where
  | kick
  | popAvail
  | completeUsed (headIdx : BitVec 16) (bytesWritten : Nat)
  | checkUsedNotify
  | updateAvailEvent (newUsedFlags : BitVec 16) (newAvailEvent : BitVec 16)
  deriving DecidableEq, Repr

/-- Execute one Split Device transition over `(ring, dev)` returning the explicit ordered
    `SplitUsedCommitEvent` sequence emitted on `.completeUsed` (§2.7.7.2, §2.7.8.2, §2.7.10.2):
    `stepSplitDevice` projects the first three components directly from this function so
    any reordering of used-ring stores (`id`, `len`, `idx`) is observable in the returned trace. -/
@[oasis "split.used.len_prior_to_idx" decision]
def stepSplitDeviceWithCommitEvents
    (pol : QueuePolicy)
    (ram : RamLayout)
    (ring : SplitSharedRing)
    (dev : SplitDevState)
    (act : SplitDeviceAction) :
    SplitSharedRing × SplitDevState × SplitStepOutcome × List SplitUsedCommitEvent :=
  match act with
  | .kick =>
    let (dev', out) := stepSplitQueue pol ram dev (.kick ring.availIdx)
    (ring, dev', out, [])
  | .popAvail =>
    let pending := (ring.availIdx - dev.nextAvail).toNat
    let availSlot := if dev.cfg.size == 0 then 0 else dev.nextAvail.toNat % dev.cfg.size
    let availHead := (ring.availRing[availSlot]?).getD 0
    let indDescs := lookupIndTable ring.indTables availHead.toNat
    if pending == 0 then
      let (dev', out) := stepSplitQueue pol ram dev (.popAvail ring.availIdx 0 [] [])
      (ring, dev', out, [])
    else
      let (dev', out) :=
        stepSplitQueue pol ram dev
          (.popAvail ring.availIdx availHead (indexedDescs ring.descTable) indDescs)
      (ring, dev', out, [])
  | .completeUsed headIdx bytesWritten =>
    let usedSlot := if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size
    let (dev', out) := stepSplitQueue pol ram dev (.completeUsed headIdx bytesWritten)
    match out with
    | .completed elem _ =>
      -- §2.7.8.2: execute and emit the ordered commit sequence `[writeUsedId, writeUsedLen, writeUsedIdx]`
      -- so `used.ring[slot]` (`id`, `len`) is written strictly prior to updating `used.idx`.
      let evs := emitSplitUsedCommit usedSlot elem dev'.nextUsed
      let ring' : SplitSharedRing := applySplitUsedCommit ring evs
      (ring', dev', out, evs)
    | _ => (ring, dev', out, [])
  | .checkUsedNotify =>
    let (dev', out) := stepSplitQueue pol ram dev (.checkUsedNotify ring.availFlags ring.usedEvent)
    (ring, dev', out, [])
  | .updateAvailEvent newUsedFlags newAvailEvent =>
    let (dev', out) := stepSplitQueue pol ram dev (.updateAvailEvent newUsedFlags newAvailEvent)
    match out with
    | .eventIdxUpdated =>
      let ring' : SplitSharedRing := {
        ring with
        usedFlags  := newUsedFlags
        availEvent := newAvailEvent
      }
      (ring', dev', out, [])
    | _ => (ring, dev', out, [])

/-- Execute one Split Device transition over `(ring, dev)` by reading inputs from `ring`,
    running `stepSplitQueue`, and committing outputs back to `ring`. -/
@[oasis "split.used.len_prior_to_idx" decision]
def stepSplitDevice
    (pol : QueuePolicy)
    (ram : RamLayout)
    (ring : SplitSharedRing)
    (dev : SplitDevState)
    (act : SplitDeviceAction) : SplitSharedRing × SplitDevState × SplitStepOutcome :=
  let (ring', dev', out, _) := stepSplitDeviceWithCommitEvents pol ram ring dev act
  (ring', dev', out)

/-- Complete a `VIRTIO_F_IN_ORDER` batch of `batchSize >= 1` consecutive in-flight Split requests,
    returning the explicit ordered `SplitUsedCommitEvent` sequence alongside the updated state
    (§2.7.8.2, §2.7.9). -/
def stepSplitDeviceCompleteInOrderBatchWithCommitEvents
    (ring : SplitSharedRing)
    (dev : SplitDevState)
    (batchSize : Nat)
    (lastBytesWritten : Nat) :
    Option (SplitSharedRing × SplitDevState × UsedElem × List SplitUsedCommitEvent) :=
  if h : dev.needsReset = true ∨ dev.cfg.features.inOrder = false ∨
      batchSize = 0 ∨ batchSize > dev.inFlight.length then
    none
  else
    let lastReq := dev.inFlight[batchSize - 1]'(by omega)
    if lastBytesWritten > lastReq.writableCap || lastBytesWritten ≥ U32_MOD then
      none
    else
      let elem : UsedElem := {
        id  := lastReq.headIdx.zeroExtend 32
        len := BitVec.ofNat 32 lastBytesWritten
      }
      let usedSlot := if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size
      let nextUsed := dev.nextUsed + BitVec.ofNat 16 batchSize
      let usedRing' := (usedSlot, elem) :: dev.usedRing.filter (fun p => p.1 != usedSlot)
      let dev' : SplitDevState := {
        dev with
        nextUsed            := nextUsed
        completedSinceCheck := dev.completedSinceCheck + batchSize
        inFlight            := dev.inFlight.drop batchSize
        usedRing            := usedRing'
      }
      let evs := emitSplitUsedCommit usedSlot elem nextUsed
      let ring' : SplitSharedRing := applySplitUsedCommit ring evs
      some (ring', dev', elem, evs)

/-- Complete a `VIRTIO_F_IN_ORDER` batch of `batchSize >= 1` consecutive in-flight Split requests
    by writing a single `UsedElem` carrying the `id` of the last request in the batch at
    `dev.nextUsed % cfg.size` (matching the first available ring entry in the batch) and advancing
    `used.idx` directly by `batchSize`, skipping `batchSize - 1` used-ring slots (§2.7.9).
    Returns `none` when preconditions are not met (`!inOrder`, `needsReset`, out-of-range
    `batchSize`, or invalid `lastBytesWritten`), without synthesizing a guest fault. -/
def stepSplitDeviceCompleteInOrderBatch
    (ring : SplitSharedRing)
    (dev : SplitDevState)
    (batchSize : Nat)
    (lastBytesWritten : Nat) : Option (SplitSharedRing × SplitDevState × UsedElem) :=
  (stepSplitDeviceCompleteInOrderBatchWithCommitEvents ring dev batchSize lastBytesWritten).map
    fun (ring', dev', elem, _) => (ring', dev', elem)

/-! ## 2. Packed Virtqueue Device Shared-Ring State Machine (§2.8, §2.8.20) -/

/-- Device-side actions executed against `PackedSharedRing` via `stepPackedQueue` (§2.8).
    None of these actions access `PackedDriverState`. -/
inductive PackedDeviceAction where
  | kick (notifOff : Nat) (notifWrap : Bool)
  | popAvail
  | completeUsed (bufferId : Nat) (bytesWritten : Nat)
  | checkUsedNotify
  | updateDeviceEvent (mode : RingEventMode) (eventOff : PackedIndex)
  deriving DecidableEq, Repr

/-- Execute one Packed Device transition over `(ring, dev)` by reading descriptors
    and Driver Event Suppression from `ring`, running `stepPackedQueue`, and writing the single
    used descriptor at `usedAt` (setting `VIRTQ_DESC_F_WRITE` iff `bytesWritten > 0` per §2.8.3 and
    skipping the remaining `req.slotCount - 1` slots per §2.8.2 / §2.8.6) back to `ring`. -/
@[oasis "packed.ring.processing_and_completion_order" decision]
def stepPackedDevice
    (pol : QueuePolicy)
    (ram : RamLayout)
    (ring : PackedSharedRing)
    (dev : PackedDevState)
    (act : PackedDeviceAction) : PackedSharedRing × PackedDevState × PackedStepOutcome :=
  match act with
  | .kick notifOff notifWrap =>
    let (dev', out) := stepPackedQueue pol ram dev (.kick notifOff notifWrap)
    (ring, dev', out)
  | .popAvail =>
    let indDescs := lookupIndTable ring.indTables dev.availCursor.index
    let (dev', out) :=
      stepPackedQueue pol ram dev (.popAvail (indexedDescs ring.descRing) indDescs)
    (ring, dev', out)
  | .completeUsed bufferId bytesWritten =>
    let (dev', out) := stepPackedQueue pol ram dev (.completeUsed bufferId bytesWritten)
    match out with
    | .completed bid written usedAt =>
      let writeFlag := if written > 0 then VIRTQ_DESC_F_WRITE else 0#16
      let usedDesc : PackedDesc := {
        addr  := 0#64
        len   := BitVec.ofNat 32 written
        id    := BitVec.ofNat 16 bid
        flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
      }
      let ring' : PackedSharedRing := {
        ring with
        descRing := ring.descRing.set usedAt.index usedDesc
      }
      (ring', dev', out)
    | _ => (ring, dev', out)
  | .checkUsedNotify =>
    let (dev', out) :=
      stepPackedQueue pol ram dev (.checkUsedNotify ring.driverEventMode ring.driverEventOff)
    (ring, dev', out)
  | .updateDeviceEvent mode eventOff =>
    if dev.needsReset then
      (ring, dev, .haltedNeedsReset)
    else if !packedDevCheckEventParamsOk dev.cfg.features dev.cfg.size mode eventOff then
      (ring, dev, .spuriousKick)
    else
      ({ ring with deviceEventMode := mode, deviceEventOff := eventOff }, dev, .spuriousKick)

/-- Complete a `VIRTIO_F_IN_ORDER` batch of `batchSize >= 1` consecutive in-flight Packed requests
    by writing a single used descriptor carrying the `Buffer ID` of the last request in the batch
    at `dev.usedCursor` (overwriting the first available descriptor in the batch) and skipping
    `dev.usedCursor` forward by the sum of `slotCount` across the batch (§2.8.8).
    Returns `none` when preconditions are not met, without synthesizing a guest fault. -/
def stepPackedDeviceCompleteInOrderBatch
    (ring : PackedSharedRing)
    (dev : PackedDevState)
    (batchSize : Nat)
    (lastBytesWritten : Nat) : Option (PackedSharedRing × PackedDevState × Nat × PackedIndex) :=
  if h : dev.needsReset = true ∨ dev.cfg.features.inOrder = false ∨
      batchSize = 0 ∨ batchSize > dev.inFlight.length then
    none
  else
    let batch := dev.inFlight.take batchSize
    let lastReq := dev.inFlight[batchSize - 1]'(by omega)
    if lastBytesWritten > lastReq.writableCap || lastBytesWritten ≥ U32_MOD then
      none
    else
      let usedAt := dev.usedCursor
      let batchSlots := (batch.map PackedInFlightReq.slotCount).sum
      let nextUsed := usedAt.advance dev.cfg.size batchSlots
      let releasedSlots := packedChainSlots dev.cfg.size usedAt.index batchSlots
      let writeFlag := if lastBytesWritten > 0 then VIRTQ_DESC_F_WRITE else 0#16
      let usedDesc : PackedDesc := {
        addr  := 0#64
        len   := BitVec.ofNat 32 lastBytesWritten
        id    := BitVec.ofNat 16 lastReq.bufferId
        flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
      }
      let dev' : PackedDevState := {
        dev with
        usedCursor          := nextUsed
        completedSinceCheck := dev.completedSinceCheck + batchSlots
        inFlight            := dev.inFlight.drop batchSize
        deviceOwnedSlots    := dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
      }
      let ring' : PackedSharedRing := {
        ring with
        descRing := ring.descRing.set usedAt.index usedDesc
      }
      some (ring', dev', lastReq.bufferId, usedAt)

/-- Build the circular sequence of `(slotIndex, usedDesc)` writes for a multi-buffer Packed
    request starting at `cur` (§2.8.9). -/
def packedBuildMultiBufferUsedList (ringSize : Nat) :
    PackedIndex → List (PackedInFlightReq × Nat) → List (Nat × PackedDesc)
  | _, [] => []
  | cur, (req, written) :: rest =>
    let writeFlag := if written > 0 then VIRTQ_DESC_F_WRITE else 0#16
    let usedDesc : PackedDesc := {
      addr  := 0#64
      len   := BitVec.ofNat 32 written
      id    := BitVec.ofNat 16 req.bufferId
      flags := packedEncodeUsedFlags writeFlag cur.wrapCounter
    }
    (cur.index, usedDesc) ::
      packedBuildMultiBufferUsedList ringSize (cur.advance ringSize req.slotCount) rest

/-- Decompose a Packed multi-buffer request combining `m = bytesWrittenList.length >= 2`
    consecutive in-flight buffers (§2.8.9 *Multi-buffer requests*) into the first buffer's
    used-descriptor write `headWrite`, the remaining buffers' writes `tailWrites`, and `devFinal`,
    without prescribing a fixed internal write order among `tailWrites` (§2.8.12). -/
def packedMultiBufferWrites
    (dev : PackedDevState)
    (bytesWrittenList : List Nat) :
    Option ((Nat × PackedDesc) × List (Nat × PackedDesc) × PackedDevState) :=
  let m := bytesWrittenList.length
  if dev.needsReset || m < 2 || m > dev.inFlight.length then
    none
  else
    let pairs := (dev.inFlight.take m).zip bytesWrittenList
    if pairs.any (fun p => decide (p.2 > p.1.writableCap) || decide (p.2 ≥ U32_MOD)) then
      none
    else
      match packedBuildMultiBufferUsedList dev.cfg.size dev.usedCursor pairs with
      | [] => none
      | headWrite :: tailWrites =>
        let totalSlots := ((dev.inFlight.take m).map PackedInFlightReq.slotCount).sum
        let releasedSlots := packedChainSlots dev.cfg.size dev.usedCursor.index totalSlots
        let devFinal : PackedDevState := {
          dev with
          usedCursor          := dev.usedCursor.advance dev.cfg.size totalSlots
          completedSinceCheck := dev.completedSinceCheck + totalSlots
          inFlight            := dev.inFlight.drop m
          deviceOwnedSlots    := dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
        }
        some (headWrite, tailWrites, devFinal)

/-- Relational OASIS §2.8.9 + §2.8.12 multi-buffer completion specification:
    the device writes all `tailWrites` in **any** permutation `tailPerm` (`tailPerm.Perm tailWrites`,
    since §2.8.12 allows reordering descriptor writes once started) into `ringAfterTail` before
    marking the first buffer's descriptor `headWrite` used in `ringFinal`. -/
def PackedMultiBufferStep
    (ring : PackedSharedRing)
    (dev : PackedDevState)
    (bytesWrittenList : List Nat)
    (ringAfterTail ringFinal : PackedSharedRing)
    (devFinal : PackedDevState) : Prop :=
  ∃ headWrite tailWrites tailPerm,
    packedMultiBufferWrites dev bytesWrittenList = some (headWrite, tailWrites, devFinal) ∧
    tailPerm.Perm tailWrites ∧
    ringAfterTail = { ring with descRing := writeIndexedEntries ring.descRing tailPerm } ∧
    ringFinal = { ringAfterTail with descRing := writeIndexedEntries ringAfterTail.descRing [headWrite] }

end LeanVirtio
