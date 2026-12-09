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
# Stateful Virtqueue Transition Machine Proofs (§2.7, §2.8)
-/
module

public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
public import LeanVirtio.Proofs.Virtqueue.Split
import all LeanVirtio.Proofs.Virtqueue.Split
public import LeanVirtio.Proofs.Virtqueue.Packed
import all LeanVirtio.Proofs.Virtqueue.Packed
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed

public section

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## Sub-`size` Chain Limits & `VIRTIO_F_IN_ORDER` Characterizations (§2.7.4.1, §2.7.5.2, §2.8.19) -/

theorem deviceChainLimitOk_iff (maxChainDescriptors : Option Nat) (n : Nat) :
    deviceChainLimitOk maxChainDescriptors n = true ↔
      (∀ lim, maxChainDescriptors = some lim → n ≤ lim) := by
  cases maxChainDescriptors <;> simp [deviceChainLimitOk]


/-! ## `DEVICE_NEEDS_RESET` Totalization & Absorbing Halt Theorems -/

@[simp]
theorem applySplitFault_cfg (st : SplitDevState) (reason : QueueFaultReason) :
    (applySplitFault st reason).cfg = st.cfg := rfl

@[simp]
theorem applySplitFault_inFlight (st : SplitDevState) (reason : QueueFaultReason) :
    (applySplitFault st reason).inFlight = st.inFlight := rfl

@[simp]
theorem applyPackedFault_cfg (st : PackedDevState) (reason : QueueFaultReason) :
    (applyPackedFault st reason).cfg = st.cfg := rfl

@[simp]
theorem applyPackedFault_inFlight (st : PackedDevState) (reason : QueueFaultReason) :
    (applyPackedFault st reason).inFlight = st.inFlight := rfl

/-- Once `st.needsReset = true`, any non-reset Split queue action leaves `st` completely
    unchanged and returns `.haltedNeedsReset`. -/
theorem stepSplitQueue_needsReset_absorbing (pol : QueuePolicy) (ram : RamLayout)
    (st : SplitDevState) (act : SplitQueueAction)
    (hnr : st.needsReset = true) (hnotReset : act ≠ .resetQueue) :
    stepSplitQueue pol ram st act = (st, .haltedNeedsReset) := by
  unfold stepSplitQueue
  have hne : (act != .resetQueue) = true := bne_iff_ne.mpr hnotReset
  simp [hne, hnr]

/-- Across any multi-step trace `tr` containing no `.resetQueue` action, a Split queue in
    `needsReset = true` remains frozen in `st` and every step outputs `.haltedNeedsReset`. -/
theorem runSplitQueueTrace_needsReset_absorbing (pol : QueuePolicy) (ram : RamLayout)
    (st : SplitDevState) (tr : List SplitQueueAction)
    (hnr : st.needsReset = true) (hnoReset : ∀ act ∈ tr, act ≠ .resetQueue) :
    runSplitQueueTrace pol ram st tr = (st, List.replicate tr.length .haltedNeedsReset) := by
  induction tr with
  | nil => rfl
  | cons act rest ih =>
    unfold runSplitQueueTrace
    have hact := hnoReset act List.mem_cons_self
    have htail := ih (fun a ha => hnoReset a (List.mem_cons_of_mem _ ha))
    rw [stepSplitQueue_needsReset_absorbing pol ram st act hnr hact]
    dsimp only []
    rw [htail]
    rfl

/-- Once `st.needsReset = true`, any non-reset Packed queue action leaves `st` completely
    unchanged and returns `.haltedNeedsReset`. -/
theorem stepPackedQueue_needsReset_absorbing (pol : QueuePolicy) (ram : RamLayout)
    (st : PackedDevState) (act : PackedQueueAction)
    (hnr : st.needsReset = true) (hnotReset : act ≠ .resetQueue) :
    stepPackedQueue pol ram st act = (st, .haltedNeedsReset) := by
  unfold stepPackedQueue
  have hne : (act != .resetQueue) = true := bne_iff_ne.mpr hnotReset
  simp [hne, hnr]

/-- Across any multi-step trace `tr` containing no `.resetQueue` action, a Packed queue in
    `needsReset = true` remains frozen in `st` and every step outputs `.haltedNeedsReset`. -/
theorem runPackedQueueTrace_needsReset_absorbing (pol : QueuePolicy) (ram : RamLayout)
    (st : PackedDevState) (tr : List PackedQueueAction)
    (hnr : st.needsReset = true) (hnoReset : ∀ act ∈ tr, act ≠ .resetQueue) :
    runPackedQueueTrace pol ram st tr = (st, List.replicate tr.length .haltedNeedsReset) := by
  induction tr with
  | nil => rfl
  | cons act rest ih =>
    unfold runPackedQueueTrace
    have hact := hnoReset act List.mem_cons_self
    have htail := ih (fun a ha => hnoReset a (List.mem_cons_of_mem _ ha))
    rw [stepPackedQueue_needsReset_absorbing pol ram st act hnr hact]
    dsimp only []
    rw [htail]
    rfl

/-- `applySplitFault` deterministically sets `needsReset = true` and records
    `faultReason = some reason`, leaving `nextAvail`, `nextUsed`, and `usedRing` untouched. -/
theorem applySplitFault_needsReset (st : SplitDevState) (reason : QueueFaultReason) :
    let st' := applySplitFault st reason
    st'.needsReset = true ∧
    st'.faultReason = some reason ∧
    st'.nextAvail = st.nextAvail ∧
    st'.nextUsed = st.nextUsed ∧
    st'.usedRing = st.usedRing := by
  simp [applySplitFault]

/-- `applyPackedFault` deterministically sets `needsReset = true` and records
    `faultReason = some reason`, leaving `availCursor` and `usedCursor` untouched. -/
theorem applyPackedFault_needsReset (st : PackedDevState) (reason : QueueFaultReason) :
    let st' := applyPackedFault st reason
    st'.needsReset = true ∧
    st'.faultReason = some reason ∧
    st'.availCursor = st.availCursor ∧
    st'.usedCursor = st.usedCursor := by
  simp [applyPackedFault]

/-! ## Declarative Relational Step & Trace Specifications -/

/-- Non-circular declarative single-step relation for the Split Virtqueue device state machine.
    Characterizes every active transition (`.kick`, `.popAvail`, `.completeUsed`, `.checkUsedNotify`,
    `.updateAvailEvent`) and protocol fault without referencing `stepSplitQueue`. -/
inductive SplitQueueStepRel (pol : QueuePolicy) (ram : RamLayout) :
    SplitDevState → SplitQueueAction → SplitDevState → SplitStepOutcome → Prop where
  | reset {st : SplitDevState} :
      SplitQueueStepRel pol ram st .resetQueue (initSplitDevState st.cfg) .resetDone
  | halted {st : SplitDevState} {act : SplitQueueAction}
      (hnotReset : act ≠ .resetQueue) (hhalted : st.needsReset = true) :
      SplitQueueStepRel pol ram st act st .haltedNeedsReset
  | kick_jumpFault {st : SplitDevState} {availIdx : UInt16}
      (hactive : st.needsReset = false)
      (hrej : pol.checkAvailIdxBounds = true)
      (hjump : mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size) :
      SplitQueueStepRel pol ram st (.kick availIdx)
        (applySplitFault st (.availJumpBeyondQueueSize availIdx st.nextAvail st.cfg.size))
        (.faultTriggered (.availJumpBeyondQueueSize availIdx st.nextAvail st.cfg.size))
  | kick_ok {st : SplitDevState} {availIdx : UInt16}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size)) :
      SplitQueueStepRel pol ram st (.kick availIdx) st .spuriousKick
  | popAvail_jumpFault {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)}
      (hactive : st.needsReset = false)
      (hrej : pol.checkAvailIdxBounds = true)
      (hjump : mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        (applySplitFault st (.availJumpBeyondQueueSize availIdx st.nextAvail st.cfg.size))
        (.faultTriggered (.availJumpBeyondQueueSize availIdx st.nextAvail st.cfg.size))
  | popAvail_spurious {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hzero : mod16Sub availIdx.toNat st.nextAvail.toNat = 0) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        st .spuriousKick
  | popAvail_headOob {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hpend : mod16Sub availIdx.toNat st.nextAvail.toNat ≠ 0)
      (hoob : availHead.toNat ≥ st.cfg.size) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        (applySplitFault st (.availHeadOutOfBounds availHead.toNat st.cfg.size))
        (.faultTriggered (.availHeadOutOfBounds availHead.toNat st.cfg.size))
  | popAvail_capExceeded {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hpend : mod16Sub availIdx.toNat st.nextAvail.toNat ≠ 0)
      (hbnd : availHead.toNat < st.cfg.size)
      (hforbid : pol.forbidInFlightCollision = true)
      (hcap : st.inFlight.length ≥ st.cfg.size) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        (applySplitFault st (.inFlightCapacityExceeded st.inFlight.length st.cfg.size))
        (.faultTriggered (.inFlightCapacityExceeded st.inFlight.length st.cfg.size))
  | popAvail_dupHead {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hpend : mod16Sub availIdx.toNat st.nextAvail.toNat ≠ 0)
      (hbnd : availHead.toNat < st.cfg.size)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hforbid : pol.forbidInFlightCollision = true)
      (hdup : (st.inFlight.any (fun r => r.headIdx == availHead)) = true) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        (applySplitFault st (.duplicateInFlightId availHead.toNat))
        (.faultTriggered (.duplicateInFlightId availHead.toNat))
  | popAvail_chainErr {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)} {err : SplitIndirectError}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hpend : mod16Sub availIdx.toNat st.nextAvail.toNat ≠ 0)
      (hbnd : availHead.toNat < st.cfg.size)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.headIdx == availHead)) = true))
      (herr : chainSpecWithIndirect pol.chainPolicy st.cfg ram
        (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat = .error err) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        (applySplitFault st (.splitChainError err))
        (.faultTriggered (.splitChainError err))
  | popAvail_limitFault {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)} {vc : ValidatedChain}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hpend : mod16Sub availIdx.toNat st.nextAvail.toNat ≠ 0)
      (hbnd : availHead.toNat < st.cfg.size)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.headIdx == availHead)) = true))
      (hacc : SplitDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = false) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        (applySplitFault st
          (.chainLimitExceeded vc.stepsVisited (pol.maxChainDescriptors.getD st.cfg.size)))
        (.faultTriggered
          (.chainLimitExceeded vc.stepsVisited (pol.maxChainDescriptors.getD st.cfg.size)))
  | popAvail_ringAliasFault {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)} {vc : ValidatedChain}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hpend : mod16Sub availIdx.toNat st.nextAvail.toNat ≠ 0)
      (hbnd : availHead.toNat < st.cfg.size)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.headIdx == availHead)) = true))
      (hacc : SplitDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hring : pol.forbidBufferRingAliasing = true)
      (halias : splitChainRingDisjoint st.cfg vc = false ∨
        splitIndirectTableRingDisjoint st.cfg vc.indirectTableRange = false) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        (applySplitFault st .bufferAliasesRing) (.faultTriggered .bufferAliasesRing)
  | popAvail_selfAliasFault {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)} {vc : ValidatedChain}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hpend : mod16Sub availIdx.toNat st.nextAvail.toNat ≠ 0)
      (hbnd : availHead.toNat < st.cfg.size)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.headIdx == availHead)) = true))
      (hacc : SplitDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hnoring : ¬ (pol.forbidBufferRingAliasing = true ∧
        (splitChainRingDisjoint st.cfg vc = false ∨
          splitIndirectTableRingDisjoint st.cfg vc.indirectTableRange = false)))
      (hself : pol.forbidBufferSelfAliasing = true)
      (halias : chainWritableNoSelfAlias vc.readable vc.writable = false ∨
        indirectTableWritableDisjoint vc.writable vc.indirectTableRange = false ∨
        splitCrossReqNoAlias st.inFlight vc = false) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        (applySplitFault st .bufferSelfAliasing) (.faultTriggered .bufferSelfAliasing)
  | popAvail_ok {st : SplitDevState} {availIdx availHead : UInt16}
      {directDescs indDescs : List (Nat × SplitDesc)} {vc : ValidatedChain}
      (hactive : st.needsReset = false)
      (hnoJump : ¬ (pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size))
      (hpend : mod16Sub availIdx.toNat st.nextAvail.toNat ≠ 0)
      (hbnd : availHead.toNat < st.cfg.size)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.headIdx == availHead)) = true))
      (hacc : SplitDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hnoring : ¬ (pol.forbidBufferRingAliasing = true ∧
        (splitChainRingDisjoint st.cfg vc = false ∨
          splitIndirectTableRingDisjoint st.cfg vc.indirectTableRange = false)))
      (hnoself : ¬ (pol.forbidBufferSelfAliasing = true ∧
        (chainWritableNoSelfAlias vc.readable vc.writable = false ∨
          indirectTableWritableDisjoint vc.writable vc.indirectTableRange = false ∨
          splitCrossReqNoAlias st.inFlight vc = false))) :
      SplitQueueStepRel pol ram st (.popAvail availIdx availHead directDescs indDescs)
        { st with
          nextAvail := st.nextAvail + 1
          inFlight  := st.inFlight ++ [{
            headIdx      := availHead
            readable     := vc.readable
            writable     := vc.writable
            writableCap  := (vc.writable.map GuestRange.len).sum
            stepsVisited := vc.stepsVisited }] }
        (.popped {
          headIdx      := availHead
          readable     := vc.readable
          writable     := vc.writable
          writableCap  := (vc.writable.map GuestRange.len).sum
          stepsVisited := vc.stepsVisited })
  | completeUsed_invalidId {st : SplitDevState} {headIdx : UInt16} {bytesWritten : Nat}
      (hactive : st.needsReset = false)
      (hnone : st.inFlight.find? (fun r => r.headIdx == headIdx) = none) :
      SplitQueueStepRel pol ram st (.completeUsed headIdx bytesWritten)
        (applySplitFault st (.invalidCompletionId headIdx.toNat))
        (.faultTriggered (.invalidCompletionId headIdx.toNat))
  | completeUsed_inOrderFault {st : SplitDevState} {headIdx : UInt16} {bytesWritten : Nat}
      {req : SplitInFlightReq}
      (hactive : st.needsReset = false)
      (hfind : st.inFlight.find? (fun r => r.headIdx == headIdx) = some req)
      (hio : st.cfg.features.inOrder = true)
      (hne : st.inFlight.head?.map SplitInFlightReq.headIdx ≠ some headIdx) :
      SplitQueueStepRel pol ram st (.completeUsed headIdx bytesWritten)
        (applySplitFault st
          (.inOrderCompletionViolation ((st.inFlight.head?.map SplitInFlightReq.headIdx).getD 0).toNat headIdx.toNat))
        (.faultTriggered
          (.inOrderCompletionViolation ((st.inFlight.head?.map SplitInFlightReq.headIdx).getD 0).toNat headIdx.toNat))
  | completeUsed_capFault {st : SplitDevState} {headIdx : UInt16} {bytesWritten : Nat}
      {req : SplitInFlightReq}
      (hactive : st.needsReset = false)
      (hfind : st.inFlight.find? (fun r => r.headIdx == headIdx) = some req)
      (hio_ok : ¬ (st.cfg.features.inOrder = true ∧ st.inFlight.head?.map SplitInFlightReq.headIdx ≠ some headIdx))
      (hcap : bytesWritten > req.writableCap) :
      SplitQueueStepRel pol ram st (.completeUsed headIdx bytesWritten)
        (applySplitFault st (.writeExceedsWritableCapacity bytesWritten req.writableCap))
        (.faultTriggered (.writeExceedsWritableCapacity bytesWritten req.writableCap))
  | completeUsed_overflowFault {st : SplitDevState} {headIdx : UInt16} {bytesWritten : Nat}
      {req : SplitInFlightReq}
      (hactive : st.needsReset = false)
      (hfind : st.inFlight.find? (fun r => r.headIdx == headIdx) = some req)
      (hio_ok : ¬ (st.cfg.features.inOrder = true ∧ st.inFlight.head?.map SplitInFlightReq.headIdx ≠ some headIdx))
      (hcap_ok : bytesWritten ≤ req.writableCap)
      (hovf : bytesWritten ≥ U32_MOD) :
      SplitQueueStepRel pol ram st (.completeUsed headIdx bytesWritten)
        (applySplitFault st (.writeLengthOverflow32 bytesWritten))
        (.faultTriggered (.writeLengthOverflow32 bytesWritten))
  | completeUsed_ok {st : SplitDevState} {headIdx : UInt16} {bytesWritten : Nat}
      {req : SplitInFlightReq}
      (hactive : st.needsReset = false)
      (hfind : st.inFlight.find? (fun r => r.headIdx == headIdx) = some req)
      (hio_ok : ¬ (st.cfg.features.inOrder = true ∧ st.inFlight.head?.map SplitInFlightReq.headIdx ≠ some headIdx))
      (hcap_ok : bytesWritten ≤ req.writableCap)
      (hu32 : bytesWritten < U32_MOD) :
      SplitQueueStepRel pol ram st (.completeUsed headIdx bytesWritten)
        { st with
          nextUsed            := st.nextUsed + 1
          completedSinceCheck := st.completedSinceCheck + 1
          inFlight            := st.inFlight.erase req
          usedRing            :=
            (st.nextUsed.toNat % st.cfg.size,
              { id := UInt32.ofNat headIdx.toNat, len := UInt32.ofNat bytesWritten }) ::
              st.usedRing.filter (fun p => p.1 != st.nextUsed.toNat % st.cfg.size) }
        (.completed { id := UInt32.ofNat headIdx.toNat, len := UInt32.ofNat bytesWritten } true)
  | checkUsedNotify_availFlagsFault {st : SplitDevState} {availFlags usedEvent : UInt16}
      (hactive : st.needsReset = false)
      (henf : pol.checkDriverEventParams = true)
      (hbad : splitDevCheckAvailFlagsOk availFlags = false) :
      SplitQueueStepRel pol ram st (.checkUsedNotify availFlags usedEvent)
        (applySplitFault st (.invalidAvailFlags availFlags))
        (.faultTriggered (.invalidAvailFlags availFlags))
  | checkUsedNotify {st : SplitDevState} {availFlags usedEvent : UInt16}
      (hactive : st.needsReset = false)
      (hok : ¬ (pol.checkDriverEventParams = true ∧
        splitDevCheckAvailFlagsOk availFlags = false)) :
      SplitQueueStepRel pol ram st (.checkUsedNotify availFlags usedEvent)
        { st with lastCheckedUsed := st.nextUsed, completedSinceCheck := 0 }
        (.notified (splitStatefulShouldNotify st availFlags usedEvent))
  | updateAvailEvent_fault {st : SplitDevState} {newUsedFlags newAvailEvent : UInt16}
      (hactive : st.needsReset = false)
      (hbad : splitDeviceUsedFlagsCheck st.cfg.features newUsedFlags = false) :
      SplitQueueStepRel pol ram st (.updateAvailEvent newUsedFlags newAvailEvent)
        (applySplitFault st
          (if st.cfg.features.eventIdx then
             .usedFlagsNonZeroWithEventIdx newUsedFlags
           else
             .invalidUsedFlags newUsedFlags))
        (.faultTriggered
          (if st.cfg.features.eventIdx then
             .usedFlagsNonZeroWithEventIdx newUsedFlags
           else
             .invalidUsedFlags newUsedFlags))
  | updateAvailEvent_ok {st : SplitDevState} {newUsedFlags newAvailEvent : UInt16}
      (hactive : st.needsReset = false)
      (hok : splitDeviceUsedFlagsCheck st.cfg.features newUsedFlags = true) :
      SplitQueueStepRel pol ram st (.updateAvailEvent newUsedFlags newAvailEvent)
        { st with usedFlags := newUsedFlags, availEvent := newAvailEvent } .eventIdxUpdated

/-- Declarative multi-step trace relation for the Split Virtqueue device state machine. -/
inductive SplitQueueTraceRel (pol : QueuePolicy) (ram : RamLayout) :
    SplitDevState → List SplitQueueAction → SplitDevState → List SplitStepOutcome → Prop where
  | nil (st : SplitDevState) :
      SplitQueueTraceRel pol ram st [] st []
  | cons {st st' stFinal : SplitDevState} {act : SplitQueueAction} {rest : List SplitQueueAction}
      {out : SplitStepOutcome} {outs : List SplitStepOutcome}
      (hhead : SplitQueueStepRel pol ram st act st' out)
      (htail : SplitQueueTraceRel pol ram st' rest stFinal outs) :
      SplitQueueTraceRel pol ram st (act :: rest) stFinal (out :: outs)

/-- Bidirectional `iff` equivalence between executable `stepSplitQueue` and non-circular
    declarative `SplitQueueStepRel`. -/
@[oasis "split.notify.dev_avail_flags_event_idx" refinement,
  oasis "split.notify.dev_avail_flags_no_event_idx" refinement,
  oasis "split.notify.drv_used_flags_event_idx" refinement,
  oasis "split.notify.drv_used_flags_no_event_idx" refinement]
theorem stepSplitQueue_iff_rel (pol : QueuePolicy) (ram : RamLayout)
    (st : SplitDevState) (act : SplitQueueAction) (st' : SplitDevState) (out : SplitStepOutcome) :
    stepSplitQueue pol ram st act = (st', out) ↔
      SplitQueueStepRel pol ram st act st' out := by
  constructor
  · intro h
    by_cases hres : act = .resetQueue
    · subst hres
      unfold stepSplitQueue at h
      simp at h
      rcases h with ⟨rfl, rfl⟩
      exact SplitQueueStepRel.reset
    · cases hnr : st.needsReset
      · unfold stepSplitQueue at h
        rw [ite_eq_right (by simp [hnr])] at h
        cases act with
        | resetQueue => exact False.elim (hres rfl)
        | kick availIdx =>
          dsimp only [] at h
          by_cases hj : pol.checkAvailIdxBounds = true ∧
              mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size
          · rw [ite_eq_left (by simp [hj.1, hj.2])] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact SplitQueueStepRel.kick_jumpFault hnr hj.1 hj.2
          · rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hj)] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact SplitQueueStepRel.kick_ok hnr hj
        | popAvail availIdx availHead directDescs indDescs =>
          dsimp only [] at h
          by_cases hj : pol.checkAvailIdxBounds = true ∧
              mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size
          · rw [ite_eq_left (by simp [hj.1, hj.2])] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact SplitQueueStepRel.popAvail_jumpFault hnr hj.1 hj.2
          · rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hj)] at h
            by_cases hzero : mod16Sub availIdx.toNat st.nextAvail.toNat = 0
            · rw [ite_eq_left (beq_iff_eq.mpr hzero)] at h
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              exact SplitQueueStepRel.popAvail_spurious hnr hj hzero
            · rw [ite_eq_right (by rw [beq_iff_eq]; exact hzero)] at h
              by_cases hoob : availHead.toNat ≥ st.cfg.size
              · rw [ite_eq_left (by omega)] at h
                rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                exact SplitQueueStepRel.popAvail_headOob hnr hj hzero hoob
              · have hbnd : availHead.toNat < st.cfg.size := by omega
                rw [ite_eq_right (by omega)] at h
                by_cases hcap : pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size
                · rw [ite_eq_left (by simp [hcap.1, hcap.2])] at h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  exact SplitQueueStepRel.popAvail_capExceeded hnr hj hzero hbnd hcap.1 hcap.2
                · rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcap)] at h
                  by_cases hdup : pol.forbidInFlightCollision = true ∧
                      (st.inFlight.any (fun r => r.headIdx == availHead)) = true
                  · rw [ite_eq_left (by simp [hdup.1, hdup.2])] at h
                    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                    exact SplitQueueStepRel.popAvail_dupHead hnr hj hzero hbnd hcap hdup.1 hdup.2
                  · rw [ite_eq_right (by simp only [Bool.and_eq_true]; exact hdup)] at h
                    cases hwalk : chainSpecWithIndirect pol.chainPolicy st.cfg ram
                        (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat with
                    | error err =>
                      rw [hwalk] at h
                      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                      exact SplitQueueStepRel.popAvail_chainErr hnr hj hzero hbnd hcap hdup hwalk
                    | ok vc =>
                      rw [hwalk] at h
                      dsimp only [] at h
                      have hacc := (chainSpecWithIndirect_ok_iff pol.chainPolicy st.cfg ram
                        (oracleOfSplitList directDescs) (oracleOfSplitList indDescs) availHead.toNat vc).mp hwalk
                      cases hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited with
                      | false =>
                        rw [ite_eq_left (by simp [hlim])] at h
                        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                        exact SplitQueueStepRel.popAvail_limitFault hnr hj hzero hbnd hcap hdup hacc hlim
                      | true =>
                        rw [ite_eq_right (by simp [hlim])] at h
                        let indRegOpt := vc.indirectTableRange
                        by_cases hring : pol.forbidBufferRingAliasing = true ∧
                            (splitChainRingDisjoint st.cfg vc = false ∨
                              splitIndirectTableRingDisjoint st.cfg indRegOpt = false)
                        · have hcond : (pol.forbidBufferRingAliasing &&
                              (!splitChainRingDisjoint st.cfg vc ||
                                !splitIndirectTableRingDisjoint st.cfg indRegOpt)) = true := by
                            rcases hring with ⟨hp, hal | hal⟩ <;> simp [hp, hal, indRegOpt]
                          rw [ite_eq_left hcond] at h
                          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                          exact SplitQueueStepRel.popAvail_ringAliasFault hnr hj hzero hbnd hcap hdup hacc hlim hring.1 hring.2
                        · have hcond : ¬ ((pol.forbidBufferRingAliasing &&
                              (!splitChainRingDisjoint st.cfg vc ||
                                !splitIndirectTableRingDisjoint st.cfg indRegOpt)) = true) := by
                            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                            exact hring
                          rw [ite_eq_right hcond] at h
                          by_cases hself : pol.forbidBufferSelfAliasing = true ∧
                              (chainWritableNoSelfAlias vc.readable vc.writable = false ∨
                                indirectTableWritableDisjoint vc.writable indRegOpt = false ∨
                                splitCrossReqNoAlias st.inFlight vc = false)
                          · have hcond2 : (pol.forbidBufferSelfAliasing &&
                                (!chainWritableNoSelfAlias vc.readable vc.writable ||
                                  !indirectTableWritableDisjoint vc.writable indRegOpt ||
                                  !splitCrossReqNoAlias st.inFlight vc)) = true := by
                              rcases hself with ⟨hp, hal | hal | hal⟩ <;> simp [hp, hal, indRegOpt]
                            rw [ite_eq_left hcond2] at h
                            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                            exact SplitQueueStepRel.popAvail_selfAliasFault hnr hj hzero hbnd hcap hdup hacc hlim hring hself.1 hself.2
                          · have hcond2 : ¬ ((pol.forbidBufferSelfAliasing &&
                                (!chainWritableNoSelfAlias vc.readable vc.writable ||
                                  !indirectTableWritableDisjoint vc.writable indRegOpt ||
                                  !splitCrossReqNoAlias st.inFlight vc)) = true) := by
                              simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                              exact fun ⟨hp, h123⟩ => hself ⟨hp, h123.elim (fun h12 => h12.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)⟩
                            rw [ite_eq_right hcond2] at h
                            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                            exact SplitQueueStepRel.popAvail_ok hnr hj hzero hbnd hcap hdup hacc hlim hring hself
        | completeUsed headIdx bytesWritten =>
          dsimp only [] at h
          cases hfind : st.inFlight.find? (fun r => r.headIdx == headIdx) with
          | none =>
            rw [hfind] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact SplitQueueStepRel.completeUsed_invalidId hnr hfind
          | some req =>
            rw [hfind] at h
            dsimp only [] at h
            by_cases hio : st.cfg.features.inOrder = true ∧ st.inFlight.head?.map SplitInFlightReq.headIdx ≠ some headIdx
            · rw [ite_eq_left (by simp [hio.1, bne_iff_ne.mpr hio.2])] at h
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              exact SplitQueueStepRel.completeUsed_inOrderFault hnr hfind hio.1 hio.2
            · rw [ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne]; exact hio)] at h
              by_cases hcap : bytesWritten > req.writableCap
              · rw [ite_eq_left (by omega)] at h
                rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                exact SplitQueueStepRel.completeUsed_capFault hnr hfind hio hcap
              · have hcap_le : bytesWritten ≤ req.writableCap := by omega
                rw [ite_eq_right (by omega)] at h
                by_cases hovf : bytesWritten ≥ U32_MOD
                · rw [ite_eq_left (by omega)] at h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  exact SplitQueueStepRel.completeUsed_overflowFault hnr hfind hio hcap_le hovf
                · rw [ite_eq_right (by omega)] at h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  exact SplitQueueStepRel.completeUsed_ok hnr hfind hio hcap_le (by omega)
        | checkUsedNotify availFlags usedEvent =>
          dsimp only [] at h
          by_cases henf : pol.checkDriverEventParams = true ∧
              splitDevCheckAvailFlagsOk availFlags = false
          · rw [ite_eq_left (by simp [henf.1, henf.2])] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact SplitQueueStepRel.checkUsedNotify_availFlagsFault hnr henf.1 henf.2
          · rw [ite_eq_right (by simp only [Bool.and_eq_true, Bool.not_eq_true']; exact henf)] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact SplitQueueStepRel.checkUsedNotify hnr henf
        | updateAvailEvent newUsedFlags newAvailEvent =>
          dsimp only [] at h
          cases hchk : splitDeviceUsedFlagsCheck st.cfg.features newUsedFlags with
          | false =>
            rw [hchk] at h
            simp only [Bool.not_false, ↓reduceIte, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact SplitQueueStepRel.updateAvailEvent_fault hnr hchk
          | true =>
            rw [hchk] at h
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact SplitQueueStepRel.updateAvailEvent_ok hnr hchk
      · rw [stepSplitQueue_needsReset_absorbing pol ram st act hnr hres, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact SplitQueueStepRel.halted hres hnr
  · intro hrel
    cases hrel with
    | reset =>
      unfold stepSplitQueue; simp
    | halted hnotReset hhalted =>
      exact stepSplitQueue_needsReset_absorbing pol ram st _ hhalted hnotReset
    | kick_jumpFault hactive hrej hjump =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      exact ite_eq_left (by simp [hrej, hjump])
    | kick_ok hactive hnoJump =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      exact ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump)
    | popAvail_jumpFault hactive hrej hjump =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      exact ite_eq_left (by simp [hrej, hjump])
    | popAvail_spurious hactive hnoJump hzero =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_left (beq_iff_eq.mpr hzero)]
    | popAvail_headOob hactive hnoJump hpend hoob =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_right (by rw [beq_iff_eq]; exact hpend),
          ite_eq_left (by omega)]
    | popAvail_capExceeded hactive hnoJump hpend hbnd hforbid hcap =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_right (by rw [beq_iff_eq]; exact hpend),
          ite_eq_right (by omega),
          ite_eq_left (by simp [hforbid, hcap])]
    | popAvail_dupHead hactive hnoJump hpend hbnd hnocap hforbid hdup =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_right (by rw [beq_iff_eq]; exact hpend),
          ite_eq_right (by omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_left (by simp [hforbid, hdup])]
    | popAvail_chainErr hactive hnoJump hpend hbnd hnocap hnodup herr =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_right (by rw [beq_iff_eq]; exact hpend),
          ite_eq_right (by omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          herr]
    | popAvail_limitFault hactive hnoJump hpend hbnd hnocap hnodup hacc hlim =>
      unfold stepSplitQueue
      have hwalk := (chainSpecWithIndirect_ok_iff _ _ _ _ _ _ _).mpr hacc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_right (by rw [beq_iff_eq]; exact hpend),
          ite_eq_right (by omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          hwalk]
      dsimp only []
      rw [ite_eq_left (by simp [hlim])]
    | popAvail_ringAliasFault hactive hnoJump hpend hbnd hnocap hnodup hacc hlim hring halias =>
      unfold stepSplitQueue
      have hwalk := (chainSpecWithIndirect_ok_iff _ _ _ _ _ _ _).mpr hacc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_right (by rw [beq_iff_eq]; exact hpend),
          ite_eq_right (by omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_left (by rcases halias with hal | hal <;> simp [hring, hal])]
    | popAvail_selfAliasFault hactive hnoJump hpend hbnd hnocap hnodup hacc hlim hnoring hself halias =>
      unfold stepSplitQueue
      have hwalk := (chainSpecWithIndirect_ok_iff _ _ _ _ _ _ _).mpr hacc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_right (by rw [beq_iff_eq]; exact hpend),
          ite_eq_right (by omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_right (by simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']; exact hnoring),
          ite_eq_left (by rcases halias with hal | hal | hal <;> simp [hself, hal])]
    | popAvail_ok hactive hnoJump hpend hbnd hnocap hnodup hacc hlim hnoring hnoself =>
      unfold stepSplitQueue
      have hwalk := (chainSpecWithIndirect_ok_iff _ _ _ _ _ _ _).mpr hacc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoJump),
          ite_eq_right (by rw [beq_iff_eq]; exact hpend),
          ite_eq_right (by omega),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_right (by simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']; exact hnoring),
          ite_eq_right (by
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
            exact fun ⟨hp, h123⟩ => hnoself ⟨hp, h123.elim (fun h12 => h12.elim Or.inl (Or.inr ∘ Or.inl)) (Or.inr ∘ Or.inr)⟩)]
    | completeUsed_invalidId hactive hnone =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hnone]
    | completeUsed_inOrderFault hactive hfind hio hne_head =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hfind]
      dsimp only []
      exact ite_eq_left (by simp [hio, bne_iff_ne.mpr hne_head])
    | completeUsed_capFault hactive hfind hio_ok hcap =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hfind]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne]; exact hio_ok),
          ite_eq_left (by omega)]
    | completeUsed_overflowFault hactive hfind hio_ok hcap_ok hovf =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hfind]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne]; exact hio_ok),
          ite_eq_right (by omega),
          ite_eq_left (by omega)]
    | completeUsed_ok hactive hfind hio_ok hcap_ok hu32 =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hfind]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne]; exact hio_ok),
          ite_eq_right (by omega),
          ite_eq_right (by omega)]
    | checkUsedNotify_availFlagsFault hactive henf hbad =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      exact ite_eq_left (by simp [henf, hbad])
    | checkUsedNotify hactive hok =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      exact ite_eq_right (by simp only [Bool.and_eq_true, Bool.not_eq_true']; exact hok)
    | updateAvailEvent_fault hactive hbad =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      simp [hbad]
    | updateAvailEvent_ok hactive hok =>
      unfold stepSplitQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      simp [hok]

/-- Bidirectional `iff` equivalence between executable `runSplitQueueTrace` and declarative `SplitQueueTraceRel`. -/
theorem runSplitQueueTrace_iff_rel (pol : QueuePolicy) (ram : RamLayout)
    (st : SplitDevState) (tr : List SplitQueueAction) :
    ∀ stFinal outs,
      runSplitQueueTrace pol ram st tr = (stFinal, outs) ↔
        SplitQueueTraceRel pol ram st tr stFinal outs := by
  induction tr generalizing st with
  | nil =>
    intro stFinal outs
    simp only [runSplitQueueTrace, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact SplitQueueTraceRel.nil st
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
  | cons act rest ih =>
    intro stFinal outs
    unfold runSplitQueueTrace
    rcases hstep : stepSplitQueue pol ram st act with ⟨st', out⟩
    dsimp only []
    rcases hrun : runSplitQueueTrace pol ram st' rest with ⟨stFinal', outs'⟩
    dsimp only []
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact SplitQueueTraceRel.cons
        ((stepSplitQueue_iff_rel pol ram st act st' out).mp hstep)
        ((ih st' stFinal' outs').mp hrun)
    · intro hrel
      cases hrel with
      | cons hhead htail =>
        have hstep' := (stepSplitQueue_iff_rel pol ram st act _ _).mpr hhead
        rw [hstep] at hstep'
        injection hstep' with hst' hout'
        subst hst' hout'
        have hrun' := (ih st' _ _).mpr htail
        rw [hrun] at hrun'
        injection hrun' with h1 h2
        exact ⟨h1, congrArg (out :: ·) h2⟩

/-- Non-circular declarative single-step relation for the Packed Virtqueue device state machine.
    Characterizes every active transition (`.kick`, `.popAvail`, `.completeUsed`, `.checkUsedNotify`)
    and protocol fault without referencing `stepPackedQueue`. -/
inductive PackedQueueStepRel (pol : QueuePolicy) (ram : RamLayout) :
    PackedDevState → PackedQueueAction → PackedDevState → PackedStepOutcome → Prop where
  | reset {st : PackedDevState} :
      PackedQueueStepRel pol ram st .resetQueue (initPackedDevState st.cfg) .resetDone
  | halted {st : PackedDevState} {act : PackedQueueAction}
      (hnotReset : act ≠ .resetQueue) (hhalted : st.needsReset = true) :
      PackedQueueStepRel pol ram st act st .haltedNeedsReset
  | kick_payloadFault {st : PackedDevState} {notifOff : Nat} {notifWrap : Bool}
      (hactive : st.needsReset = false)
      (hrej : pol.checkAvailIdxBounds = true)
      (hoob : notifOff ≥ st.cfg.size) :
      PackedQueueStepRel pol ram st (.kick notifOff notifWrap)
        (applyPackedFault st (.invalidNotificationPayload notifOff st.cfg.size))
        (.faultTriggered (.invalidNotificationPayload notifOff st.cfg.size))
  | kick_wrapFault {st : PackedDevState} {notifOff : Nat} {notifWrap : Bool}
      (hactive : st.needsReset = false)
      (hnoOob : ¬ (pol.checkAvailIdxBounds = true ∧ notifOff ≥ st.cfg.size))
      (hval : pol.checkPackedNotifyPayload = true)
      (hbad : packedKickPayloadReachable st.cfg.size st.usedCursor notifOff notifWrap = false) :
      PackedQueueStepRel pol ram st (.kick notifOff notifWrap)
        (applyPackedFault st (.invalidNotificationWrap notifOff notifWrap st.usedCursor))
        (.faultTriggered (.invalidNotificationWrap notifOff notifWrap st.usedCursor))
  | kick_ok {st : PackedDevState} {notifOff : Nat} {notifWrap : Bool}
      (hactive : st.needsReset = false)
      (hok : ¬ (pol.checkAvailIdxBounds = true ∧ notifOff ≥ st.cfg.size))
      (hnoWrap : ¬ (pol.checkPackedNotifyPayload = true ∧
        packedKickPayloadReachable st.cfg.size st.usedCursor notifOff notifWrap = false)) :
      PackedQueueStepRel pol ram st (.kick notifOff notifWrap) st .spuriousKick
  | popAvail_chainErr {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      {err : PackedIndirectError}
      (hactive : st.needsReset = false)
      (herr : packedChainSpecWithIndirect pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor = .error err) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs)
        (applyPackedFault st (.packedChainError err))
        (.faultTriggered (.packedChainError err))
  | popAvail_noAvail {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      (hactive : st.needsReset = false)
      (hsz : st.cfg.size > 0)
      (hbnd : st.availCursor.index < st.cfg.size)
      (hunavail : ∃ d0, oracleOfPackedList directDescs 0 st.availCursor.index = some d0 ∧
        d0.isAvailable st.availCursor.wrapCounter = false) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs) st .noAvail
  | popAvail_limitFault {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      {vc : ValidatedPackedChain}
      (hactive : st.needsReset = false)
      (hacc : PackedDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = false) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs)
        (applyPackedFault st
          (.chainLimitExceeded vc.stepsVisited (pol.maxChainDescriptors.getD st.cfg.size)))
        (.faultTriggered
          (.chainLimitExceeded vc.stepsVisited (pol.maxChainDescriptors.getD st.cfg.size)))
  | popAvail_capExceeded {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      {vc : ValidatedPackedChain}
      (hactive : st.needsReset = false)
      (hacc : PackedDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hforbid : pol.forbidInFlightCollision = true)
      (hcap : st.inFlight.length ≥ st.cfg.size) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs)
        (applyPackedFault st (.inFlightCapacityExceeded st.inFlight.length st.cfg.size))
        (.faultTriggered (.inFlightCapacityExceeded st.inFlight.length st.cfg.size))
  | popAvail_dupId {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      {vc : ValidatedPackedChain}
      (hactive : st.needsReset = false)
      (hacc : PackedDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hforbid : pol.forbidInFlightCollision = true)
      (hdup : (st.inFlight.any (fun r => r.bufferId == vc.bufferId)) = true) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs)
        (applyPackedFault st (.duplicateInFlightId vc.bufferId))
        (.faultTriggered (.duplicateInFlightId vc.bufferId))
  | popAvail_slotOwned {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      {vc : ValidatedPackedChain} {badSlot : Nat}
      (hactive : st.needsReset = false)
      (hacc : PackedDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.bufferId == vc.bufferId)) = true))
      (hforbid : pol.forbidInFlightCollision = true)
      (hslot : (packedChainSlots st.cfg.size st.availCursor.index
        (packedRingDistance st.cfg.size st.availCursor vc.nextAvail)).find?
          (fun s => st.deviceOwnedSlots.contains s) = some badSlot) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs)
        (applyPackedFault st (.slotAlreadyDeviceOwned badSlot))
        (.faultTriggered (.slotAlreadyDeviceOwned badSlot))
  | popAvail_ringAliasFault {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      {vc : ValidatedPackedChain}
      (hactive : st.needsReset = false)
      (hacc : PackedDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.bufferId == vc.bufferId)) = true))
      (hnoslot : pol.forbidInFlightCollision = true →
        (packedChainSlots st.cfg.size st.availCursor.index
          (packedRingDistance st.cfg.size st.availCursor vc.nextAvail)).find?
            (fun s => st.deviceOwnedSlots.contains s) = none)
      (hring : pol.forbidBufferRingAliasing = true)
      (halias : packedChainRingDisjoint st.cfg vc = false ∨
        packedIndirectTableRingDisjoint st.cfg vc.indirectTableRange = false) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs)
        (applyPackedFault st .bufferAliasesRing)
        (.faultTriggered .bufferAliasesRing)
  | popAvail_selfAliasFault {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      {vc : ValidatedPackedChain}
      (hactive : st.needsReset = false)
      (hacc : PackedDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.bufferId == vc.bufferId)) = true))
      (hnoslot : pol.forbidInFlightCollision = true →
        (packedChainSlots st.cfg.size st.availCursor.index
          (packedRingDistance st.cfg.size st.availCursor vc.nextAvail)).find?
            (fun s => st.deviceOwnedSlots.contains s) = none)
      (hnoring : ¬ (pol.forbidBufferRingAliasing = true ∧
        (packedChainRingDisjoint st.cfg vc = false ∨
          packedIndirectTableRingDisjoint st.cfg vc.indirectTableRange = false)))
      (hself : pol.forbidBufferSelfAliasing = true)
      (halias : (chainWritableNoSelfAlias vc.readable vc.writable = false ∨
        indirectTableWritableDisjoint vc.writable vc.indirectTableRange = false) ∨
        packedCrossReqNoAlias st.inFlight vc = false) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs)
        (applyPackedFault st .bufferSelfAliasing)
        (.faultTriggered .bufferSelfAliasing)
  | popAvail_ok {st : PackedDevState} {directDescs indDescs : List (Nat × PackedDesc)}
      {vc : ValidatedPackedChain}
      (hactive : st.needsReset = false)
      (hacc : PackedDeviceIndirectChainAccepted pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc)
      (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
      (hnocap : ¬ (pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size))
      (hnodup : ¬ (pol.forbidInFlightCollision = true ∧
        (st.inFlight.any (fun r => r.bufferId == vc.bufferId)) = true))
      (hnoslot : pol.forbidInFlightCollision = true →
        (packedChainSlots st.cfg.size st.availCursor.index
          (packedRingDistance st.cfg.size st.availCursor vc.nextAvail)).find?
            (fun s => st.deviceOwnedSlots.contains s) = none)
      (hnoring : ¬ (pol.forbidBufferRingAliasing = true ∧
        (packedChainRingDisjoint st.cfg vc = false ∨
          packedIndirectTableRingDisjoint st.cfg vc.indirectTableRange = false)))
      (hnoself : ¬ (pol.forbidBufferSelfAliasing = true ∧
        ((chainWritableNoSelfAlias vc.readable vc.writable = false ∨
          indirectTableWritableDisjoint vc.writable vc.indirectTableRange = false) ∨
          packedCrossReqNoAlias st.inFlight vc = false))) :
      PackedQueueStepRel pol ram st (.popAvail directDescs indDescs)
        { st with
          availCursor := vc.nextAvail
          inFlight := st.inFlight ++ [{
            bufferId    := vc.bufferId
            headSlot    := st.availCursor.index
            slotCount   := packedRingDistance st.cfg.size st.availCursor vc.nextAvail
            readable    := vc.readable
            writable    := vc.writable
            writableCap := (vc.writable.map GuestRange.len).sum }]
          deviceOwnedSlots := st.deviceOwnedSlots ++
            packedChainSlots st.cfg.size st.availCursor.index
              (packedRingDistance st.cfg.size st.availCursor vc.nextAvail) }
        (.popped {
          bufferId    := vc.bufferId
          headSlot    := st.availCursor.index
          slotCount   := packedRingDistance st.cfg.size st.availCursor vc.nextAvail
          readable    := vc.readable
          writable    := vc.writable
          writableCap := (vc.writable.map GuestRange.len).sum })
  | completeUsed_invalidId {st : PackedDevState} {bufferId bytesWritten : Nat}
      (hactive : st.needsReset = false)
      (hnone : st.inFlight.find? (fun r => r.bufferId == bufferId) = none) :
      PackedQueueStepRel pol ram st (.completeUsed bufferId bytesWritten)
        (applyPackedFault st (.invalidCompletionId bufferId))
        (.faultTriggered (.invalidCompletionId bufferId))
  | completeUsed_inOrderFault {st : PackedDevState} {bufferId bytesWritten : Nat}
      {req : PackedInFlightReq}
      (hactive : st.needsReset = false)
      (hfind : st.inFlight.find? (fun r => r.bufferId == bufferId) = some req)
      (hio : st.cfg.features.inOrder = true)
      (hne : st.inFlight.head?.map PackedInFlightReq.bufferId ≠ some bufferId) :
      PackedQueueStepRel pol ram st (.completeUsed bufferId bytesWritten)
        (applyPackedFault st
          (.inOrderCompletionViolation ((st.inFlight.head?.map PackedInFlightReq.bufferId).getD 0) bufferId))
        (.faultTriggered
          (.inOrderCompletionViolation ((st.inFlight.head?.map PackedInFlightReq.bufferId).getD 0) bufferId))
  | completeUsed_capFault {st : PackedDevState} {bufferId bytesWritten : Nat}
      {req : PackedInFlightReq}
      (hactive : st.needsReset = false)
      (hfind : st.inFlight.find? (fun r => r.bufferId == bufferId) = some req)
      (hio_ok : ¬ (st.cfg.features.inOrder = true ∧ st.inFlight.head?.map PackedInFlightReq.bufferId ≠ some bufferId))
      (hcap : bytesWritten > req.writableCap) :
      PackedQueueStepRel pol ram st (.completeUsed bufferId bytesWritten)
        (applyPackedFault st (.writeExceedsWritableCapacity bytesWritten req.writableCap))
        (.faultTriggered (.writeExceedsWritableCapacity bytesWritten req.writableCap))
  | completeUsed_overflowFault {st : PackedDevState} {bufferId bytesWritten : Nat}
      {req : PackedInFlightReq}
      (hactive : st.needsReset = false)
      (hfind : st.inFlight.find? (fun r => r.bufferId == bufferId) = some req)
      (hio_ok : ¬ (st.cfg.features.inOrder = true ∧ st.inFlight.head?.map PackedInFlightReq.bufferId ≠ some bufferId))
      (hcap_ok : bytesWritten ≤ req.writableCap)
      (hovf : bytesWritten ≥ U32_MOD) :
      PackedQueueStepRel pol ram st (.completeUsed bufferId bytesWritten)
        (applyPackedFault st (.writeLengthOverflow32 bytesWritten))
        (.faultTriggered (.writeLengthOverflow32 bytesWritten))
  | completeUsed_ok {st : PackedDevState} {bufferId bytesWritten : Nat}
      {req : PackedInFlightReq}
      (hactive : st.needsReset = false)
      (hfind : st.inFlight.find? (fun r => r.bufferId == bufferId) = some req)
      (hio_ok : ¬ (st.cfg.features.inOrder = true ∧ st.inFlight.head?.map PackedInFlightReq.bufferId ≠ some bufferId))
      (hcap_ok : bytesWritten ≤ req.writableCap)
      (hu32 : bytesWritten < U32_MOD) :
      PackedQueueStepRel pol ram st (.completeUsed bufferId bytesWritten)
        { st with
          usedCursor          := st.usedCursor.advance st.cfg.size req.slotCount
          completedSinceCheck := st.completedSinceCheck + req.slotCount
          inFlight            := st.inFlight.erase req
          deviceOwnedSlots    := st.deviceOwnedSlots.filter (fun s =>
            !(packedChainSlots st.cfg.size st.usedCursor.index req.slotCount).contains s) }
        (.completed bufferId bytesWritten st.usedCursor)
  | checkUsedNotify_fault {st : PackedDevState} {mode : RingEventMode} {eventOff : PackedIndex}
      (hactive : st.needsReset = false)
      (henf : pol.checkDriverEventParams = true)
      (hbad : packedDevCheckEventParamsOk st.cfg.features st.cfg.size mode eventOff = false) :
      PackedQueueStepRel pol ram st (.checkUsedNotify mode eventOff)
        (applyPackedFault st (.invalidAvailFlags (ringEventModeCode mode)))
        (.faultTriggered (.invalidAvailFlags (ringEventModeCode mode)))
  | checkUsedNotify {st : PackedDevState} {mode : RingEventMode} {eventOff : PackedIndex}
      (hactive : st.needsReset = false)
      (hok : ¬ (pol.checkDriverEventParams = true ∧
        packedDevCheckEventParamsOk st.cfg.features st.cfg.size mode eventOff = false)) :
      PackedQueueStepRel pol ram st (.checkUsedNotify mode eventOff)
        { st with lastCheckedUsed := st.usedCursor, completedSinceCheck := 0 }
        (.notified (packedStatefulShouldNotify st mode eventOff))

/-- Declarative multi-step trace relation for the Packed Virtqueue device state machine. -/
inductive PackedQueueTraceRel (pol : QueuePolicy) (ram : RamLayout) :
    PackedDevState → List PackedQueueAction → PackedDevState → List PackedStepOutcome → Prop where
  | nil (st : PackedDevState) :
      PackedQueueTraceRel pol ram st [] st []
  | cons {st st' stFinal : PackedDevState} {act : PackedQueueAction} {rest : List PackedQueueAction}
      {out : PackedStepOutcome} {outs : List PackedStepOutcome}
      (hhead : PackedQueueStepRel pol ram st act st' out)
      (htail : PackedQueueTraceRel pol ram st' rest stFinal outs) :
      PackedQueueTraceRel pol ram st (act :: rest) stFinal (out :: outs)

/-- Bidirectional `iff` equivalence between executable `stepPackedQueue` and non-circular
    declarative `PackedQueueStepRel`. -/
theorem stepPackedQueue_iff_rel (pol : QueuePolicy) (ram : RamLayout)
    (st : PackedDevState) (act : PackedQueueAction) (st' : PackedDevState) (out : PackedStepOutcome) :
    stepPackedQueue pol ram st act = (st', out) ↔
      PackedQueueStepRel pol ram st act st' out := by
  constructor
  · intro h
    by_cases hres : act = .resetQueue
    · subst hres
      unfold stepPackedQueue at h
      simp at h
      rcases h with ⟨rfl, rfl⟩
      exact PackedQueueStepRel.reset
    · cases hnr : st.needsReset
      · unfold stepPackedQueue at h
        rw [ite_eq_right (by simp [hnr])] at h
        cases act with
        | resetQueue => exact False.elim (hres rfl)
        | kick notifOff notifWrap =>
          dsimp only [] at h
          by_cases hj : pol.checkAvailIdxBounds = true ∧ notifOff ≥ st.cfg.size
          · rw [ite_eq_left (by simp [hj.1, hj.2])] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact PackedQueueStepRel.kick_payloadFault hnr hj.1 hj.2
          · rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hj)] at h
            by_cases hw : pol.checkPackedNotifyPayload = true ∧
                packedKickPayloadReachable st.cfg.size st.usedCursor notifOff notifWrap = false
            · rw [ite_eq_left (by simp [hw.1, hw.2])] at h
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              exact PackedQueueStepRel.kick_wrapFault hnr hj hw.1 hw.2
            · rw [ite_eq_right (by simp only [Bool.and_eq_true, Bool.not_eq_true']; exact hw)] at h
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              exact PackedQueueStepRel.kick_ok hnr hj hw
        | popAvail directDescs indDescs =>
          dsimp only [] at h
          cases hwalk : packedChainSpecWithIndirect pol.chainPolicy st.cfg ram
              (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor with
          | error err =>
            rw [hwalk] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact PackedQueueStepRel.popAvail_chainErr hnr hwalk
          | ok optVc =>
            rw [hwalk] at h
            cases optVc with
            | none =>
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              have ⟨hsz, hbnd, hunavail⟩ :=
                (packedChainSpecWithIndirect_ok_none_iff pol.chainPolicy st.cfg ram
                  (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor).mp hwalk
              exact PackedQueueStepRel.popAvail_noAvail hnr hsz hbnd hunavail
            | some vc =>
              dsimp only [] at h
              have hacc :=
                (packedChainSpecWithIndirect_ok_some_iff pol.chainPolicy st.cfg ram
                  (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor vc).mp hwalk
              let slotCount := packedRingDistance st.cfg.size st.availCursor vc.nextAvail
              let newSlots := packedChainSlots st.cfg.size st.availCursor.index slotCount
              let totalDescs := vc.stepsVisited
              let indRegOpt := vc.indirectTableRange
              cases hlim : deviceChainLimitOk pol.maxChainDescriptors totalDescs with
              | false =>
                rw [ite_eq_left (by simp [hlim, totalDescs])] at h
                rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                exact PackedQueueStepRel.popAvail_limitFault hnr hacc hlim
              | true =>
                rw [ite_eq_right (by simp [hlim, totalDescs])] at h
                by_cases hcap : pol.forbidInFlightCollision = true ∧ st.inFlight.length ≥ st.cfg.size
                · rw [ite_eq_left (by simp [hcap.1, hcap.2])] at h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  exact PackedQueueStepRel.popAvail_capExceeded hnr hacc hlim hcap.1 hcap.2
                · rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hcap)] at h
                  by_cases hdup : pol.forbidInFlightCollision = true ∧
                      (st.inFlight.any (fun r => r.bufferId == vc.bufferId)) = true
                  · rw [ite_eq_left (by simp [hdup.1, hdup.2])] at h
                    rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                    exact PackedQueueStepRel.popAvail_dupId hnr hacc hlim hcap hdup.1 hdup.2
                  · rw [ite_eq_right (by simp only [Bool.and_eq_true]; exact hdup)] at h
                    cases hslot_chk : (if pol.forbidInFlightCollision then
                        newSlots.find? (fun s => st.deviceOwnedSlots.contains s) else none) with
                    | some badSlot =>
                      rw [hslot_chk] at h
                      rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                      cases hfc : pol.forbidInFlightCollision with
                      | false => rw [hfc] at hslot_chk; simp at hslot_chk
                      | true =>
                        rw [hfc] at hslot_chk
                        simp only [↓reduceIte] at hslot_chk
                        exact PackedQueueStepRel.popAvail_slotOwned hnr hacc hlim hcap hdup hfc hslot_chk
                    | none =>
                      rw [hslot_chk] at h
                      dsimp only [] at h
                      have hnoslot : pol.forbidInFlightCollision = true →
                          newSlots.find? (fun s => st.deviceOwnedSlots.contains s) = none := by
                        intro hfc
                        rw [hfc] at hslot_chk
                        simpa using hslot_chk
                      by_cases hring : pol.forbidBufferRingAliasing = true ∧
                          (packedChainRingDisjoint st.cfg vc = false ∨
                            packedIndirectTableRingDisjoint st.cfg indRegOpt = false)
                      · have hcond : (pol.forbidBufferRingAliasing &&
                            (!packedChainRingDisjoint st.cfg vc ||
                              !packedIndirectTableRingDisjoint st.cfg indRegOpt)) = true := by
                          rcases hring with ⟨hp, hal | hal⟩ <;> simp [hp, hal, indRegOpt]
                        rw [ite_eq_left hcond] at h
                        rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                        exact PackedQueueStepRel.popAvail_ringAliasFault hnr hacc hlim hcap hdup hnoslot hring.1 hring.2
                      · have hcond : ¬ ((pol.forbidBufferRingAliasing &&
                            (!packedChainRingDisjoint st.cfg vc ||
                              !packedIndirectTableRingDisjoint st.cfg indRegOpt)) = true) := by
                          simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                          exact hring
                        rw [ite_eq_right hcond] at h
                        by_cases hself : pol.forbidBufferSelfAliasing = true ∧
                            ((chainWritableNoSelfAlias vc.readable vc.writable = false ∨
                              indirectTableWritableDisjoint vc.writable indRegOpt = false) ∨
                              packedCrossReqNoAlias st.inFlight vc = false)
                        · have hcond2 : (pol.forbidBufferSelfAliasing &&
                              (!chainWritableNoSelfAlias vc.readable vc.writable ||
                                !indirectTableWritableDisjoint vc.writable indRegOpt ||
                                !packedCrossReqNoAlias st.inFlight vc)) = true := by
                            rcases hself with ⟨hp, (hal | hal) | hal⟩ <;> simp [hp, hal, indRegOpt]
                          rw [ite_eq_left hcond2] at h
                          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                          exact PackedQueueStepRel.popAvail_selfAliasFault hnr hacc hlim hcap hdup hnoslot hring hself.1 hself.2
                        · have hcond2 : ¬ ((pol.forbidBufferSelfAliasing &&
                              (!chainWritableNoSelfAlias vc.readable vc.writable ||
                                !indirectTableWritableDisjoint vc.writable indRegOpt ||
                                !packedCrossReqNoAlias st.inFlight vc)) = true) := by
                            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
                            exact hself
                          rw [ite_eq_right hcond2] at h
                          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                          exact PackedQueueStepRel.popAvail_ok hnr hacc hlim hcap hdup hnoslot hring hself
        | completeUsed bufferId bytesWritten =>
          dsimp only [] at h
          cases hfind : st.inFlight.find? (fun r => r.bufferId == bufferId) with
          | none =>
            rw [hfind] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact PackedQueueStepRel.completeUsed_invalidId hnr hfind
          | some req =>
            rw [hfind] at h
            dsimp only [] at h
            by_cases hio : st.cfg.features.inOrder = true ∧ st.inFlight.head?.map PackedInFlightReq.bufferId ≠ some bufferId
            · rw [ite_eq_left (by simp [hio.1, bne_iff_ne.mpr hio.2])] at h
              rcases Prod.mk.inj h with ⟨rfl, rfl⟩
              exact PackedQueueStepRel.completeUsed_inOrderFault hnr hfind hio.1 hio.2
            · rw [ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne]; exact hio)] at h
              by_cases hcap : bytesWritten > req.writableCap
              · rw [ite_eq_left (by omega)] at h
                rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                exact PackedQueueStepRel.completeUsed_capFault hnr hfind hio hcap
              · have hcap_le : bytesWritten ≤ req.writableCap := by omega
                rw [ite_eq_right (by omega)] at h
                by_cases hovf : bytesWritten ≥ U32_MOD
                · rw [ite_eq_left (by omega)] at h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  exact PackedQueueStepRel.completeUsed_overflowFault hnr hfind hio hcap_le hovf
                · rw [ite_eq_right (by omega)] at h
                  rcases Prod.mk.inj h with ⟨rfl, rfl⟩
                  exact PackedQueueStepRel.completeUsed_ok hnr hfind hio hcap_le (by omega)
        | checkUsedNotify mode eventOff =>
          dsimp only [] at h
          by_cases hbad : pol.checkDriverEventParams = true ∧
              packedDevCheckEventParamsOk st.cfg.features st.cfg.size mode eventOff = false
          · rw [ite_eq_left (by simp [hbad.1, hbad.2])] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact PackedQueueStepRel.checkUsedNotify_fault hnr hbad.1 hbad.2
          · rw [ite_eq_right (by simp only [Bool.and_eq_true, Bool.not_eq_true']; exact hbad)] at h
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact PackedQueueStepRel.checkUsedNotify hnr hbad
      · rw [stepPackedQueue_needsReset_absorbing pol ram st act hnr hres, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        exact PackedQueueStepRel.halted hres hnr
  · intro hrel
    cases hrel with
    | reset =>
      unfold stepPackedQueue; simp
    | halted hnotReset hhalted =>
      exact stepPackedQueue_needsReset_absorbing pol ram st _ hhalted hnotReset
    | kick_payloadFault hactive hrej hoob =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      exact ite_eq_left (by simp [hrej, hoob])
    | kick_wrapFault hactive hnoOob hval hbad =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnoOob)]
      exact ite_eq_left (by simp [hval, hbad])
    | kick_ok hactive hok hnoWrap =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hok)]
      exact ite_eq_right (by simp only [Bool.and_eq_true, Bool.not_eq_true']; exact hnoWrap)
    | popAvail_chainErr hactive herr =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [herr]
    | @popAvail_noAvail directDescs indDescs hactive hsz hbnd hunavail =>
      unfold stepPackedQueue
      have hwalk := (packedChainSpecWithIndirect_ok_none_iff pol.chainPolicy st.cfg ram
        (oracleOfPackedList directDescs) (oracleOfPackedList indDescs) st.availCursor).mpr ⟨hsz, hbnd, hunavail⟩
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hwalk]
    | popAvail_limitFault hactive hacc hlim =>
      unfold stepPackedQueue
      have hwalk := (packedChainSpecWithIndirect_ok_some_iff _ _ _ _ _ _ _).mpr hacc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hwalk]
      dsimp only []
      exact ite_eq_left (by simp [hlim])
    | popAvail_capExceeded hactive hacc hlim hforbid hcap =>
      unfold stepPackedQueue
      have hwalk := (packedChainSpecWithIndirect_ok_some_iff _ _ _ _ _ _ _).mpr hacc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_left (by simp [hforbid, hcap])]
    | popAvail_dupId hactive hacc hlim hnocap hforbid hdup =>
      unfold stepPackedQueue
      have hwalk := (packedChainSpecWithIndirect_ok_some_iff _ _ _ _ _ _ _).mpr hacc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_left (by simp [hforbid, hdup])]
    | popAvail_slotOwned hactive hacc hlim hnocap hnodup hforbid hslot =>
      unfold stepPackedQueue
      have hwalk := (packedChainSpecWithIndirect_ok_some_iff _ _ _ _ _ _ _).mpr hacc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          ite_eq_left hforbid, hslot]
    | @popAvail_ringAliasFault _ _ vc hactive hacc hlim hnocap hnodup hnoslot hring halias =>
      unfold stepPackedQueue
      have hwalk := (packedChainSpecWithIndirect_ok_some_iff _ _ _ _ _ _ _).mpr hacc
      have hslot_none : (if pol.forbidInFlightCollision then
          (packedChainSlots st.cfg.size st.availCursor.index
            (packedRingDistance st.cfg.size st.availCursor vc.nextAvail)).find?
              (fun s => st.deviceOwnedSlots.contains s) else none) = none := by
        cases hfc : pol.forbidInFlightCollision
        · rfl
        · exact hnoslot hfc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          hslot_none]
      dsimp only []
      rw [ite_eq_left (by rcases halias with hal | hal <;> simp [hring, hal])]
    | @popAvail_selfAliasFault _ _ vc hactive hacc hlim hnocap hnodup hnoslot hnoring hself halias =>
      unfold stepPackedQueue
      have hwalk := (packedChainSpecWithIndirect_ok_some_iff _ _ _ _ _ _ _).mpr hacc
      have hslot_none : (if pol.forbidInFlightCollision then
          (packedChainSlots st.cfg.size st.availCursor.index
            (packedRingDistance st.cfg.size st.availCursor vc.nextAvail)).find?
              (fun s => st.deviceOwnedSlots.contains s) else none) = none := by
        cases hfc : pol.forbidInFlightCollision
        · rfl
        · exact hnoslot hfc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          hslot_none]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']; exact hnoring),
          ite_eq_left (by rcases halias with (hal | hal) | hal <;> simp [hself, hal])]
    | @popAvail_ok _ _ vc hactive hacc hlim hnocap hnodup hnoslot hnoring hnoself =>
      unfold stepPackedQueue
      have hwalk := (packedChainSpecWithIndirect_ok_some_iff _ _ _ _ _ _ _).mpr hacc
      have hslot_none : (if pol.forbidInFlightCollision then
          (packedChainSlots st.cfg.size st.availCursor.index
            (packedRingDistance st.cfg.size st.availCursor vc.nextAvail)).find?
              (fun s => st.deviceOwnedSlots.contains s) else none) = none := by
        cases hfc : pol.forbidInFlightCollision
        · rfl
        · exact hnoslot hfc
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hwalk]
      dsimp only []
      rw [ite_eq_right (by simp [hlim]),
          ite_eq_right (by simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hnocap),
          ite_eq_right (by simp only [Bool.and_eq_true]; exact hnodup),
          hslot_none]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']; exact hnoring),
          ite_eq_right (by simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']; exact hnoself)]
    | completeUsed_invalidId hactive hnone =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hnone]
    | completeUsed_inOrderFault hactive hfind hio hne_id =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hfind]
      dsimp only []
      exact ite_eq_left (by simp [hio, bne_iff_ne.mpr hne_id])
    | completeUsed_capFault hactive hfind hio_ok hcap =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hfind]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne]; exact hio_ok),
          ite_eq_left (by omega)]
    | completeUsed_overflowFault hactive hfind hio_ok hcap_ok hovf =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hfind]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne]; exact hio_ok),
          ite_eq_right (by omega),
          ite_eq_left (by omega)]
    | completeUsed_ok hactive hfind hio_ok hcap_ok hu32 =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      rw [hfind]
      dsimp only []
      rw [ite_eq_right (by simp only [Bool.and_eq_true, bne_iff_ne]; exact hio_ok),
          ite_eq_right (by omega),
          ite_eq_right (by omega)]
    | checkUsedNotify_fault hactive henf hbad =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      exact ite_eq_left (by simp [henf, hbad])
    | checkUsedNotify hactive hok =>
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hactive])]
      dsimp only []
      exact ite_eq_right (by simp only [Bool.and_eq_true, Bool.not_eq_true']; exact hok)

/-- Bidirectional `iff` equivalence between executable `runPackedQueueTrace` and declarative `PackedQueueTraceRel`. -/
theorem runPackedQueueTrace_iff_rel (pol : QueuePolicy) (ram : RamLayout)
    (st : PackedDevState) (tr : List PackedQueueAction) :
    ∀ stFinal outs,
      runPackedQueueTrace pol ram st tr = (stFinal, outs) ↔
        PackedQueueTraceRel pol ram st tr stFinal outs := by
  induction tr generalizing st with
  | nil =>
    intro stFinal outs
    simp only [runPackedQueueTrace, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact PackedQueueTraceRel.nil st
    · intro h
      cases h
      exact ⟨rfl, rfl⟩
  | cons act rest ih =>
    intro stFinal outs
    unfold runPackedQueueTrace
    rcases hstep : stepPackedQueue pol ram st act with ⟨st', out⟩
    dsimp only []
    rcases hrun : runPackedQueueTrace pol ram st' rest with ⟨stFinal', outs'⟩
    dsimp only []
    simp only [Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact PackedQueueTraceRel.cons
        ((stepPackedQueue_iff_rel pol ram st act st' out).mp hstep)
        ((ih st' stFinal' outs').mp hrun)
    · intro hrel
      cases hrel with
      | cons hhead htail =>
        have hstep' := (stepPackedQueue_iff_rel pol ram st act _ _).mpr hhead
        rw [hstep] at hstep'
        injection hstep' with hst' hout'
        subst hst' hout'
        have hrun' := (ih st' _ _).mpr htail
        rw [hrun] at hrun'
        injection hrun' with h1 h2
        exact ⟨h1, congrArg (out :: ·) h2⟩

/-! ## Parameterized `AMB-07` Writable-Slice & Ring Non-Interference (`AMB-07`) -/

theorem allDisjointFrom_iff (regs : List GuestRange) (target : GuestRange) :
    allDisjointFrom regs target = true ↔ ∀ r ∈ regs, GuestRange.disjoint r target := by
  unfold allDisjointFrom
  simp [List.all_eq_true, GuestRange.disjointBool_iff]

theorem pairwiseDisjointBool_iff (regs : List GuestRange) :
    pairwiseDisjointBool regs = true ↔ regs.Pairwise GuestRange.disjoint := by
  induction regs with
  | nil => simp [pairwiseDisjointBool]
  | cons r rs ih =>
    unfold pairwiseDisjointBool
    rw [Bool.and_eq_true, allDisjointFrom_iff, ih, List.pairwise_cons]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun x hx => GuestRange.disjoint_symm (h1 x hx), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun x hx => GuestRange.disjoint_symm (h1 x hx), h2⟩

theorem splitChainRingDisjoint_iff (cfg : VqConfig) (vc : ValidatedChain) :
    splitChainRingDisjoint cfg vc = true ↔
      (∀ r ∈ vc.readable ++ vc.writable,
        GuestRange.disjoint r cfg.splitDescArea ∧
        GuestRange.disjoint r cfg.splitAvailArea ∧
        GuestRange.disjoint r cfg.splitUsedArea) := by
  unfold splitChainRingDisjoint
  simp only [Bool.and_eq_true, allDisjointFrom_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ r hr
    exact ⟨h1 r hr, h2 r hr, h3 r hr⟩
  · intro h
    refine ⟨⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2.1⟩, fun r hr => (h r hr).2.2⟩

theorem packedChainRingDisjoint_iff (cfg : VqConfig) (vc : ValidatedPackedChain) :
    packedChainRingDisjoint cfg vc = true ↔
      (∀ r ∈ vc.readable ++ vc.writable,
        GuestRange.disjoint r cfg.packedDescArea ∧
        GuestRange.disjoint r cfg.packedDriverArea ∧
        GuestRange.disjoint r cfg.packedDeviceArea) := by
  unfold packedChainRingDisjoint
  simp only [Bool.and_eq_true, allDisjointFrom_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩ r hr
    exact ⟨h1 r hr, h2 r hr, h3 r hr⟩
  · intro h
    refine ⟨⟨fun r hr => (h r hr).1, fun r hr => (h r hr).2.1⟩, fun r hr => (h r hr).2.2⟩

theorem chainWritableNoSelfAlias_iff (readable writable : List GuestRange) :
    chainWritableNoSelfAlias readable writable = true ↔
      writable.Pairwise GuestRange.disjoint ∧
      (∀ w ∈ writable, ∀ r ∈ readable, GuestRange.disjoint r w) := by
  unfold chainWritableNoSelfAlias
  simp [Bool.and_eq_true, pairwiseDisjointBool_iff, List.all_eq_true, allDisjointFrom_iff]

theorem splitIndirectTableRingDisjoint_iff (cfg : VqConfig) (indRegOpt : Option GuestRange) :
    splitIndirectTableRingDisjoint cfg indRegOpt = true ↔
      ∀ indReg, indRegOpt = some indReg →
        GuestRange.disjoint indReg cfg.splitDescArea ∧
        GuestRange.disjoint indReg cfg.splitAvailArea ∧
        GuestRange.disjoint indReg cfg.splitUsedArea := by
  cases indRegOpt with
  | none => simp [splitIndirectTableRingDisjoint]
  | some indReg =>
    unfold splitIndirectTableRingDisjoint
    simp only [Bool.and_eq_true, GuestRange.disjointBool_iff, Option.some.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ _ rfl; exact ⟨h1, h2, h3⟩
    · intro h; rcases h indReg rfl with ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem packedIndirectTableRingDisjoint_iff (cfg : VqConfig) (indRegOpt : Option GuestRange) :
    packedIndirectTableRingDisjoint cfg indRegOpt = true ↔
      ∀ indReg, indRegOpt = some indReg →
        GuestRange.disjoint indReg cfg.packedDescArea ∧
        GuestRange.disjoint indReg cfg.packedDriverArea ∧
        GuestRange.disjoint indReg cfg.packedDeviceArea := by
  cases indRegOpt with
  | none => simp [packedIndirectTableRingDisjoint]
  | some indReg =>
    unfold packedIndirectTableRingDisjoint
    simp only [Bool.and_eq_true, GuestRange.disjointBool_iff, Option.some.injEq]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩ _ rfl; exact ⟨h1, h2, h3⟩
    · intro h; rcases h indReg rfl with ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem indirectTableWritableDisjoint_iff (writable : List GuestRange) (indRegOpt : Option GuestRange) :
    indirectTableWritableDisjoint writable indRegOpt = true ↔
      ∀ indReg, indRegOpt = some indReg → ∀ w ∈ writable, GuestRange.disjoint w indReg := by
  cases indRegOpt with
  | none => simp [indirectTableWritableDisjoint]
  | some indReg =>
    unfold indirectTableWritableDisjoint
    simp only [allDisjointFrom_iff, Option.some.injEq]
    constructor
    · intro h _ rfl; exact h
    · intro h; exact h indReg rfl

/-- Predicate asserting that a popped Split request's buffers are disjoint from all Split Virtqueue
    rings and free of writable self-aliasing (`AMB-07`). -/
def SplitReqNonInterfering (cfg : VqConfig) (req : SplitInFlightReq) : Prop :=
  (∀ r ∈ req.readable ++ req.writable,
    GuestRange.disjoint r cfg.splitDescArea ∧
    GuestRange.disjoint r cfg.splitAvailArea ∧
    GuestRange.disjoint r cfg.splitUsedArea) ∧
  req.writable.Pairwise GuestRange.disjoint ∧
  (∀ w ∈ req.writable, ∀ r ∈ req.readable, GuestRange.disjoint r w)

/-- Predicate asserting that a popped Packed request's buffers are disjoint from all Packed Virtqueue
    rings and free of writable self-aliasing (`AMB-07`). -/
def PackedReqNonInterfering (cfg : VqConfig) (req : PackedInFlightReq) : Prop :=
  (∀ r ∈ req.readable ++ req.writable,
    GuestRange.disjoint r cfg.packedDescArea ∧
    GuestRange.disjoint r cfg.packedDriverArea ∧
    GuestRange.disjoint r cfg.packedDeviceArea) ∧
  req.writable.Pairwise GuestRange.disjoint ∧
  (∀ w ∈ req.writable, ∀ r ∈ req.readable, GuestRange.disjoint r w)

/-- Helper: `List.erase` preserves membership in a list. -/
theorem mem_of_mem_erase {α : Type} [BEq α] {x a : α} {l : List α}
    (h : x ∈ l.erase a) : x ∈ l := by
  induction l with
  | nil => simp [List.erase] at h
  | cons hd tl ih =>
    simp only [List.erase] at h
    split at h
    · exact List.mem_cons_of_mem _ h
    · cases h with
      | head => exact List.mem_cons_self
      | tail _ htl => exact List.mem_cons_of_mem _ (ih htl)

/-- Single-Step Split Non-Interference:
    Under `pol.forbidBufferRingAliasing = true` and `pol.forbidBufferSelfAliasing = true`,
    `stepSplitQueue` preserves `SplitReqNonInterfering` across all in-flight requests and ensures
    any newly popped request satisfies `SplitReqNonInterfering`. -/
theorem stepSplitQueue_preserves_nonInterfering
    {pol : QueuePolicy} {ram : RamLayout} {st st' : SplitDevState}
    {act : SplitQueueAction} {out : SplitStepOutcome}
    (hring : pol.forbidBufferRingAliasing = true)
    (hself : pol.forbidBufferSelfAliasing = true)
    (hinv : ∀ req ∈ st.inFlight, SplitReqNonInterfering st.cfg req)
    (hstep : stepSplitQueue pol ram st act = (st', out)) :
    st'.cfg = st.cfg ∧ ∀ req ∈ st'.inFlight, SplitReqNonInterfering st'.cfg req := by
  have hrel := (stepSplitQueue_iff_rel pol ram st act st' out).mp hstep
  cases hrel with
  | reset => simp [initSplitDevState]
  | halted => exact ⟨rfl, hinv⟩
  | kick_jumpFault => simp; exact hinv
  | kick_ok => exact ⟨rfl, hinv⟩
  | popAvail_jumpFault => simp; exact hinv
  | popAvail_spurious => exact ⟨rfl, hinv⟩
  | popAvail_headOob => simp; exact hinv
  | popAvail_capExceeded => simp; exact hinv
  | popAvail_dupHead => simp; exact hinv
  | popAvail_chainErr => simp; exact hinv
  | popAvail_limitFault => simp; exact hinv
  | popAvail_ringAliasFault => simp; exact hinv
  | popAvail_selfAliasFault => simp; exact hinv
  | @popAvail_ok _ _ _ _ vc _ _ _ _ _ _ _ _ hnoring hnoself =>
    have hdisj : splitChainRingDisjoint st.cfg vc = true := by
      cases hd : splitChainRingDisjoint st.cfg vc
      · exact False.elim (hnoring ⟨hring, Or.inl hd⟩)
      · rfl
    have hnoalias : chainWritableNoSelfAlias vc.readable vc.writable = true := by
      cases hn : chainWritableNoSelfAlias vc.readable vc.writable
      · exact False.elim (hnoself ⟨hself, Or.inl hn⟩)
      · rfl
    refine ⟨rfl, ?_⟩
    intro req hmem
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hold | rfl
    · exact hinv req hold
    · exact ⟨(splitChainRingDisjoint_iff st.cfg vc).mp hdisj,
        ((chainWritableNoSelfAlias_iff vc.readable vc.writable).mp hnoalias).1,
        ((chainWritableNoSelfAlias_iff vc.readable vc.writable).mp hnoalias).2⟩
  | completeUsed_invalidId => simp; exact hinv
  | completeUsed_inOrderFault => simp; exact hinv
  | completeUsed_capFault => simp; exact hinv
  | completeUsed_overflowFault => simp; exact hinv
  | completeUsed_ok => exact ⟨rfl, fun r hr => hinv r (mem_of_mem_erase hr)⟩
  | checkUsedNotify_availFlagsFault => simp; exact hinv
  | checkUsedNotify => exact ⟨rfl, hinv⟩
  | updateAvailEvent_fault => simp; exact hinv
  | updateAvailEvent_ok => exact ⟨rfl, hinv⟩

/-- Multi-Step Split Trace Non-Interference Theorem:
    Under `pol.forbidBufferRingAliasing = true` and `pol.forbidBufferSelfAliasing = true`,
    across any arbitrary multi-step trace `runSplitQueueTrace pol ram st0 tr = (stFinal, outs)`
    starting from `initSplitDevState cfg` (or any state satisfying `SplitReqNonInterfering`),
    every in-flight request `req ∈ stFinal.inFlight` is guaranteed to be pairwise disjoint on its
    writable buffers, disjoint between readable and writable buffers, and strictly disjoint from
    `cfg.splitDescArea`, `cfg.splitAvailArea`, and `cfg.splitUsedArea`. -/
theorem runSplitQueueTrace_inFlight_nonInterfering
    {pol : QueuePolicy} {ram : RamLayout} {st0 stFinal : SplitDevState}
    {tr : List SplitQueueAction} {outs : List SplitStepOutcome}
    (hring : pol.forbidBufferRingAliasing = true)
    (hself : pol.forbidBufferSelfAliasing = true)
    (hinit : ∀ req ∈ st0.inFlight, SplitReqNonInterfering st0.cfg req)
    (htrace : runSplitQueueTrace pol ram st0 tr = (stFinal, outs)) :
    stFinal.cfg = st0.cfg ∧ ∀ req ∈ stFinal.inFlight, SplitReqNonInterfering st0.cfg req := by
  induction tr generalizing st0 outs with
  | nil =>
    simp only [runSplitQueueTrace, Prod.mk.injEq] at htrace
    rcases htrace with ⟨rfl, _⟩
    exact ⟨rfl, hinit⟩
  | cons act rest ih =>
    unfold runSplitQueueTrace at htrace
    rcases hstep : stepSplitQueue pol ram st0 act with ⟨st1, out1⟩
    rcases hrest : runSplitQueueTrace pol ram st1 rest with ⟨stFinal', outs'⟩
    rw [hstep] at htrace
    dsimp only [] at htrace
    rw [hrest] at htrace
    injection htrace with hst _
    subst hst
    have ⟨hcfg1, hinv1⟩ := stepSplitQueue_preserves_nonInterfering hring hself hinit hstep
    have ⟨hcfg2, hinv2⟩ := ih hinv1 hrest
    rw [hcfg1] at hcfg2 hinv2
    exact ⟨hcfg2, hinv2⟩

/-- Address-Level Byte Disjointness Corollary for Split Virtqueue Traces:
    For any request `req ∈ stFinal.inFlight` along a trace starting from `initSplitDevState cfg`
    under `QueuePolicy.oasisStrict`, no byte address `a` in any writable slice `w ∈ req.writable`
    can ever belong to the Descriptor Table, Available Ring, Used Ring, or any readable slice `r ∈ req.readable`. -/
theorem runSplitQueueTrace_oasisStrict_byte_disjoint
    {ram : RamLayout} {cfg : VqConfig} {tr : List SplitQueueAction}
    {stFinal : SplitDevState} {outs : List SplitStepOutcome}
    (htrace : runSplitQueueTrace QueuePolicy.oasisStrict ram (initSplitDevState cfg) tr = (stFinal, outs))
    {req : SplitInFlightReq} (hreq : req ∈ stFinal.inFlight)
    {w : GuestRange} (hw : w ∈ req.writable) {a : Addr} (ha : w.containsAddr a) :
    ¬ cfg.splitDescArea.containsAddr a ∧
    ¬ cfg.splitAvailArea.containsAddr a ∧
    ¬ cfg.splitUsedArea.containsAddr a ∧
    (∀ r ∈ req.readable, ¬ r.containsAddr a) := by
  have ⟨_, hinv⟩ := runSplitQueueTrace_inFlight_nonInterfering rfl rfl (by simp [initSplitDevState]) htrace
  have ⟨hrings, _, hrw⟩ := hinv req hreq
  have hw_all : w ∈ req.readable ++ req.writable := List.mem_append_right _ hw
  have ⟨hd, hav, hus⟩ := hrings w hw_all
  refine ⟨fun h => GuestRange.disjoint_not_both_contain hd ha h,
          fun h => GuestRange.disjoint_not_both_contain hav ha h,
          fun h => GuestRange.disjoint_not_both_contain hus ha h,
          fun r hr h => GuestRange.disjoint_not_both_contain (hrw w hw r hr) h ha⟩

/-- Single-Step Packed Non-Interference:
    Under `pol.forbidBufferRingAliasing = true` and `pol.forbidBufferSelfAliasing = true`,
    `stepPackedQueue` preserves `PackedReqNonInterfering` across all in-flight requests. -/
theorem stepPackedQueue_preserves_nonInterfering
    {pol : QueuePolicy} {ram : RamLayout} {st st' : PackedDevState}
    {act : PackedQueueAction} {out : PackedStepOutcome}
    (hring : pol.forbidBufferRingAliasing = true)
    (hself : pol.forbidBufferSelfAliasing = true)
    (hinv : ∀ req ∈ st.inFlight, PackedReqNonInterfering st.cfg req)
    (hstep : stepPackedQueue pol ram st act = (st', out)) :
    st'.cfg = st.cfg ∧ ∀ req ∈ st'.inFlight, PackedReqNonInterfering st'.cfg req := by
  have hrel := (stepPackedQueue_iff_rel pol ram st act st' out).mp hstep
  cases hrel with
  | reset => simp [initPackedDevState]
  | halted => exact ⟨rfl, hinv⟩
  | kick_payloadFault => simp; exact hinv
  | kick_wrapFault => simp; exact hinv
  | kick_ok => exact ⟨rfl, hinv⟩
  | popAvail_chainErr => simp; exact hinv
  | popAvail_noAvail => exact ⟨rfl, hinv⟩
  | popAvail_limitFault => simp; exact hinv
  | popAvail_capExceeded => simp; exact hinv
  | popAvail_dupId => simp; exact hinv
  | popAvail_slotOwned => simp; exact hinv
  | popAvail_ringAliasFault => simp; exact hinv
  | popAvail_selfAliasFault => simp; exact hinv
  | @popAvail_ok _ _ vc _ _ _ _ _ _ hnoring hnoself =>
    have hdisj : packedChainRingDisjoint st.cfg vc = true := by
      cases hd : packedChainRingDisjoint st.cfg vc
      · exact False.elim (hnoring ⟨hring, Or.inl hd⟩)
      · rfl
    have hnoalias : chainWritableNoSelfAlias vc.readable vc.writable = true := by
      cases hn : chainWritableNoSelfAlias vc.readable vc.writable
      · exact False.elim (hnoself ⟨hself, Or.inl (Or.inl hn)⟩)
      · rfl
    refine ⟨rfl, ?_⟩
    intro req hmem
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hold | rfl
    · exact hinv req hold
    · exact ⟨(packedChainRingDisjoint_iff st.cfg vc).mp hdisj,
        ((chainWritableNoSelfAlias_iff vc.readable vc.writable).mp hnoalias).1,
        ((chainWritableNoSelfAlias_iff vc.readable vc.writable).mp hnoalias).2⟩
  | completeUsed_invalidId => simp; exact hinv
  | completeUsed_inOrderFault => simp; exact hinv
  | completeUsed_capFault => simp; exact hinv
  | completeUsed_overflowFault => simp; exact hinv
  | completeUsed_ok => exact ⟨rfl, fun r hr => hinv r (mem_of_mem_erase hr)⟩
  | checkUsedNotify_fault => simp; exact hinv
  | checkUsedNotify => exact ⟨rfl, hinv⟩

/-- Multi-Step Packed Trace Non-Interference Theorem:
    Under `pol.forbidBufferRingAliasing = true` and `pol.forbidBufferSelfAliasing = true`,
    across any arbitrary multi-step trace `runPackedQueueTrace pol ram st0 tr = (stFinal, outs)`
    starting from `initPackedDevState cfg`, every in-flight request `req ∈ stFinal.inFlight`
    satisfies `PackedReqNonInterfering st0.cfg req`. -/
theorem runPackedQueueTrace_inFlight_nonInterfering
    {pol : QueuePolicy} {ram : RamLayout} {st0 stFinal : PackedDevState}
    {tr : List PackedQueueAction} {outs : List PackedStepOutcome}
    (hring : pol.forbidBufferRingAliasing = true)
    (hself : pol.forbidBufferSelfAliasing = true)
    (hinit : ∀ req ∈ st0.inFlight, PackedReqNonInterfering st0.cfg req)
    (htrace : runPackedQueueTrace pol ram st0 tr = (stFinal, outs)) :
    stFinal.cfg = st0.cfg ∧ ∀ req ∈ stFinal.inFlight, PackedReqNonInterfering st0.cfg req := by
  induction tr generalizing st0 outs with
  | nil =>
    simp only [runPackedQueueTrace, Prod.mk.injEq] at htrace
    rcases htrace with ⟨rfl, _⟩
    exact ⟨rfl, hinit⟩
  | cons act rest ih =>
    unfold runPackedQueueTrace at htrace
    rcases hstep : stepPackedQueue pol ram st0 act with ⟨st1, out1⟩
    rcases hrest : runPackedQueueTrace pol ram st1 rest with ⟨stFinal', outs'⟩
    rw [hstep] at htrace
    dsimp only [] at htrace
    rw [hrest] at htrace
    injection htrace with hst _
    subst hst
    have ⟨hcfg1, hinv1⟩ := stepPackedQueue_preserves_nonInterfering hring hself hinit hstep
    have ⟨hcfg2, hinv2⟩ := ih hinv1 hrest
    rw [hcfg1] at hcfg2 hinv2
    exact ⟨hcfg2, hinv2⟩

/-! ## Multi-Lap Notification Suppression Soundness Theorems (§2.7.7.2, §2.8.10) -/

/-- Absence of Lost Notifications on Split Multi-Lap Wraparound (§2.7.7.2):
    When `st.cfg.features.eventIdx = true` and `st.completedSinceCheck >= U16_MOD` (i.e., at least
    one full `2^16` modular wraparound of Used elements has been produced since `lastCheckedUsed`
    while notifications were unchecked), `splitStatefulShouldNotify` unconditionally
    returns `true` for EVERY `usedEvent`, preventing wrap-boundary interrupt loss! -/
theorem splitStatefulShouldNotify_multi_lap_no_loss
    (st : SplitDevState) (availFlags usedEvent : UInt16)
    (hei : st.cfg.features.eventIdx = true)
    (hlap : st.completedSinceCheck ≥ U16_MOD) :
    splitStatefulShouldNotify st availFlags usedEvent = true := by
  unfold splitStatefulShouldNotify U16_MOD at *
  have hpos : st.completedSinceCheck ≠ 0 := by omega
  simp [hpos, hei, hlap]

/-- Sub-Lap Exact Coincidence with `virtqNeedEvent` (§2.7.7.2):
    When `0 < st.completedSinceCheck < U16_MOD` and `st.cfg.features.eventIdx = true`,
    `splitStatefulShouldNotify` coincides identically with `virtqNeedEvent usedEvent st.nextUsed st.lastCheckedUsed`. -/
theorem splitStatefulShouldNotify_sub_lap_eq_virtqNeedEvent
    (st : SplitDevState) (availFlags usedEvent : UInt16)
    (hei : st.cfg.features.eventIdx = true)
    (hpos : 0 < st.completedSinceCheck)
    (hsub : st.completedSinceCheck < U16_MOD) :
    splitStatefulShouldNotify st availFlags usedEvent =
      virtqNeedEvent usedEvent st.nextUsed st.lastCheckedUsed := by
  unfold splitStatefulShouldNotify
  have hne : (st.completedSinceCheck == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hge : decide (st.completedSinceCheck ≥ U16_MOD) = false := by
    rw [decide_eq_false_iff_not]; omega
  simp [hne, hei, hge]

/-- Absence of Lost Notifications on Packed Multi-Lap `DISABLE -> DESC` Transition (§2.8.10):
    When `st.cfg.features.eventIdx = true` and `st.completedSinceCheck >= 2 * st.cfg.size`
    (with `st.cfg.size > 0`, i.e., at least one full `2 * size` wrap-counter cycle has elapsed
    since `lastCheckedUsed` before the driver re-arms `RING_EVENT_FLAGS_DESC`),
    `packedStatefulShouldNotify st .Desc eventOff = true` holds unconditionally for EVERY `eventOff`! -/
theorem packedStatefulShouldNotify_multi_lap_no_loss
    (st : PackedDevState) (eventOff : PackedIndex)
    (hei : st.cfg.features.eventIdx = true)
    (hsz : st.cfg.size > 0)
    (hlap : st.completedSinceCheck ≥ 2 * st.cfg.size) :
    packedStatefulShouldNotify st .Desc eventOff = true := by
  unfold packedStatefulShouldNotify
  have hpos : (st.completedSinceCheck == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp [hpos, hei, hlap]

/-- Sub-Lap Exact Coincidence with `packedShouldSendNotify` (§2.8.10):
    When `0 < st.completedSinceCheck < 2 * st.cfg.size` and `st.cfg.features.eventIdx = true`,
    `packedStatefulShouldNotify st .Desc eventOff` coincides identically with
    `packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor`. -/
theorem packedStatefulShouldNotify_sub_lap_eq_dist
    (st : PackedDevState) (eventOff : PackedIndex)
    (hei : st.cfg.features.eventIdx = true)
    (hpos : 0 < st.completedSinceCheck)
    (hsub : st.completedSinceCheck < 2 * st.cfg.size) :
    packedStatefulShouldNotify st .Desc eventOff =
      packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor := by
  unfold packedStatefulShouldNotify
  have hne : (st.completedSinceCheck == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hge : decide (st.completedSinceCheck ≥ 2 * st.cfg.size) = false := by
    rw [decide_eq_false_iff_not]; omega
  simp [hne, hei, hge]

/-- After any `.checkUsedNotify` step on an active Split queue with valid (or policy-unchecked)
    `availFlags`, `completedSinceCheck` is reset to `0` and `lastCheckedUsed` is synchronized to
    `nextUsed`. -/
theorem stepSplitQueue_checkUsedNotify_syncs
    (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState)
    (availFlags usedEvent : UInt16) (hactive : st.needsReset = false)
    (hok : ¬ (pol.checkDriverEventParams = true ∧
      splitDevCheckAvailFlagsOk availFlags = false)) :
    let (st', out) := stepSplitQueue pol ram st (.checkUsedNotify availFlags usedEvent)
    st'.lastCheckedUsed = st.nextUsed ∧
    st'.completedSinceCheck = 0 ∧
    out = .notified (splitStatefulShouldNotify st availFlags usedEvent) := by
  have hstep := (stepSplitQueue_iff_rel pol ram st (.checkUsedNotify availFlags usedEvent) _ _).mpr
    (SplitQueueStepRel.checkUsedNotify hactive hok)
  rw [hstep]
  simp

/-- After any `.checkUsedNotify` step on an active Packed queue with valid
    (or policy-unchecked) event parameters, `completedSinceCheck` is reset to `0` and
    `lastCheckedUsed` is synchronized to `usedCursor`. -/
theorem stepPackedQueue_checkUsedNotify_syncs
    (pol : QueuePolicy) (ram : RamLayout) (st : PackedDevState)
    (mode : RingEventMode) (eventOff : PackedIndex) (hactive : st.needsReset = false)
    (hok : ¬ (pol.checkDriverEventParams = true ∧
      packedDevCheckEventParamsOk st.cfg.features st.cfg.size mode eventOff = false)) :
    let (st', out) := stepPackedQueue pol ram st (.checkUsedNotify mode eventOff)
    st'.lastCheckedUsed = st.usedCursor ∧
    st'.completedSinceCheck = 0 ∧
    out = .notified (packedStatefulShouldNotify st mode eventOff) := by
  have hstep := (stepPackedQueue_iff_rel pol ram st (.checkUsedNotify mode eventOff) _ _).mpr
    (PackedQueueStepRel.checkUsedNotify hactive hok)
  rw [hstep]
  simp

/-! ## Bidirectional `iff` Refinements for Promoted Split Virtqueue Clauses -/

/-- §2.7.4.1 (`split.framing.device_chain_limit`): Bidirectional `iff` equivalence between
    executable `splitDeviceChainLimitCheck` and declarative `SplitDeviceChainLimitOk`. -/
@[oasis "split.framing.device_chain_limit" refinement]
theorem splitDeviceChainLimitCheck_iff (pol : QueuePolicy) (stepsVisited : Nat) :
    splitDeviceChainLimitCheck pol stepsVisited = true ↔
      SplitDeviceChainLimitOk pol stepsVisited := by
  unfold splitDeviceChainLimitCheck SplitDeviceChainLimitOk
  exact deviceChainLimitOk_iff pol.maxChainDescriptors stepsVisited

/-- §2.7.5.2 (`split.desc.in_order_next_offsets`): Bidirectional `iff` equivalence between
    executable `splitChainInOrderNextOffsetsCheck` and declarative `SplitChainInOrderNextOffsetsOk`. -/
@[oasis "split.desc.in_order_next_offsets" refinement]
theorem splitChainInOrderNextOffsetsCheck_iff (cfg : VqConfig)
    (tr : List (Nat × SplitDesc)) :
    splitChainInOrderNextOffsetsCheck cfg tr = true ↔
      SplitChainInOrderNextOffsetsOk cfg tr := by
  unfold splitChainInOrderNextOffsetsCheck SplitChainInOrderNextOffsetsOk
  cases hio : cfg.features.inOrder
  · simp
  · simp only [Bool.not_true, Bool.false_or, List.all_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, splitRingInOrderNextOk_iff, true_implies]

theorem splitIndirectEntriesSeqOk_iff (inOrder : Bool) :
    ∀ (base : Nat) (ds : List SplitDesc),
      splitIndirectEntriesSeqOk inOrder base ds = true ↔
        (∀ d ∈ ds, d.isIndirect = false) ∧
        (inOrder = true →
          ∀ (i : Nat) (hi : i < ds.length),
            ds[i].hasNext = true → ds[i].next = base + i + 1) := by
  intro base ds
  induction ds generalizing base with
  | nil =>
    simp [splitIndirectEntriesSeqOk]
  | cons d rest ih =>
    unfold splitIndirectEntriesSeqOk
    rw [Bool.and_eq_true, Bool.and_eq_true, ih (base + 1)]
    simp only [Bool.not_eq_true', Bool.or_eq_true, splitIndirectInOrderNextOk_iff,
      List.mem_cons, forall_eq_or_imp, List.length_cons]
    constructor
    · rintro ⟨⟨hd_ind, hd_io⟩, hrest_ind, hrest_io⟩
      refine ⟨⟨hd_ind, hrest_ind⟩, ?_⟩
      intro hio i hi hnext
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero] at hnext ⊢
        rcases hd_io with hnio | hok
        · rw [hio] at hnio; cases hnio
        · have := hok hnext; omega
      | succ j =>
        simp only [List.getElem_cons_succ] at hnext ⊢
        have hj : j < rest.length := by omega
        have := hrest_io hio j hj hnext
        omega
    · rintro ⟨⟨hd_ind, hrest_ind⟩, hio_all⟩
      refine ⟨⟨hd_ind, ?_⟩, hrest_ind, ?_⟩
      · cases hio : inOrder
        · exact Or.inl rfl
        · right
          intro hnext
          have := hio_all hio 0 (by omega) hnext
          simp only [List.getElem_cons_zero] at this
          omega
      · intro hio j hj hnext
        have := hio_all hio (j + 1) (by omega) (by simpa using hnext)
        simp only [List.getElem_cons_succ] at this
        omega

/-- §2.7.5.3.1 (`split.indirect.driver_table_rules`): Bidirectional `iff` equivalence between
    executable `splitIndirectDriverRulesCheck` and declarative `SplitIndirectDriverRulesOk`. -/
@[oasis "split.indirect.driver_table_rules" refinement]
theorem splitIndirectDriverRulesCheck_iff (cfg : VqConfig)
    (ptr : SplitDesc) (indTable : List SplitDesc) :
    splitIndirectDriverRulesCheck cfg ptr indTable = true ↔
      SplitIndirectDriverRulesOk cfg ptr indTable := by
  unfold splitIndirectDriverRulesCheck
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, splitIndirectEntriesSeqOk_iff]
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_true_eq, Nat.zero_add]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    refine ⟨?_, ?_, ?_, h4, h5⟩
    · intro hp
      rcases h1 with hnp | hf
      · rw [hp] at hnp; cases hnp
      · exact hf
    · rintro ⟨hp, hn⟩
      rcases h2 with hnp | hnn
      · rw [hp] at hnp; cases hnp
      · rw [hn] at hnn; cases hnn
    · intro hp
      rcases h3 with hnp | ⟨⟨ha, hb⟩, hc⟩
      · rw [hp] at hnp; cases hnp
      · exact ⟨ha, hb, hc⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, h4, h5⟩
    · cases hp : ptr.isIndirect
      · exact Or.inl rfl
      · exact Or.inr (h1 hp)
    · cases hp : ptr.isIndirect
      · exact Or.inl rfl
      · cases hn : ptr.hasNext
        · exact Or.inr rfl
        · exact False.elim (h2 ⟨hp, hn⟩)
    · cases hp : ptr.isIndirect
      · exact Or.inl rfl
      · rcases h3 hp with ⟨ha, hb, hc⟩
        exact Or.inr ⟨⟨ha, hb⟩, hc⟩

/-- §2.7.6.1 (`split.avail.monotonic_idx`): Bidirectional `iff` equivalence between executable
    `splitAvailMonotonicOk` and declarative `SplitAvailMonotonicStep`. -/
@[oasis "split.avail.monotonic_idx" refinement]
theorem splitAvailMonotonicOk_iff (size inFlightCount : Nat)
    (oldAvailIdx newAvailIdx : UInt16) :
    splitAvailMonotonicOk size inFlightCount oldAvailIdx newAvailIdx = true ↔
      SplitAvailMonotonicStep size inFlightCount oldAvailIdx newAvailIdx := by
  unfold splitAvailMonotonicOk SplitAvailMonotonicStep
  simp [Bool.and_eq_true, decide_eq_true_eq]

/-- §2.7.6.1 (`split.avail.monotonic_idx`): Any backward step `oldAvailIdx - UInt16.ofNat k` with
    `1 ≤ k` and `size - inFlightCount + k < U16_MOD` (including when `inFlightCount = 0` as well as
    `1 ≤ k ≤ inFlightCount` on any queue of `size ≤ MAX_QUEUE_SIZE`, and any out-of-range
    `size > MAX_QUEUE_SIZE`) is strictly rejected (`splitAvailMonotonicOk = false`). -/
theorem splitAvailMonotonicOk_rejects_unexpose
    (size inFlightCount k : Nat) (oldAvailIdx : UInt16)
    (hk_pos : 1 ≤ k) (hinf : inFlightCount ≤ size)
    (hk_bound : size - inFlightCount + k < U16_MOD) :
    splitAvailMonotonicOk size inFlightCount oldAvailIdx (oldAvailIdx - UInt16.ofNat k) = false := by
  unfold splitAvailMonotonicOk mod16Sub MAX_QUEUE_SIZE U16_MOD at *
  have hold : oldAvailIdx.toNat < 65536 := oldAvailIdx.toBitVec.isLt
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, UInt16.toNat_sub, UInt16.toNat_ofNat']
  by_cases hs : size ≤ 32768
  · right; omega
  · left; exact hs

/-- §2.7.7.1 (`split.notify.drv_handle_spurious`): Bidirectional `iff` equivalence between
    executable `splitDrvHandleNotification` and declarative `SplitDrvNotificationHandled`. -/
@[oasis "split.notify.drv_handle_spurious" refinement]
theorem splitDrvHandleNotification_iff (st : SplitDrvState) (devUsedIdx : UInt16)
    (st' : SplitDrvState) (consumed : Nat) :
    splitDrvHandleNotification st devUsedIdx = (st', consumed) ↔
      SplitDrvNotificationHandled st devUsedIdx st' consumed := by
  unfold splitDrvHandleNotification
  have hdev : devUsedIdx.toNat < 65536 := devUsedIdx.toBitVec.isLt
  have hlast : st.lastConsumedUsed.toNat < 65536 := st.lastConsumedUsed.toBitVec.isLt
  have hzero_iff : (mod16Sub devUsedIdx.toNat st.lastConsumedUsed.toNat == 0) = true ↔
      devUsedIdx = st.lastConsumedUsed := by
    rw [beq_iff_eq, ← UInt16.toNat_inj]
    unfold mod16Sub U16_MOD
    omega
  by_cases heq : devUsedIdx = st.lastConsumedUsed
  · have hz : (mod16Sub devUsedIdx.toNat st.lastConsumedUsed.toNat == 0) = true :=
      hzero_iff.mpr heq
    simp only [hz, ↓reduceIte, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun _ => ⟨rfl, rfl⟩, fun hne => False.elim (hne heq)⟩
    · intro hspec
      rcases hspec.spurious_noop heq with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  · have hnz : (mod16Sub devUsedIdx.toNat st.lastConsumedUsed.toNat == 0) = false := by
      cases hb : (mod16Sub devUsedIdx.toNat st.lastConsumedUsed.toNat == 0)
      · rfl
      · exact False.elim (heq (hzero_iff.mp hb))
    simp only [hnz, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨fun h => False.elim (heq h), fun _ => ⟨rfl, rfl⟩⟩
    · intro hspec
      rcases hspec.genuine_advance heq with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

theorem splitAtFirstIdxWrite_some_iff (evs : List SplitUsedCommitEvent)
    (pre : List SplitUsedCommitEvent) (idxVal : UInt16) (post : List SplitUsedCommitEvent) :
    splitAtFirstIdxWrite evs = some (pre, idxVal, post) ↔
      evs = pre ++ (.writeUsedIdx idxVal :: post) ∧
      (∀ e ∈ pre, e.isIdxWrite = false) := by
  induction evs generalizing pre idxVal post with
  | nil =>
    simp only [splitAtFirstIdxWrite, reduceCtorEq, false_iff]
    rintro ⟨heq, _⟩
    cases pre <;> simp at heq
  | cons ev rest ih =>
    cases ev with
    | writeUsedIdx v =>
      simp only [splitAtFirstIdxWrite, Option.some.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl, rfl⟩
        exact ⟨rfl, by simp⟩
      · rintro ⟨heq, hno⟩
        cases pre with
        | nil =>
          simp only [List.nil_append, List.cons.injEq, SplitUsedCommitEvent.writeUsedIdx.injEq] at heq
          exact ⟨rfl, heq.1, heq.2⟩
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have hp := hno p List.mem_cons_self
          rw [← heq.1] at hp
          simp [SplitUsedCommitEvent.isIdxWrite] at hp
    | writeUsedId s idVal =>
      unfold splitAtFirstIdxWrite
      cases hsp : splitAtFirstIdxWrite rest with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨heq, hno⟩
        cases pre with
        | nil => simp at heq
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have hps := (ih ps idxVal post).mpr ⟨heq.2, fun e he => hno e (List.mem_cons_of_mem _ he)⟩
          rw [hsp] at hps; cases hps
      | some triple =>
        rcases triple with ⟨pre', v', post'⟩
        simp only [Option.some.injEq, Prod.mk.injEq]
        have ⟨hrest_eq, hrest_no⟩ := (ih pre' v' post').mp hsp
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          refine ⟨by simp [hrest_eq], ?_⟩
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · rfl
          · exact hrest_no e hmem
        · rintro ⟨heq, hno⟩
          cases pre with
          | nil => simp at heq
          | cons p ps =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, hrest'⟩
            have hps := (ih ps idxVal post).mpr ⟨hrest', fun e he => hno e (List.mem_cons_of_mem _ he)⟩
            rw [hsp] at hps
            injection hps with h1
            rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl⟩
    | writeUsedLen s lenVal =>
      unfold splitAtFirstIdxWrite
      cases hsp : splitAtFirstIdxWrite rest with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨heq, hno⟩
        cases pre with
        | nil => simp at heq
        | cons p ps =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have hps := (ih ps idxVal post).mpr ⟨heq.2, fun e he => hno e (List.mem_cons_of_mem _ he)⟩
          rw [hsp] at hps; cases hps
      | some triple =>
        rcases triple with ⟨pre', v', post'⟩
        simp only [Option.some.injEq, Prod.mk.injEq]
        have ⟨hrest_eq, hrest_no⟩ := (ih pre' v' post').mp hsp
        constructor
        · rintro ⟨rfl, rfl, rfl⟩
          refine ⟨by simp [hrest_eq], ?_⟩
          intro e he
          rcases List.mem_cons.mp he with rfl | hmem
          · rfl
          · exact hrest_no e hmem
        · rintro ⟨heq, hno⟩
          cases pre with
          | nil => simp at heq
          | cons p ps =>
            simp only [List.cons_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, hrest'⟩
            have hps := (ih ps idxVal post).mpr ⟨hrest', fun e he => hno e (List.mem_cons_of_mem _ he)⟩
            rw [hsp] at hps
            injection hps with h1
            rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
            rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
            exact ⟨rfl, rfl, rfl⟩

/-- §2.7.8.2 (`split.used.len_prior_to_idx`): Bidirectional `iff` equivalence between executable
    `splitUsedLenPriorToIdxCheck` and declarative `SplitUsedLenPriorToIdx`. -/
@[oasis "split.used.len_prior_to_idx" refinement]
theorem splitUsedLenPriorToIdxCheck_iff (slot : Nat) (elem : UsedElem) (newIdx : UInt16)
    (evs : List SplitUsedCommitEvent) :
    splitUsedLenPriorToIdxCheck slot elem newIdx evs = true ↔
      SplitUsedLenPriorToIdx slot elem newIdx evs := by
  unfold splitUsedLenPriorToIdxCheck SplitUsedLenPriorToIdx
  cases hsp : splitAtFirstIdxWrite evs with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨pre, post, heq, _, hno, _⟩
    have hs := (splitAtFirstIdxWrite_some_iff evs pre newIdx post).mpr ⟨heq, hno⟩
    rw [hsp] at hs; cases hs
  | some triple =>
    rcases triple with ⟨pre, idxVal, post⟩
    have ⟨heq, hno⟩ := (splitAtFirstIdxWrite_some_iff evs pre idxVal post).mp hsp
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨⟨rfl, hlen⟩, hpost⟩
      exact ⟨pre, post, heq, hlen, hno, hpost⟩
    · rintro ⟨pre', post', heq', hlen', hno', hpost'⟩
      have hs' := (splitAtFirstIdxWrite_some_iff evs pre' newIdx post').mpr ⟨heq', hno'⟩
      rw [hsp] at hs'
      injection hs' with h1
      rcases Prod.mk.inj h1 with ⟨rfl, h2⟩
      rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      exact ⟨⟨rfl, hlen'⟩, hpost'⟩

/-- §2.7.8.2 (`split.used.len_prior_to_idx`): Canonical Used Ring commit `emitSplitUsedCommit`
    always satisfies `SplitUsedLenPriorToIdx` (`lastSlotLenWrite` equals `some elem.len` prior to
    `writeUsedIdx`). -/
theorem emitSplitUsedCommit_satisfies_lenPriorToIdx (slot : Nat) (elem : UsedElem) (newIdx : UInt16) :
    SplitUsedLenPriorToIdx slot elem newIdx (emitSplitUsedCommit slot elem newIdx) := by
  refine ⟨[.writeUsedId slot elem.id, .writeUsedLen slot elem.len], [], rfl, ?_, ?_, by simp⟩
  · simp [lastSlotLenWrite]
  · intro e he
    rcases List.mem_cons.mp he with rfl | h2
    · rfl
    · rcases List.mem_cons.mp h2 with rfl | h3
      · rfl
      · cases h3

/-- Executing the canonical 3-store sequence `emitSplitUsedCommit slot elem newIdx` via
    `applySplitUsedCommit` yields the exact post-commit ring `{ ring with usedRing := ring.usedRing.set slot elem, usedIdx := newIdx }`. -/
@[simp] theorem applySplitUsedCommit_emitSplitUsedCommit_eq
    (ring : SplitSharedRing) (slot : Nat) (elem : UsedElem) (newIdx : UInt16) :
    applySplitUsedCommit ring (emitSplitUsedCommit slot elem newIdx) =
      { ring with usedRing := ring.usedRing.set slot elem, usedIdx := newIdx } := by
  unfold applySplitUsedCommit emitSplitUsedCommit
  simp only [List.foldl_cons, List.foldl_nil, applySplitUsedCommitEvent]
  cases hGet : ring.usedRing[slot]? with
  | none =>
    have hGe : ring.usedRing.length ≤ slot := List.getElem?_eq_none_iff.mp hGet
    simp [hGet, List.set_eq_of_length_le hGe]
  | some e =>
    have hLt : slot < ring.usedRing.length := by
      by_cases h : slot < ring.usedRing.length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGet; cases hGet
    have hGet2 : (ring.usedRing.set slot { e with id := elem.id })[slot]? = some { e with id := elem.id } := by
      simp [List.getElem?_set_self hLt]
    simp only [hGet2]
    have hSet2 : (ring.usedRing.set slot { e with id := elem.id }).set slot { id := elem.id, len := elem.len } =
        ring.usedRing.set slot elem := by
      cases elem with
      | mk eid elen =>
        simp [List.set_set]
    simp [hSet2]

/-- §2.7.8.3 (`split.used.drv_ignore_beyond_len`): Bidirectional `iff` equivalence between
    executable `splitDrvUsedSliceCheck` and declarative `SplitDrvUsedSliceValid`. -/
@[oasis "split.used.drv_ignore_beyond_len" refinement]
theorem splitDrvUsedSliceCheck_iff (elem : UsedElem)
    (writableBytes consumedBytes : List UInt8) :
    splitDrvUsedSliceCheck elem writableBytes consumedBytes = true ↔
      SplitDrvUsedSliceValid elem writableBytes consumedBytes := by
  unfold splitDrvUsedSliceCheck splitDrvConsumeUsedBytes
  rw [decide_eq_true_eq]
  constructor
  · intro h
    subst h
    exact ⟨rfl⟩
  · intro h
    exact h.eq_prefix_up_to_len

/-- §2.7.8.3 (`split.used.drv_ignore_beyond_len`): Modifying arbitrary trailing bytes beyond
    `elem.len.toNat` has zero effect on `splitDrvConsumeUsedBytes`. -/
theorem splitDrvConsumeUsedBytes_suffix_invariant (elem : UsedElem)
    (pfx tail1 tail2 : List UInt8) (hlen : elem.len.toNat ≤ pfx.length) :
    splitDrvConsumeUsedBytes elem (pfx ++ tail1) =
      splitDrvConsumeUsedBytes elem (pfx ++ tail2) := by
  unfold splitDrvConsumeUsedBytes
  rw [List.take_append_of_le_length hlen, List.take_append_of_le_length hlen]

/-- §2.7.10.2 (`split.notify.dev_handle_spurious`): Bidirectional `iff` equivalence between
    executable `splitDevKickStepCheck` and declarative `SplitDevSpuriousKickHandled`. -/
@[oasis "split.notify.dev_handle_spurious" refinement]
theorem splitDevKickStepCheck_iff (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState)
    (availIdx : UInt16) (st' : SplitDevState) (out : SplitStepOutcome) :
    splitDevKickStepCheck pol ram st availIdx st' out = true ↔
      SplitDevSpuriousKickHandled pol st availIdx st' out := by
  unfold splitDevKickStepCheck SplitDevSpuriousKickHandled
  cases hnr : st.needsReset
  · simp only [Bool.false_eq_true, ↓reduceIte]
    by_cases hj : pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size
    · rcases hj with ⟨hp, hgt⟩
      simp [hp, hgt, Bool.and_eq_true, decide_eq_true_eq]
    · have hcond : (pol.checkAvailIdxBounds &&
          decide (mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size)) = false := by
        cases hp : pol.checkAvailIdxBounds
        · simp
        · simp only [Bool.true_and, decide_eq_false_iff_not]
          exact fun hgt => hj ⟨hp, hgt⟩
      simp [hj, hcond, Bool.and_eq_true, decide_eq_true_eq]
  · simp [Bool.and_eq_true, decide_eq_true_eq]

/-- §2.7.10.2 (`split.notify.dev_handle_spurious`): Bidirectional `iff` equivalence between
    executable `stepSplitQueue` on `.kick availIdx` and declarative `SplitDevSpuriousKickHandled`. -/
@[oasis "split.notify.dev_handle_spurious" refinement]
theorem stepSplitQueue_kick_iff (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState)
    (availIdx : UInt16) (st' : SplitDevState) (out : SplitStepOutcome) :
    stepSplitQueue pol ram st (.kick availIdx) = (st', out) ↔
      SplitDevSpuriousKickHandled pol st availIdx st' out := by
  unfold stepSplitQueue SplitDevSpuriousKickHandled
  have hne : (SplitQueueAction.kick availIdx != .resetQueue) = true := rfl
  cases hnr : st.needsReset
  · simp only [hne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hj : pol.checkAvailIdxBounds = true ∧
        mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size
    · rcases hj with ⟨hp, hgt⟩
      simp only [hp, hgt, Bool.true_and, decide_true, and_self, ↓reduceIte, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
    · have hcond : (pol.checkAvailIdxBounds &&
          decide (mod16Sub availIdx.toNat st.nextAvail.toNat > st.cfg.size)) = false := by
        cases hp : pol.checkAvailIdxBounds
        · simp
        · simp only [Bool.true_and, decide_eq_false_iff_not]
          exact fun hgt => hj ⟨hp, hgt⟩
      simp only [hj, hcond, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  · simp only [hne, Bool.and_true, ↓reduceIte, Prod.mk.injEq]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩

/-- §2.7.10.2 (`split.notify.dev_handle_spurious`): When `st.needsReset = false`, polling the
    Available Ring on a spurious notification (`availIdx = st.nextAvail`) via `.popAvail` always
    returns `(st, .spuriousKick)` without inspecting `headIdx`, `directDescs`, or `indDescs`. -/
@[oasis "split.notify.dev_handle_spurious" refinement]
theorem stepSplitQueue_popAvail_spurious_noop
    (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState)
    (headIdx : UInt16) (directDescs indDescs : List (Nat × SplitDesc))
    (hreset : st.needsReset = false) :
    stepSplitQueue pol ram st (.popAvail st.nextAvail headIdx directDescs indDescs) =
      (st, .spuriousKick) := by
  unfold stepSplitQueue
  have hne : (SplitQueueAction.popAvail st.nextAvail headIdx directDescs indDescs != .resetQueue) = true := rfl
  have hmod : mod16Sub st.nextAvail.toNat st.nextAvail.toNat = 0 := by
    unfold mod16Sub U16_MOD
    omega
  simp [hne, hreset, hmod]

/-! ## Bidirectional `iff` Refinements for Promoted Packed Virtqueue Clauses -/

/-- §2.8.1, §2.8.13 (`packed.init.wrap_counter_and_zero_ring`): Bidirectional `iff` equivalence
    between executable `packedQueueInitCheck` and declarative `PackedQueueInitOk`. -/
@[oasis "packed.init.wrap_counter_and_zero_ring" refinement]
theorem packedQueueInitCheck_iff (cfg : VqConfig) (drvWrap devWrap : Bool)
    (ring : List PackedDesc) :
    packedQueueInitCheck cfg drvWrap devWrap ring = true ↔
      PackedQueueInitOk cfg drvWrap devWrap ring := by
  unfold packedQueueInitCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- §2.8.1, §2.8.13 (`packed.init.wrap_counter_and_zero_ring`): Every slot in a `PackedQueueInitOk`
    ring encodes to 16 zero bytes and is neither available nor used under initial wrap counter `1`. -/
theorem packedQueueInitOk_slots_unavailable_and_zero_bytes
    {cfg : VqConfig} {drvWrap devWrap : Bool} {ring : List PackedDesc}
    (hok : PackedQueueInitOk cfg drvWrap devWrap ring) :
    (initPackedDevState cfg).availCursor.wrapCounter = devWrap ∧
    (∀ d ∈ ring,
      encodePackedDescLE d = List.replicate 16 0 ∧
      d.isAvailable devWrap = false ∧
      packedDescIsUsed d drvWrap = false) := by
  rcases hok with ⟨rfl, rfl, _, hzero⟩
  refine ⟨rfl, ?_⟩
  intro d hd
  rw [hzero d hd]
  decide

private theorem clear_bit0_and_two_pow_succ (n k : Nat) :
    (n - (n &&& 1)) &&& (1 <<< (k + 1)) = n &&& (1 <<< (k + 1)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and]
  have h1 : n &&& 1 = n % 2 := Nat.and_one_is_mod n
  rw [h1]
  cases i with
  | zero =>
    have hpow : (1 <<< (k + 1)).testBit 0 = false := by
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
      simp
    simp [hpow]
  | succ j =>
    congr 1
    rw [Nat.testBit_succ, Nat.testBit_succ]
    have hdiv : (n - n % 2) / 2 = n / 2 := by omega
    rw [hdiv]

theorem packedDrvIgnoreUsedNextFlag_preserves_status (d : PackedDesc) (usedWrap : Bool) :
    let sanitized : PackedDesc := { d with flags := packedDrvIgnoreUsedNextFlag d }
    sanitized.isWrite = d.isWrite ∧
    sanitized.availBit = d.availBit ∧
    sanitized.usedBit = d.usedBit ∧
    packedDescIsUsed sanitized usedWrap = packedDescIsUsed d usedWrap := by
  intro sanitized
  have hw : sanitized.isWrite = d.isWrite := by
    dsimp only [PackedDesc.isWrite, sanitized, packedDrvIgnoreUsedNextFlag,
      VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_WRITE]
    exact congrArg (· != 0) (clear_bit0_and_two_pow_succ d.flags 0)
  have ha : sanitized.availBit = d.availBit := by
    dsimp only [PackedDesc.availBit, sanitized, packedDrvIgnoreUsedNextFlag,
      VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_AVAIL]
    exact congrArg (· != 0) (clear_bit0_and_two_pow_succ d.flags 6)
  have hu : sanitized.usedBit = d.usedBit := by
    dsimp only [PackedDesc.usedBit, sanitized, packedDrvIgnoreUsedNextFlag,
      VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_USED]
    exact congrArg (· != 0) (clear_bit0_and_two_pow_succ d.flags 14)
  refine ⟨hw, ha, hu, ?_⟩
  unfold packedDescIsUsed
  rw [ha, hu]

/-- §2.8.6 (`packed.chaining.used_next_ignored`): Bidirectional `iff` equivalence between
    executable `packedDrvUsedNextIgnoredCheck` and declarative `PackedDrvUsedNextIgnoredSpec`,
    establishing that `VIRTQ_DESC_F_NEXT` has zero effect on used-descriptor consumption. -/
@[oasis "packed.chaining.used_next_ignored" refinement]
theorem packedDrvUsedNextIgnoredCheck_iff (usedWrap : Bool) (d : PackedDesc)
    (res : Option (Nat × Nat)) :
    packedDrvUsedNextIgnoredCheck usedWrap d res = true ↔
      PackedDrvUsedNextIgnoredSpec usedWrap d res := by
  unfold packedDrvUsedNextIgnoredCheck packedDrvConsumeUsedDesc PackedDrvUsedNextIgnoredSpec
  rw [decide_eq_true_eq]
  have ⟨hw, _, _, hus⟩ := packedDrvIgnoreUsedNextFlag_preserves_status d usedWrap
  dsimp only [] at hw hus ⊢
  rw [hus, hw]
  cases hused : packedDescIsUsed d usedWrap
  · simp only [Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_or]
    exact ⟨Eq.symm, Eq.symm⟩
  · simp only [↓reduceIte, true_and, Bool.true_eq_false, false_and, or_false]
    exact ⟨Eq.symm, Eq.symm⟩

/-- §2.8.12 (`packed.ring.processing_and_completion_order`): Bidirectional `iff` equivalence between
    executable `packedOrderTraceCheck` and declarative `PackedOrderTraceOk`. -/
@[oasis "packed.ring.processing_and_completion_order" refinement]
theorem packedOrderTraceCheck_iff (ringSize : Nat) :
    ∀ (availCur usedCur : PackedIndex) (processing startedWrites : List (Nat × Nat))
      (evs : List PackedOrderEvent),
      packedOrderTraceCheck ringSize availCur usedCur processing startedWrites evs = true ↔
        PackedOrderTraceOk ringSize availCur usedCur processing startedWrites evs := by
  intro availCur usedCur processing startedWrites evs
  induction evs generalizing availCur usedCur processing startedWrites with
  | nil =>
    simp only [packedOrderTraceCheck, true_iff]
    exact PackedOrderTraceOk.nil availCur usedCur processing startedWrites
  | cons ev rest ih =>
    cases ev with
    | startProcess reqId headCur slotCount =>
      unfold packedOrderTraceCheck
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq,
        decide_eq_true_eq, ih]
      constructor
      · rintro ⟨⟨⟨⟨hpos, hcur⟩, hfresh⟩, hfresh_w⟩, htail⟩
        exact PackedOrderTraceOk.start_process_in_ring_order hpos hcur hfresh hfresh_w htail
      · intro hrel
        cases hrel with
        | start_process_in_ring_order hpos hcur hfresh hfresh_w htail =>
          exact ⟨⟨⟨⟨hpos, hcur⟩, hfresh⟩, hfresh_w⟩, htail⟩
    | startWriteUsed reqId uCur slotCount =>
      unfold packedOrderTraceCheck
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨⟨hcur, hproc⟩, htail⟩
        exact PackedOrderTraceOk.start_write_in_completion_order hcur hproc htail
      · intro hrel
        cases hrel with
        | start_write_in_completion_order hcur hproc htail =>
          exact ⟨⟨hcur, hproc⟩, htail⟩
    | finishWriteUsed reqId uSlot =>
      unfold packedOrderTraceCheck
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hstarted, htail⟩
        exact PackedOrderTraceOk.finish_write_may_reorder hstarted htail
      · intro hrel
        cases hrel with
        | finish_write_may_reorder hstarted htail =>
          exact ⟨hstarted, htail⟩

/-- §2.8.15, §2.8.16 (`packed.desc.ownership_transitions`): Bidirectional `iff` equivalence between
    executable `packedSlotOwnershipTraceCheck` and declarative `PackedSlotOwnershipTraceOk`. -/
@[oasis "packed.desc.ownership_transitions" refinement]
theorem packedSlotOwnershipTraceCheck_iff :
    ∀ (own : PackedSlotOwner) (evs : List PackedSlotEvent),
      packedSlotOwnershipTraceCheck own evs = true ↔
        PackedSlotOwnershipTraceOk own evs := by
  intro own evs
  induction evs generalizing own with
  | nil =>
    simp only [packedSlotOwnershipTraceCheck, true_iff]
    exact PackedSlotOwnershipTraceOk.nil own
  | cons ev rest ih =>
    cases own <;> cases ev <;> simp only [packedSlotOwnershipTraceCheck, Bool.false_eq_true, false_iff]
    · rw [ih]
      exact ⟨PackedSlotOwnershipTraceOk.driver_write_when_driver_owned,
        fun h => by cases h with | driver_write_when_driver_owned ht => exact ht⟩
    · rw [ih]
      exact ⟨PackedSlotOwnershipTraceOk.driver_flip_avail_hands_to_device,
        fun h => by cases h with | driver_flip_avail_hands_to_device ht => exact ht⟩
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · intro h; cases h
    · rw [ih]
      exact ⟨PackedSlotOwnershipTraceOk.device_write_when_device_owned,
        fun h => by cases h with | device_write_when_device_owned ht => exact ht⟩
    · rw [ih]
      exact ⟨PackedSlotOwnershipTraceOk.device_flip_used_hands_to_driver,
        fun h => by cases h with | device_flip_used_hands_to_driver ht => exact ht⟩

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`): Bidirectional `iff` equivalence
    between executable `packedDrvNotifyTraceCheck` and declarative `PackedDrvNotifyTraceOk`. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" refinement]
theorem packedDrvNotifyTraceCheck_iff (ringSize : Nat) :
    ∀ (cur : PackedIndex) (evs : List PackedDrvNotifyEvent),
      packedDrvNotifyTraceCheck ringSize cur evs = true ↔
        PackedDrvNotifyTraceOk ringSize cur evs := by
  intro cur evs
  induction evs generalizing cur with
  | nil =>
    simp only [packedDrvNotifyTraceCheck, true_iff]
    exact PackedDrvNotifyTraceOk.nil cur
  | cons ev rest ih =>
    cases ev with
    | publishAvail slotCount =>
      unfold packedDrvNotifyTraceCheck
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
      exact ⟨fun ⟨hpos, ht⟩ => PackedDrvNotifyTraceOk.publish_avail hpos ht,
        fun h => by cases h with | publish_avail hp ht => exact ⟨hp, ht⟩⟩
    | notifyDevice nextOff nextWrap =>
      unfold packedDrvNotifyTraceCheck packedDrvNotificationPayloadOk
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, ih]
      exact ⟨fun ⟨⟨ho, hw⟩, ht⟩ => PackedDrvNotifyTraceOk.notify_matching_cursor ho hw ht,
        fun h => by cases h with | notify_matching_cursor ho hw ht => exact ⟨⟨ho, hw⟩, ht⟩⟩

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`): Arbitrary `k` repeated driver
    notifications without publishing any new descriptors satisfy `PackedDrvNotifyTraceOk`. -/
theorem packedDrvNotifyTrace_repeats_accepted (ringSize : Nat) (cur : PackedIndex) (k : Nat) :
    PackedDrvNotifyTraceOk ringSize cur
      (List.replicate k (.notifyDevice cur.index cur.wrapCounter)) := by
  induction k with
  | zero => exact PackedDrvNotifyTraceOk.nil cur
  | succ k' ih => exact PackedDrvNotifyTraceOk.notify_matching_cursor rfl rfl ih

/-- §2.8.17, §2.8.18, §2.8.19 (`packed.sg.device_list_limit`): Bidirectional `iff` equivalence
    between executable `packedSgDeviceListLimitCheck` and declarative `PackedSgDeviceListLimitOk`. -/
@[oasis "packed.sg.device_list_limit" refinement]
theorem packedSgDeviceListLimitCheck_iff (cfg : VqConfig) (pol : QueuePolicy)
    (directListLen indChainLen : Nat) :
    packedSgDeviceListLimitCheck cfg pol directListLen indChainLen = true ↔
      PackedSgDeviceListLimitOk cfg pol directListLen indChainLen := by
  unfold packedSgDeviceListLimitCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, deviceChainLimitOk_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- §2.8.17 (`packed.sg.ring_space_before_publish`): Bidirectional `iff` equivalence between
    executable `packedRingSpaceTraceCheck` and declarative `PackedRingSpaceTraceOk`. -/
@[oasis "packed.sg.ring_space_before_publish" refinement]
theorem packedRingSpaceTraceCheck_iff (ringSize : Nat) :
    ∀ (inFlight : Nat) (staged : Option (Nat × Nat)) (evs : List PackedRingSpaceEvent),
      packedRingSpaceTraceCheck ringSize inFlight staged evs = true ↔
        PackedRingSpaceTraceOk ringSize inFlight staged evs := by
  intro inFlight staged evs
  induction evs generalizing inFlight staged with
  | nil =>
    cases staged with
    | none =>
      unfold packedRingSpaceTraceCheck
      simp only [decide_eq_true_eq]
      exact ⟨PackedRingSpaceTraceOk.nil, fun h => by cases h with | nil hle => exact hle⟩
    | some p =>
      simp only [packedRingSpaceTraceCheck, Bool.false_eq_true, false_iff]
      intro h; cases h
  | cons ev rest ih =>
    cases ev with
    | beginList listSlotCount =>
      cases staged with
      | none =>
        unfold packedRingSpaceTraceCheck packedDrvSpaceBeforePublishOk
        simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
        exact ⟨fun ⟨⟨hfits, hpos⟩, ht⟩ =>
            PackedRingSpaceTraceOk.begin_publish_whole_list_fits hpos hfits ht,
          fun h => by
            cases h with
            | begin_publish_whole_list_fits hpos hfits ht => exact ⟨⟨hfits, hpos⟩, ht⟩⟩
      | some p =>
        simp only [packedRingSpaceTraceCheck, Bool.false_eq_true, false_iff]
        intro h; cases h
    | writeTailSlot =>
      cases staged with
      | none =>
        simp only [packedRingSpaceTraceCheck, Bool.false_eq_true, false_iff]
        intro h; cases h
      | some p =>
        rcases p with ⟨tot, rem⟩
        cases rem with
        | zero =>
          simp only [packedRingSpaceTraceCheck, Bool.false_eq_true, false_iff]
          intro h; cases h
        | succ r =>
          unfold packedRingSpaceTraceCheck
          rw [ih]
          exact ⟨PackedRingSpaceTraceOk.write_remaining_no_device_dependency,
            fun h => by cases h with | write_remaining_no_device_dependency ht => exact ht⟩
    | publishHead =>
      cases staged with
      | none =>
        simp only [packedRingSpaceTraceCheck, Bool.false_eq_true, false_iff]
        intro h; cases h
      | some p =>
        rcases p with ⟨tot, rem⟩
        cases rem with
        | zero =>
          simp only [packedRingSpaceTraceCheck, ih]
          exact ⟨PackedRingSpaceTraceOk.publish_head,
            fun h => by cases h with | publish_head ht => exact ht⟩
        | succ r =>
          simp only [packedRingSpaceTraceCheck, Bool.false_eq_true, false_iff]
          intro h; cases h
    | deviceMarkUsed consumed =>
      unfold packedRingSpaceTraceCheck
      simp only [Bool.and_eq_true, decide_eq_true_eq, ih]
      exact ⟨fun ⟨hc, ht⟩ => PackedRingSpaceTraceOk.device_reclaim_used hc ht,
        fun h => by cases h with | device_reclaim_used hc ht => exact ⟨hc, ht⟩⟩

/-- §2.8.17 (`packed.sg.ring_space_before_publish`): Once upfront space for `listSlotCount > 0`
    is verified (`inFlight + listSlotCount ≤ ringSize`), the driver can stage, write out all
    `listSlotCount - 1` tail descriptors, and publish the head descriptor with zero intervening
    device completions. -/
theorem packedRingSpaceTrace_completes_without_device
    {ringSize inFlight listSlotCount : Nat}
    (hpos : listSlotCount > 0)
    (hfits : inFlight + listSlotCount ≤ ringSize) :
    PackedRingSpaceTraceOk ringSize inFlight none
      (.beginList listSlotCount ::
        (List.replicate (listSlotCount - 1) .writeTailSlot ++ [.publishHead])) := by
  refine PackedRingSpaceTraceOk.begin_publish_whole_list_fits hpos hfits ?_
  have haux : ∀ rem, inFlight + listSlotCount ≤ ringSize →
      PackedRingSpaceTraceOk ringSize inFlight (some (listSlotCount, rem))
        (List.replicate rem .writeTailSlot ++ [.publishHead]) := by
    intro rem hle
    induction rem with
    | zero => exact PackedRingSpaceTraceOk.publish_head (PackedRingSpaceTraceOk.nil hle)
    | succ r ih => exact PackedRingSpaceTraceOk.write_remaining_no_device_dependency ih
  exact haux (listSlotCount - 1) hfits

/-! ## Trace Composition, `ValidUsedElem`, Cursor `WF`, and Notification Sync -/

/-- Conservative Packed `.Desc` notification under unnegotiated `VIRTIO_F_EVENT_IDX`:
    Whenever `st.completedSinceCheck > 0` and `st.cfg.features.eventIdx = false`,
    `packedStatefulShouldNotify st .Desc eventOff = true` so completions are never silently dropped. -/
theorem packedStatefulShouldNotify_unnegotiated_desc_notifies
    (st : PackedDevState) (eventOff : PackedIndex)
    (hpos : st.completedSinceCheck > 0)
    (hnoEi : st.cfg.features.eventIdx = false) :
    packedStatefulShouldNotify st .Desc eventOff = true := by
  unfold packedStatefulShouldNotify
  have hne : (st.completedSinceCheck == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  simp [hne, hnoEi]

/-- `.completeUsed` 32-bit exactness & `ValidUsedElem` soundness:
    Whenever `stepSplitQueue` succeeds with `.completed elem true`, `bytesWritten < U32_MOD`,
    `elem.len.toNat = bytesWritten` (zero 32-bit wraparound truncation), and if `headIdx.toNat < st.cfg.size`,
    `elem` satisfies `ValidUsedElem st.cfg headIdx.toNat bytesWritten req.writableCap elem`. -/
theorem stepSplitQueue_completeUsed_validUsedElem
    {pol : QueuePolicy} {ram : RamLayout} {st st' : SplitDevState}
    {headIdx : UInt16} {bytesWritten : Nat} {elem : UsedElem}
    (hstep : stepSplitQueue pol ram st (.completeUsed headIdx bytesWritten) = (st', .completed elem true)) :
    bytesWritten < U32_MOD ∧
    elem.len.toNat = bytesWritten ∧
    ∃ req, st.inFlight.find? (fun r => r.headIdx == headIdx) = some req ∧
      bytesWritten ≤ req.writableCap ∧
      (headIdx.toNat < st.cfg.size →
        ValidUsedElem st.cfg headIdx.toNat bytesWritten req.writableCap elem) := by
  have hrel := (stepSplitQueue_iff_rel pol ram st (.completeUsed headIdx bytesWritten) st' (.completed elem true)).mp hstep
  cases hrel with
  | @completeUsed_ok _ _ req _ hfind _ hcap_ok hu32 =>
    have hbw_lt : bytesWritten < 4294967296 := by unfold U32_MOD at hu32; omega
    have hid_lt : headIdx.toNat < 4294967296 := by
      have h16 := headIdx.toNat_lt
      omega
    have hlen_eq : (UInt32.ofNat bytesWritten).toNat = bytesWritten := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hbw_lt]
    have hid_eq : (UInt32.ofNat headIdx.toNat).toNat = headIdx.toNat := by
      rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt hid_lt]
    refine ⟨hu32, hlen_eq, req, hfind, hcap_ok, ?_⟩
    intro hhead
    exact ⟨hhead, hid_eq, Nat.le_of_eq hlen_eq, hcap_ok⟩

/-- Multi-step Split trace concatenation theorem. -/
theorem runSplitQueueTrace_append
    (pol : QueuePolicy) (ram : RamLayout) (st0 : SplitDevState)
    (tr1 tr2 : List SplitQueueAction) :
    let (st1, outs1) := runSplitQueueTrace pol ram st0 tr1
    let (st2, outs2) := runSplitQueueTrace pol ram st1 tr2
    runSplitQueueTrace pol ram st0 (tr1 ++ tr2) = (st2, outs1 ++ outs2) := by
  induction tr1 generalizing st0 with
  | nil =>
    simp [runSplitQueueTrace]
  | cons act rest ih =>
    simp only [List.cons_append, runSplitQueueTrace]
    rcases stepSplitQueue pol ram st0 act with ⟨st', out⟩
    dsimp only []
    have hrec := ih st'
    rcases hmid : runSplitQueueTrace pol ram st' rest with ⟨stMid, outsMid⟩
    rw [hmid] at hrec
    dsimp only [] at hrec ⊢
    rcases hfin : runSplitQueueTrace pol ram stMid tr2 with ⟨stFin, outsFin⟩
    rw [hfin] at hrec
    dsimp only [] at hrec ⊢
    rw [hrec]

/-- Relational Split trace concatenation theorem (`2-4`). -/
theorem SplitQueueTraceRel_append
    {pol : QueuePolicy} {ram : RamLayout} {st0 st1 st2 : SplitDevState}
    {tr1 tr2 : List SplitQueueAction} {outs1 outs2 : List SplitStepOutcome}
    (h1 : SplitQueueTraceRel pol ram st0 tr1 st1 outs1)
    (h2 : SplitQueueTraceRel pol ram st1 tr2 st2 outs2) :
    SplitQueueTraceRel pol ram st0 (tr1 ++ tr2) st2 (outs1 ++ outs2) := by
  have hr1 := (runSplitQueueTrace_iff_rel pol ram st0 tr1 st1 outs1).mpr h1
  have hr2 := (runSplitQueueTrace_iff_rel pol ram st1 tr2 st2 outs2).mpr h2
  have happ := runSplitQueueTrace_append pol ram st0 tr1 tr2
  rw [hr1] at happ
  dsimp only [] at happ
  rw [hr2] at happ
  exact (runSplitQueueTrace_iff_rel pol ram st0 (tr1 ++ tr2) st2 (outs1 ++ outs2)).mp happ

/-- Multi-step Packed trace concatenation theorem (`2-4`). -/
theorem runPackedQueueTrace_append
    (pol : QueuePolicy) (ram : RamLayout) (st0 : PackedDevState)
    (tr1 tr2 : List PackedQueueAction) :
    let (st1, outs1) := runPackedQueueTrace pol ram st0 tr1
    let (st2, outs2) := runPackedQueueTrace pol ram st1 tr2
    runPackedQueueTrace pol ram st0 (tr1 ++ tr2) = (st2, outs1 ++ outs2) := by
  induction tr1 generalizing st0 with
  | nil =>
    simp [runPackedQueueTrace]
  | cons act rest ih =>
    simp only [List.cons_append, runPackedQueueTrace]
    rcases stepPackedQueue pol ram st0 act with ⟨st', out⟩
    dsimp only []
    have hrec := ih st'
    rcases hmid : runPackedQueueTrace pol ram st' rest with ⟨stMid, outsMid⟩
    rw [hmid] at hrec
    dsimp only [] at hrec ⊢
    rcases hfin : runPackedQueueTrace pol ram stMid tr2 with ⟨stFin, outsFin⟩
    rw [hfin] at hrec
    dsimp only [] at hrec ⊢
    rw [hrec]

/-- Relational Packed trace concatenation theorem (`2-4`). -/
theorem PackedQueueTraceRel_append
    {pol : QueuePolicy} {ram : RamLayout} {st0 st1 st2 : PackedDevState}
    {tr1 tr2 : List PackedQueueAction} {outs1 outs2 : List PackedStepOutcome}
    (h1 : PackedQueueTraceRel pol ram st0 tr1 st1 outs1)
    (h2 : PackedQueueTraceRel pol ram st1 tr2 st2 outs2) :
    PackedQueueTraceRel pol ram st0 (tr1 ++ tr2) st2 (outs1 ++ outs2) := by
  have hr1 := (runPackedQueueTrace_iff_rel pol ram st0 tr1 st1 outs1).mpr h1
  have hr2 := (runPackedQueueTrace_iff_rel pol ram st1 tr2 st2 outs2).mpr h2
  have happ := runPackedQueueTrace_append pol ram st0 tr1 tr2
  rw [hr1] at happ
  dsimp only [] at happ
  rw [hr2] at happ
  exact (runPackedQueueTrace_iff_rel pol ram st0 (tr1 ++ tr2) st2 (outs1 ++ outs2)).mp happ

/-- Joint cursor well-formedness invariant on `PackedDevState`. -/
def PackedCursorsWF (st : PackedDevState) : Prop :=
  st.availCursor.WF st.cfg.size ∧
  st.usedCursor.WF st.cfg.size ∧
  st.lastCheckedUsed.WF st.cfg.size

theorem initPackedDevState_cursorsWF {cfg : VqConfig} (hsz : cfg.size > 0) :
    PackedCursorsWF (initPackedDevState cfg) :=
  ⟨⟨hsz, hsz⟩, ⟨hsz, hsz⟩, ⟨hsz, hsz⟩⟩

theorem applyPackedFault_preserves_cursorsWF
    {st : PackedDevState} {reason : QueueFaultReason}
    (hwf : PackedCursorsWF st) :
    PackedCursorsWF (applyPackedFault st reason) := by
  simpa [PackedCursorsWF, applyPackedFault] using hwf

/-- Single-step preservation of `PackedCursorsWF` across `stepPackedQueue`. -/
theorem stepPackedQueue_preserves_cursorsWF
    {pol : QueuePolicy} {ram : RamLayout} {st st' : PackedDevState}
    {act : PackedQueueAction} {out : PackedStepOutcome}
    (hwf : PackedCursorsWF st)
    (hstep : stepPackedQueue pol ram st act = (st', out)) :
    st'.cfg = st.cfg ∧ PackedCursorsWF st' := by
  have hrel := (stepPackedQueue_iff_rel pol ram st act st' out).mp hstep
  rcases hwf with ⟨hav, hus, hsig⟩
  cases hrel with
  | reset =>
    exact ⟨rfl, initPackedDevState_cursorsWF hav.2⟩
  | halted => exact ⟨rfl, hav, hus, hsig⟩
  | kick_payloadFault => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | kick_wrapFault => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | kick_ok => exact ⟨rfl, hav, hus, hsig⟩
  | popAvail_chainErr => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | popAvail_noAvail => exact ⟨rfl, hav, hus, hsig⟩
  | popAvail_limitFault => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | popAvail_capExceeded => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | popAvail_dupId => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | popAvail_slotOwned => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | popAvail_ringAliasFault => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | popAvail_selfAliasFault => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | popAvail_ok _ hacc =>
    refine ⟨rfl, ?_, hus, hsig⟩
    rcases hacc with ⟨_, _, ⟨_, _, _, _, _, _, hvc⟩ | ⟨ds, _, _, _, _, hvc⟩⟩
    · rw [hvc]; exact PackedIndex.stepOne_wf hav
    · rw [hvc]; exact PackedIndex.advance_wf hav ds.length
  | completeUsed_invalidId => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | completeUsed_inOrderFault => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | completeUsed_capFault => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | completeUsed_overflowFault => exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | completeUsed_ok =>
    exact ⟨rfl, hav, PackedIndex.advance_wf hus _, hsig⟩
  | checkUsedNotify_fault =>
    exact ⟨by simp [applyPackedFault], applyPackedFault_preserves_cursorsWF ⟨hav, hus, hsig⟩⟩
  | checkUsedNotify =>
    exact ⟨rfl, hav, hus, hus⟩

/-- Multi-step preservation of `PackedCursorsWF` across arbitrary traces. -/
theorem runPackedQueueTrace_preserves_cursorsWF
    {pol : QueuePolicy} {ram : RamLayout} {st0 stFinal : PackedDevState}
    {tr : List PackedQueueAction} {outs : List PackedStepOutcome}
    (hwf : PackedCursorsWF st0)
    (htrace : runPackedQueueTrace pol ram st0 tr = (stFinal, outs)) :
    stFinal.cfg = st0.cfg ∧ PackedCursorsWF stFinal := by
  induction tr generalizing st0 outs with
  | nil =>
    simp only [runPackedQueueTrace, Prod.mk.injEq] at htrace
    rcases htrace with ⟨rfl, _⟩
    exact ⟨rfl, hwf⟩
  | cons act rest ih =>
    unfold runPackedQueueTrace at htrace
    rcases hstep : stepPackedQueue pol ram st0 act with ⟨st1, out1⟩
    rcases hrest : runPackedQueueTrace pol ram st1 rest with ⟨stFin, outsFin⟩
    rw [hstep] at htrace
    dsimp only [] at htrace
    rw [hrest] at htrace
    injection htrace with hst _
    subst hst
    have ⟨hcfg1, hwf1⟩ := stepPackedQueue_preserves_cursorsWF hwf hstep
    have ⟨hcfg2, hwf2⟩ := ih hwf1 hrest
    exact ⟨hcfg2.trans hcfg1, hwf2⟩

/-- Synchronization invariant between `nextUsed`, `lastCheckedUsed`, and `completedSinceCheck`
    on `SplitDevState`. -/
def SplitUsedNotifySync (st : SplitDevState) : Prop :=
  st.nextUsed = st.lastCheckedUsed + UInt16.ofNat st.completedSinceCheck

theorem applySplitFault_preserves_usedNotifySync
    {st : SplitDevState} {reason : QueueFaultReason}
    (hsync : SplitUsedNotifySync st) :
    SplitUsedNotifySync (applySplitFault st reason) := by
  simpa [SplitUsedNotifySync, applySplitFault] using hsync

/-- Single-step preservation of `SplitUsedNotifySync` across all `stepSplitQueue` transitions
    (including `.resetQueue`, `.completeUsed`, and `.checkUsedNotify`). -/
theorem stepSplitQueue_preserves_usedNotifySync
    {pol : QueuePolicy} {ram : RamLayout} {st st' : SplitDevState}
    {act : SplitQueueAction} {out : SplitStepOutcome}
    (hsync : SplitUsedNotifySync st)
    (hstep : stepSplitQueue pol ram st act = (st', out)) :
    SplitUsedNotifySync st' := by
  have hrel := (stepSplitQueue_iff_rel pol ram st act st' out).mp hstep
  cases hrel with
  | reset => rfl
  | halted => exact hsync
  | kick_jumpFault => exact applySplitFault_preserves_usedNotifySync hsync
  | kick_ok => exact hsync
  | popAvail_jumpFault => exact applySplitFault_preserves_usedNotifySync hsync
  | popAvail_spurious => exact hsync
  | popAvail_headOob => exact applySplitFault_preserves_usedNotifySync hsync
  | popAvail_capExceeded => exact applySplitFault_preserves_usedNotifySync hsync
  | popAvail_dupHead => exact applySplitFault_preserves_usedNotifySync hsync
  | popAvail_chainErr => exact applySplitFault_preserves_usedNotifySync hsync
  | popAvail_limitFault => exact applySplitFault_preserves_usedNotifySync hsync
  | popAvail_ringAliasFault => exact applySplitFault_preserves_usedNotifySync hsync
  | popAvail_selfAliasFault => exact applySplitFault_preserves_usedNotifySync hsync
  | popAvail_ok => exact hsync
  | completeUsed_invalidId => exact applySplitFault_preserves_usedNotifySync hsync
  | completeUsed_inOrderFault => exact applySplitFault_preserves_usedNotifySync hsync
  | completeUsed_capFault => exact applySplitFault_preserves_usedNotifySync hsync
  | completeUsed_overflowFault => exact applySplitFault_preserves_usedNotifySync hsync
  | completeUsed_ok =>
    unfold SplitUsedNotifySync at hsync ⊢
    dsimp only []
    rw [hsync, ← UInt16.toNat_inj]
    have h1 : UInt16.toNat 1 = 1 := rfl
    simp only [UInt16.toNat_add, UInt16.toNat_ofNat', h1]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc,
        Nat.add_comm (st.completedSinceCheck % 2 ^ 16) 1, ← Nat.add_assoc, Nat.add_mod_mod,
        Nat.add_assoc, Nat.add_comm 1 st.completedSinceCheck]
  | checkUsedNotify_availFlagsFault => exact applySplitFault_preserves_usedNotifySync hsync
  | checkUsedNotify =>
    unfold SplitUsedNotifySync
    dsimp only []
    simp
  | updateAvailEvent_fault => exact applySplitFault_preserves_usedNotifySync hsync
  | updateAvailEvent_ok => exact hsync

/-- Multi-step preservation of `SplitUsedNotifySync` across arbitrary traces. -/
theorem runSplitQueueTrace_preserves_usedNotifySync
    {pol : QueuePolicy} {ram : RamLayout} {st0 stFinal : SplitDevState}
    {tr : List SplitQueueAction} {outs : List SplitStepOutcome}
    (hsync : SplitUsedNotifySync st0)
    (htrace : runSplitQueueTrace pol ram st0 tr = (stFinal, outs)) :
    SplitUsedNotifySync stFinal := by
  induction tr generalizing st0 outs with
  | nil =>
    simp only [runSplitQueueTrace, Prod.mk.injEq] at htrace
    rcases htrace with ⟨rfl, _⟩
    exact hsync
  | cons act rest ih =>
    unfold runSplitQueueTrace at htrace
    rcases hstep : stepSplitQueue pol ram st0 act with ⟨st1, out1⟩
    rcases hrest : runSplitQueueTrace pol ram st1 rest with ⟨stFin, outsFin⟩
    rw [hstep] at htrace
    dsimp only [] at htrace
    rw [hrest] at htrace
    injection htrace with hst _
    subst hst
    exact ih (stepSplitQueue_preserves_usedNotifySync hsync hstep) hrest

/-- Synchronization invariant between `usedCursor`, `lastCheckedUsed`, and `completedSinceCheck`
    on `PackedDevState`. -/
def PackedUsedNotifySync (st : PackedDevState) : Prop :=
  st.usedCursor = st.lastCheckedUsed.advance st.cfg.size st.completedSinceCheck

theorem applyPackedFault_preserves_usedNotifySync
    {st : PackedDevState} {reason : QueueFaultReason}
    (hsync : PackedUsedNotifySync st) :
    PackedUsedNotifySync (applyPackedFault st reason) := by
  simpa [PackedUsedNotifySync, applyPackedFault] using hsync

/-- Single-step preservation of `PackedUsedNotifySync` across all `stepPackedQueue` transitions. -/
theorem stepPackedQueue_preserves_usedNotifySync
    {pol : QueuePolicy} {ram : RamLayout} {st st' : PackedDevState}
    {act : PackedQueueAction} {out : PackedStepOutcome}
    (hsync : PackedUsedNotifySync st)
    (hstep : stepPackedQueue pol ram st act = (st', out)) :
    PackedUsedNotifySync st' := by
  have hrel := (stepPackedQueue_iff_rel pol ram st act st' out).mp hstep
  cases hrel with
  | reset => rfl
  | halted => exact hsync
  | kick_payloadFault => exact applyPackedFault_preserves_usedNotifySync hsync
  | kick_wrapFault => exact applyPackedFault_preserves_usedNotifySync hsync
  | kick_ok => exact hsync
  | popAvail_chainErr => exact applyPackedFault_preserves_usedNotifySync hsync
  | popAvail_noAvail => exact hsync
  | popAvail_limitFault => exact applyPackedFault_preserves_usedNotifySync hsync
  | popAvail_capExceeded => exact applyPackedFault_preserves_usedNotifySync hsync
  | popAvail_dupId => exact applyPackedFault_preserves_usedNotifySync hsync
  | popAvail_slotOwned => exact applyPackedFault_preserves_usedNotifySync hsync
  | popAvail_ringAliasFault => exact applyPackedFault_preserves_usedNotifySync hsync
  | popAvail_selfAliasFault => exact applyPackedFault_preserves_usedNotifySync hsync
  | popAvail_ok => exact hsync
  | completeUsed_invalidId => exact applyPackedFault_preserves_usedNotifySync hsync
  | completeUsed_inOrderFault => exact applyPackedFault_preserves_usedNotifySync hsync
  | completeUsed_capFault => exact applyPackedFault_preserves_usedNotifySync hsync
  | completeUsed_overflowFault => exact applyPackedFault_preserves_usedNotifySync hsync
  | completeUsed_ok =>
    unfold PackedUsedNotifySync at hsync ⊢
    dsimp only []
    rw [hsync, PackedIndex.advance_add]
  | checkUsedNotify_fault =>
    exact applyPackedFault_preserves_usedNotifySync hsync
  | checkUsedNotify =>
    rfl

/-- Multi-step preservation of `PackedUsedNotifySync` across arbitrary traces. -/
theorem runPackedQueueTrace_preserves_usedNotifySync
    {pol : QueuePolicy} {ram : RamLayout} {st0 stFinal : PackedDevState}
    {tr : List PackedQueueAction} {outs : List PackedStepOutcome}
    (hsync : PackedUsedNotifySync st0)
    (htrace : runPackedQueueTrace pol ram st0 tr = (stFinal, outs)) :
    PackedUsedNotifySync stFinal := by
  induction tr generalizing st0 outs with
  | nil =>
    simp only [runPackedQueueTrace, Prod.mk.injEq] at htrace
    rcases htrace with ⟨rfl, _⟩
    exact hsync
  | cons act rest ih =>
    unfold runPackedQueueTrace at htrace
    rcases hstep : stepPackedQueue pol ram st0 act with ⟨st1, out1⟩
    rcases hrest : runPackedQueueTrace pol ram st1 rest with ⟨stFin, outsFin⟩
    rw [hstep] at htrace
    dsimp only [] at htrace
    rw [hrest] at htrace
    injection htrace with hst _
    subst hst
    exact ih (stepPackedQueue_preserves_usedNotifySync hsync hstep) hrest

/-! ## Exact Bidirectional Soundness & Zero-Used Quietness of Stateful Notification Suppression (§2.7.7.2, §2.8.10) -/

/-- Zero-used quietness and exact bidirectional characterization of `splitStatefulShouldNotify`
    (§2.7.7.2): notifications fire ONLY when `0 < st.completedSinceCheck`, and match either the
    multi-lap wraparound guard (`≥ U16_MOD`), `virtqNeedEvent` under `eventIdx`, or
    `!VIRTQ_AVAIL_F_NO_INTERRUPT` without `eventIdx`. -/
theorem splitStatefulShouldNotify_eq_true_iff
    (st : SplitDevState) (availFlags usedEvent : UInt16) :
    splitStatefulShouldNotify st availFlags usedEvent = true ↔
      0 < st.completedSinceCheck ∧
      (if st.cfg.features.eventIdx then
        st.completedSinceCheck ≥ U16_MOD ∨
          virtqNeedEvent usedEvent st.nextUsed st.lastCheckedUsed = true
       else
        (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) = 0) := by
  unfold splitStatefulShouldNotify
  by_cases hz : st.completedSinceCheck = 0
  · simp [hz]
  · have hbeq : (st.completedSinceCheck == 0) = false := beq_eq_false_iff_ne.mpr hz
    have hpos : 0 < st.completedSinceCheck := Nat.pos_of_ne_zero hz
    cases st.cfg.features.eventIdx <;>
      simp [hbeq, hpos, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]

/-- Zero-used quietness and exact bidirectional characterization of `packedStatefulShouldNotify`
    (§2.8.10): notifications never fire when `st.completedSinceCheck = 0`, `.Disable`, or `.Reserved`. -/
theorem packedStatefulShouldNotify_eq_true_iff
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) :
    packedStatefulShouldNotify st mode eventOff = true ↔
      0 < st.completedSinceCheck ∧
      match mode with
      | .Disable  => False
      | .Reserved => False
      | .Enable   => True
      | .Desc     =>
        if st.cfg.features.eventIdx then
          st.completedSinceCheck ≥ 2 * st.cfg.size ∨
            packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor = true
        else
          True := by
  unfold packedStatefulShouldNotify
  by_cases hz : st.completedSinceCheck = 0
  · simp [hz]
  · have hbeq : (st.completedSinceCheck == 0) = false := beq_eq_false_iff_ne.mpr hz
    have hpos : 0 < st.completedSinceCheck := Nat.pos_of_ne_zero hz
    cases mode <;> cases st.cfg.features.eventIdx <;> simp [hbeq, hpos]

private theorem packedRingDistance_le_ringSize_iff
    {ringSize : Nat} {availCur : PackedIndex} {notifOff : Nat} {notifWrap : Bool}
    (hcur : availCur.index < ringSize) (hoff : notifOff < ringSize) :
    decide (packedRingDistance ringSize availCur ⟨notifOff, notifWrap⟩ ≤ ringSize) =
      (if notifOff > availCur.index then
         notifWrap == availCur.wrapCounter
       else if notifOff < availCur.index then
         notifWrap == !availCur.wrapCounter
       else
         true) := by
  rcases availCur with ⟨ai, aw⟩
  dsimp only [packedRingDistance] at hcur ⊢
  by_cases hgt : notifOff > ai <;> by_cases hlt : notifOff < ai <;> by_cases hge : notifOff ≥ ai <;>
    cases aw <;> cases notifWrap <;> simp [hgt, hlt, hge] <;> omega

/-- Exact reachability characterization of `packedKickPayloadReachable` (§2.8.16):
    For any well-formed cursor `availCur.WF ringSize`, `packedKickPayloadReachable` accepts
    `(notifOff, notifWrap)` if and only if `(notifOff, notifWrap)` is reachable from `availCur`
    by advancing `k` slots with `0 ≤ k ≤ ringSize`. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" refinement]
theorem packedKickPayloadReachable_iff_exists_advance
    {ringSize : Nat} {availCur : PackedIndex} {notifOff : Nat} {notifWrap : Bool}
    (hwf : availCur.WF ringSize) :
    packedKickPayloadReachable ringSize availCur notifOff notifWrap = true ↔
      ∃ k ≤ ringSize,
        availCur.advance ringSize k = { index := notifOff, wrapCounter := notifWrap } := by
  rcases hwf with ⟨hcur, hsz⟩
  have hsz_beq : (ringSize == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have hadv : ∀ k, availCur.advance ringSize k = availCur.advanceClosed ringSize k := fun k =>
    (PackedIndex.advanceClosed_eq_advance ⟨hcur, hsz⟩ k).symm
  unfold packedKickPayloadReachable
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hoff_dec, hbranch⟩
    have hoff : notifOff < ringSize := decide_eq_true_eq.mp hoff_dec
    rw [packedRingDistance_le_ringSize_iff hcur hoff] at hbranch
    by_cases hgt : notifOff > availCur.index
    · rw [ite_eq_left hgt, beq_iff_eq] at hbranch
      refine ⟨notifOff - availCur.index, by omega, ?_⟩
      rw [hadv]
      unfold PackedIndex.advanceClosed
      rw [ite_eq_right (by rw [hsz_beq]; decide)]
      have htot : availCur.index + (notifOff - availCur.index) = notifOff := by omega
      have hdiv : notifOff / ringSize = 0 := Nat.div_eq_of_lt hoff
      have hmod : notifOff % ringSize = notifOff := Nat.mod_eq_of_lt hoff
      simp [htot, hdiv, hmod, hbranch]
    · rw [ite_eq_right hgt] at hbranch
      by_cases hlt : notifOff < availCur.index
      · rw [ite_eq_left hlt, beq_iff_eq] at hbranch
        refine ⟨ringSize + notifOff - availCur.index, by omega, ?_⟩
        rw [hadv]
        unfold PackedIndex.advanceClosed
        rw [ite_eq_right (by rw [hsz_beq]; decide)]
        have htot : availCur.index + (ringSize + notifOff - availCur.index) = ringSize + notifOff := by omega
        have hdiv : (ringSize + notifOff) / ringSize = 1 := by
          have h1 : (ringSize + notifOff) / ringSize = 1 + notifOff / ringSize := by
            rw [Nat.add_comm, Nat.add_div_right notifOff hsz, Nat.add_comm]
          rw [h1, Nat.div_eq_of_lt hoff]
        have hmod : (ringSize + notifOff) % ringSize = notifOff := by
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt hoff]
        simp [htot, hdiv, hmod, hbranch]
      · have heq : notifOff = availCur.index := by omega
        subst heq
        cases hw : (notifWrap == availCur.wrapCounter)
        · have hw' : notifWrap = !availCur.wrapCounter := by
            revert hw; cases notifWrap <;> cases availCur.wrapCounter <;> decide
          refine ⟨ringSize, Nat.le_refl _, ?_⟩
          rw [hadv]
          unfold PackedIndex.advanceClosed
          rw [ite_eq_right (by rw [hsz_beq]; decide)]
          have hdiv : (availCur.index + ringSize) / ringSize = 1 := by
            rw [Nat.add_div_right availCur.index hsz, Nat.div_eq_of_lt hcur]
          have hmod : (availCur.index + ringSize) % ringSize = availCur.index := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hcur]
          simp [hdiv, hmod, hw']
        · have hw' : notifWrap = availCur.wrapCounter := beq_iff_eq.mp hw
          refine ⟨0, Nat.zero_le _, ?_⟩
          simp [PackedIndex.advance, hw']
  · rintro ⟨k, hkle, hk_eq⟩
    rw [hadv] at hk_eq
    unfold PackedIndex.advanceClosed at hk_eq
    rw [ite_eq_right (by rw [hsz_beq]; decide)] at hk_eq
    injection hk_eq with hidx hwrap
    have hoff : notifOff < ringSize := by
      rw [← hidx]
      exact Nat.mod_lt _ hsz
    rw [Bool.and_eq_true, decide_eq_true_iff]
    refine ⟨hoff, ?_⟩
    rw [packedRingDistance_le_ringSize_iff hcur hoff]
    by_cases hlt_sz : availCur.index + k < ringSize
    · have hdiv : (availCur.index + k) / ringSize = 0 := Nat.div_eq_of_lt hlt_sz
      have hmod : (availCur.index + k) % ringSize = availCur.index + k := Nat.mod_eq_of_lt hlt_sz
      rw [hmod] at hidx
      rw [hdiv] at hwrap
      simp only [Nat.zero_mod, beq_iff_eq, reduceCtorEq, ↓reduceIte] at hwrap
      by_cases hk0 : k = 0
      · have heq : notifOff = availCur.index := by omega
        simp [heq]
      · have hgt : notifOff > availCur.index := by omega
        rw [ite_eq_left hgt, beq_iff_eq]
        exact hwrap.symm
    · have hge_sz : ringSize ≤ availCur.index + k := by omega
      have hlt_2sz : availCur.index + k < 2 * ringSize := by omega
      have hsub_lt : availCur.index + k - ringSize < ringSize := by omega
      have htot_eq : availCur.index + k = (availCur.index + k - ringSize) + ringSize := by omega
      have hdiv : (availCur.index + k) / ringSize = 1 := by
        rw [htot_eq, Nat.add_div_right _ hsz, Nat.div_eq_of_lt hsub_lt]
      have hmod : (availCur.index + k) % ringSize = availCur.index + k - ringSize := by
        calc
          (availCur.index + k) % ringSize
            = ((availCur.index + k - ringSize) + ringSize) % ringSize := by rw [← htot_eq]
          _ = (availCur.index + k - ringSize) % ringSize := Nat.add_mod_right _ _
          _ = availCur.index + k - ringSize := Nat.mod_eq_of_lt hsub_lt
      have h1mod : (1 % 2 == 1) = true := rfl
      rw [hmod] at hidx
      rw [hdiv, h1mod, ite_eq_left rfl] at hwrap
      by_cases hkr : k = ringSize
      · have heq : notifOff = availCur.index := by omega
        simp [heq]
      · have hlt : notifOff < availCur.index := by omega
        have hngt : ¬ (notifOff > availCur.index) := by omega
        rw [ite_eq_right hngt, ite_eq_left hlt, beq_iff_eq]
        exact hwrap.symm

/-! ## Out-of-Order Completion, Notification Payload, and `EVENT_IDX` Flag Edge Cases -/

/-- Out-of-order completion on a Packed ring (§2.8.12 & §2.8.15):
    Popping request `id = 0` at slot `0` and request `id = 1` at slot `1`, then completing
    request `id = 1` out-of-order writes the used descriptor at `usedCursor = ⟨0, true⟩`, releases
    slot `0` (`packedChainSlots st.cfg.size st.usedCursor.index req.slotCount`), and preserves
    device ownership of slot `1` until the second completion occurs. -/
@[oasis "packed.ring.processing_and_completion_order" refinement,
  oasis "packed.desc.ownership_transitions" refinement]
theorem stepPackedQueue_ooo_completion_preserves_inflight_slots :
    let cfg : VqConfig := {
      size := 4, features := { ringPacked := true },
      descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000 }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let pol : QueuePolicy := QueuePolicy.oasisStrict
    let d0 : PackedDesc := { addr := 0x4000, len := 64, id := 0, flags := VIRTQ_DESC_F_AVAIL }
    let d1 : PackedDesc := { addr := 0x5000, len := 64, id := 1, flags := VIRTQ_DESC_F_AVAIL }
    let (st1, _) := stepPackedQueue pol ram (initPackedDevState cfg) (.popAvail [(0, d0)] [])
    let (st2, _) := stepPackedQueue pol ram st1 (.popAvail [(1, d1)] [])
    let (st3, out3) := stepPackedQueue pol ram st2 (.completeUsed 1 0)
    out3 = .completed 1 0 { index := 0, wrapCounter := true } ∧
    st3.deviceOwnedSlots = [1] ∧
    st3.usedCursor = { index := 1, wrapCounter := true } := by
  decide

/-- Packed driver notification payload validation anchors against `st.usedCursor` (§2.8.16):
    When `inFlight` is non-empty (`availCursor = ⟨2, true⟩` while `usedCursor = ⟨0, true⟩` on a ring
    of size `4`), a driver kick payload `(notifOff = 1, notifWrap = false)` — which would represent
    `5 > 4` unconsumed slots beyond `usedCursor` — is rejected with `.invalidNotificationWrap` even
    though its distance from `availCursor` is `3 ≤ 4`. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" refinement]
theorem stepPackedQueue_kick_validates_against_usedCursor :
    let cfg : VqConfig := {
      size := 4, features := { ringPacked := true },
      descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000 }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let st : PackedDevState := {
      (initPackedDevState cfg) with
      availCursor := { index := 2, wrapCounter := true }
      usedCursor  := { index := 0, wrapCounter := true } }
    packedRingDistance 4 st.availCursor ⟨1, false⟩ ≤ 4 ∧
    packedRingDistance 4 st.usedCursor ⟨1, false⟩ > 4 ∧
    (stepPackedQueue QueuePolicy.oasisStrict ram st (.kick 1 false)).2 =
      .faultTriggered (.invalidNotificationWrap 1 false st.usedCursor) := by
  decide

/-- Split device notification check ignores `VIRTQ_AVAIL_F_NO_INTERRUPT` when `VIRTIO_F_EVENT_IDX`
    is negotiated (§2.7.7.2):
    Under `pol.checkDriverEventParams = true` and `st.cfg.features.eventIdx = true`, passing
    `availFlags = VIRTQ_AVAIL_F_NO_INTERRUPT` (`1`) to `.checkUsedNotify` does NOT trigger a
    protocol fault, whereas setting any reserved upper bit (`availFlags = 2`) still faults. -/
@[oasis "split.notify.dev_used_event_idx" refinement]
theorem stepSplitQueue_eventIdx_ignores_no_interrupt_flag :
    let cfg : VqConfig := {
      size := 4, features := { eventIdx := true },
      descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000 }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let st0 := initSplitDevState cfg
    (stepSplitQueue QueuePolicy.oasisStrict ram st0 (.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0)).2 =
      .notified false ∧
    (stepSplitQueue QueuePolicy.oasisStrict ram st0 (.checkUsedNotify 2 0)).2 =
      .faultTriggered (.invalidAvailFlags 2) := by
  decide

end LeanVirtio.Strong
