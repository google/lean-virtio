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
# Phase 1b Specification Adequacy, Completeness, & Progress Theorems (§2.7.4, §2.7.5, §2.7.6, §2.7.8, §2.8)

Strengthens the Phase 1b Device-Queue Consumer Contract proof suite so that paired
(`Bool` + `Prop`) specification relaxations, no-op write mutations, dead-worker mutations,
pre-allocation guard drops, and single-clause omissions cannot survive:
1. Exact byte write-back (`T_consumer_writeRange_exact_readback`), `discardConsumerRange`
   zero-fill characterization, read-transcript confidentiality (`T_consumer_read_confidentiality`),
   and Layer 1 guest-RAM confinement corollaries.
2. Multi-in-flight Split/Packed `used.len` soundness, over-report `DEVICE_NEEDS_RESET` fault
   characterization, and under-report payload truncation.
3. Bidirectional (`↔`) characterization of `execDeviceConsumer` (`.completed` and pre-read
   `allocBytes = 0` rejection).
4. Universal Split and Packed `step*ConsumerWorker` progress, closed-loop Driver round-tripping
   across 16-bit and Packed wrap-counter boundaries, non-leaking over-budget completion, and
   active spatial memory confinement.
5. Invariants of `stepSplitWorkerTrace` and `stepPackedWorkerTrace` (`UNPOP` inverse,
   `NOTIFY_DATA` wrap reachability, and absorbing `broken` latch).
6. Minimal single-violation negative witnesses and closed-loop worker positive witnesses.
-/

module

public import LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
public import LeanVirtio.Proofs.Virtqueue.Consumer.Contracts
import all LeanVirtio.Proofs.Virtqueue.Consumer.Contracts
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed
import all LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice

@[expose] public section

namespace LeanVirtio

/-! ## 1. Exact Byte Effects, Read Confidentiality, & Layer 1 Confinement (§2.7.5.1, §2.8.15) -/

theorem runConsumerMemTrace_fst_eq_applyConsumerMemTrace
    (m : ByteMem) (ops : List ConsumerMemOp) :
    (runConsumerMemTrace m ops).1 = applyConsumerMemTrace m ops := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    unfold runConsumerMemTrace applyConsumerMemTrace
    simp only [List.foldl_cons]
    rcases h : runConsumerMemTrace (applyConsumerMemOp m op) rest with ⟨mF, reads⟩
    have h_ih := ih (applyConsumerMemOp m op)
    rw [h] at h_ih
    cases op <;> exact h_ih

/-- **Exact Write-Range Read-Back Theorem (§2.7.5.1, §2.8.15)**:
    Any valid `.writeRange r payload` (`ConsumerMemOpValid readable writable (.writeRange r payload)`)
    writes `payload` byte-for-byte across `r.flat` (`readConsumerBytes ... r = payload`) and
    leaves all addresses outside `r.flat` unchanged. Because exact read-back requires
    `payload.length = r.len`, paired relaxations dropping `payload.length = r.len` from both
    `ConsumerMemOpValid` and `consumerMemOpCheck` falsify this theorem. -/
@[oasis "split.desc.no_write_readable" refinement,
  oasis "packed.desc.no_write_readable" refinement]
theorem T_consumer_writeRange_exact_readback
    (readable writable : List GuestRange)
    (r : GuestRange) (payload : List UInt8) (m : ByteMem)
    (h_valid : ConsumerMemOpValid readable writable (.writeRange r payload)) :
    let m' := applyConsumerMemOp m (.writeRange r payload)
    payload.length = r.len ∧
    readConsumerBytes m' r = payload ∧
    (∀ a, a ∉ r.flat → m' a = m a) := by
  have ⟨h_len, _⟩ := h_valid
  have h_le : payload.length ≤ r.flat.length := by
    rw [GuestRange.flat_length]
    omega
  refine ⟨h_len, ?_, fun a ha => writeConsumerBytes_frame m r.flat payload a ha⟩
  dsimp only [readConsumerBytes, applyConsumerMemOp]
  rw [writeConsumerBytes_eq_writeBytes]
  have h_pre := Strong.writeBytes_read_prefix_of_nodup m r.flat payload (Strong.GuestRange.flat_nodup r) h_le
  have h_map_len : (r.flat.map (Strong.writeBytes m r.flat payload)).length = payload.length := by
    simp [h_len]
  rw [← List.take_of_length_le (Nat.le_of_eq h_map_len)]
  exact h_pre

/-- **Exact Page-Discard Zero-Fill & Confinement Theorem (§2.7.5.1, §2.8.15)**:
    `discardConsumerRange m r` sets every byte in `r.flat` to `0` and preserves every byte
    outside `r.flat`. -/
@[oasis "split.desc.no_write_readable" refinement,
  oasis "packed.desc.no_write_readable" refinement]
theorem discardConsumerRange_zeroes_and_confines (m : ByteMem) (r : GuestRange) :
    (∀ a ∈ r.flat, discardConsumerRange m r a = 0) ∧
    (∀ a, a ∉ r.flat → discardConsumerRange m r a = m a) := by
  have h_le : (List.replicate r.len (0 : UInt8)).length ≤ r.flat.length := by
    simp
  have h_pre :=
    Strong.writeBytes_read_prefix_of_nodup m r.flat (List.replicate r.len (0 : UInt8)) (Strong.GuestRange.flat_nodup r) h_le
  simp only [List.length_replicate] at h_pre
  have h_map_len :
      (r.flat.map (Strong.writeBytes m r.flat (List.replicate r.len 0))).length = r.len := by
    simp
  rw [List.take_of_length_le (Nat.le_of_eq h_map_len)] at h_pre
  constructor
  · intro a ha
    unfold discardConsumerRange
    rw [writeConsumerBytes_eq_writeBytes]
    have h_mem : Strong.writeBytes m r.flat (List.replicate r.len 0) a ∈
        r.flat.map (Strong.writeBytes m r.flat (List.replicate r.len 0)) :=
      List.mem_map_of_mem ha
    rw [h_pre] at h_mem
    exact List.eq_of_mem_replicate h_mem
  · intro a ha
    unfold discardConsumerRange
    exact writeConsumerBytes_frame m r.flat (List.replicate r.len 0) a ha

/-- **Consumer Read Confidentiality / Information-Flow Non-Interference (§2.7.5.1, §2.8.15)**:
    Under a valid consumer access trace `ConsumerAccessTraceValid readable writable ops` where
    `readable` and `writable` are pairwise disjoint, the entire transcript of `readRange`
    observations `(runConsumerMemTrace _ ops).2` depends solely on the initial bytes inside
    `flatRanges readable`—secret bytes in write-only descriptors or outside declared descriptor
    bounds can never influence any consumer read. -/
@[oasis "split.desc.no_write_readable" refinement,
  oasis "packed.desc.no_write_readable" refinement]
theorem T_consumer_read_confidentiality
    (readable writable : List GuestRange)
    (ops : List ConsumerMemOp)
    (m1 m2 : ByteMem)
    (h_valid : ConsumerAccessTraceValid readable writable ops)
    (h_disj : ∀ r ∈ readable, ∀ w ∈ writable, GuestRange.disjoint r w)
    (h_eq_read : ∀ a ∈ flatRanges readable, m1 a = m2 a) :
    (runConsumerMemTrace m1 ops).2 = (runConsumerMemTrace m2 ops).2 := by
  induction ops generalizing m1 m2 with
  | nil => rfl
  | cons op rest ih =>
    have h_head : ConsumerMemOpValid readable writable op := h_valid op List.mem_cons_self
    have h_tail : ConsumerAccessTraceValid readable writable rest :=
      fun x hx => h_valid x (List.mem_cons_of_mem _ hx)
    have h_eq_after : ∀ a ∈ flatRanges readable,
        applyConsumerMemOp m1 op a = applyConsumerMemOp m2 op a := by
      intro a ha_r
      have ha_not_w : a ∉ flatRanges writable := fun ha_w =>
        (Strong.T2_pairwise_disjoint_iff_flatRanges_disjoint readable writable).mp h_disj a ha_r ha_w
      rw [applyConsumerMemOp_frame h_head m1 ha_not_w,
          applyConsumerMemOp_frame h_head m2 ha_not_w]
      exact h_eq_read a ha_r
    have h_rest := ih (applyConsumerMemOp m1 op) (applyConsumerMemOp m2 op) h_tail h_eq_after
    cases op with
    | readRange r =>
      unfold runConsumerMemTrace
      dsimp only []
      have h_obs : readConsumerBytes m1 r = readConsumerBytes m2 r := by
        unfold readConsumerBytes
        apply List.map_congr_left
        intro a ha
        exact h_eq_read a (h_head a ha)
      rw [h_obs]
      exact congrArg (List.cons _) h_rest
    | writeRange r payload =>
      unfold runConsumerMemTrace
      exact h_rest
    | discardRange r =>
      unfold runConsumerMemTrace
      exact h_rest

/-- `readConsumerBytes` agrees identically with `readByteStream` on a singleton range, and
    `runConsumerMemTrace` records the exact observed byte slice on `.readRange r`. -/
@[oasis "split.desc.no_write_readable" refinement,
  oasis "packed.desc.no_write_readable" refinement]
theorem runConsumerMemTrace_singleton_readRange (m : ByteMem) (r : GuestRange) :
    readConsumerBytes m r = readByteStream m [r] ∧
    (runConsumerMemTrace m [.readRange r]).2 = [readByteStream m [r]] := by
  simp [readConsumerBytes, readByteStream, flatRanges, runConsumerMemTrace, applyConsumerMemOp]

/-- Layer 1 Split connection: every byte modified by a valid consumer trace over an accepted Split
    chain `chainSpec pol cfg ram rd head = .ok vc` lies strictly within guest `ram`. -/
theorem T_consumer_trace_within_split_chain_ram
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle) (head : Nat) (vc : ValidatedChain)
    (ops : List ConsumerMemOp) (m : ByteMem)
    (h_chain : chainSpec pol cfg ram rd head = .ok vc)
    (h_trace : ConsumerAccessTraceValid vc.readable vc.writable ops) :
    ∀ a : Nat, ¬ ram.ContainsAddr a → applyConsumerMemTrace m ops a = m a := by
  intro a h_not_ram
  apply applyConsumerMemTrace_frame h_trace m
  intro ha_w
  exact h_not_ram (T2_spatial_confinement pol cfg ram rd head vc h_chain a (Or.inr ha_w)).1

/-! ## 2. Multi-In-Flight `used.len` Soundness & Bidirectional Fault / Truncation (§2.7.8.2, §2.8.4) -/

/-- **Multi-In-Flight Split `used.len` Soundness (§2.7.8.2, §2.7.8.3)**:
    Generalizes `T_consumer_used_len_sound` from single-element `dev.inFlight = [req]` to
    arbitrary active in-flight queues (`dev.inFlight.find? (·.headIdx == req.headIdx) = some req`,
    respecting `inOrder` head ordering when negotiated). -/
@[oasis "split.used.len_and_write_bounds" refinement]
theorem T_consumer_used_len_sound_multi_inflight
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : SplitSharedRing) (dev : SplitDevState)
    (req : SplitInFlightReq) (m : ByteMem)
    (payload : List UInt8) (reportedUsedLen : Nat)
    (h_active : dev.needsReset = false)
    (h_head_bound : req.headIdx.toNat < dev.cfg.size)
    (h_find : dev.inFlight.find? (fun r => r.headIdx == req.headIdx) = some req)
    (h_inorder : dev.cfg.features.inOrder = true →
      (dev.inFlight.head?.map (·.headIdx) != some req.headIdx) = false)
    (h_cap : req.writableCap = totalRangeBytes req.writable)
    (h_nodup : (flatRanges req.writable).Nodup)
    (h_sound : ConsumerUsedLenSound req.writable payload reportedUsedLen) :
    let m' := writeConsumerStream m req.writable payload
    let stepRes := stepSplitDevice pol ram ring dev (.completeUsed req.headIdx reportedUsedLen)
    ∃ elem : UsedElem,
      stepRes.2.2 = .completed elem true ∧
      elem.id.toNat = req.headIdx.toNat ∧
      elem.len.toNat = payload.length ∧
      ValidUsedElem dev.cfg req.headIdx.toNat payload.length req.writableCap elem ∧
      stepRes.2.1.inFlight = dev.inFlight.erase req ∧
      splitDrvConsumeUsedBytes elem (readByteStream m' req.writable) = payload := by
  have ⟨h_eq, h_le_cap, h_lt_u32⟩ := h_sound
  subst h_eq
  dsimp only []
  let elem : UsedElem := { id := UInt32.ofNat req.headIdx.toNat, len := UInt32.ofNat payload.length }
  have h_id_lt : req.headIdx.toNat < 4294967296 := by
    have : req.headIdx.toNat < 65536 := req.headIdx.toNat_lt
    omega
  have h_len_lt : payload.length < 4294967296 := by
    unfold U32_MOD at h_lt_u32
    exact h_lt_u32
  have h_elem_id : elem.id.toNat = req.headIdx.toNat := by
    simp only [elem, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt h_id_lt
  have h_elem_len : elem.len.toNat = payload.length := by
    simp only [elem, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt h_len_lt
  have h_not_inord :
      (dev.cfg.features.inOrder &&
        (dev.inFlight.head?.map (·.headIdx) != some req.headIdx)) = false := by
    cases hio : dev.cfg.features.inOrder
    · rfl
    · simp [h_inorder hio]
  have h_not_gt : ¬ (payload.length > req.writableCap) := by omega
  have h_not_ge : ¬ (payload.length ≥ U32_MOD) := by omega
  let usedSlot := if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size
  let dev_expected : SplitDevState := {
    dev with
    nextUsed            := dev.nextUsed + 1
    completedSinceCheck := dev.completedSinceCheck + 1
    inFlight            := dev.inFlight.erase req
    usedRing            := (dev.nextUsed.toNat % dev.cfg.size, elem) ::
                             dev.usedRing.filter (fun p => p.1 != dev.nextUsed.toNat % dev.cfg.size)
  }
  let ring_expected : SplitSharedRing := {
    ring with
    usedRing := ring.usedRing.set usedSlot elem
    usedIdx  := dev_expected.nextUsed
  }
  have h_step : stepSplitDevice pol ram ring dev (.completeUsed req.headIdx payload.length) =
      (ring_expected, dev_expected, .completed elem true) := by
    unfold stepSplitDevice stepSplitDeviceWithCommitEvents stepSplitQueue
    dsimp only []
    have h_act : (SplitQueueAction.completeUsed req.headIdx payload.length != .resetQueue) = true := rfl
    rw [h_act, Bool.true_and, ite_eq_right_of_eq_false _ _ (eq_false (by simp [h_active]))]
    rw [h_find]
    dsimp only []
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h_not_inord])),
        ite_eq_right_of_eq_false _ _ (eq_false h_not_gt),
        ite_eq_right_of_eq_false _ _ (eq_false h_not_ge)]
    dsimp only []
    rw [Strong.applySplitUsedCommit_emitSplitUsedCommit_eq]
  refine ⟨elem, ?_⟩
  rw [h_step]
  have h_flat_len : payload.length ≤ (flatRanges req.writable).length := by
    rw [flatRanges_length]
    exact h_le_cap
  refine ⟨rfl, h_elem_id, h_elem_len, ⟨h_head_bound, h_elem_id, by omega, by omega⟩, rfl, ?_⟩
  unfold splitDrvConsumeUsedBytes readByteStream writeConsumerStream
  rw [h_elem_len, writeConsumerBytes_eq_writeBytes]
  exact Strong.writeBytes_read_prefix_of_nodup m (flatRanges req.writable) payload h_nodup h_flat_len

/-- **Multi-In-Flight Packed `used.len` Soundness (§2.8.4, §2.8.12)**:
    Generalizes `T_packed_consumer_used_len_sound` to arbitrary active `dev.inFlight` lists. -/
@[oasis "packed.ring.processing_and_completion_order" refinement]
theorem T_packed_consumer_used_len_sound_multi_inflight
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : PackedSharedRing) (dev : PackedDevState)
    (req : PackedInFlightReq) (m : ByteMem)
    (payload : List UInt8) (reportedUsedLen : Nat)
    (h_active : dev.needsReset = false)
    (h_find : dev.inFlight.find? (fun r => r.bufferId == req.bufferId) = some req)
    (h_inorder : dev.cfg.features.inOrder = true →
      (dev.inFlight.head?.map (·.bufferId) != some req.bufferId) = false)
    (h_slot : dev.usedCursor.index < ring.descRing.length)
    (h_cap : req.writableCap = totalRangeBytes req.writable)
    (h_nodup : (flatRanges req.writable).Nodup)
    (h_sound : ConsumerUsedLenSound req.writable payload reportedUsedLen) :
    let m' := writeConsumerStream m req.writable payload
    let stepRes := stepPackedDevice pol ram ring dev (.completeUsed req.bufferId reportedUsedLen)
    ∃ usedDesc : PackedDesc,
      stepRes.2.2 = .completed req.bufferId payload.length dev.usedCursor ∧
      stepRes.2.1.inFlight = dev.inFlight.erase req ∧
      stepRes.1.descRing[dev.usedCursor.index]? = some usedDesc ∧
      packedDrvConsumeUsedDesc dev.usedCursor.wrapCounter usedDesc =
        some (req.bufferId, payload.length) ∧
      (readByteStream m' req.writable).take payload.length = payload := by
  have ⟨h_eq, h_le_cap, h_lt_u32⟩ := h_sound
  subst h_eq
  dsimp only []
  have h_not_inord :
      (dev.cfg.features.inOrder &&
        (dev.inFlight.head?.map (·.bufferId) != some req.bufferId)) = false := by
    cases hio : dev.cfg.features.inOrder
    · rfl
    · simp [h_inorder hio]
  have h_not_gt : ¬ (payload.length > req.writableCap) := by omega
  have h_not_ge : ¬ (payload.length ≥ U32_MOD) := by omega
  let usedAt := dev.usedCursor
  let nextUsed := dev.usedCursor.advance dev.cfg.size req.slotCount
  let releasedSlots := packedChainSlots dev.cfg.size dev.usedCursor.index req.slotCount
  let dev_expected : PackedDevState := {
    dev with
    usedCursor          := nextUsed
    completedSinceCheck := dev.completedSinceCheck + req.slotCount
    inFlight            := dev.inFlight.erase req
    deviceOwnedSlots    := dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
  }
  let writeFlag := if payload.length > 0 then VIRTQ_DESC_F_WRITE else 0
  let usedDesc : PackedDesc := {
    addr  := 0
    len   := payload.length
    id    := req.bufferId
    flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
  }
  let ring_expected : PackedSharedRing := {
    ring with
    descRing := ring.descRing.set usedAt.index usedDesc
  }
  have h_step : stepPackedDevice pol ram ring dev (.completeUsed req.bufferId payload.length) =
      (ring_expected, dev_expected, .completed req.bufferId payload.length usedAt) := by
    unfold stepPackedDevice stepPackedQueue
    dsimp only []
    have h_act : (PackedQueueAction.completeUsed req.bufferId payload.length != .resetQueue) = true := rfl
    rw [h_act, Bool.true_and, ite_eq_right_of_eq_false _ _ (eq_false (by simp [h_active]))]
    rw [h_find]
    dsimp only []
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h_not_inord])),
        ite_eq_right_of_eq_false _ _ (eq_false h_not_gt),
        ite_eq_right_of_eq_false _ _ (eq_false h_not_ge)]
  refine ⟨usedDesc, ?_⟩
  rw [h_step]
  have h_bits :=
    Strong.packedEncodeUsedFlags_bits_and_write req.bufferId payload.length usedAt.wrapCounter
  have h_flat_len : payload.length ≤ (flatRanges req.writable).length := by
    rw [flatRanges_length]
    exact h_le_cap
  refine ⟨rfl, rfl, List.getElem?_set_self h_slot, h_bits.2.2.2, ?_⟩
  unfold readByteStream writeConsumerStream
  rw [writeConsumerBytes_eq_writeBytes]
  exact Strong.writeBytes_read_prefix_of_nodup m (flatRanges req.writable) payload h_nodup h_flat_len

/-- **Reverse Fault Characterization (Split)**: over-reporting `bytesWritten > req.writableCap` or
    overflowing 32 bits (`bytesWritten ≥ U32_MOD`) violates `ConsumerUsedLenSound` and
    deterministically latches `needsReset = true`. -/
@[oasis "split.used.len_and_write_bounds" refinement]
theorem T_consumer_used_len_overreport_faults_split
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : SplitSharedRing) (dev : SplitDevState)
    (req : SplitInFlightReq) (bytesWritten : Nat)
    (h_active : dev.needsReset = false)
    (h_head : dev.inFlight = [req])
    (h_cap : req.writableCap = totalRangeBytes req.writable)
    (h_bad : bytesWritten > req.writableCap ∨ bytesWritten ≥ U32_MOD) :
    let res := stepSplitDevice pol ram ring dev (.completeUsed req.headIdx bytesWritten)
    (∀ payload, ¬ ConsumerUsedLenSound req.writable payload bytesWritten) ∧
    res.2.1.needsReset = true ∧
    ∃ reason, res.2.2 = .faultTriggered reason := by
  refine ⟨?_, ?_⟩
  · rintro payload ⟨rfl, h_w, h_u32⟩
    rcases h_bad with h1 | h2 <;> omega
  · unfold stepSplitDevice stepSplitDeviceWithCommitEvents stepSplitQueue
    by_cases h_gt : bytesWritten > req.writableCap
    · simp [h_active, h_head, h_gt, applySplitFault]
    · have h_ge : bytesWritten ≥ U32_MOD := by omega
      simp [h_active, h_head, h_gt, h_ge, applySplitFault]

/-- **Reverse Fault Characterization (Packed)**: over-reporting `bytesWritten > req.writableCap` or
    `bytesWritten ≥ U32_MOD` deterministically latches `needsReset = true`. -/
@[oasis "packed.ring.processing_and_completion_order" refinement]
theorem T_consumer_used_len_overreport_faults_packed
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : PackedSharedRing) (dev : PackedDevState)
    (req : PackedInFlightReq) (bytesWritten : Nat)
    (h_active : dev.needsReset = false)
    (h_head : dev.inFlight = [req])
    (h_bad : bytesWritten > req.writableCap ∨ bytesWritten ≥ U32_MOD) :
    let res := stepPackedDevice pol ram ring dev (.completeUsed req.bufferId bytesWritten)
    res.2.1.needsReset = true ∧
    ∃ reason, res.2.2 = .faultTriggered reason := by
  unfold stepPackedDevice stepPackedQueue
  by_cases h_gt : bytesWritten > req.writableCap
  · simp [h_active, h_head, h_gt, applyPackedFault]
  · have h_ge : bytesWritten ≥ U32_MOD := by omega
    simp [h_active, h_head, h_gt, h_ge, applyPackedFault]

/-- **Under-Report Truncation Theorem (§2.7.8.2)**:
    Reporting `reportedUsedLen < payload.length` causes `splitDrvConsumeUsedBytes` to truncate
    the driver's consumed slice so it strictly fails to recover `payload`. -/
@[oasis "split.used.len_and_write_bounds" refinement]
theorem T_consumer_used_len_underreport_truncates
    (writable : List GuestRange) (m : ByteMem)
    (payload : List UInt8) (headId : UInt32) (reportedUsedLen : Nat)
    (h_lt : reportedUsedLen < payload.length)
    (h_u32 : reportedUsedLen < U32_MOD) :
    let m' := writeConsumerStream m writable payload
    let elem : UsedElem := { id := headId, len := UInt32.ofNat reportedUsedLen }
    splitDrvConsumeUsedBytes elem (readByteStream m' writable) ≠ payload := by
  dsimp only []
  intro h_eq
  have h_len := congrArg List.length h_eq
  unfold splitDrvConsumeUsedBytes at h_len
  have h_toNat : (UInt32.ofNat reportedUsedLen).toNat = reportedUsedLen := by
    rw [UInt32.toNat_ofNat']
    unfold U32_MOD at h_u32
    exact Nat.mod_eq_of_lt h_u32
  rw [List.length_take, h_toNat] at h_len
  omega

/-! ## 3. Bidirectional (`↔`) `execDeviceConsumer` Characterization (§2.7.4.1, §2.7.8.2) -/

/-- **Bidirectional Completeness & Exactness of `execDeviceConsumer` (`.completed`)**:
    `execDeviceConsumer` returns `.completed st' mem' usedLen allocBytes` if and only if all four
    resource/bounds guards hold, updating `mem'` via `writeConsumerStream`, reporting exact
    `usedLen = out.respBytes.length` (`ConsumerUsedLenSound`), and charging exact
    `allocBytes = max readCap out.requestedAlloc`. -/
@[oasis "split.framing.representation_independence" refinement]
theorem T_execDeviceConsumer_completed_iff {σ : Type}
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem)
    (readable writable : List GuestRange)
    (st' : σ) (mem' : ByteMem) (usedLen allocBytes : Nat) :
    execDeviceConsumer c st mem readable writable = .completed st' mem' usedLen allocBytes ↔
      let readCap := totalRangeBytes readable
      let writeCap := totalRangeBytes writable
      let out := c.handle st (readByteStream mem readable) writeCap
      readCap ≤ c.maxAllocBudget ∧
      out.requestedAlloc ≤ c.maxAllocBudget ∧
      out.respBytes.length ≤ writeCap ∧
      out.respBytes.length < U32_MOD ∧
      st' = out.nextState ∧
      mem' = writeConsumerStream mem writable out.respBytes ∧
      usedLen = out.respBytes.length ∧
      allocBytes = max readCap out.requestedAlloc := by
  dsimp only []
  unfold execDeviceConsumer
  dsimp only []
  by_cases h_pre : totalRangeBytes readable > c.maxAllocBudget
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h_pre)]
    constructor
    · intro h; cases h
    · intro h; omega
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h_pre)]
    generalize c.handle st (readByteStream mem readable) (totalRangeBytes writable) = out
    by_cases h_post :
        (decide (max (totalRangeBytes readable) out.requestedAlloc > c.maxAllocBudget) ||
         decide (out.respBytes.length > totalRangeBytes writable) ||
         decide (out.respBytes.length ≥ U32_MOD)) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h_post)]
      simp only [Bool.or_eq_true, decide_eq_true_eq] at h_post
      constructor
      · intro h; cases h
      · rintro ⟨_, h_req, h_w, h_u32, _⟩
        have h_tot : max (totalRangeBytes readable) out.requestedAlloc ≤ c.maxAllocBudget :=
          Nat.max_le.mpr ⟨by omega, h_req⟩
        rcases h_post with (h1 | h2) | h3 <;> omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h_post)]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h_post
      have h_max := Nat.max_le.mp (Nat.le_of_not_gt h_post.1.1)
      constructor
      · intro h
        injection h with hs hm hu ha
        exact ⟨h_max.1, h_max.2, by omega, by omega, hs.symm, hm.symm, hu.symm, ha.symm⟩
      · rintro ⟨_, _, _, _, rfl, rfl, rfl, rfl⟩
        rfl

/-- Every `.completed` outcome of `execDeviceConsumer` satisfies `ConsumerUsedLenSound`. -/
theorem execDeviceConsumer_completed_sound {σ : Type}
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem)
    (readable writable : List GuestRange)
    {st' : σ} {mem' : ByteMem} {usedLen allocBytes : Nat}
    (h : execDeviceConsumer c st mem readable writable = .completed st' mem' usedLen allocBytes) :
    let out := c.handle st (readByteStream mem readable) (totalRangeBytes writable)
    ConsumerUsedLenSound writable out.respBytes usedLen := by
  have h_iff := (T_execDeviceConsumer_completed_iff c st mem readable writable st' mem' usedLen allocBytes).mp h
  dsimp only [] at h_iff ⊢
  exact ⟨h_iff.2.2.2.2.2.2.1, h_iff.2.2.1, h_iff.2.2.2.1⟩

/-- **Pre-Allocation Gate Exactness**: when `totalRangeBytes readable > c.maxAllocBudget`,
    `execDeviceConsumer` rejects prior to buffer materialization with `allocBytes = 0`. -/
@[oasis "split.framing.representation_independence" refinement]
theorem execDeviceConsumer_pre_read_reject_exact {σ : Type}
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem)
    (readable writable : List GuestRange)
    (h_over : totalRangeBytes readable > c.maxAllocBudget) :
    execDeviceConsumer c st mem readable writable = .rejectedOverBudget st mem 0 0 := by
  unfold execDeviceConsumer
  dsimp only []
  rw [ite_eq_left_of_eq_true _ _ (eq_true h_over)]

/-! ## 4. Worker Progress, Closed-Loop Roundtrip, & Active Memory Confinement -/

/-- **Universal Split Consumer Worker Progress & Over-Budget Non-Leak Theorem (§2.7.6.1, §2.7.8.2)**:
    Across all 16-bit indices (including `65535 → 0` wraparound where `splitHasPendingAvail = true`),
    whenever `w.dev.inFlight = []` and `stepSplitDevice ... .popAvail` pops `req` (with valid
    `checkUsedNotify` flags yielding `.notified sent`):
    - `stepSplitConsumerWorker` deterministically returns `.requestCompleted elem rejected sent allocBytes`
      (never idling, dropping, or leaking `req`), advances `nextUsed = dev1.nextUsed + 1`, and clears `inFlight = []`.
    - When `execDeviceConsumer` succeeds (`.completed`), `rejected = false`, `elem.len.toNat = respBytes.length`,
      and under `(flatRanges req.writable).Nodup`, `splitDrvConsumeUsedBytes` recovers `respBytes` byte-for-byte.
    - When `execDeviceConsumer` rejects over-budget, `rejected = true`, `elem.len = 0`, `w'.mem = w.mem`,
      `w'.devModelState = w.devModelState`, and `w'.dev.needsReset = false`. -/
@[oasis "split.used.len_and_write_bounds" refinement,
  oasis "split.avail.monotonic_idx" refinement]
theorem T_split_worker_progress_and_roundtrip {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : SplitConsumerWorkerState σ)
    (ring1 : SplitSharedRing) (dev1 : SplitDevState) (req : SplitInFlightReq)
    (h_active : w.dev.needsReset = false)
    (h_empty : w.dev.inFlight = [])
    (h_pend : splitHasPendingAvail w.ring.availIdx w.dev.nextAvail = true)
    (h_pop : stepSplitDevice pol ram w.ring w.dev .popAvail = (ring1, dev1, .popped req))
    (h_flags : pol.checkDriverEventParams = false ∨ splitDevCheckAvailFlagsOk ring1.availFlags = true) :
    let execOut := execDeviceConsumer c w.devModelState w.mem req.readable req.writable
    let (st', mem', usedLen, allocBytes) := execOut.tuple
    let (w', stepOut) := stepSplitConsumerWorker pol ram c w
    ∃ (elem : UsedElem) (sent : Bool),
      stepOut = .requestCompleted elem execOut.isRejected sent allocBytes ∧
      elem.id.toNat = req.headIdx.toNat ∧
      elem.len.toNat = usedLen ∧
      w'.mem = mem' ∧
      w'.devModelState = st' ∧
      w'.lastAlloc = allocBytes ∧
      w'.dev.inFlight = [] ∧
      w'.dev.needsReset = false ∧
      w'.dev.nextUsed = dev1.nextUsed + 1 ∧
      (execOut.isRejected = true →
        usedLen = 0 ∧ mem' = w.mem ∧ st' = w.devModelState) ∧
      (execOut.isRejected = false →
        (flatRanges req.writable).Nodup →
        let out := c.handle w.devModelState (readByteStream w.mem req.readable) (totalRangeBytes req.writable)
        splitDrvConsumeUsedBytes elem (readByteStream w'.mem req.writable) = out.respBytes) := by
  have h_pop_spec := stepSplitDevice_popAvail_from_empty pol ram w.ring w.dev h_empty
  rw [h_pop] at h_pop_spec
  dsimp only [] at h_pop_spec
  rcases h_pop_spec with ⟨_, ⟨req', h_eq_p, h_nr1, h_inf1, h_cap1⟩ | ⟨h_not_p, _⟩⟩
  · injection h_eq_p with h_req_eq
    subst h_req_eq
    dsimp only []
    have h_exec := execDeviceConsumer_bounds_and_frame c w.devModelState w.mem req.readable req.writable
    rcases h_tup : (execDeviceConsumer c w.devModelState w.mem req.readable req.writable).tuple with
      ⟨st', mem', usedLen, allocBytes⟩
    rw [h_tup] at h_exec
    dsimp only [] at h_exec
    have ⟨_, h_ulen_cap, h_ulen_u32, _⟩ := h_exec
    have h_not_gt : ¬ (usedLen > req.writableCap) := by omega
    have h_not_ge : ¬ (usedLen ≥ U32_MOD) := by omega
    let elem : UsedElem := { id := UInt32.ofNat req.headIdx.toNat, len := UInt32.ofNat usedLen }
    have h_id_lt : req.headIdx.toNat < 4294967296 := by
      have : req.headIdx.toNat < 65536 := req.headIdx.toNat_lt
      omega
    have h_len_lt : usedLen < 4294967296 := by
      unfold U32_MOD at h_ulen_u32
      exact h_ulen_u32
    have h_elem_id : elem.id.toNat = req.headIdx.toNat := by
      simp only [elem, UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt h_id_lt
    have h_elem_len : elem.len.toNat = usedLen := by
      simp only [elem, UInt32.toNat_ofNat']
      exact Nat.mod_eq_of_lt h_len_lt
    let usedSlot := if dev1.cfg.size == 0 then 0 else dev1.nextUsed.toNat % dev1.cfg.size
    let dev2_expected : SplitDevState := {
      dev1 with
      nextUsed            := dev1.nextUsed + 1
      completedSinceCheck := dev1.completedSinceCheck + 1
      inFlight            := []
      usedRing            := (dev1.nextUsed.toNat % dev1.cfg.size, elem) ::
                               dev1.usedRing.filter (fun p => p.1 != dev1.nextUsed.toNat % dev1.cfg.size)
    }
    let ring2_expected : SplitSharedRing := {
      ring1 with
      usedRing := ring1.usedRing.set usedSlot elem
      usedIdx  := dev2_expected.nextUsed
    }
    have h_comp : stepSplitDevice pol ram ring1 dev1 (.completeUsed req.headIdx usedLen) =
        (ring2_expected, dev2_expected, .completed elem true) := by
      unfold stepSplitDevice stepSplitDeviceWithCommitEvents stepSplitQueue
      simp [h_nr1, h_inf1, h_not_gt, h_not_ge, elem, usedSlot, dev2_expected, ring2_expected,
        Strong.applySplitUsedCommit_emitSplitUsedCommit_eq]
    have h_bad_fl : (pol.checkDriverEventParams && !splitDevCheckAvailFlagsOk ring2_expected.availFlags) = false := by
      dsimp only [ring2_expected]
      rcases h_flags with h_off | h_ok
      · simp [h_off]
      · simp [h_ok]
    let sent := splitStatefulShouldNotify dev2_expected ring2_expected.availFlags ring2_expected.usedEvent
    let dev3_expected : SplitDevState := {
      dev2_expected with
      lastCheckedUsed     := dev2_expected.nextUsed
      completedSinceCheck := 0
    }
    have h_notif : stepSplitDevice pol ram ring2_expected dev2_expected .checkUsedNotify =
        (ring2_expected, dev3_expected, .notified sent) := by
      unfold stepSplitDevice stepSplitDeviceWithCommitEvents stepSplitQueue
      have h_nr2 : dev2_expected.needsReset = false := h_nr1
      simp [h_nr2, h_bad_fl, sent, dev3_expected]
    unfold stepSplitConsumerWorker
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h_active])),
        ite_eq_right_of_eq_false _ _ (eq_false (by simp [h_pend]))]
    dsimp only []
    rw [h_pop]
    dsimp only []
    rw [h_tup]
    dsimp only []
    rw [h_comp]
    dsimp only []
    rw [h_notif]
    dsimp only []
    refine ⟨elem, sent, rfl, h_elem_id, h_elem_len, rfl, rfl, rfl, rfl, h_nr1, rfl, ?_, ?_⟩
    · intro h_rej
      unfold execDeviceConsumer at h_tup h_rej
      dsimp only [] at h_tup h_rej
      split at h_tup
      · cases h_tup
        exact ⟨rfl, rfl, rfl⟩
      · split at h_tup
        · cases h_tup
          exact ⟨rfl, rfl, rfl⟩
        · rename_i h1 h2
          rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
              ite_eq_right_of_eq_false _ _ (eq_false h2)] at h_rej
          cases h_rej
    · intro h_not_rej h_nodup
      rcases h_ex : execDeviceConsumer c w.devModelState w.mem req.readable req.writable with
        ⟨s1, m1, u1, a1⟩ | ⟨s1, m1, u1, a1⟩
      · rw [h_ex] at h_tup
        cases h_tup
        have h_iff := (T_execDeviceConsumer_completed_iff c w.devModelState w.mem
          req.readable req.writable st' mem' usedLen allocBytes).mp h_ex
        dsimp only [] at h_iff ⊢
        have ⟨_, _, h_w_cap, _, _, h_m1, h_u1, _⟩ := h_iff
        subst h_m1 h_u1
        have h_flat_len :
            (c.handle w.devModelState (readByteStream w.mem req.readable)
              (totalRangeBytes req.writable)).respBytes.length ≤ (flatRanges req.writable).length := by
          rw [flatRanges_length]
          exact h_w_cap
        unfold splitDrvConsumeUsedBytes readByteStream writeConsumerStream
        rw [h_elem_len, writeConsumerBytes_eq_writeBytes]
        exact Strong.writeBytes_read_prefix_of_nodup w.mem (flatRanges req.writable) _ h_nodup h_flat_len
      · rw [h_ex] at h_not_rej
        cases h_not_rej
  · exact False.elim (h_not_p req rfl)

/-- **Universal Packed Consumer Worker Progress & Wrap-Flip Roundtrip Theorem (§2.8.4, §2.8.12)**:
    Across arbitrary Packed ring positions (including `availCursor` / `usedCursor` wraparound flipping
    `wrapCounter`), whenever `w.dev.inFlight = []`, `stepPackedDevice ... .popAvail` pops `req`,
    and `checkUsedNotify` returns `.notified sent`, `stepPackedConsumerWorker` completes `req` at
    `dev1.usedCursor`, advances `usedCursor` via `advance`, and enables exact driver recovery via
    `packedDrvConsumeUsedDesc`. -/
@[oasis "packed.ring.processing_and_completion_order" refinement]
theorem T_packed_worker_progress_and_wrap_flip {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : PackedConsumerWorkerState σ)
    (ring1 : PackedSharedRing) (dev1 : PackedDevState) (req : PackedInFlightReq)
    (h_active : w.dev.needsReset = false)
    (h_empty : w.dev.inFlight = [])
    (h_pop : stepPackedDevice pol ram w.ring w.dev .popAvail = (ring1, dev1, .popped req))
    (h_slot : dev1.usedCursor.index < ring1.descRing.length)
    (h_ev : pol.checkDriverEventParams = false ∨
      packedDevCheckEventParamsOk dev1.cfg.features dev1.cfg.size ring1.driverEventMode ring1.driverEventOff = true) :
    let execOut := execDeviceConsumer c w.devModelState w.mem req.readable req.writable
    let (st', mem', usedLen, allocBytes) := execOut.tuple
    let (w', stepOut) := stepPackedConsumerWorker pol ram c w
    ∃ (sent : Bool) (usedDesc : PackedDesc),
      stepOut = .requestCompleted req.bufferId usedLen execOut.isRejected sent allocBytes ∧
      w'.mem = mem' ∧
      w'.devModelState = st' ∧
      w'.lastAlloc = allocBytes ∧
      w'.dev.inFlight = [] ∧
      w'.dev.needsReset = false ∧
      w'.dev.usedCursor = dev1.usedCursor.advance dev1.cfg.size req.slotCount ∧
      w'.ring.descRing[dev1.usedCursor.index]? = some usedDesc ∧
      packedDrvConsumeUsedDesc dev1.usedCursor.wrapCounter usedDesc = some (req.bufferId, usedLen) ∧
      (execOut.isRejected = true →
        usedLen = 0 ∧ mem' = w.mem ∧ st' = w.devModelState) := by
  have _ := h_active
  have h_pop_spec := stepPackedDevice_popAvail_from_empty pol ram w.ring w.dev h_empty
  rw [h_pop] at h_pop_spec
  dsimp only [] at h_pop_spec
  rcases h_pop_spec with ⟨_, ⟨req', h_eq_p, h_nr1, h_inf1, h_cap1⟩ | ⟨h_not_p, _⟩⟩
  · injection h_eq_p with h_req_eq
    subst h_req_eq
    dsimp only []
    have h_exec := execDeviceConsumer_bounds_and_frame c w.devModelState w.mem req.readable req.writable
    rcases h_tup : (execDeviceConsumer c w.devModelState w.mem req.readable req.writable).tuple with
      ⟨st', mem', usedLen, allocBytes⟩
    rw [h_tup] at h_exec
    dsimp only [] at h_exec
    have ⟨_, h_ulen_cap, h_ulen_u32, _⟩ := h_exec
    have h_not_gt : ¬ (usedLen > req.writableCap) := by omega
    have h_not_ge : ¬ (usedLen ≥ U32_MOD) := by omega
    let usedAt := dev1.usedCursor
    let nextUsed := dev1.usedCursor.advance dev1.cfg.size req.slotCount
    let releasedSlots := packedChainSlots dev1.cfg.size dev1.usedCursor.index req.slotCount
    let dev2_expected : PackedDevState := {
      dev1 with
      usedCursor          := nextUsed
      completedSinceCheck := dev1.completedSinceCheck + req.slotCount
      inFlight            := []
      deviceOwnedSlots    := dev1.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
    }
    let writeFlag := if usedLen > 0 then VIRTQ_DESC_F_WRITE else 0
    let usedDesc : PackedDesc := {
      addr  := 0
      len   := usedLen
      id    := req.bufferId
      flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
    }
    let ring2_expected : PackedSharedRing := {
      ring1 with
      descRing := ring1.descRing.set usedAt.index usedDesc
    }
    have h_comp : stepPackedDevice pol ram ring1 dev1 (.completeUsed req.bufferId usedLen) =
        (ring2_expected, dev2_expected, .completed req.bufferId usedLen usedAt) := by
      unfold stepPackedDevice stepPackedQueue
      simp [h_nr1, h_inf1, h_not_gt, h_not_ge, usedAt, nextUsed, releasedSlots, dev2_expected,
            writeFlag, usedDesc, ring2_expected]
    have h_bad_ev :
        (pol.checkDriverEventParams &&
          !packedDevCheckEventParamsOk dev2_expected.cfg.features dev2_expected.cfg.size
            ring2_expected.driverEventMode ring2_expected.driverEventOff) = false := by
      dsimp only [dev2_expected, ring2_expected]
      rcases h_ev with h_off | h_ok
      · simp [h_off]
      · simp [h_ok]
    let sent := packedStatefulShouldNotify dev2_expected ring2_expected.driverEventMode ring2_expected.driverEventOff
    let dev3_expected : PackedDevState := {
      dev2_expected with
      lastCheckedUsed     := dev2_expected.usedCursor
      completedSinceCheck := 0
    }
    have h_notif : stepPackedDevice pol ram ring2_expected dev2_expected .checkUsedNotify =
        (ring2_expected, dev3_expected, .notified sent) := by
      unfold stepPackedDevice stepPackedQueue
      have h_nr2 : dev2_expected.needsReset = false := h_nr1
      simp [h_nr2, h_bad_ev, sent, dev3_expected]
    have h_bits :=
      Strong.packedEncodeUsedFlags_bits_and_write req.bufferId usedLen usedAt.wrapCounter
    unfold stepPackedConsumerWorker
    dsimp only []
    rw [h_pop]
    dsimp only []
    rw [h_tup]
    dsimp only []
    rw [h_comp]
    dsimp only []
    rw [h_notif]
    dsimp only []
    refine ⟨sent, usedDesc, rfl, rfl, rfl, rfl, rfl, h_nr1, rfl, List.getElem?_set_self h_slot,
            h_bits.2.2.2, ?_⟩
    intro h_rej
    unfold execDeviceConsumer at h_tup h_rej
    dsimp only [] at h_tup h_rej
    split at h_tup
    · cases h_tup
      exact ⟨rfl, rfl, rfl⟩
    · split at h_tup
      · cases h_tup
        exact ⟨rfl, rfl, rfl⟩
      · rename_i h1 h2
        rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
            ite_eq_right_of_eq_false _ _ (eq_false h2)] at h_rej
        cases h_rej
  · exact False.elim (h_not_p req rfl)

/-- **Active Worker Spatial Memory Confinement (Split)**:
    Even while active (`needsReset = false`), a Split consumer worker turn modifies guest `ByteMem`
    ONLY within `flatRanges req.writable` of a freshly popped chain `req`, and leaves `w.mem`
    completely untouched on every idle, halted, or faulted turn. -/
@[oasis "split.used.len_and_write_bounds" refinement]
theorem stepSplitConsumerWorker_active_mem_confined {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : SplitConsumerWorkerState σ) :
    let (w', _) := stepSplitConsumerWorker pol ram c w
    match (stepSplitDevice pol ram w.ring w.dev .popAvail).2.2 with
    | .popped req => ∀ a, a ∉ flatRanges req.writable → w'.mem a = w.mem a
    | _           => w'.mem = w.mem := by
  by_cases h_nr : w.dev.needsReset = true
  · unfold stepSplitConsumerWorker
    rw [ite_eq_left_of_eq_true _ _ (eq_true h_nr),
        stepSplitDevice_popAvail_needsReset_absorbing pol ram w.ring w.dev h_nr]
  · unfold stepSplitConsumerWorker
    rw [ite_eq_right_of_eq_false _ _ (eq_false h_nr)]
    by_cases h_np : (!splitHasPendingAvail w.ring.availIdx w.dev.nextAvail) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h_np)]
      have h_nr_f : w.dev.needsReset = false := Bool.eq_false_iff.mpr h_nr
      have h_pend0 : mod16Sub w.ring.availIdx.toNat w.dev.nextAvail.toNat = 0 := by
        simp only [Bool.not_eq_true'] at h_np
        unfold splitHasPendingAvail at h_np
        have h_eq : w.ring.availIdx = w.dev.nextAvail := by
          simpa [bne_iff_ne] using h_np
        rw [h_eq]
        unfold mod16Sub U16_MOD
        omega
      have h_sp : (stepSplitDevice pol ram w.ring w.dev .popAvail).2.2 = .spuriousKick := by
        unfold stepSplitDevice stepSplitDeviceWithCommitEvents
        rw [ite_eq_left_of_eq_true _ _ (eq_true (beq_iff_eq.mpr h_pend0))]
        dsimp only []
        unfold stepSplitQueue
        simp [h_nr_f, h_pend0]
      rw [h_sp]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h_np)]
      rcases h_pop : stepSplitDevice pol ram w.ring w.dev .popAvail with ⟨ring1, dev1, popOut⟩
      dsimp only []
      cases popOut with
      | popped req =>
        dsimp only []
        have h_frame := (execDeviceConsumer_bounds_and_frame c w.devModelState w.mem req.readable req.writable).2.2.2
        rcases h_tup : (execDeviceConsumer c w.devModelState w.mem req.readable req.writable).tuple with
          ⟨st', mem', usedLen, allocBytes⟩
        rw [h_tup] at h_frame
        dsimp only [] at h_frame ⊢
        rcases stepSplitDevice pol ram ring1 dev1 (.completeUsed req.headIdx usedLen) with ⟨ring2, dev2, compOut⟩
        cases compOut with
        | completed elem flag =>
          dsimp only []
          rcases stepSplitDevice pol ram ring2 dev2 .checkUsedNotify with ⟨ring3, dev3, notifOut⟩
          cases notifOut <;> exact h_frame
        | faultTriggered _ => intro _ _; rfl
        | _ => intro _ _; rfl
      | haltedNeedsReset => rfl
      | spuriousKick => rfl
      | faultTriggered _ => rfl
      | completed _ _ => rfl
      | notified _ => rfl
      | eventIdxUpdated => rfl
      | resetDone => rfl

/-- **Active Worker Spatial Memory Confinement (Packed)**:
    A Packed consumer worker turn modifies guest `ByteMem` ONLY within `flatRanges req.writable`
    of a freshly popped chain `req`, and preserves `w.mem` identically on all other outcomes. -/
@[oasis "packed.ring.processing_and_completion_order" refinement]
theorem stepPackedConsumerWorker_active_mem_confined {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : PackedConsumerWorkerState σ) :
    let (w', _) := stepPackedConsumerWorker pol ram c w
    match (stepPackedDevice pol ram w.ring w.dev .popAvail).2.2 with
    | .popped req => ∀ a, a ∉ flatRanges req.writable → w'.mem a = w.mem a
    | _           => w'.mem = w.mem := by
  unfold stepPackedConsumerWorker
  rcases h_pop : stepPackedDevice pol ram w.ring w.dev .popAvail with ⟨ring1, dev1, popOut⟩
  dsimp only []
  cases popOut with
  | popped req =>
    dsimp only []
    have h_frame := (execDeviceConsumer_bounds_and_frame c w.devModelState w.mem req.readable req.writable).2.2.2
    rcases h_tup : (execDeviceConsumer c w.devModelState w.mem req.readable req.writable).tuple with
      ⟨st', mem', usedLen, allocBytes⟩
    rw [h_tup] at h_frame
    dsimp only [] at h_frame ⊢
    rcases stepPackedDevice pol ram ring1 dev1 (.completeUsed req.bufferId usedLen) with ⟨ring2, dev2, compOut⟩
    cases compOut with
    | completed bid written uAt =>
      dsimp only []
      rcases stepPackedDevice pol ram ring2 dev2 .checkUsedNotify with ⟨ring3, dev3, notifOut⟩
      cases notifOut <;> exact h_frame
    | faultTriggered _ => intro _ _; rfl
    | _ => intro _ _; rfl
  | haltedNeedsReset => rfl
  | spuriousKick => rfl
  | noAvail => rfl
  | faultTriggered _ => rfl
  | completed _ _ _ => rfl
  | notified _ => rfl
  | resetDone => rfl

/-! ## 5. Multi-Step `WorkerTrace` State-Machine Invariants (§2.7.9, §2.8.8, §2.8.12, §2.8.16) -/

/-- **Packed `POP → UNPOP` Exact Cursor & In-Flight Rewind (§2.8.12)**:
    When `st.broken = false`, `st.readyInOrder = []`, `0 < sl ≤ sz`, `packedWorkerActiveSlots st + sl ≤ sz`,
    and `bid` is not already in `st.inFlight`, executing `.pop bid sl` followed by `.unpop`
    restores `availCur = st.availCur` and `inFlight = st.inFlight` identically while accounting
    `poppedSlots = st.poppedSlots + sl` and `unpoppedSlots = st.unpoppedSlots + sl`. -/
@[oasis "packed.ring.processing_and_completion_order" refinement]
theorem stepPackedWorkerTrace_pop_then_unpop_inverse
    (sz : Nat) (inOrd : Bool) (st : PackedWorkerSimState) (bid sl : Nat)
    (h_ok : st.broken = false)
    (h_rdy : st.readyInOrder = [])
    (h_sl_pos : 0 < sl) (h_sl_le : sl ≤ sz)
    (h_cap : packedWorkerActiveSlots st + sl ≤ sz)
    (h_fresh : (st.inFlight.any (fun (b, _, _) => b == bid)) = false) :
    let (st1, _) := stepPackedWorkerTrace sz inOrd st (.pop bid sl)
    let (st2, _) := stepPackedWorkerTrace sz inOrd st1 .unpop
    st2.availCur = st.availCur ∧
    st2.usedCur = st.usedCur ∧
    st2.inFlight = st.inFlight ∧
    st2.broken = false ∧
    st2.poppedSlots = st.poppedSlots + sl ∧
    st2.unpoppedSlots = st.unpoppedSlots + sl := by
  have h1 : (sl == 0) = false := beq_false_of_ne (by omega)
  have h2 : decide (sl > sz) = false := decide_eq_false (by omega)
  have h3 : decide (packedWorkerActiveSlots st + sl > sz) = false := decide_eq_false (by omega)
  unfold stepPackedWorkerTrace
  simp [h_ok, h_rdy, h1, h2, h3, h_fresh]

/-- **Packed `NOTIFY_DATA` Offset & Wrap Reachability Characterization (§2.8.16)**:
    On an unbroken `PackedWorkerSimState`, `.notifyData raw16` keeps `broken = false` if and only if
    `(raw16 &&& 0x7FFF) < sz` AND `packedKickPayloadReachable sz st.usedCur (raw16 &&& 0x7FFF) (((raw16 >>> 15) &&& 1) == 1) = true`. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" refinement]
theorem stepPackedWorkerTrace_notifyData_ok_iff
    (sz : Nat) (inOrd : Bool) (st : PackedWorkerSimState) (raw16 : Nat)
    (h_ok : st.broken = false) :
    (stepPackedWorkerTrace sz inOrd st (.notifyData raw16)).1.broken = false ↔
      (raw16 &&& 0x7FFF) < sz ∧
      packedKickPayloadReachable sz st.usedCur (raw16 &&& 0x7FFF) (((raw16 >>> 15) &&& 1) == 1) = true := by
  unfold stepPackedWorkerTrace
  dsimp only []
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [h_ok]))]
  by_cases h_oob : (raw16 &&& 0x7FFF) ≥ sz
  · simp [h_oob]; omega
  · have h_lt : (raw16 &&& 0x7FFF) < sz := by omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false h_oob)]
    cases h_reach : packedKickPayloadReachable sz st.usedCur (raw16 &&& 0x7FFF) (((raw16 >>> 15) &&& 1) == 1) <;>
      simp [h_ok, h_lt]

/-- Once `broken = true` is latched on `SplitWorkerSimState` or `PackedWorkerSimState`,
    every subsequent trace step preserves `broken = true`. -/
@[oasis "split.avail.monotonic_idx" refinement,
  oasis "split.used.len_and_write_bounds" refinement]
theorem stepWorkerTrace_broken_absorbing
    (sz : Nat) (inOrd : Bool)
    (sSplit : SplitWorkerSimState) (stepS : SplitWorkerTraceStep)
    (sPacked : PackedWorkerSimState) (stepP : PackedWorkerTraceStep)
    (hS : sSplit.broken = true) (hP : sPacked.broken = true) :
    (stepSplitWorkerTrace sz inOrd sSplit stepS).1.broken = true ∧
    (stepPackedWorkerTrace sz inOrd sPacked stepP).1.broken = true := by
  constructor
  · cases stepS with
    | pending => simp [stepSplitWorkerTrace, hS]
    | pop _ _ => simp [stepSplitWorkerTrace, hS]
    | complete _ _ => simp [stepSplitWorkerTrace, hS]
    | saveLoad => simp [stepSplitWorkerTrace, hS]
    | batch items =>
      unfold stepSplitWorkerTrace
      dsimp only []
      have h_fold : ∀ (ls : List SplitWorkerBatchItem) (cur : SplitWorkerSimState),
          cur.broken = true → (ls.foldl (stepSplitWorkerBatchItem sz) cur).broken = true := by
        intro ls
        induction ls with
        | nil => intro cur hc; exact hc
        | cons it tl ih =>
          intro cur hc
          simp only [List.foldl_cons, stepSplitWorkerBatchItem, hc, ↓reduceIte]
          exact ih cur hc
      exact h_fold items sSplit hS
  · cases stepP <;> simp [stepPackedWorkerTrace, hP]

/-! ## 6. Single-Violation Negative Witnesses & Closed-Loop Worker Positive Witnesses -/

/-- Negative Witness (§2.7.5.1, §2.8.15): writing into a read-only descriptor is rejected. -/
@[oasis "split.desc.no_write_readable" witness,
  oasis "packed.desc.no_write_readable" witness]
theorem neg_consumer_write_into_readonly_rejected :
    let readable : List GuestRange := [⟨0x10000, 8⟩]
    let writable : List GuestRange := [⟨0x20000, 8⟩]
    consumerMemOpCheck readable writable (.writeRange ⟨0x10000, 4⟩ [1, 2, 3, 4]) = false := by
  decide

/-- Negative Witness (§2.7.5.1): writing past declared `[addr, addr + len)` writable bounds is rejected. -/
@[oasis "split.desc.no_write_readable" witness]
theorem neg_consumer_write_past_declared_len_rejected :
    let readable : List GuestRange := [⟨0x10000, 8⟩]
    let writable : List GuestRange := [⟨0x20000, 4⟩]
    consumerMemOpCheck readable writable (.writeRange ⟨0x20000, 8⟩ [1, 2, 3, 4, 5, 6, 7, 8]) = false := by
  decide

/-- Negative Witness (§2.7.5.1, §2.8.15): `writeRange` with `payload.length ≠ r.len` is rejected
    for both short (`2 < 4`) and overlong (`5 > 4`) payloads. -/
@[oasis "split.desc.no_write_readable" witness,
  oasis "packed.desc.no_write_readable" witness]
theorem neg_consumer_write_payload_len_mismatch_rejected :
    let readable : List GuestRange := [⟨0x10000, 8⟩]
    let writable : List GuestRange := [⟨0x20000, 8⟩]
    consumerMemOpCheck readable writable (.writeRange ⟨0x20000, 4⟩ [1, 2]) = false ∧
    consumerMemOpCheck readable writable (.writeRange ⟨0x20000, 4⟩ [1, 2, 3, 4, 5]) = false := by
  decide

/-- Negative Witness (§2.7.5.1, §2.8.15): page-discarding past declared writable bounds is rejected. -/
@[oasis "split.desc.no_write_readable" witness,
  oasis "packed.desc.no_write_readable" witness]
theorem neg_consumer_discard_past_declared_len_rejected :
    let readable : List GuestRange := [⟨0x10000, 8⟩]
    let writable : List GuestRange := [⟨0x20000, 4⟩]
    consumerMemOpCheck readable writable (.discardRange ⟨0x20000, 8⟩) = false := by
  decide

/-- Negative Witness (§2.7.5.1, §2.8.15): reading from a write-only descriptor is rejected. -/
@[oasis "split.desc.no_write_readable" witness,
  oasis "packed.desc.no_write_readable" witness]
theorem neg_consumer_read_from_writeonly_rejected :
    let readable : List GuestRange := [⟨0x10000, 8⟩]
    let writable : List GuestRange := [⟨0x20000, 8⟩]
    consumerMemOpCheck readable writable (.readRange ⟨0x20000, 4⟩) = false := by
  decide

/-- Negative Witness (§2.7.8.2): exact-match `reportedUsedLen = payloadLen = 9` exceeding an 8-byte
    writable descriptor capacity is rejected (`within_writable` single violation). -/
@[oasis "split.used.len_and_write_bounds" witness]
theorem neg_consumer_used_len_exceeds_writable_rejected :
    consumerUsedLenCheck [⟨0x20000, 8⟩] 9 9 = false := by
  decide

/-- Negative Witness (§2.7.8.2): exact-match `reportedUsedLen = payloadLen = 2^32` (`U32_MOD`)
    within a `2^32 + 16`-byte writable capacity is rejected (`fits_u32` single violation). -/
@[oasis "split.used.len_and_write_bounds" witness]
theorem neg_consumer_used_len_u32_overflow_rejected :
    consumerUsedLenCheck [⟨0x20000, U32_MOD + 16⟩] U32_MOD U32_MOD = false := by
  decide

/-- Negative Witness (§2.7.6.1, §2.7.8.2): Split worker trace rejects `availIdx` jump (`delta > sz`),
    duplicate `bufferId` (both in `inFlight` and buffered in `readyInOrder`), active-slot capacity
    overflow (`splitWorkerActiveSlots + sl > sz`), 32-bit `used.len` overflow (`uLen ≥ U32_MOD`),
    unknown completion ID, and `batch [.rejFault]`, while holding out-of-order completions buffered
    when `inOrder = true`. -/
@[oasis "split.used.len_and_write_bounds" witness,
  oasis "split.avail.monotonic_idx" witness]
theorem neg_split_worker_trace_violations_rejected :
    let anyAccepted : Bool :=
      let stJump := initSplitWorkerSimState 10 0
      let (stJumpPend, outJumpPend) := stepSplitWorkerTrace 4 false stJump .pending
      let st0 := initSplitWorkerSimState 3 0
      let (st1, _) := stepSplitWorkerTrace 4 true st0 (.pop 10 1)
      let (stDup, outDup) := stepSplitWorkerTrace 4 true st1 (.pop 10 1)
      let (stCap, outCap) := stepSplitWorkerTrace 4 true st1 (.pop 12 4)
      let (stU32, outU32) := stepSplitWorkerTrace 4 true st1 (.complete 10 U32_MOD)
      let (stUnk, outUnk) := stepSplitWorkerTrace 4 true st1 (.complete 99 4)
      let (st2, _) := stepSplitWorkerTrace 4 true st1 (.pop 11 1)
      let (stHold, _) := stepSplitWorkerTrace 4 true st2 (.complete 11 4)
      let (stDupRdy, outDupRdy) := stepSplitWorkerTrace 4 true stHold (.pop 11 1)
      let (stFlush, _) := stepSplitWorkerTrace 4 true stHold (.complete 10 4)
      let (stBatchFault, _) := stepSplitWorkerTrace 4 false st0 (.batch [.rejFault])
      !stJumpPend.broken || (outJumpPend != .pendFault) ||
      !stDup.broken || (outDup != .popFault) ||
      !stCap.broken || (outCap != .popFault) ||
      !stU32.broken || (outU32 != .compFault) ||
      !stUnk.broken || (outUnk != .compUnknown) ||
      (stHold.usedIdx != 0) ||
      !stDupRdy.broken || (outDupRdy != .popFault) ||
      (stFlush.usedIdx != 2) ||
      !stBatchFault.broken || (stBatchFault.usedIdx != 0)
    anyAccepted = false := by
  decide

/-- Negative Witness (§2.8.12, §2.8.16): Packed worker trace rejects OOB & unreachable wrap-bit
    `NOTIFY_DATA`, duplicate `bufferId` (both in `inFlight` and buffered in `readyInOrder`),
    slot-capacity overflow, 32-bit `used.len` overflow (`uLen ≥ U32_MOD`), and `UNPOP` while
    `readyInOrder` holds buffered `IN_ORDER` completions. -/
@[oasis "packed.ring.processing_and_completion_order" witness]
theorem neg_packed_worker_trace_violations_rejected :
    let anyAccepted : Bool :=
      let st0 := initPackedWorkerSimState 0 0 true
      let (stOobNotify, outOobNotify) := stepPackedWorkerTrace 4 false st0 (.notifyData 4)
      let (stBadNotify, outNotify) := stepPackedWorkerTrace 4 false st0 (.notifyData 1)
      let (st1, _) := stepPackedWorkerTrace 4 true st0 (.pop 10 1)
      let (stDup, outDup) := stepPackedWorkerTrace 4 true st1 (.pop 10 1)
      let (stCap, outCap) := stepPackedWorkerTrace 4 true st1 (.pop 12 4)
      let (stU32, outU32) := stepPackedWorkerTrace 4 true st1 (.complete 10 U32_MOD)
      let (st2, _) := stepPackedWorkerTrace 4 true st1 (.pop 11 1)
      let (st3, _) := stepPackedWorkerTrace 4 true st2 (.complete 11 4)
      let (stDupRdy, outDupRdy) := stepPackedWorkerTrace 4 true st3 (.pop 11 1)
      let (stBadUnpop, outUnpop) := stepPackedWorkerTrace 4 true st3 .unpop
      let (stFlush, _) := stepPackedWorkerTrace 4 true st3 (.complete 10 4)
      !stOobNotify.broken || (outOobNotify != .notifyOobReject) ||
      !stBadNotify.broken || (outNotify != .notifyWrapReject) ||
      !stDup.broken || (outDup != .popFault) ||
      !stCap.broken || (outCap != .popFault) ||
      !stU32.broken || (outU32 != .compFault) ||
      (st3.usedCur != { index := 0, wrapCounter := true }) ||
      !stDupRdy.broken || (outDupRdy != .popFault) ||
      !stBadUnpop.broken || (outUnpop != .unpopFault) ||
      (stFlush.usedCur != { index := 2, wrapCounter := true })
    anyAccepted = false := by
  decide

/-- Positive Witness (§2.7.6.1, §2.7.8.2): closed-loop Split Driver → `stepSplitConsumerWorker` →
    Driver execution across the `65535 → 0` 16-bit wraparound boundary:
    1. Request 1 (`65535 → 0`) completes with exact 4-byte response write-back and Driver consumption.
    2. Request 2 (`0 → 1`) exceeds `maxAllocBudget = 16` (`readable = 32B`), yet completes cleanly
       with `usedLen = 0`, `rejectedByConsumer = true`, `inFlight = []`, and `needsReset = false`,
       allowing Request 3 (`1 → 2`) to succeed immediately afterward. -/
@[oasis "split.used.len_and_write_bounds" witness,
  oasis "split.avail.monotonic_idx" witness]
theorem pos_split_consumer_worker_closed_loop_and_overbudget_no_leak :
    let ram : RamLayout := { ranges := [⟨0x0, 0x100000⟩] }
    let cfg : VqConfig := {
      size := 4, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000,
      features := { eventIdx := true }
    }
    let pol := QueuePolicy.oasisStrict
    let c := mkCanonicalEchoConsumer 4 4 16
    let m0 : ByteMem := fun a => UInt8.ofNat ((a + 5) % 256)
    let ring0 : SplitSharedRing := {
      (initSplitSharedRing cfg) with
      availIdx := 65535, usedIdx := 65535, usedEvent := 65535
    }
    let drv0 : SplitDriverState := {
      (initSplitDriverState cfg) with
      availIdxShadow := 65535, lastNotifiedAvail := 65535, lastSeenUsed := 65535
    }
    let dev0 : SplitDevState := {
      (initSplitDevState cfg) with
      nextAvail := 65535, nextUsed := 65535, lastCheckedUsed := 65535
    }
    let ok : Bool :=
      match splitDrvPublishDirectBuffer pol ram ring0 drv0 [⟨0x10000, 4⟩] [⟨0x20000, 4⟩] with
      | none => false
      | some (ring1, drv1, _) =>
        let w0 : SplitConsumerWorkerState Unit := { ring := ring1, dev := dev0, mem := m0, devModelState := () }
        let (w1, out1) := stepSplitConsumerWorker pol ram c w0
        match splitDrvConsumeUsed w1.ring drv1 with
        | none => false
        | some (drv2, elem1, _) =>
          match splitDrvPublishDirectBuffer pol ram w1.ring drv2 [⟨0x11000, 32⟩] [⟨0x21000, 4⟩] with
          | none => false
          | some (ring2, drv3, _) =>
            let (w2, out2) := stepSplitConsumerWorker pol ram c { w1 with ring := ring2 }
            match splitDrvConsumeUsed w2.ring drv3 with
            | none => false
            | some (drv4, elem2, _) =>
              match splitDrvPublishDirectBuffer pol ram w2.ring drv4 [⟨0x12000, 4⟩] [⟨0x22000, 4⟩] with
              | none => false
              | some (ring3, _, _) =>
                let (w3, out3) := stepSplitConsumerWorker pol ram c { w2 with ring := ring3 }
                (ring1.availIdx == 0) &&
                (out1 == .requestCompleted { id := 0, len := 4 } false true 4) &&
                (splitDrvConsumeUsedBytes elem1 (readByteStream w1.mem [⟨0x20000, 4⟩]) ==
                  canonicalConsumerTransform (readByteStream m0 [⟨0x10000, 4⟩]) 4) &&
                (out2 == .requestCompleted { id := 2, len := 0 } true false 0) &&
                (elem2.len == 0) &&
                w2.dev.inFlight.isEmpty &&
                (out3 == .requestCompleted { id := 0, len := 4 } false false 4) &&
                (w3.dev.nextUsed == 2)
    ok = true := by
  decide

/-- Positive Witness (§2.8.4, §2.8.12): closed-loop Packed Driver → `stepPackedConsumerWorker` →
    Driver execution across ring wraparound (`size = 4`, starting at `index = 3, wrap = true`,
    wrapping to `index = 1, wrap = false` on a 2-descriptor chain) plus `stepPackedWorkerTrace`
    `POP` → `UNPOP` → `POP` cursor rewind. -/
@[oasis "packed.ring.processing_and_completion_order" witness]
theorem pos_packed_consumer_worker_closed_loop_wrap_flip :
    let ram : RamLayout := { ranges := [⟨0x0, 0x100000⟩] }
    let cfg : VqConfig := {
      size := 4, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000,
      features := { eventIdx := true, ringPacked := true }
    }
    let pol := QueuePolicy.oasisStrict
    let c := mkCanonicalEchoConsumer 4 3 16
    let m0 : ByteMem := fun a => UInt8.ofNat ((a + 9) % 256)
    let cur3 : PackedIndex := { index := 3, wrapCounter := true }
    let ring0 : PackedSharedRing := { (initPackedSharedRing cfg) with driverEventMode := .Enable }
    let drv0 : PackedDriverState := {
      (initPackedDriverState cfg) with availCursor := cur3, lastNotifiedAvail := cur3, usedCursor := cur3
    }
    let dev0 : PackedDevState := {
      (initPackedDevState cfg) with availCursor := cur3, usedCursor := cur3, lastCheckedUsed := cur3
    }
    let ok : Bool :=
      match packedDrvPublishDirect pol ram ring0 drv0 42 [⟨0x10000, 4⟩] [⟨0x20000, 4⟩] with
      | none => false
      | some (ring1, drv1, _) =>
        let w0 : PackedConsumerWorkerState Unit := { ring := ring1, dev := dev0, mem := m0, devModelState := () }
        let (w1, out1) := stepPackedConsumerWorker pol ram c w0
        match packedDrvConsumeUsed w1.ring drv1 with
        | none => false
        | some (_, bid, uLen, _) =>
          let (trF, notes) := runPackedWorkerTrace 4 false (initPackedWorkerSimState 3 3 true)
            [.pop 42 2, .unpop, .pop 42 2, .complete 42 3]
          (out1 == .requestCompleted 42 3 false true 4) &&
          (w1.dev.usedCursor == { index := 1, wrapCounter := false }) &&
          (bid == 42) &&
          (uLen == 3) &&
          ((readByteStream w1.mem [⟨0x20000, 4⟩]).take 3 ==
            canonicalConsumerTransform (readByteStream m0 [⟨0x10000, 4⟩]) 3) &&
          (trF.usedCur == { index := 1, wrapCounter := false }) &&
          (trF.unpoppedSlots == 2) &&
          (notes.length == 4)
    ok = true := by
  decide

end LeanVirtio
