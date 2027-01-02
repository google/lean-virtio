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
Protocol Completeness & Symmetric Driver ↔ Device Correspondence Theorems
(§2.7 Split & §2.8 Packed):
1. Exact Split used-ring polling biconditional (`splitCoupled_consumeUsed_isSome_iff`) and general
   out-of-order completion-order FIFO reclamation (`splitCoupled_completeById_fifo_consumption`,
   `packedCoupled_completeById_fifo_consumption`).
2. Symmetric Device-side available-buffer drain and Dekker disable-drain-enable-recheck kick
   completeness (`splitCoupled_drainAllAvail_drains_to_empty`,
   `splitCoupled_drainAvailWithRecheck_complete_and_kick`,
   `packedCoupled_drainAllAvail_drains_to_empty`,
   `packedCoupled_drainAvailWithRecheck_complete_and_kick`).
3. `VIRTIO_F_IN_ORDER` multi-buffer batch completion (`b >= 1`), ring-offset alignment, multi-lap
   skipped-slot wrap safety, and prefix-batch reclamation (§2.7.9, §2.8.8).
4. Packed multi-buffer request deferred first-descriptor used-flag atomicity (§2.8.9).
5. End-to-end `GuestByteMem` scatter-gather request/response payload fidelity, framing
   independence (`T3`), and Packed 4-byte `pvirtq_event_suppress` (§2.8.14) byte coupling.
-/

module

public import LeanVirtio.Proofs.Virtqueue.Consumer
import all LeanVirtio.Proofs.Virtqueue.Consumer
public import LeanVirtio.Proofs.Virtqueue.Split.Notification
import all LeanVirtio.Proofs.Virtqueue.Split.Notification
import all LeanVirtio.Proofs.Virtqueue.Split.Indirect
public import LeanVirtio.Proofs.Virtqueue.Packed.Notification
import all LeanVirtio.Proofs.Virtqueue.Packed.Notification
import all LeanVirtio.Proofs.Virtqueue.Packed.Indirect
public import LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
import all LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Split
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Split
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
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
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed

public section

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## 1. Exact Split Polling Biconditional & General Out-of-Order Completion Reclamation -/

/-- Exact evaluation of `splitDrvConsumeUsed` at the head of `wit.completedPairs` in any reachable
    `SplitCoupledInv` state with `totalConsumed < totalCompleted`. -/
@[oasis_helper] theorem splitCoupled_consumeUsed_head_of_witness
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {wit : SplitCoupledWitness pol ram w}
    {req0 : SplitDrvActiveReq} {elem0 : UsedElem}
    {restComp : List (SplitDrvActiveReq × UsedElem)}
    (hinv : SplitCoupledInv pol ram w)
    (hcp : wit.completedPairs = (req0, elem0) :: restComp) :
    splitDrvConsumeUsed w.ring w.drv =
      some ({ w.drv with
              lastSeenUsed := w.drv.lastSeenUsed + 1
              freeSlots    := w.drv.freeSlots ++ req0.slots
              activeReqs   := w.drv.activeReqs.erase req0 }, elem0, req0) := by
  have ⟨_, hsz_max⟩ := splitWF_size_bounds hinv.wf
  have hc_lt_u : w.totalConsumed < w.totalCompleted := by
    have hl := wit.comp_len
    rw [hcp, List.length_cons] at hl
    omega
  have hc0 := wit.completed_ok 0 (by rw [hcp]; simp)
  simp only [hcp, List.getElem_cons_zero, Nat.add_zero] at hc0
  have hpend_eq : (w.ring.usedIdx - w.drv.lastSeenUsed).toNat =
      w.totalCompleted - w.totalConsumed := by
    rw [hinv.ring_used_eq, hinv.drv_used_eq]
    exact mod16Sub_ofNat_eq_sub hinv.c_le_u
      (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap; omega)
  have hslot_eq : w.drv.lastSeenUsed.toNat % w.drv.cfg.size =
      w.totalConsumed % w.dev.cfg.size := by
    rw [hinv.cfg_eq, hinv.drv_used_eq]
    simp only [BitVec.toNat_ofNat]
    exact splitWF_free_running_idx hinv.wf _
  have hreq0_act : req0 ∈ w.drv.activeReqs := (wit.active_mem req0).mpr (by rw [hcp]; simp)
  obtain ⟨hin, _, hsbnd, _⟩ := wit.heads_ok req0 hreq0_act
  have hlt := hsbnd _ hin
  have helem0_id : elem0.id.toNat = req0.headIdx.toNat := by
    rw [hc0.2.1]
    simp; omega
  have hfind := find?_key_eq_some_of_mem (fun r => r.headIdx.toNat) wit.active_nodup hreq0_act
  unfold splitDrvConsumeUsed
  have hcond_f : (w.drv.cfg.size == 0 ||
      (w.ring.usedIdx - w.drv.lastSeenUsed).toNat == 0) = false := by
    rw [hinv.cfg_eq, hpend_eq]
    simp
    omega
  rw [ite_eq_right (by rw [hcond_f]; decide)]
  dsimp only
  rw [hslot_eq, hc0.1]
  dsimp only
  rw [helem0_id, hfind]

/-- **Exact Split Used-Ring Polling Biconditional (§2.7.8, §2.7.14)**:
    In any reachable `SplitCoupledInv` state (across arbitrary `2^16` counter wraparounds,
    direct and 1-level indirect chains, and out-of-order completions), `splitDrvConsumeUsed`
    returns `some (drv', elem, req)` if and only if `w.totalConsumed < w.totalCompleted`. -/
@[oasis_helper] theorem splitCoupled_consumeUsed_isSome_iff
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    (hinv : SplitCoupledInv pol ram w) :
    (splitDrvConsumeUsed w.ring w.drv).isSome = true ↔ w.totalConsumed < w.totalCompleted := by
  have ⟨_, hsz_max⟩ := splitWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  by_cases hlt : w.totalConsumed < w.totalCompleted
  · constructor
    · intro _; exact hlt
    · intro _
      cases hcp : wit.completedPairs with
      | nil =>
        have hl := wit.comp_len
        rw [hcp] at hl; simp at hl; omega
      | cons fc restComp =>
        rcases fc with ⟨req0, elem0⟩
        rw [splitCoupled_consumeUsed_head_of_witness hinv hcp]
        rfl
  · have hcu : w.totalCompleted = w.totalConsumed := by have := hinv.c_le_u; omega
    have hnone : splitDrvConsumeUsed w.ring w.drv = none := by
      unfold splitDrvConsumeUsed
      rw [hinv.ring_used_eq, hinv.drv_used_eq, hcu,
          mod16Sub_ofNat_eq_sub (Nat.le_refl _) (by unfold U16_MOD; omega)]
      simp
    rw [hnone]
    simp [hlt]

/-- Exact FIFO completion-sequence characterization of `splitDrvDrainAllUsed`:
    draining with `fuel >= w.totalCompleted - w.totalConsumed` yields the exact sequence of
    `UsedElem`s in `wit.completedPairs.map Prod.snd`. -/
@[oasis_helper] theorem splitCoupled_drainAllUsed_elems_eq_witness
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    (wit : SplitCoupledWitness pol ram w) {fuel : Nat}
    (hinv : SplitCoupledInv pol ram w)
    (hfuel : w.totalCompleted - w.totalConsumed ≤ fuel) :
    (splitDrvDrainAllUsed fuel w.ring w.drv).2 = wit.completedPairs.map Prod.snd := by
  induction fuel generalizing w with
  | zero =>
    have hlen : wit.completedPairs.length = 0 := by rw [wit.comp_len]; omega
    cases hcp : wit.completedPairs with
    | nil => rfl
    | cons _ _ => rw [hcp] at hlen; simp at hlen
  | succ fuel' ih =>
    unfold splitDrvDrainAllUsed
    cases hcp : wit.completedPairs with
    | nil =>
      have hcu : w.totalCompleted = w.totalConsumed := by
        have hl := wit.comp_len; rw [hcp] at hl; simp at hl; have := hinv.c_le_u; omega
      have hnone : splitDrvConsumeUsed w.ring w.drv = none := by
        cases hc : splitDrvConsumeUsed w.ring w.drv with
        | none => rfl
        | some _ =>
          have hs : (splitDrvConsumeUsed w.ring w.drv).isSome = true := by simp [hc]
          have := (splitCoupled_consumeUsed_isSome_iff hinv).mp hs
          omega
      rw [hnone]
      rfl
    | cons fc restComp =>
      rcases fc with ⟨req0, elem0⟩
      have hcons := splitCoupled_consumeUsed_head_of_witness hinv hcp
      rw [hcons]
      dsimp only
      let drv1 : SplitDriverState := {
        w.drv with
        lastSeenUsed := w.drv.lastSeenUsed + 1
        freeSlots    := w.drv.freeSlots ++ req0.slots
        activeReqs   := w.drv.activeReqs.erase req0
      }
      have hstep_all := stepSplitCoupled_preserves_inv_and_never_faults pol ram w .drvConsumeUsed hinv
      dsimp only [stepSplitCoupled] at hstep_all
      rw [hcons] at hstep_all
      have hstep0 := hstep_all.1
      -- Construct the stepped witness explicitly with `completedPairs := restComp`
      have hreq0_act : req0 ∈ w.drv.activeReqs := (wit.active_mem req0).mpr (by rw [hcp]; simp)
      let wNext : SplitCoupledWorld := { w with drv := drv1, totalConsumed := w.totalConsumed + 1 }
      let witNext : SplitCoupledWitness pol ram wNext := {
        completedPairs := restComp
        inFlightPairs  := wit.inFlightPairs
        unpopped       := wit.unpopped
        comp_len       := by
          dsimp only [wNext]
          have hl := wit.comp_len; rw [hcp, List.length_cons] at hl; omega
        inflight_eq    := wit.inflight_eq
        inflight_len   := wit.inflight_len
        unpopped_len   := wit.unpopped_len
        inflight_match := wit.inflight_match
        all_nodup      := by
          have hall := wit.all_nodup
          rw [hcp] at hall; simp only [List.map_cons, List.cons_append] at hall
          exact (List.nodup_cons.mp hall).2
        active_nodup   := nodup_key_erase (fun r => r.headIdx.toNat) wit.active_nodup req0
        active_len     := by
          dsimp only [wNext, drv1]
          rw [List.length_erase_of_mem hreq0_act, wit.active_len, hcp]; simp
        active_mem     := by
          intro r; dsimp only [wNext, drv1]
          rw [mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat) wit.active_nodup req0 r,
              wit.active_mem r, hcp]
          simp only [List.map_cons, List.cons_append, List.mem_cons]
          have hall := wit.all_nodup; rw [hcp] at hall
          simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_map] at hall
          constructor
          · rintro ⟨(rfl | hr_t), hne⟩
            · exact absurd rfl hne
            · exact hr_t
          · intro hr_t
            refine ⟨Or.inr hr_t, ?_⟩
            intro heq; exact hall.1 ⟨r, hr_t, heq ▸ rfl⟩
        slots_free_disj := by
          dsimp only [wNext, drv1]
          intro r hr s hs hsin
          have ⟨hr_old, hr_ne⟩ := (mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat) wit.active_nodup req0 r).mp hr
          rcases List.mem_append.mp hsin with hfree | hreq0_s
          · exact wit.slots_free_disj r hr_old s hs hfree
          · exact wit.slots_pairwise_disj r hr_old req0 hreq0_act hr_ne s hs hreq0_s
        slots_pairwise_disj := by
          dsimp only [wNext, drv1]
          intro r1 hr1 r2 hr2 hne
          have ⟨hr1_old, _⟩ := (mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat) wit.active_nodup req0 r1).mp hr1
          have ⟨hr2_old, _⟩ := (mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat) wit.active_nodup req0 r2).mp hr2
          exact wit.slots_pairwise_disj r1 hr1_old r2 hr2_old hne
        heads_ok := by
          dsimp only [wNext, drv1]
          intro r hr
          exact wit.heads_ok r ((mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat) wit.active_nodup req0 r).mp hr).1
        unpopped_ok := wit.unpopped_ok
        completed_ok := by
          intro j hj; dsimp only [wNext]
          have hold := wit.completed_ok (j + 1) (by rw [hcp, List.length_cons]; omega)
          simp only [hcp, List.getElem_cons_succ] at hold
          have hadd : w.totalConsumed + 1 + j = w.totalConsumed + (j + 1) := by omega
          rw [hadd]; exact hold
      }
      have hc_lt_u : w.totalConsumed < w.totalCompleted := by
        have hl := wit.comp_len; rw [hcp, List.length_cons] at hl; omega
      have hih := ih witNext hstep0 (by dsimp only [wNext]; omega)
      cases hd : splitDrvDrainAllUsed fuel' w.ring drv1 with
      | mk drvF restE =>
        rw [hd] at hih
        dsimp only at hih ⊢
        rw [hih, List.map_cons]

/-- **General Split Out-of-Order Completion-Order Reclamation Theorem (§2.7.8, §2.7.14)**:
    In any reachable `SplitCoupledInv` state `w` (even when prior completions are already queued in
    `used.ring`), completing **any** in-flight request `ireq ∈ w.dev.inFlight` via `.devCompleteById`
    (`!inOrder` or head of `inFlight`) with `bytesWritten <= ireq.writableCap`:
    1. Emits `.devStep (.completed expectedElem true)` without faulting, and
    2. Appends `expectedElem` at the tail of the Driver's pending drain stream:
       `(splitDrvDrainAllUsed w1.drv.cfg.size w1.ring w1.drv).2 = priorElems ++ [expectedElem]`,
       synchronizing `drvFinal.lastSeenUsed = w1.ring.usedIdx`! -/
@[oasis_helper] theorem splitCoupled_completeById_fifo_consumption
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (ireq : SplitInFlightReq) (bytesWritten : Nat)
    (hinv : SplitCoupledInv pol ram w)
    (hmem : ireq ∈ w.dev.inFlight)
    (hinOrd : w.dev.cfg.features.inOrder = true → w.dev.inFlight.head? = some ireq)
    (hcap : bytesWritten ≤ ireq.writableCap) :
    let (w0_drv_after, priorElems) := splitDrvDrainAllUsed w.drv.cfg.size w.ring w.drv
    let (w1, outComp) := stepSplitCoupled pol ram w (.devCompleteById ireq.headIdx bytesWritten)
    let (drvFinal, allElems) := splitDrvDrainAllUsed w1.drv.cfg.size w1.ring w1.drv
    let expectedElem : UsedElem := {
      id  := ireq.headIdx.zeroExtend 32
      len := BitVec.ofNat 32 bytesWritten
    }
    SplitCoupledInv pol ram w1 ∧
    outComp = .devStep (.completed expectedElem true) ∧
    w0_drv_after.lastSeenUsed = w.ring.usedIdx ∧
    allElems = priorElems ++ [expectedElem] ∧
    drvFinal.lastSeenUsed = w1.ring.usedIdx ∧
    splitDrvConsumeUsed w1.ring drvFinal = none := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  have hmem_map : ireq ∈ wit.inFlightPairs.map Prod.snd := by rw [← wit.inflight_eq]; exact hmem
  rcases List.mem_map.mp hmem_map with ⟨pair, hp_mem, hpair2⟩
  have hp1_act : pair.1 ∈ w.drv.activeReqs :=
    (wit.active_mem pair.1).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩)))
  obtain ⟨_, _, _, hcap_u32⟩ := wit.heads_ok pair.1 hp1_act
  have hmatch := wit.inflight_match pair hp_mem
  have hbw_u32 : bytesWritten < U32_MOD := by
    rw [hpair2] at hmatch; have := hmatch.2.2.2; omega
  have hinF_nodup : (w.dev.inFlight.map (fun r => r.headIdx.toNat)).Nodup := by
    rw [wit.inflight_eq, List.map_map]
    have hsub : (wit.inFlightPairs.map (Function.comp (fun r => r.headIdx.toNat) Prod.snd)) =
        (wit.inFlightPairs.map Prod.fst).map (fun r => r.headIdx.toNat) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp; simp [Function.comp, (wit.inflight_match p hp).1]
    rw [hsub]
    have hall := wit.all_nodup
    simp only [List.map_append] at hall
    exact (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1
  have hfind_ireq : w.dev.inFlight.find? (fun r => r.headIdx == ireq.headIdx) = some ireq := by
    have hcongr : (fun r : SplitInFlightReq => r.headIdx == ireq.headIdx) =
        (fun r : SplitInFlightReq => r.headIdx.toNat == ireq.headIdx.toNat) := by
      funext r
      cases h1 : r.headIdx == ireq.headIdx <;> cases h2 : r.headIdx.toNat == ireq.headIdx.toNat
      · rfl
      · exfalso; exact Bool.false_ne_true (h1 ▸ beq_iff_eq.mpr (BitVec.eq_of_toNat_eq (beq_iff_eq.mp h2)))
      · exfalso; exact Bool.false_ne_true (h2 ▸ beq_iff_eq.mpr (congrArg BitVec.toNat (beq_iff_eq.mp h1)))
      · rfl
    rw [hcongr]
    exact find?_key_eq_some_of_mem (fun r => r.headIdx.toNat) hinF_nodup hmem
  let expectedElem : UsedElem := { id := ireq.headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten }
  let usedSlot := w.dev.nextUsed.toNat % w.dev.cfg.size
  let dev1 : SplitDevState := {
    w.dev with
    nextUsed := w.dev.nextUsed + 1
    completedSinceCheck := w.dev.completedSinceCheck + 1
    inFlight := w.dev.inFlight.erase ireq
    usedRing := (usedSlot, expectedElem) :: w.dev.usedRing.filter (fun p => p.1 != usedSlot)
  }
  let ring1 : SplitSharedRing := {
    w.ring with
    usedRing := w.ring.usedRing.set usedSlot expectedElem
    usedIdx  := dev1.nextUsed
  }
  have hdev_eq : stepSplitDevice pol ram w.ring w.dev (.completeUsed ireq.headIdx bytesWritten) =
      (ring1, dev1, .completed expectedElem true) := by
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have hsz_b : (w.dev.cfg.size == 0) = false := by simp; omega
    rw [ite_eq_right (by simp [hsz_b])]
    unfold stepSplitQueue
    have hnr : (SplitQueueAction.completeUsed ireq.headIdx bytesWritten != .resetQueue &&
        w.dev.needsReset) = false := by simp [hinv.no_fault.1]
    rw [ite_eq_right (by simp [hnr])]
    dsimp only
    rw [hfind_ireq]
    dsimp only
    have hinOrd_chk : (w.dev.cfg.features.inOrder &&
        (w.dev.inFlight.head?.map SplitInFlightReq.headIdx != some ireq.headIdx)) = false := by
      cases hio : w.dev.cfg.features.inOrder
      · simp
      · rw [hinOrd hio]; simp
    rw [ite_eq_right (by simp [hinOrd_chk]), ite_eq_right (by omega), ite_eq_right (by omega)]
    dsimp only
    rw [applySplitUsedCommit_emitSplitUsedCommit_eq]
  have hstep_coupled : stepSplitCoupled pol ram w (.devCompleteById ireq.headIdx bytesWritten) =
      ({ w with ring := ring1, dev := dev1, totalCompleted := w.totalCompleted + 1 },
       .devStep (.completed expectedElem true)) := by
    dsimp only [stepSplitCoupled]
    by_cases hio : w.dev.cfg.features.inOrder = true
    · rw [ite_eq_left hio]
      cases hinF : w.dev.inFlight with
      | nil => rw [hinF] at hmem; cases hmem
      | cons r0 rest =>
        have hh := hinOrd hio
        rw [hinF] at hh; simp at hh; subst hh
        dsimp only
        have hc : (r0.headIdx == r0.headIdx && decide (bytesWritten ≤ r0.writableCap) &&
            decide (bytesWritten < U32_MOD)) = true := by simp [hcap, hbw_u32]
        rw [ite_eq_left hc, hdev_eq]
    · rw [ite_eq_right hio, hfind_ireq]
      dsimp only
      have hc : (decide (bytesWritten ≤ ireq.writableCap) && decide (bytesWritten < U32_MOD)) = true := by
        simp [hcap, hbw_u32]
      rw [ite_eq_left hc, hdev_eq]
  have hstep_all := stepSplitCoupled_preserves_inv_and_never_faults pol ram w
    (.devCompleteById ireq.headIdx bytesWritten) hinv
  rw [hstep_coupled] at hstep_all
  have hinv1 := hstep_all.1
  -- Relate `wit1.completedPairs` on `w1` to `wit.completedPairs ++ [(pair.1, expectedElem)]`
  have hused_slot_eq : w.dev.nextUsed.toNat % w.dev.cfg.size = w.totalCompleted % w.dev.cfg.size := by
    rw [hinv.dev_used_eq]; simp only [BitVec.toNat_ofNat]; exact splitWF_free_running_idx hinv.wf _
  have hinF1_nodup : (wit.inFlightPairs.map (fun p => p.1.headIdx.toNat)).Nodup := by
    have hall := wit.all_nodup
    simp only [List.map_append, List.map_map] at hall
    exact (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1
  let w1 : SplitCoupledWorld := { w with ring := ring1, dev := dev1, totalCompleted := w.totalCompleted + 1 }
  let wit1 : SplitCoupledWitness pol ram w1 := {
    completedPairs := wit.completedPairs ++ [(pair.1, expectedElem)]
    inFlightPairs  := wit.inFlightPairs.erase pair
    unpopped       := wit.unpopped
    comp_len       := by
      dsimp only [w1]
      simp only [List.length_append, List.length_singleton, wit.comp_len]
      have := hinv.c_le_u; omega
    inflight_eq    := by
      dsimp only [w1, dev1]
      rw [wit.inflight_eq, ← hpair2]
      exact (map_snd_erase_of_nodup_pair
        (fun r => r.headIdx.toNat) (fun r => r.headIdx.toNat)
        (fun p hp => by rw [(wit.inflight_match p hp).1])
        hinF1_nodup hp_mem).symm
    inflight_len   := by
      dsimp only [w1]
      rw [List.length_erase_of_mem hp_mem, wit.inflight_len]
      have hpos : wit.inFlightPairs.length ≥ 1 := by
        cases hps : wit.inFlightPairs with
        | nil => rw [hps] at hp_mem; cases hp_mem
        | cons _ _ => simp
      omega
    unpopped_len   := wit.unpopped_len
    inflight_match := by
      intro p hp
      exact wit.inflight_match p ((mem_erase_iff_of_nodup_key (fun q => q.1.headIdx.toNat) hinF1_nodup pair p).mp hp).1
    all_nodup      := by
      have hall := wit.all_nodup
      simp only [List.map_append, List.map_singleton] at hall ⊢
      have hc_nd := (List.nodup_append.mp (List.nodup_append.mp hall).1).1
      have hu_nd := (List.nodup_append.mp hall).2.1
      have hci_disj := (List.nodup_append.mp (List.nodup_append.mp hall).1).2.2
      have hciu_disj := (List.nodup_append.mp hall).2.2
      have hp1_in_i : pair.1.headIdx.toNat ∈ (wit.inFlightPairs.map Prod.fst).map (fun r => r.headIdx.toNat) :=
        List.mem_map.mpr ⟨pair.1, List.mem_map.mpr ⟨pair, hp_mem, rfl⟩, rfl⟩
      have her_nd : (((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.headIdx.toNat)).Nodup := by
        rw [List.map_map]; exact nodup_key_erase (fun q => q.1.headIdx.toNat) hinF1_nodup pair
      have her_sub : ∀ x ∈ ((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.headIdx.toNat),
          x ∈ (wit.inFlightPairs.map Prod.fst).map (fun r => r.headIdx.toNat) ∧ x ≠ pair.1.headIdx.toNat := by
        intro x hx; simp only [List.mem_map] at hx
        rcases hx with ⟨r, ⟨q, hq_er, rfl⟩, rfl⟩
        have ⟨hq_in, hq_ne⟩ := (mem_erase_iff_of_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup pair q).mp hq_er
        refine ⟨List.mem_map.mpr ⟨q.1, List.mem_map.mpr ⟨q, hq_in, rfl⟩, rfl⟩, ?_⟩
        intro hkeq; exact hq_ne (eq_of_mem_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup hq_in hp_mem hkeq)
      have h1 : ((wit.completedPairs.map Prod.fst).map (fun r => r.headIdx.toNat) ++ [pair.1.headIdx.toNat]).Nodup := by
        rw [List.nodup_append]; refine ⟨hc_nd, by simp [List.Nodup], ?_⟩
        intro x hx y hy hxy; simp only [List.mem_singleton] at hy; subst hy; subst hxy
        exact hci_disj _ hx _ hp1_in_i rfl
      have h2 : (((wit.completedPairs.map Prod.fst).map (fun r => r.headIdx.toNat) ++ [pair.1.headIdx.toNat]) ++
          ((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.headIdx.toNat)).Nodup := by
        rw [List.nodup_append]; refine ⟨h1, her_nd, ?_⟩
        intro x hx y hy hxy; subst hxy; have ⟨hy_in, hy_ne⟩ := her_sub x hy
        rcases List.mem_append.mp hx with hx_c | hx_p
        · exact hci_disj x hx_c x hy_in rfl
        · simp only [List.mem_singleton] at hx_p; exact hy_ne hx_p
      rw [List.nodup_append]; refine ⟨h2, hu_nd, ?_⟩
      intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with hx_cp | hx_er
      · rcases List.mem_append.mp hx_cp with hx_c | hx_p
        · exact hciu_disj x (List.mem_append_left _ hx_c) x hy rfl
        · simp only [List.mem_singleton] at hx_p; subst hx_p
          exact hciu_disj _ (List.mem_append_right _ hp1_in_i) _ hy rfl
      · exact hciu_disj x (List.mem_append_right _ (her_sub x hx_er).1) x hy rfl
    active_nodup   := wit.active_nodup
    active_len     := by
      dsimp only [w1]
      rw [wit.active_len]
      simp only [List.length_append, List.length_map, List.length_singleton, List.length_erase_of_mem hp_mem]
      have hpos : wit.inFlightPairs.length ≥ 1 := by
        cases hps : wit.inFlightPairs with
        | nil => rw [hps] at hp_mem; cases hp_mem
        | cons _ _ => simp
      omega
    active_mem     := by
      intro r; dsimp only [w1]; rw [wit.active_mem r]
      simp only [List.mem_append, List.map_append, List.map_singleton, List.mem_singleton]
      constructor
      · rintro ((hr_c | hr_i) | hr_u)
        · exact Or.inl (Or.inl (Or.inl hr_c))
        · by_cases hrp : r = pair.1
          · subst hrp; exact Or.inl (Or.inl (Or.inr rfl))
          · refine Or.inl (Or.inr ?_)
            simp only [List.mem_map] at hr_i ⊢
            rcases hr_i with ⟨q, hq_in, rfl⟩
            exact ⟨q, (mem_erase_iff_of_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup pair q).mpr
              ⟨hq_in, fun hqe => hrp (congrArg Prod.fst hqe)⟩, rfl⟩
        · exact Or.inr hr_u
      · rintro (((hr_c | rfl) | hr_er) | hr_u)
        · exact Or.inl (Or.inl hr_c)
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩))
        · simp only [List.mem_map] at hr_er
          rcases hr_er with ⟨q, hq_er, rfl⟩
          exact Or.inl (Or.inr (List.mem_map.mpr ⟨q, ((mem_erase_iff_of_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup pair q).mp hq_er).1, rfl⟩))
        · exact Or.inr hr_u
    slots_free_disj     := wit.slots_free_disj
    slots_pairwise_disj := wit.slots_pairwise_disj
    heads_ok            := wit.heads_ok
    unpopped_ok         := by
      intro j hj; dsimp only [w1, ring1, dev1]
      have hold := wit.unpopped_ok j hj
      dsimp only at hold ⊢
      rcases hold with ⟨ha, hs, ht, hi, hsp, hrd, hwr, hcp, hir, hlm, hrdj, hsdj⟩
      refine ⟨ha, hs, ht, hi, hsp, hrd, hwr, hcp, hir, hlm, hrdj, ?_⟩
      intro hspol
      obtain ⟨h1, h2, h3, h4, h5⟩ := hsdj hspol
      exact ⟨h1, h2, h3, h4, fun q hq => h5 q ((mem_erase_iff_of_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup pair q).mp hq).1⟩
    completed_ok        := by
      intro j hj; dsimp only [w1, ring1, dev1, usedSlot]
      simp only [List.length_append, List.length_singleton] at hj
      by_cases hlt_c : j < wit.completedPairs.length
      · rw [List.getElem_append_left hlt_c]
        have hold := wit.completed_ok j hlt_c
        dsimp only at hold ⊢
        refine ⟨?_, hold.2⟩
        rw [hused_slot_eq]
        have hpos_i : wit.inFlightPairs.length ≥ 1 := by
          cases hps : wit.inFlightPairs with
          | nil => rw [hps] at hp_mem; cases hp_mem
          | cons _ _ => simp
        have hne_mod : w.totalCompleted % w.dev.cfg.size ≠ (w.totalConsumed + j) % w.dev.cfg.size := by
          apply Ne.symm
          apply mod_ne_of_lt_sub
          · rw [wit.comp_len] at hlt_c; omega
          · rw [wit.inflight_len] at hpos_i; have := hinv.a_le_p; have := hinv.p_le_cap; omega
        rw [List.getElem?_set_ne hne_mod]; exact hold.1
      · have hjeq : j = wit.completedPairs.length := by omega
        subst hjeq
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
        have hcu_eq : w.totalConsumed + wit.completedPairs.length = w.totalCompleted := by
          rw [wit.comp_len]; have := hinv.c_le_u; omega
        refine ⟨?_, ?_, ?_⟩
        · rw [hused_slot_eq, hcu_eq]
          exact List.getElem?_set_self (by rw [hinv.used_len]; exact Nat.mod_lt _ hsz_pos)
        · dsimp only [expectedElem]; rw [← hpair2, hmatch.1]
        · dsimp only [expectedElem]
          simp only [BitVec.toNat_ofNat]
          unfold U32_MOD at hbw_u32
          rw [Nat.mod_eq_of_lt hbw_u32, hmatch.2.2.2, hpair2]
          exact hcap
  }
  have hfuel0 : w.totalCompleted - w.totalConsumed ≤ w.drv.cfg.size := by
    rw [hinv.cfg_eq]; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap; omega
  have hfuel1 : w1.totalCompleted - w1.totalConsumed ≤ w1.drv.cfg.size := by
    have hcfg1 := hinv1.cfg_eq
    have hu1 := hinv1.u_le_a
    have ha1 := hinv1.a_le_p
    have hp1 := hinv1.p_le_cap
    dsimp only [w1, dev1] at hcfg1 hu1 ha1 hp1 ⊢
    rw [hcfg1]
    omega
  have hdr0 := splitCoupled_drainAllUsed_drains_to_empty hinv hfuel0
  have hdr1 := splitCoupled_drainAllUsed_drains_to_empty hinv1 hfuel1
  have hel0 := splitCoupled_drainAllUsed_elems_eq_witness wit hinv hfuel0
  have hel1 := splitCoupled_drainAllUsed_elems_eq_witness wit1 hinv1 hfuel1
  rw [hstep_coupled]
  dsimp only
  cases hd0 : splitDrvDrainAllUsed w.drv.cfg.size w.ring w.drv with
  | mk drv0 priorElems =>
    cases hd1 : splitDrvDrainAllUsed w.drv.cfg.size ring1 w.drv with
    | mk drvF allElems =>
      rw [hd0] at hdr0 hel0
      dsimp only [w1] at hdr1 hel1
      rw [hd1] at hdr1 hel1
      dsimp only at hdr0 hdr1 hel0 hel1 ⊢
      refine ⟨hinv1, rfl, hdr0.2.2.1, ?_, hdr1.2.2.1, hdr1.2.2.2.1⟩
      rw [hel1, hel0, List.map_append, List.map_singleton]

/-- Exact evaluation of `packedDrvConsumeUsed` at the head of `wit.completedEntries` in any
    reachable `PackedCoupledInv` state with `consumedSlots < completedSlots`. -/
@[oasis_helper] theorem packedCoupled_consumeUsed_head_of_witness
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {wit : PackedCoupledWitness pol ram w}
    {c0 : PackedCompletedEntry} {restC : List PackedCompletedEntry}
    (hinv : PackedCoupledInv pol ram w)
    (hcs : wit.completedEntries = c0 :: restC) :
    packedDrvConsumeUsed w.ring w.drv =
      some ({ w.drv with
              usedCursor      := w.drv.usedCursor.advance w.drv.cfg.size c0.req.slotCount
              usedSlotsInRing := w.drv.usedSlotsInRing - c0.req.slotCount
              activeReqs      := w.drv.activeReqs.erase c0.req },
            c0.req.bufferId, c0.writtenBytes, c0.req) := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hcomp := wit.completed_ok
  rw [hcs] at hcomp
  rcases hcomp with ⟨_, hc0_bw, hc0_ring, _⟩
  have hc0_act : c0.req ∈ w.drv.activeReqs := (wit.active_mem c0.req).mpr (by rw [hcs]; simp)
  have hfind := find?_key_eq_some_of_mem (fun r => r.bufferId) wit.active_nodup hc0_act
  have ⟨_, _, _, hcons_desc⟩ := packedEncodeUsedFlags_bits_and_write
    c0.req.bufferId c0.writtenBytes (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
    (wit.reqs_valid c0.req hc0_act).2.1
    (by have := (wit.reqs_valid c0.req hc0_act).2.2; omega)
  unfold packedDrvConsumeUsed
  have hsz0 : (w.drv.cfg.size == 0) = false := by rw [hinv.cfg_eq]; simp; omega
  rw [ite_eq_right (by simp [hsz0]), hinv.drv_used_eq, packedPos_index hsz w.consumedSlots, hc0_ring]
  dsimp only
  rw [hcons_desc]
  dsimp only
  rw [hfind]

/-- Exact FIFO completion-sequence characterization of `packedDrvDrainAllUsed`:
    draining with `fuel >= w.completedSlots - w.consumedSlots` yields the exact sequence of
    `(bufferId, writtenBytes)` pairs in `wit.completedEntries`. -/
@[oasis_helper] theorem packedCoupled_drainAllUsed_elems_eq_witness
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (wit : PackedCoupledWitness pol ram w) {fuel : Nat}
    (hinv : PackedCoupledInv pol ram w)
    (hfuel : w.completedSlots - w.consumedSlots ≤ fuel) :
    (packedDrvDrainAllUsed fuel w.ring w.drv).2 =
      wit.completedEntries.map (fun c => (c.req.bufferId, c.writtenBytes)) := by
  induction fuel generalizing w with
  | zero =>
    cases hcs : wit.completedEntries with
    | nil => rfl
    | cons c0 restC =>
      have hc0_act : c0.req ∈ w.drv.activeReqs := (wit.active_mem c0.req).mpr (by rw [hcs]; simp)
      have ⟨hsc0, _, _⟩ := wit.reqs_valid c0.req hc0_act
      have hsp := wit.comp_span
      rw [hcs] at hsp; unfold packedCompletedSpan at hsp; simp at hsp; omega
  | succ fuel' ih =>
    unfold packedDrvDrainAllUsed
    cases hcs : wit.completedEntries with
    | nil =>
      have hcu : w.completedSlots = w.consumedSlots := by
        have hsp := wit.comp_span; rw [hcs] at hsp; unfold packedCompletedSpan at hsp; simp at hsp
        have := hinv.c_le_u; omega
      have hnone : packedDrvConsumeUsed w.ring w.drv = none := by
        cases hc : packedDrvConsumeUsed w.ring w.drv with
        | none => rfl
        | some _ =>
          have hs : (packedDrvConsumeUsed w.ring w.drv).isSome = true := by simp [hc]
          have := (packedCoupled_consumeUsed_isSome_iff hinv).mp hs
          omega
      rw [hnone]
      rfl
    | cons c0 restC =>
      have hcons := packedCoupled_consumeUsed_head_of_witness hinv hcs
      rw [hcons]
      dsimp only
      have hc0_act : c0.req ∈ w.drv.activeReqs := (wit.active_mem c0.req).mpr (by rw [hcs]; simp)
      have ⟨hsc0, _, _⟩ := wit.reqs_valid c0.req hc0_act
      let drv1 : PackedDriverState := {
        w.drv with
        usedCursor      := w.drv.usedCursor.advance w.drv.cfg.size c0.req.slotCount
        usedSlotsInRing := w.drv.usedSlotsInRing - c0.req.slotCount
        activeReqs      := w.drv.activeReqs.erase c0.req
      }
      have hstep_all := stepPackedCoupled_preserves_inv_and_never_faults pol ram w .drvConsumeUsed hinv
      dsimp only [stepPackedCoupled] at hstep_all
      rw [hcons] at hstep_all
      have hstep0 := hstep_all.1
      let wNext : PackedCoupledWorld := {
        w with
        drv           := drv1
        consumedSlots := w.consumedSlots + c0.req.slotCount
      }
      let witNext : PackedCoupledWitness pol ram wNext := {
        completedEntries := restC
        inFlightPairs    := wit.inFlightPairs
        unpopped         := wit.unpopped
        comp_span        := by
          dsimp only [wNext]
          have hsp := wit.comp_span
          rw [hcs] at hsp; unfold packedCompletedSpan at hsp ⊢; simp at hsp; omega
        inflight_eq      := wit.inflight_eq
        inflight_span    := wit.inflight_span
        unpopped_span    := wit.unpopped_span
        inflight_match   := wit.inflight_match
        all_nodup        := by
          have hall := wit.all_nodup
          rw [hcs] at hall; simp only [List.map_cons, List.cons_append] at hall
          exact (List.nodup_cons.mp hall).2
        active_nodup     := nodup_key_erase (fun r => r.bufferId) wit.active_nodup c0.req
        active_len       := by
          dsimp only [wNext, drv1]
          rw [List.length_erase_of_mem hc0_act, wit.active_len, hcs]; simp
        active_mem       := by
          intro r; dsimp only [wNext, drv1]
          rw [mem_erase_iff_of_nodup_key (fun q => q.bufferId) wit.active_nodup c0.req r,
              wit.active_mem r, hcs]
          simp only [List.map_cons, List.cons_append, List.mem_cons]
          have hall := wit.all_nodup; rw [hcs] at hall
          simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_map] at hall
          constructor
          · rintro ⟨(rfl | hr_t), hne⟩
            · exact absurd rfl hne
            · exact hr_t
          · intro hr_t
            refine ⟨Or.inr hr_t, ?_⟩
            intro heq; exact hall.1 ⟨r, hr_t, heq ▸ rfl⟩
        reqs_valid       := by
          dsimp only [wNext, drv1]
          intro r hr
          exact wit.reqs_valid r ((mem_erase_iff_of_nodup_key (fun q => q.bufferId) wit.active_nodup c0.req r).mp hr).1
        completed_ok     := by
          have hcomp := wit.completed_ok; rw [hcs] at hcomp; exact hcomp.2.2.2
        unpopped_ok      := wit.unpopped_ok
      }
      have hsp_pos : c0.req.slotCount ≤ w.completedSlots - w.consumedSlots := by
        have hsp := wit.comp_span
        rw [hcs] at hsp; unfold packedCompletedSpan at hsp; simp at hsp; omega
      have hih := ih witNext hstep0 (by dsimp only [wNext]; omega)
      cases hd : packedDrvDrainAllUsed fuel' w.ring drv1 with
      | mk drvF restE =>
        rw [hd] at hih
        dsimp only at hih ⊢
        rw [hih, List.map_cons]

/-- **General Packed Out-of-Order Completion-Order Reclamation Theorem (§2.8.12, §2.8.22)**:
    In any reachable `PackedCoupledInv` state `w` (across arbitrary multi-lap wraparounds,
    non-power-of-two ring sizes, and pre-existing unconsumed completions), completing **any**
    in-flight request `ireq ∈ w.dev.inFlight` via `.devCompleteById` (`!inOrder` or head of `inFlight`)
    with `bytesWritten <= ireq.writableCap` (`0`-byte or `> 0`-byte):
    1. Emits `.devStep (.completed ireq.bufferId bytesWritten (packedPos w.dev.cfg.size w.completedSlots))`
       without faulting, and
    2. Appends `(ireq.bufferId, bytesWritten)` at the tail of the Driver's pending drain stream:
       `(packedDrvDrainAllUsed w1.drv.cfg.size w1.ring w1.drv).2 = priorElems ++ [(ireq.bufferId, bytesWritten)]`,
       synchronizing `drvFinal.usedCursor = w1.dev.usedCursor`! -/
@[oasis_helper] theorem packedCoupled_completeById_fifo_consumption
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (ireq : PackedInFlightReq) (bytesWritten : Nat)
    (hinv : PackedCoupledInv pol ram w)
    (hmem : ireq ∈ w.dev.inFlight)
    (hinOrd : w.dev.cfg.features.inOrder = true → w.dev.inFlight.head? = some ireq)
    (hcap : bytesWritten ≤ ireq.writableCap) :
    let (w0_drv_after, priorElems) := packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv
    let (w1, outComp) := stepPackedCoupled pol ram w (.devCompleteById ireq.bufferId bytesWritten)
    let (drvFinal, allElems) := packedDrvDrainAllUsed w1.drv.cfg.size w1.ring w1.drv
    PackedCoupledInv pol ram w1 ∧
    outComp = .devStep (.completed ireq.bufferId bytesWritten
      (packedPos w.dev.cfg.size w.completedSlots)) ∧
    w0_drv_after.usedCursor = w.dev.usedCursor ∧
    allElems = priorElems ++ [(ireq.bufferId, bytesWritten)] ∧
    drvFinal.usedCursor = w1.dev.usedCursor ∧
    packedDrvConsumeUsed w1.ring drvFinal = none := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  have hmem_map : ireq ∈ wit.inFlightPairs.map Prod.snd := by rw [← wit.inflight_eq]; exact hmem
  rcases List.mem_map.mp hmem_map with ⟨pair, hp_mem, hpair2⟩
  have hp1_act : pair.1 ∈ w.drv.activeReqs :=
    (wit.active_mem pair.1).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩)))
  have ⟨hsc_pos1, _, hcap_u32⟩ := wit.reqs_valid pair.1 hp1_act
  have hmatch := wit.inflight_match pair hp_mem
  have hbw_u32 : bytesWritten < U32_MOD := by
    rw [hpair2] at hmatch; have := hmatch.2.2.2.2; omega
  have hinF1_nodup : (wit.inFlightPairs.map (fun p => p.1.bufferId)).Nodup := by
    have hall := wit.all_nodup
    simp only [List.map_append, List.map_map] at hall
    exact (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1
  have hinF_nodup : (w.dev.inFlight.map (fun r => r.bufferId)).Nodup := by
    rw [wit.inflight_eq, List.map_map]
    have hsub : wit.inFlightPairs.map (Function.comp (fun r => r.bufferId) Prod.snd) =
        wit.inFlightPairs.map (fun p => p.1.bufferId) := by
      apply List.map_congr_left
      intro p hp; simp [Function.comp, (wit.inflight_match p hp).1]
    rw [hsub]; exact hinF1_nodup
  have hfind_ireq : w.dev.inFlight.find? (fun r => r.bufferId == ireq.bufferId) = some ireq :=
    find?_key_eq_some_of_mem (fun r => r.bufferId) hinF_nodup hmem
  have hsc_le_inF : ireq.slotCount ≤ w.poppedSlots - w.completedSlots := by
    rw [← hpair2, ← hmatch.2.1, ← wit.inflight_span]
    unfold packedInFlightSpan
    have hmem_sum : ∀ {xs : List (PackedDrvActiveReq × PackedInFlightReq)}, pair ∈ xs →
        pair.1.slotCount ≤ (xs.map (fun p => p.1.slotCount)).sum := by
      intro xs hmx; induction xs with
      | nil => cases hmx
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmx with rfl | htl
        · omega
        · have := ih htl; omega
    exact hmem_sum hp_mem
  let usedAt := packedPos w.dev.cfg.size w.completedSlots
  let nextUsed := packedPos w.dev.cfg.size (w.completedSlots + ireq.slotCount)
  let releasedSlots := packedChainSlots w.dev.cfg.size (w.completedSlots % w.dev.cfg.size) ireq.slotCount
  let dev1 : PackedDevState := {
    w.dev with
    usedCursor          := nextUsed
    completedSinceCheck := w.dev.completedSinceCheck + ireq.slotCount
    inFlight            := w.dev.inFlight.erase ireq
    deviceOwnedSlots    := w.dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
  }
  let writeFlag := if bytesWritten > 0 then VIRTQ_DESC_F_WRITE else 0#16
  let usedDesc : PackedDesc := {
    addr  := 0#64
    len   := BitVec.ofNat 32 bytesWritten
    id    := BitVec.ofNat 16 ireq.bufferId
    flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
  }
  let ring1 : PackedSharedRing := {
    w.ring with
    descRing := w.ring.descRing.set (w.completedSlots % w.dev.cfg.size) usedDesc
  }
  have hinOrd_chk : (w.dev.cfg.features.inOrder &&
      (w.dev.inFlight.head?.map PackedInFlightReq.bufferId != some ireq.bufferId)) = false := by
    cases hio : w.dev.cfg.features.inOrder
    · simp
    · rw [hinOrd hio]; simp
  have hdev_eq : stepPackedDevice pol ram w.ring w.dev (.completeUsed ireq.bufferId bytesWritten) =
      (ring1, dev1, .completed ireq.bufferId bytesWritten usedAt) := by
    dsimp only [stepPackedDevice]
    have hsq : stepPackedQueue pol ram w.dev (.completeUsed ireq.bufferId bytesWritten) =
        (dev1, .completed ireq.bufferId bytesWritten usedAt) := by
      unfold stepPackedQueue
      have hnr : (PackedQueueAction.completeUsed ireq.bufferId bytesWritten != .resetQueue &&
          w.dev.needsReset) = false := by simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]
      dsimp only
      rw [hfind_ireq]
      dsimp only
      rw [ite_eq_right (by simp [hinOrd_chk]), ite_eq_right (by omega), ite_eq_right (by omega)]
      dsimp only [dev1, usedAt, nextUsed, releasedSlots]
      rw [hinv.dev_used_eq, packedPos_advance, packedPos_index hsz w.completedSlots]
    rw [hsq]
    dsimp only [ring1, usedDesc, writeFlag, usedAt]
    rw [packedPos_index hsz w.completedSlots]
  have hstep_coupled : stepPackedCoupled pol ram w (.devCompleteById ireq.bufferId bytesWritten) =
      ({ w with ring := ring1, dev := dev1, completedSlots := w.completedSlots + ireq.slotCount },
       .devStep (.completed ireq.bufferId bytesWritten usedAt)) := by
    dsimp only [stepPackedCoupled]
    by_cases hio : w.dev.cfg.features.inOrder = true
    · rw [ite_eq_left hio]
      cases hinF : w.dev.inFlight with
      | nil => rw [hinF] at hmem; cases hmem
      | cons r0 rest =>
        have hh := hinOrd hio
        rw [hinF] at hh; simp at hh; subst hh
        dsimp only
        have hc : (r0.bufferId == r0.bufferId && decide (bytesWritten ≤ r0.writableCap) &&
            decide (bytesWritten < U32_MOD)) = true := by simp [hcap, hbw_u32]
        rw [ite_eq_left hc, hdev_eq]
    · rw [ite_eq_right hio, hfind_ireq]
      dsimp only
      have hc : (decide (bytesWritten ≤ ireq.writableCap) && decide (bytesWritten < U32_MOD)) = true := by
        simp [hcap, hbw_u32]
      rw [ite_eq_left hc, hdev_eq]
  have hstep_all := stepPackedCoupled_preserves_inv_and_never_faults pol ram w
    (.devCompleteById ireq.bufferId bytesWritten) hinv
  rw [hstep_coupled] at hstep_all
  have hinv1 := hstep_all.1
  let w1 : PackedCoupledWorld := {
    w with ring := ring1, dev := dev1, completedSlots := w.completedSlots + ireq.slotCount
  }
  let newComp : PackedCompletedEntry := { req := pair.1, writtenBytes := bytesWritten }
  let wit1 : PackedCoupledWitness pol ram w1 := {
    completedEntries := wit.completedEntries ++ [newComp]
    inFlightPairs    := wit.inFlightPairs.erase pair
    unpopped         := wit.unpopped
    comp_span        := by
      dsimp only [w1, newComp]
      unfold packedCompletedSpan
      have hsp := wit.comp_span; unfold packedCompletedSpan at hsp
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
      rw [hmatch.2.1, hpair2]
      have := hinv.c_le_u; omega
    inflight_eq      := by
      dsimp only [w1, dev1]
      rw [wit.inflight_eq, ← hpair2]
      exact (map_snd_erase_of_nodup_pair
        (fun r => r.bufferId) (fun r => r.bufferId)
        (fun p hp => (wit.inflight_match p hp).1)
        hinF1_nodup hp_mem).symm
    inflight_span    := by
      dsimp only [w1]
      have her_sum : packedInFlightSpan (wit.inFlightPairs.erase pair) + pair.1.slotCount =
          packedInFlightSpan wit.inFlightPairs :=
        sum_erase_of_nodup_key (fun p => p.1.bufferId) (fun p => p.1.slotCount) hinF1_nodup hp_mem
      rw [wit.inflight_span, hmatch.2.1, hpair2] at her_sum
      omega
    unpopped_span    := wit.unpopped_span
    inflight_match   := by
      intro p hp
      exact wit.inflight_match p ((mem_erase_iff_of_nodup_key (fun q => q.1.bufferId) hinF1_nodup pair p).mp hp).1
    all_nodup        := by
      have hall := wit.all_nodup
      simp only [List.map_append, List.map_singleton] at hall ⊢
      have hc_nd := (List.nodup_append.mp (List.nodup_append.mp hall).1).1
      have hu_nd := (List.nodup_append.mp hall).2.1
      have hci_disj := (List.nodup_append.mp (List.nodup_append.mp hall).1).2.2
      have hciu_disj := (List.nodup_append.mp hall).2.2
      have hp1_in_i : pair.1.bufferId ∈ (wit.inFlightPairs.map Prod.fst).map (fun r => r.bufferId) :=
        List.mem_map.mpr ⟨pair.1, List.mem_map.mpr ⟨pair, hp_mem, rfl⟩, rfl⟩
      have her_nd : (((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.bufferId)).Nodup := by
        rw [List.map_map]; exact nodup_key_erase (fun q => q.1.bufferId) hinF1_nodup pair
      have her_sub : ∀ x ∈ ((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.bufferId),
          x ∈ (wit.inFlightPairs.map Prod.fst).map (fun r => r.bufferId) ∧ x ≠ pair.1.bufferId := by
        intro x hx; simp only [List.mem_map] at hx
        rcases hx with ⟨r, ⟨q, hq_er, rfl⟩, rfl⟩
        have ⟨hq_in, hq_ne⟩ := (mem_erase_iff_of_nodup_key (fun z => z.1.bufferId) hinF1_nodup pair q).mp hq_er
        refine ⟨List.mem_map.mpr ⟨q.1, List.mem_map.mpr ⟨q, hq_in, rfl⟩, rfl⟩, ?_⟩
        intro hkeq; exact hq_ne (eq_of_mem_nodup_key (fun z => z.1.bufferId) hinF1_nodup hq_in hp_mem hkeq)
      have h1 : ((wit.completedEntries.map (·.req)).map (fun r => r.bufferId) ++ [pair.1.bufferId]).Nodup := by
        rw [List.nodup_append]; refine ⟨hc_nd, by simp [List.Nodup], ?_⟩
        intro x hx y hy hxy; simp only [List.mem_singleton] at hy; subst hy; subst hxy
        exact hci_disj _ hx _ hp1_in_i rfl
      have h2 : (((wit.completedEntries.map (·.req)).map (fun r => r.bufferId) ++ [pair.1.bufferId]) ++
          ((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.bufferId)).Nodup := by
        rw [List.nodup_append]; refine ⟨h1, her_nd, ?_⟩
        intro x hx y hy hxy; subst hxy; have ⟨hy_in, hy_ne⟩ := her_sub x hy
        rcases List.mem_append.mp hx with hx_c | hx_p
        · exact hci_disj x hx_c x hy_in rfl
        · simp only [List.mem_singleton] at hx_p; exact hy_ne hx_p
      rw [List.nodup_append]; refine ⟨h2, hu_nd, ?_⟩
      intro x hx y hy hxy; subst hxy
      rcases List.mem_append.mp hx with hx_cp | hx_er
      · rcases List.mem_append.mp hx_cp with hx_c | hx_p
        · exact hciu_disj x (List.mem_append_left _ hx_c) x hy rfl
        · simp only [List.mem_singleton] at hx_p; subst hx_p
          exact hciu_disj _ (List.mem_append_right _ hp1_in_i) _ hy rfl
      · exact hciu_disj x (List.mem_append_right _ (her_sub x hx_er).1) x hy rfl
    active_nodup     := wit.active_nodup
    active_len       := by
      dsimp only [w1]
      rw [wit.active_len]
      simp only [List.length_append, List.length_map, List.length_singleton, List.length_erase_of_mem hp_mem]
      have hpos : wit.inFlightPairs.length ≥ 1 := by
        cases hps : wit.inFlightPairs with
        | nil => rw [hps] at hp_mem; cases hp_mem
        | cons _ _ => simp
      omega
    active_mem       := by
      intro r; dsimp only [w1]; rw [wit.active_mem r]
      simp only [List.mem_append, List.map_append, List.map_singleton, List.mem_singleton]
      constructor
      · rintro ((hr_c | hr_i) | hr_u)
        · exact Or.inl (Or.inl (Or.inl hr_c))
        · by_cases hrp : r = pair.1
          · subst hrp; exact Or.inl (Or.inl (Or.inr rfl))
          · refine Or.inl (Or.inr ?_)
            simp only [List.mem_map] at hr_i ⊢
            rcases hr_i with ⟨q, hq_in, rfl⟩
            exact ⟨q, (mem_erase_iff_of_nodup_key (fun z => z.1.bufferId) hinF1_nodup pair q).mpr
              ⟨hq_in, fun hqe => hrp (congrArg Prod.fst hqe)⟩, rfl⟩
        · exact Or.inr hr_u
      · rintro (((hr_c | rfl) | hr_er) | hr_u)
        · exact Or.inl (Or.inl hr_c)
        · exact Or.inl (Or.inr (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩))
        · simp only [List.mem_map] at hr_er
          rcases hr_er with ⟨q, hq_er, rfl⟩
          exact Or.inl (Or.inr (List.mem_map.mpr ⟨q, ((mem_erase_iff_of_nodup_key (fun z => z.1.bufferId) hinF1_nodup pair q).mp hq_er).1, rfl⟩))
        · exact Or.inr hr_u
    reqs_valid       := wit.reqs_valid
    completed_ok     := by
      dsimp only [w1, dev1, ring1, usedDesc, writeFlag, usedAt]
      have hcu_eq : w.consumedSlots + packedCompletedSpan wit.completedEntries = w.completedSlots := by
        rw [wit.comp_span]; have := hinv.c_le_u; omega
      have hbid_eq : pair.1.bufferId = ireq.bufferId := by rw [hmatch.1, hpair2]
      have hcap1 : bytesWritten ≤ pair.1.writableCap := by rw [hmatch.2.2.2.2, hpair2]; exact hcap
      have hwin : packedCompletedSpan wit.completedEntries + newComp.req.slotCount ≤ w.dev.cfg.size := by
        dsimp only [newComp]
        rw [wit.comp_span, hmatch.2.1, hpair2]
        have hs := hsc_le_inF; have hc := hinv.c_le_u; have hu := hinv.u_le_a
        have ha := hinv.a_le_p; have hp := hinv.p_le_cap
        omega
      have hsnoc := PackedCompletedListOk_snoc (cNew := newComp) hsz hinv.ring_len wit.completed_ok hsc_pos1 hcap1 hwin
      dsimp only [newComp] at hsnoc
      rw [hcu_eq, hbid_eq] at hsnoc
      exact hsnoc
    unpopped_ok      := by
      dsimp only [w1, dev1, ring1]
      apply PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok
      · intro p hp
        exact ((mem_erase_iff_of_nodup_key (fun z => z.1.bufferId) hinF1_nodup pair p).mp hp).1
      · intro q hq_lo hq_hi
        rw [wit.unpopped_span] at hq_hi
        have hsc_pos_i : 0 < ireq.slotCount := by rw [← hpair2, ← hmatch.2.1]; exact hsc_pos1
        have hne_mod : w.completedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size :=
          mod_ne_of_lt_sub (by omega)
            (by have hc := hinv.c_le_u; have hp := hinv.p_le_cap; omega)
        exact List.getElem?_set_ne hne_mod
      · intro _ _ _; rfl
  }
  have hfuel0 : w.completedSlots - w.consumedSlots ≤ w.drv.cfg.size := by
    rw [hinv.cfg_eq]; have hu := hinv.u_le_a; have ha := hinv.a_le_p; have hp := hinv.p_le_cap; omega
  have hfuel1 : w1.completedSlots - w1.consumedSlots ≤ w1.drv.cfg.size := by
    have hcfg1 := hinv1.cfg_eq; have hu1 := hinv1.u_le_a; have ha1 := hinv1.a_le_p; have hp1 := hinv1.p_le_cap
    dsimp only [w1, dev1] at hcfg1 hu1 ha1 hp1 ⊢; rw [hcfg1]; omega
  have hdr0 := packedCoupled_drainAllUsed_drains_to_empty hinv hfuel0
  have hdr1 := packedCoupled_drainAllUsed_drains_to_empty hinv1 hfuel1
  have hel0 := packedCoupled_drainAllUsed_elems_eq_witness wit hinv hfuel0
  have hel1 := packedCoupled_drainAllUsed_elems_eq_witness wit1 hinv1 hfuel1
  rw [hstep_coupled]
  dsimp only
  cases hd0 : packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv with
  | mk drv0 priorElems =>
    cases hd1 : packedDrvDrainAllUsed w.drv.cfg.size ring1 w.drv with
    | mk drvF allElems =>
      rw [hd0] at hdr0 hel0
      dsimp only [w1] at hdr1 hel1
      rw [hd1] at hdr1 hel1
      dsimp only at hdr0 hdr1 hel0 hel1 ⊢
      refine ⟨hinv1, rfl, hdr0.2.1, ?_, hdr1.2.1, hdr1.2.2.1⟩
      rw [hel1, hel0, List.map_append, List.map_singleton]
      dsimp only [newComp]
      rw [hmatch.1, hpair2]

/-! ## 2. Symmetric Device-Side Available-Buffer Drain & Dekker Race-Window Kick Completeness -/

/-- Non-normative reference fuel-bounded Split Device available-ring drain loop witnessing
    §2.7.6 / §2.7.10.2 polling completeness (kept in `StrongTheorems` rather than `Spec/` so
    concrete polling loop structure is never conflated with mandatory OASIS device rules). -/
def splitDevDrainAllAvail
    (fuel : Nat) (pol : QueuePolicy) (ram : RamLayout)
    (ring : SplitSharedRing) (dev : SplitDevState) :
    SplitSharedRing × SplitDevState × List SplitInFlightReq :=
  match fuel with
  | 0 => (ring, dev, [])
  | fuel' + 1 =>
    let (ring1, dev1, out) := stepSplitDevice pol ram ring dev .popAvail
    match out with
    | .popped req =>
      let (ringFinal, devFinal, rest) := splitDevDrainAllAvail fuel' pol ram ring1 dev1
      (ringFinal, devFinal, req :: rest)
    | _ => (ring1, dev1, [])

/-- Non-normative reference Split Device disable-drain-enable-recheck routine witnessing that
    OASIS §2.7.10.2 available-buffer notification suppression (analogous to the §2.7.14 `\begin{note}`
    pattern) admits a lost-kick-free polling realization. -/
def splitDevDrainAvailWithRecheck
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : SplitSharedRing) (ringAfterEnable : SplitSharedRing)
    (dev : SplitDevState) : SplitSharedRing × SplitDevState × List SplitInFlightReq :=
  let (_, dev1, batch1) := splitDevDrainAllAvail dev.cfg.size pol ram ring dev
  let (reenabledRing, devArmed, _) :=
    stepSplitDevice pol ram ringAfterEnable dev1 (.updateAvailEvent 0 dev1.nextAvail)
  if devArmed.nextAvail == reenabledRing.availIdx then
    (reenabledRing, devArmed, batch1)
  else
    let (ring2, dev2, batch2) :=
      splitDevDrainAllAvail devArmed.cfg.size pol ram reenabledRing devArmed
    let (finalRing, devFinal, _) :=
      stepSplitDevice pol ram ring2 dev2 (.updateAvailEvent 0 dev2.nextAvail)
    (finalRing, devFinal, batch1 ++ batch2)

/-- **Split Device Drain-All-Available Completeness Theorem (§2.7.6, §2.7.10.2)**:
    In any reachable `SplitCoupledInv` world `w` and any `fuel >= w.totalPublished - w.totalPopped`
    (in particular `fuel = w.dev.cfg.size`), `splitDevDrainAllAvail fuel pol ram w.ring w.dev`:
    1. Leaves `w.ring` untouched,
    2. Pops all `w.totalPublished - w.totalPopped` pending available chains into `dev'.inFlight`,
    3. Synchronizes `dev'.nextAvail = w.ring.availIdx` so the next `.popAvail` returns `.spuriousKick`, and
    4. Preserves `SplitCoupledInv` at `totalPopped = w.totalPublished`! -/
@[oasis_helper] theorem splitCoupled_drainAllAvail_drains_to_empty
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld} {fuel : Nat}
    (hinv : SplitCoupledInv pol ram w)
    (hfuel : w.totalPublished - w.totalPopped ≤ fuel) :
    let (ring', dev', popped) := splitDevDrainAllAvail fuel pol ram w.ring w.dev
    ring' = w.ring ∧
    popped.length = w.totalPublished - w.totalPopped ∧
    dev'.inFlight = w.dev.inFlight ++ popped ∧
    dev'.cfg = w.dev.cfg ∧
    dev'.nextAvail = w.ring.availIdx ∧
    stepSplitDevice pol ram ring' dev' .popAvail = (ring', dev', .spuriousKick) ∧
    SplitCoupledInv pol ram { w with dev := dev', totalPopped := w.totalPublished } := by
  induction fuel generalizing w with
  | zero =>
    have hap : w.totalPublished = w.totalPopped := by have := hinv.a_le_p; omega
    unfold splitDevDrainAllAvail
    dsimp only
    have hsp : stepSplitDevice pol ram w.ring w.dev .popAvail = (w.ring, w.dev, .spuriousKick) := by
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
      have hp0 : ((w.ring.availIdx - w.dev.nextAvail).toNat == 0) = true := by
        rw [hinv.ring_avail_eq, hinv.dev_avail_eq, hap,
            mod16Sub_ofNat_eq_sub (Nat.le_refl _) (by unfold U16_MOD; omega)]
        simp
      rw [ite_eq_left hp0]
      unfold stepSplitQueue
      have hnr : (SplitQueueAction.popAvail w.ring.availIdx 0 [] [] != .resetQueue &&
          w.dev.needsReset) = false := by simp [hinv.no_fault.1]
      rw [ite_eq_right (by rw [hnr]; decide)]
      dsimp only
      have hm : (w.ring.availIdx - w.dev.nextAvail).toNat = 0 := beq_iff_eq.mp hp0
      rw [hm]; simp
    refine ⟨rfl, by simp; omega, by simp, rfl, ?_, hsp, ?_⟩
    · rw [hinv.dev_avail_eq, hinv.ring_avail_eq, hap]
    · have hw_eq : ({ w with dev := w.dev, totalPopped := w.totalPublished } : SplitCoupledWorld) = w := by
        cases w; dsimp only at hap ⊢; subst hap; rfl
      rw [hw_eq]; exact hinv
  | succ fuel' ih =>
    unfold splitDevDrainAllAvail
    by_cases hap : w.totalPublished = w.totalPopped
    · have hsp : stepSplitDevice pol ram w.ring w.dev .popAvail = (w.ring, w.dev, .spuriousKick) := by
        dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
        have hp0 : ((w.ring.availIdx - w.dev.nextAvail).toNat == 0) = true := by
          rw [hinv.ring_avail_eq, hinv.dev_avail_eq, hap,
              mod16Sub_ofNat_eq_sub (Nat.le_refl _) (by unfold U16_MOD; omega)]
          simp
        rw [ite_eq_left hp0]
        unfold stepSplitQueue
        have hnr : (SplitQueueAction.popAvail w.ring.availIdx 0 [] [] != .resetQueue &&
            w.dev.needsReset) = false := by simp [hinv.no_fault.1]
        rw [ite_eq_right (by rw [hnr]; decide)]
        dsimp only
        have hm : (w.ring.availIdx - w.dev.nextAvail).toNat = 0 := beq_iff_eq.mp hp0
        rw [hm]; simp
      rw [hsp]
      dsimp only
      refine ⟨rfl, by simp; omega, by simp, rfl, ?_, hsp, ?_⟩
      · rw [hinv.dev_avail_eq, hinv.ring_avail_eq, hap]
      · have hw_eq : ({ w with dev := w.dev, totalPopped := w.totalPublished } : SplitCoupledWorld) = w := by
          cases w; dsimp only at hap ⊢; subst hap; rfl
        rw [hw_eq]; exact hinv
    · have ha_lt_p : w.totalPopped < w.totalPublished := by have := hinv.a_le_p; omega
      have ⟨_, hsz_max⟩ := splitWF_size_bounds hinv.wf
      have hpend_pos : 0 < (w.ring.availIdx - w.dev.nextAvail).toNat := by
        rw [hinv.ring_avail_eq, hinv.dev_avail_eq,
            mod16Sub_ofNat_eq_sub hinv.a_le_p
              (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega)]
        omega
      have hstep0 := stepSplitCoupled_preserves_inv_and_never_faults pol ram w .devPopAvail hinv
      dsimp only [stepSplitCoupled] at hstep0
      cases hpop : stepSplitDevice pol ram w.ring w.dev .popAvail with
      | mk ring1 rest1 =>
        cases rest1 with
        | mk dev1 out1 =>
          rw [hpop] at hstep0
          dsimp only at hstep0 ⊢
          rcases hstep0 with ⟨hinv1, hf1, hf2, _, _⟩
          have hring_eq : ring1 = w.ring := by
            dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents] at hpop
            split at hpop
            · injection hpop with h _; exact h.symm
            · injection hpop with h _; exact h.symm
          -- Since `pending > 0` and `out1` neither faults nor halts, `out1` MUST be `.popped req`!
          have hout_popped : ∃ req, out1 = .popped req ∧ dev1.inFlight = w.dev.inFlight ++ [req] := by
            dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents] at hpop
            have hp_f : ((w.ring.availIdx - w.dev.nextAvail).toNat == 0) = false := by
              simp only [beq_eq_false_iff_ne]; omega
            rw [ite_eq_right (by rw [hp_f]; decide)] at hpop
            injection hpop with _ hp_dev_out
            have hq : stepSplitQueue pol ram w.dev
                (.popAvail w.ring.availIdx
                  ((w.ring.availRing[if w.dev.cfg.size == 0 then 0 else w.dev.nextAvail.toNat % w.dev.cfg.size]?).getD 0)
                  (indexedDescs w.ring.descTable)
                  (lookupIndTable w.ring.indTables
                    ((w.ring.availRing[if w.dev.cfg.size == 0 then 0 else w.dev.nextAvail.toNat % w.dev.cfg.size]?).getD 0).toNat)) =
                (dev1, out1) := hp_dev_out
            have hsz0 : (w.dev.cfg.size == 0) = false := by
              have hpos := (splitWF_size_bounds hinv.wf).1
              simp; omega
            unfold stepSplitQueue at hq
            simp only [hinv.no_fault.1, hsz0, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hq
            split at hq
            · injection hq with _ ho; exact False.elim (hf1 _ (congrArg SplitCoupledOutcome.devStep ho.symm))
            · rw [ite_eq_right (by rw [hp_f]; decide)] at hq
              split at hq
              · injection hq with _ ho; exact False.elim (hf1 _ (congrArg SplitCoupledOutcome.devStep ho.symm))
              · split at hq
                · injection hq with _ ho; exact False.elim (hf1 _ (congrArg SplitCoupledOutcome.devStep ho.symm))
                · split at hq
                  · injection hq with _ ho; exact False.elim (hf1 _ (congrArg SplitCoupledOutcome.devStep ho.symm))
                  · cases hcs : chainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
                      (oracleOfSplitList (indexedDescs w.ring.descTable))
                      (oracleOfSplitList (lookupIndTable w.ring.indTables
                        ((w.ring.availRing[w.dev.nextAvail.toNat % w.dev.cfg.size]?).getD 0).toNat))
                      ((w.ring.availRing[w.dev.nextAvail.toNat % w.dev.cfg.size]?).getD 0).toNat with
                    | error _ =>
                      rw [hcs] at hq
                      injection hq with _ ho
                      exact False.elim (hf1 _ (congrArg SplitCoupledOutcome.devStep ho.symm))
                    | ok vc =>
                      rw [hcs] at hq
                      dsimp only at hq
                      split at hq
                      · injection hq with _ ho; exact False.elim (hf1 _ (congrArg SplitCoupledOutcome.devStep ho.symm))
                      · split at hq
                        · injection hq with _ ho; exact False.elim (hf1 _ (congrArg SplitCoupledOutcome.devStep ho.symm))
                        · split at hq
                          · injection hq with _ ho; exact False.elim (hf1 _ (congrArg SplitCoupledOutcome.devStep ho.symm))
                          · injection hq with hd1 ho; exact ⟨_, ho.symm, by rw [← hd1]⟩
          rcases hout_popped with ⟨req1, hout_eq, hinf1⟩
          subst hout_eq
          subst hring_eq
          dsimp only at hinv1 ⊢
          have hcfg1 : dev1.cfg = w.dev.cfg := hinv1.cfg_eq.symm.trans hinv.cfg_eq
          have hih := ih hinv1 (by dsimp only; omega)
          dsimp only at hih
          cases hd : splitDevDrainAllAvail fuel' pol ram w.ring dev1 with
          | mk ringF restF =>
            cases restF with
            | mk devF poppedRest =>
              rw [hd] at hih
              dsimp only at hih ⊢
              rcases hih with ⟨hringF, hlenF, hinfF, hcfgF, hnaF, hspF, hinvF⟩
              refine ⟨hringF, by simp [hlenF]; omega, ?_, hcfgF.trans hcfg1, hnaF, hspF, hinvF⟩
              rw [hinfF, hinf1, List.append_assoc]; rfl

/-- Predicate characterizing pure Driver-side actions in `SplitCoupledAction` (which never touch `w.dev`). -/
def isSplitDrvOnlyAction : SplitCoupledAction → Bool
  | .drvPublishDirect _ _ | .drvPublishIndirect _ _ _
  | .drvReceiveUsedNotify | .drvConsumeUsed | .drvSetUsedNotifyHints _ _ => true
  | _ => false

@[oasis_helper] theorem runSplitCoupledTrace_drv_preserves_dev
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (acts : List SplitCoupledAction) (hdrv : ∀ a ∈ acts, isSplitDrvOnlyAction a = true)
    (hinv : SplitCoupledInv pol ram w) :
    let w' := (runSplitCoupledTrace pol ram w acts).1
    SplitCoupledInv pol ram w' ∧
    w'.dev = w.dev ∧
    w'.totalPopped = w.totalPopped ∧
    w'.totalCompleted = w.totalCompleted ∧
    w.totalPublished ≤ w'.totalPublished := by
  induction acts generalizing w with
  | nil => exact ⟨hinv, rfl, rfl, rfl, Nat.le_refl _⟩
  | cons a rest ih =>
    have ha := hdrv a List.mem_cons_self
    have hstep_all := stepSplitCoupled_preserves_inv_and_never_faults pol ram w a hinv
    have ⟨hdev1, hpop1, hcomp1, hpub1⟩ :
        (stepSplitCoupled pol ram w a).1.dev = w.dev ∧
        (stepSplitCoupled pol ram w a).1.totalPopped = w.totalPopped ∧
        (stepSplitCoupled pol ram w a).1.totalCompleted = w.totalCompleted ∧
        w.totalPublished ≤ (stepSplitCoupled pol ram w a).1.totalPublished := by
      cases a <;> simp [isSplitDrvOnlyAction] at ha
      · dsimp only [stepSplitCoupled]
        cases splitDrvPublishDirectBuffer pol ram w.ring w.drv _ _ with
        | none => exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
        | some v => rcases v with ⟨_, _, _⟩; exact ⟨rfl, rfl, rfl, Nat.le_succ _⟩
      · dsimp only [stepSplitCoupled]
        cases splitDrvPublishIndirect pol ram w.ring w.drv _ _ _ with
        | none => exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
        | some v => rcases v with ⟨_, _, _⟩; exact ⟨rfl, rfl, rfl, Nat.le_succ _⟩
      · exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
      · dsimp only [stepSplitCoupled]
        cases splitDrvConsumeUsed w.ring w.drv <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
      · dsimp only [stepSplitCoupled]
        cases splitDrvSetUsedNotifyHints w.ring w.drv _ _ <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
    unfold runSplitCoupledTrace
    cases hs : stepSplitCoupled pol ram w a with
    | mk w1 out1 =>
      rw [hs] at hstep_all hdev1 hpop1 hcomp1 hpub1
      dsimp only at hdev1 hpop1 hcomp1 hpub1 ⊢
      obtain ⟨hinvF, hdevF, hpopF, hcompF, hpubF⟩ :=
        ih w1 (fun x hx => hdrv x (List.mem_cons_of_mem _ hx)) hstep_all.1
      exact ⟨hinvF, hdevF.trans hdev1, hpopF.trans hpop1, hcompF.trans hcomp1, Nat.le_trans hpub1 hpubF⟩

/-- **Split §2.7.10.2 Device Dekker Disable-Drain-Enable-Recheck Kick Completeness Theorem**:
    Starting from any reachable `SplitCoupledInv` world `w0`, suppose Phase 1 drains `w0.ring` while
    the Driver concurrently executes **any** finite sequence of Driver actions `raceActs`
    (publishing `m >= 0` additional requests in the race window before `avail_event` / `used.flags`
    are updated). Then `splitDevDrainAvailWithRecheck pol ram w0.ring wRace.ring w0.dev`:
    1. Drains **both** the initial `w0.totalPublished - w0.totalPopped` requests and all `m`
       concurrent race-window publications (`popped.length = wRace.totalPublished - w0.totalPopped`,
       `devFinal.inFlight = w0.dev.inFlight ++ popped`),
    2. Synchronizes `devFinal.nextAvail = wRace.ring.availIdx` (`stepSplitDevice ... .popAvail = .spuriousKick`),
    3. Arms `finalRing.usedFlags = 0` and `finalRing.availEvent = wRace.drv.availIdxShadow` while
       preserving `SplitCoupledInv`, and
    4. Guarantees that after the Driver synchronizes `lastNotifiedAvail` (via `splitDrvCheckAvailNotify`),
       any subsequent `k > 0` published buffers fire `shouldKick = true` with **zero lost kicks**! -/
@[oasis_helper] theorem splitCoupled_drainAvailWithRecheck_complete_and_kick
    (pol : QueuePolicy) (ram : RamLayout) (w0 : SplitCoupledWorld)
    (raceActs : List SplitCoupledAction)
    (hinv0 : SplitCoupledInv pol ram w0)
    (hrace_drv : ∀ a ∈ raceActs, isSplitDrvOnlyAction a = true) :
    let (_, dev1, _) := splitDevDrainAllAvail w0.dev.cfg.size pol ram w0.ring w0.dev
    let w1 : SplitCoupledWorld := { w0 with dev := dev1, totalPopped := w0.totalPublished }
    let wRace := (runSplitCoupledTrace pol ram w1 raceActs).1
    let (finalRing, devFinal, popped) :=
      splitDevDrainAvailWithRecheck pol ram w0.ring wRace.ring w0.dev
    popped.length = wRace.totalPublished - w0.totalPopped ∧
    devFinal.inFlight = w0.dev.inFlight ++ popped ∧
    devFinal.nextAvail = wRace.ring.availIdx ∧
    stepSplitDevice pol ram finalRing devFinal .popAvail = (finalRing, devFinal, .spuriousKick) ∧
    finalRing.usedFlags = 0 ∧
    finalRing.availEvent = wRace.drv.availIdxShadow ∧
    SplitCoupledInv pol ram
      { wRace with ring := finalRing, dev := devFinal, totalPopped := wRace.totalPublished } ∧
    (∀ (drvAfter : SplitDriverState),
      let drvSync := (splitDrvCheckAvailNotify finalRing wRace.drv).1
      drvAfter.lastNotifiedAvail = drvSync.lastNotifiedAvail →
      drvAfter.publishedSinceNotify > 0 →
      drvAfter.availIdxShadow = drvAfter.lastNotifiedAvail + BitVec.ofNat 16 drvAfter.publishedSinceNotify →
      (splitDrvCheckAvailNotify finalRing drvAfter).2 = true) := by
  have hfuel1 : w0.totalPublished - w0.totalPopped ≤ w0.dev.cfg.size := by
    have := hinv0.c_le_u; have := hinv0.u_le_a; have := hinv0.p_le_cap; omega
  have hdrain1 := splitCoupled_drainAllAvail_drains_to_empty hinv0 hfuel1
  cases hd1 : splitDevDrainAllAvail w0.dev.cfg.size pol ram w0.ring w0.dev with
  | mk ring1 rest1 =>
    cases rest1 with
    | mk dev1 batch1 =>
      rw [hd1] at hdrain1
      dsimp only at hdrain1 ⊢
      rcases hdrain1 with ⟨_, hb1_len, hb1_inf, hdev1_cfg, _, _, hinv1⟩
      let w1 : SplitCoupledWorld := { w0 with dev := dev1, totalPopped := w0.totalPublished }
      obtain ⟨hinvR, hdevR, hpopR, _, hpubR⟩ :=
        runSplitCoupledTrace_drv_preserves_dev pol ram w1 raceActs hrace_drv hinv1
      let wRace := (runSplitCoupledTrace pol ram w1 raceActs).1
      change SplitCoupledInv pol ram wRace at hinvR
      change wRace.dev = dev1 at hdevR
      change wRace.totalPopped = w0.totalPublished at hpopR
      change w0.totalPublished ≤ wRace.totalPublished at hpubR
      unfold splitDevDrainAvailWithRecheck
      rw [hd1]
      dsimp only
      -- Evaluate `stepSplitDevice pol ram wRace.ring dev1 (.updateAvailEvent 0 dev1.nextAvail)`
      have huf_ok : splitDeviceUsedFlagsCheck dev1.cfg.features 0 = true := by
        unfold splitDeviceUsedFlagsCheck; cases dev1.cfg.features.eventIdx <;> rfl
      have hupd1 : stepSplitDevice pol ram wRace.ring dev1 (.updateAvailEvent 0 dev1.nextAvail) =
          ({ wRace.ring with usedFlags := 0, availEvent := dev1.nextAvail },
           { dev1 with usedFlags := 0, availEvent := dev1.nextAvail },
           .eventIdxUpdated) := by
        dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
        unfold stepSplitQueue
        have hnr1 : dev1.needsReset = false := by rw [← hdevR]; exact hinvR.no_fault.1
        have hnotReset : (SplitQueueAction.updateAvailEvent 0 dev1.nextAvail != .resetQueue &&
            dev1.needsReset) = false := by simp [hnr1]
        rw [ite_eq_right (by rw [hnotReset]; decide)]
        dsimp only
        rw [huf_ok]; simp
      rw [hupd1]
      dsimp only
      let reenabledRing : SplitSharedRing := { wRace.ring with usedFlags := 0, availEvent := dev1.nextAvail }
      let devArmed : SplitDevState := { dev1 with usedFlags := 0, availEvent := dev1.nextAvail }
      have hinv_reen : SplitCoupledInv pol ram { wRace with ring := reenabledRing, dev := devArmed } := by
        have hstep_u := stepSplitCoupled_preserves_inv_and_never_faults pol ram wRace
          (.devUpdateAvailEvent 0 dev1.nextAvail) hinvR
        dsimp only [stepSplitCoupled] at hstep_u
        rw [hdevR, huf_ok] at hstep_u
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hupd1] at hstep_u
        exact hstep_u.1
      have ⟨_, hsz_maxR⟩ := splitWF_size_bounds hinvR.wf
      by_cases hrechk : (devArmed.nextAvail == reenabledRing.availIdx) = true
      · rw [ite_eq_left hrechk]
        have heq_u16 : dev1.nextAvail = wRace.ring.availIdx := beq_iff_eq.mp hrechk
        have hno_race_pub : wRace.totalPublished = w0.totalPublished := by
          have hmod0 : (wRace.ring.availIdx - wRace.dev.nextAvail).toNat = 0 := by
            rw [hdevR, heq_u16]; simp
          rw [hinvR.ring_avail_eq, hinvR.dev_avail_eq,
              mod16Sub_ofNat_eq_sub hinvR.a_le_p
                (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_maxR; have := hinvR.c_le_u; have := hinvR.u_le_a; have := hinvR.p_le_cap; omega),
              hpopR] at hmod0
          omega
        have hsp_final : stepSplitDevice pol ram reenabledRing devArmed .popAvail =
            (reenabledRing, devArmed, .spuriousKick) := by
          dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents, reenabledRing, devArmed]
          rw [← heq_u16]
          have hm0 : (dev1.nextAvail - dev1.nextAvail).toNat = 0 := by
            simp
          rw [hm0]; simp only [beq_self_eq_true, ↓reduceIte]
          unfold stepSplitQueue
          have hnr1 : dev1.needsReset = false := by rw [← hdevR]; exact hinvR.no_fault.1
          have hnotReset : (SplitQueueAction.popAvail dev1.nextAvail 0 [] [] != .resetQueue &&
              dev1.needsReset) = false := by simp [hnr1]
          rw [ite_eq_right (by rw [hnotReset]; decide)]; dsimp only
          rw [hm0]; simp
        have hev_eq : dev1.nextAvail = wRace.drv.availIdxShadow := by
          rw [heq_u16, hinvR.ring_avail_eq, ← hinvR.drv_avail_eq]
        have hinv_post : SplitCoupledInv pol ram
            { wRace with ring := reenabledRing, dev := devArmed, totalPopped := wRace.totalPublished } := by
          have hsame : ({ wRace with ring := reenabledRing, dev := devArmed, totalPopped := wRace.totalPublished } : SplitCoupledWorld) =
              { wRace with ring := reenabledRing, dev := devArmed } := by
            rw [hno_race_pub, ← hpopR]
          rw [hsame]; exact hinv_reen
        refine ⟨by rw [hb1_len, hno_race_pub], hb1_inf, heq_u16, hsp_final, rfl, hev_eq, hinv_post, ?_⟩
        intro drvAfter hlast_a hpos_a hnext_a
        exact splitDrvCheckAvailNotify_armed_fires reenabledRing drvAfter hpos_a hnext_a (by
          cases drvAfter.cfg.features.eventIdx
          · rfl
          · simp only [↓reduceIte]; dsimp only [reenabledRing, splitDrvCheckAvailNotify] at hlast_a ⊢
            rw [hev_eq, ← hlast_a])
      · rw [ite_eq_right hrechk]
        have hfuel2 : ({ wRace with ring := reenabledRing, dev := devArmed }).totalPublished -
            ({ wRace with ring := reenabledRing, dev := devArmed }).totalPopped ≤
            devArmed.cfg.size := by
          have hc := hinv_reen.c_le_u
          have hu := hinv_reen.u_le_a
          have hp := hinv_reen.p_le_cap
          dsimp only at hc hu hp ⊢
          omega
        have hdrain2 := splitCoupled_drainAllAvail_drains_to_empty hinv_reen hfuel2
        dsimp only at hdrain2
        cases hd2 : splitDevDrainAllAvail devArmed.cfg.size pol ram reenabledRing devArmed with
        | mk ring2 rest2 =>
          cases rest2 with
          | mk dev2 batch2 =>
            rw [hd2] at hdrain2
            dsimp only at hdrain2 ⊢
            rcases hdrain2 with ⟨hring2_eq, hb2_len, hb2_inf, hdev2_cfg, hdev2_na, hsp2, hinv2⟩
            have huf2_ok : splitDeviceUsedFlagsCheck dev2.cfg.features 0 = true := by
              unfold splitDeviceUsedFlagsCheck; cases dev2.cfg.features.eventIdx <;> rfl
            have hupd2 : stepSplitDevice pol ram ring2 dev2 (.updateAvailEvent 0 dev2.nextAvail) =
                ({ ring2 with usedFlags := 0, availEvent := dev2.nextAvail },
                 { dev2 with usedFlags := 0, availEvent := dev2.nextAvail },
                 .eventIdxUpdated) := by
              dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
              unfold stepSplitQueue
              have hnr2 : dev2.needsReset = false := hinv2.no_fault.1
              have hnotReset : (SplitQueueAction.updateAvailEvent 0 dev2.nextAvail != .resetQueue &&
                  dev2.needsReset) = false := by simp [hnr2]
              rw [ite_eq_right (by rw [hnotReset]; decide)]; dsimp only; rw [huf2_ok]; simp
            rw [hupd2]
            dsimp only
            let finalRing : SplitSharedRing := { ring2 with usedFlags := 0, availEvent := dev2.nextAvail }
            let devFinal : SplitDevState := { dev2 with usedFlags := 0, availEvent := dev2.nextAvail }
            have hna_final : dev2.nextAvail = wRace.ring.availIdx := hdev2_na
            have hev2_eq : dev2.nextAvail = wRace.drv.availIdxShadow := by
              rw [hna_final, hinvR.ring_avail_eq, ← hinvR.drv_avail_eq]
            have hsp_final : stepSplitDevice pol ram finalRing devFinal .popAvail =
                (finalRing, devFinal, .spuriousKick) := by
              dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents, finalRing, devFinal]
              rw [hring2_eq]; dsimp only [reenabledRing]
              rw [← hna_final]
              have hm0 : (dev2.nextAvail - dev2.nextAvail).toNat = 0 := by
                simp
              rw [hm0]; simp only [beq_self_eq_true, ↓reduceIte]
              unfold stepSplitQueue
              have hnr2 : dev2.needsReset = false := hinv2.no_fault.1
              have hnotReset : (SplitQueueAction.popAvail dev2.nextAvail 0 [] [] != .resetQueue &&
                  dev2.needsReset) = false := by simp [hnr2]
              rw [ite_eq_right (by rw [hnotReset]; decide)]; dsimp only
              rw [hm0]; simp
            have hinv_final : SplitCoupledInv pol ram
                { wRace with ring := finalRing, dev := devFinal, totalPopped := wRace.totalPublished } := by
              have hstep_u2 := stepSplitCoupled_preserves_inv_and_never_faults pol ram
                { wRace with ring := reenabledRing, dev := dev2, totalPopped := wRace.totalPublished }
                (.devUpdateAvailEvent 0 dev2.nextAvail) hinv2
              dsimp only [stepSplitCoupled] at hstep_u2
              rw [huf2_ok] at hstep_u2
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep_u2
              rw [← hring2_eq, hupd2] at hstep_u2
              exact hstep_u2.1
            refine ⟨?_, ?_, hna_final, hsp_final, rfl, hev2_eq, hinv_final, ?_⟩
            · change (batch1 ++ batch2).length = wRace.totalPublished - w0.totalPopped
              rw [List.length_append, hb1_len, hb2_len, hpopR]
              have := hinv0.a_le_p; have := hpubR; omega
            · change dev2.inFlight = w0.dev.inFlight ++ (batch1 ++ batch2)
              dsimp only [devArmed] at hb2_inf
              rw [hb2_inf, hb1_inf, List.append_assoc]
            · intro drvAfter hlast_a hpos_a hnext_a
              exact splitDrvCheckAvailNotify_armed_fires finalRing drvAfter hpos_a hnext_a (by
                cases drvAfter.cfg.features.eventIdx
                · rfl
                · simp only [↓reduceIte]; dsimp only [finalRing, splitDrvCheckAvailNotify] at hlast_a ⊢
                  rw [hev2_eq, ← hlast_a])

/-- Non-normative reference fuel-bounded Packed Device available-descriptor drain loop witnessing
    §2.8.2 / §2.8.10 / §2.8.12 polling completeness. -/
def packedDevDrainAllAvail
    (fuel : Nat) (pol : QueuePolicy) (ram : RamLayout)
    (ring : PackedSharedRing) (dev : PackedDevState) :
    PackedSharedRing × PackedDevState × List PackedInFlightReq :=
  match fuel with
  | 0 => (ring, dev, [])
  | fuel' + 1 =>
    let (ring1, dev1, out) := stepPackedDevice pol ram ring dev .popAvail
    match out with
    | .popped req =>
      let (ringFinal, devFinal, rest) := packedDevDrainAllAvail fuel' pol ram ring1 dev1
      (ringFinal, devFinal, req :: rest)
    | _ => (ring1, dev1, [])

/-- Non-normative reference Packed Device disable-drain-enable-recheck routine witnessing that
    OASIS §2.8.10 `DeviceEventSuppression` (analogous to the §2.8.22 `\begin{note}` pattern)
    admits a lost-kick-free polling realization. -/
def packedDevDrainAvailWithRecheck
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : PackedSharedRing) (ringAfterEnable : PackedSharedRing)
    (dev : PackedDevState) : PackedSharedRing × PackedDevState × List PackedInFlightReq :=
  let rearmMode : RingEventMode := if dev.cfg.features.eventIdx then .Desc else .Enable
  let (_, dev1, batch1) := packedDevDrainAllAvail dev.cfg.size pol ram ring dev
  let (reenabledRing, devArmed, _) :=
    stepPackedDevice pol ram ringAfterEnable dev1 (.updateDeviceEvent rearmMode dev1.availCursor)
  let (ring2, dev2, batch2) :=
    packedDevDrainAllAvail devArmed.cfg.size pol ram reenabledRing devArmed
  if batch2.isEmpty then
    (ring2, dev2, batch1)
  else
    let (finalRing, devFinal, _) :=
      stepPackedDevice pol ram ring2 dev2 (.updateDeviceEvent rearmMode dev2.availCursor)
    (finalRing, devFinal, batch1 ++ batch2)

/-- **Packed Device Drain-All-Available Completeness Theorem (§2.8.2, §2.8.10, §2.8.12)**:
    In any reachable `PackedCoupledInv` world `w` and any `fuel >= w.publishedSlots - w.poppedSlots`
    (in particular `fuel = w.dev.cfg.size`), `packedDevDrainAllAvail fuel pol ram w.ring w.dev`:
    1. Leaves `w.ring` untouched,
    2. Pops all unpopped Packed chains into `dev'.inFlight` (`dev'.inFlight = w.dev.inFlight ++ popped`
       and `(popped.map PackedInFlightReq.slotCount).sum = w.publishedSlots - w.poppedSlots`),
    3. Synchronizes `dev'.availCursor = w.drv.availCursor` so `.popAvail` returns `.noAvail`, and
    4. Preserves `PackedCoupledInv` at `poppedSlots = w.publishedSlots`! -/
@[oasis_helper] theorem packedCoupled_drainAllAvail_drains_to_empty
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld} {fuel : Nat}
    (hinv : PackedCoupledInv pol ram w)
    (hfuel : w.publishedSlots - w.poppedSlots ≤ fuel) :
    let (ring', dev', popped) := packedDevDrainAllAvail fuel pol ram w.ring w.dev
    ring' = w.ring ∧
    dev'.inFlight = w.dev.inFlight ++ popped ∧
    (popped.map PackedInFlightReq.slotCount).sum = w.publishedSlots - w.poppedSlots ∧
    dev'.cfg = w.dev.cfg ∧
    dev'.availCursor = w.drv.availCursor ∧
    stepPackedDevice pol ram ring' dev' .popAvail = (ring', dev', .noAvail) ∧
    PackedCoupledInv pol ram { w with dev := dev', poppedSlots := w.publishedSlots } := by
  have hnoAvail_of_eq : ∀ (wCur : PackedCoupledWorld),
      PackedCoupledInv pol ram wCur →
      wCur.publishedSlots = wCur.poppedSlots →
      stepPackedDevice pol ram wCur.ring wCur.dev .popAvail = (wCur.ring, wCur.dev, .noAvail) := by
    intro wCur hinvC hapC
    have ⟨hszC, _⟩ := packedWF_size_bounds hinvC.wf
    obtain ⟨d, hd_get, hd_ab⟩ := hinvC.availBit_at_published
    dsimp only [stepPackedDevice]
    congr 1
    unfold stepPackedQueue
    have hnr : (PackedQueueAction.popAvail (indexedDescs wCur.ring.descRing)
        (lookupIndTable wCur.ring.indTables wCur.dev.availCursor.index) != .resetQueue &&
        wCur.dev.needsReset) = false := by simp [hinvC.no_fault.1]
    rw [ite_eq_right (by simp [hnr])]
    dsimp only
    have hspec_none : packedChainSpecWithIndirect pol.chainPolicy wCur.dev.cfg ram
        (oracleOfPackedList (indexedDescs wCur.ring.descRing))
        (oracleOfPackedList (lookupIndTable wCur.ring.indTables wCur.dev.availCursor.index))
        wCur.dev.availCursor = .ok none := by
      unfold packedChainSpecWithIndirect
      have hsz0 : (wCur.dev.cfg.size == 0) = false := by simp; omega
      have hav_lt : ¬ (wCur.dev.availCursor.index ≥ wCur.dev.cfg.size) := by
        rw [hinvC.dev_avail_eq, packedPos_index hszC]; exact Nat.not_le_of_gt (Nat.mod_lt _ hszC)
      rw [ite_eq_right (by simp [hsz0]), ite_eq_right hav_lt,
          oracleOfPackedList_indexedDescs, hinvC.dev_avail_eq, ← hapC, packedPos_index hszC, hd_get]
      dsimp only
      have hnot_av : (!d.isAvailable (packedPos wCur.dev.cfg.size wCur.publishedSlots).wrapCounter) = true := by
        unfold PackedDesc.isAvailable; rw [hd_ab]
        cases (packedPos wCur.dev.cfg.size wCur.publishedSlots).wrapCounter <;> simp
      rw [ite_eq_left hnot_av]
    rw [hspec_none]
  induction fuel generalizing w with
  | zero =>
    have hap : w.publishedSlots = w.poppedSlots := by have := hinv.a_le_p; omega
    unfold packedDevDrainAllAvail
    dsimp only
    refine ⟨rfl, by simp, by simp [hap], rfl, ?_, hnoAvail_of_eq w hinv hap, ?_⟩
    · rw [hinv.dev_avail_eq, hinv.drv_avail_eq, hap]
    · have hw_eq : ({ w with dev := w.dev, poppedSlots := w.publishedSlots } : PackedCoupledWorld) = w := by
        cases w; dsimp only at hap ⊢; subst hap; rfl
      rw [hw_eq]; exact hinv
  | succ fuel' ih =>
    unfold packedDevDrainAllAvail
    by_cases hap : w.publishedSlots = w.poppedSlots
    · have hna := hnoAvail_of_eq w hinv hap
      rw [hna]
      dsimp only
      refine ⟨rfl, by simp, by simp [hap], rfl, ?_, hna, ?_⟩
      · rw [hinv.dev_avail_eq, hinv.drv_avail_eq, hap]
      · have hw_eq : ({ w with dev := w.dev, poppedSlots := w.publishedSlots } : PackedCoupledWorld) = w := by
          cases w; dsimp only at hap ⊢; subst hap; rfl
        rw [hw_eq]; exact hinv
    · have ha_lt_p : w.poppedSlots < w.publishedSlots := by have := hinv.a_le_p; omega
      have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
      rcases hinv.witness with ⟨wit⟩
      -- Show `stepPackedDevice ... .popAvail` cannot be `.noAvail` because `wit.unpopped` has an available head!
      have hnot_noAvail : (stepPackedDevice pol ram w.ring w.dev .popAvail).2.2 ≠ .noAvail := by
        cases hunp : wit.unpopped with
        | nil =>
          have hsp := wit.unpopped_span; rw [hunp] at hsp
          unfold packedUnpoppedSpan at hsp; simp at hsp; omega
        | cons e0 restU =>
          have hunp_ok := wit.unpopped_ok; rw [hunp] at hunp_ok
          rcases hunp_ok with ⟨_, _, he0_tbl, he0_ind, he0_spec, _⟩
          have hspec_tbl : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
              (oracleOfPackedList (indexedDescs w.ring.descRing))
              (oracleOfPackedList (lookupIndTable w.ring.indTables w.dev.availCursor.index))
              w.dev.availCursor = .ok (some e0.vc) := by
            rw [hinv.dev_avail_eq, packedPos_index hsz, he0_ind]
            apply packedChainSpecWithIndirect_mono_ok_some _ _ _ _ _ _ _ _ _ he0_spec
            intro s idx d hrd1
            rw [oracleOfPackedList_indexedDescs]
            exact he0_tbl (idx, d) (oracleOfPackedList_mem hrd1)
          dsimp only [stepPackedDevice]
          unfold stepPackedQueue
          have hnr : (PackedQueueAction.popAvail (indexedDescs w.ring.descRing)
              (lookupIndTable w.ring.indTables w.dev.availCursor.index) != .resetQueue &&
              w.dev.needsReset) = false := by simp [hinv.no_fault.1]
          rw [ite_eq_right (by simp [hnr])]
          dsimp only
          rw [hspec_tbl]
          dsimp only
          repeat (split <;> try (intro hc; cases hc))
      have hstep0 := stepPackedCoupled_preserves_inv_and_never_faults pol ram w .devPopAvail hinv
      dsimp only [stepPackedCoupled] at hstep0
      cases hpop : stepPackedDevice pol ram w.ring w.dev .popAvail with
      | mk ring1 rest1 =>
        cases rest1 with
        | mk dev1 out1 =>
          rw [hpop] at hstep0 hnot_noAvail
          dsimp only at hstep0 hnot_noAvail ⊢
          rcases hstep0 with ⟨hinv1, hf1, hf2, _, _⟩
          have hring_eq : ring1 = w.ring := by
            dsimp only [stepPackedDevice] at hpop
            injection hpop with h _; exact h.symm
          subst hring_eq
          have hout_popped : ∃ req, out1 = .popped req ∧ dev1.inFlight = w.dev.inFlight ++ [req] := by
            dsimp only [stepPackedDevice] at hpop
            injection hpop with _ hp_do
            unfold stepPackedQueue at hp_do
            simp only [hinv.no_fault.1, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hp_do
            cases hcs : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
                (oracleOfPackedList (indexedDescs w.ring.descRing))
                (oracleOfPackedList (lookupIndTable w.ring.indTables w.dev.availCursor.index))
                w.dev.availCursor with
            | error _ =>
              rw [hcs] at hp_do
              injection hp_do with _ ho
              exact False.elim (hf1 _ (congrArg PackedCoupledOutcome.devStep ho.symm))
            | ok opt =>
              rw [hcs] at hp_do
              cases opt with
              | none =>
                injection hp_do with _ ho
                exact False.elim (hnot_noAvail ho.symm)
              | some vc =>
                dsimp only at hp_do
                repeat (first
                  | (split at hp_do; try (injection hp_do with _ ho; exact False.elim (hf1 _ (congrArg PackedCoupledOutcome.devStep ho.symm))))
                  | (injection hp_do with hd1 ho; exact ⟨_, ho.symm, by rw [← hd1]⟩))
          rcases hout_popped with ⟨req1, hout_eq, hinf1⟩
          subst hout_eq
          dsimp only at hinv1 ⊢
          have ⟨hsc_pos, _, _⟩ := stepPackedDevice_popAvail_preserves_order hinv hpop
          have ha1_le_p : w.poppedSlots + req1.slotCount ≤ w.publishedSlots := hinv1.a_le_p
          have hcfg1 : dev1.cfg = w.dev.cfg := hinv1.cfg_eq.symm.trans hinv.cfg_eq
          have hih := ih hinv1 (by dsimp only; omega)
          dsimp only at hih
          cases hd : packedDevDrainAllAvail fuel' pol ram w.ring dev1 with
          | mk ringF restF =>
            cases restF with
            | mk devF poppedRest =>
              rw [hd] at hih
              dsimp only at hih ⊢
              rcases hih with ⟨hringF, hinfF, hsumF, hcfgF, havF, hnaF, hinvF⟩
              refine ⟨hringF, ?_, ?_, hcfgF.trans hcfg1, havF, hnaF, hinvF⟩
              · rw [hinfF, hinf1, List.append_assoc]; rfl
              · simp only [List.map_cons, List.sum_cons, hsumF]; omega

/-- Predicate characterizing pure Driver-side actions in `PackedCoupledAction` (which never touch `w.dev`). -/
def isPackedDrvOnlyAction : PackedCoupledAction → Bool
  | .drvPublishDirect _ _ _ | .drvPublishIndirect _ _ _ _
  | .drvConsumeUsed | .drvSetEventSuppression _ _ => true
  | _ => false

@[oasis_helper] theorem runPackedCoupledTrace_drv_preserves_dev
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (acts : List PackedCoupledAction) (hdrv : ∀ a ∈ acts, isPackedDrvOnlyAction a = true)
    (hinv : PackedCoupledInv pol ram w) :
    let w' := (runPackedCoupledTrace pol ram w acts).1
    PackedCoupledInv pol ram w' ∧
    w'.dev = w.dev ∧
    w'.poppedSlots = w.poppedSlots ∧
    w'.completedSlots = w.completedSlots ∧
    w.publishedSlots ≤ w'.publishedSlots := by
  induction acts generalizing w with
  | nil => exact ⟨hinv, rfl, rfl, rfl, Nat.le_refl _⟩
  | cons a rest ih =>
    have ha := hdrv a List.mem_cons_self
    have hstep_all := stepPackedCoupled_preserves_inv_and_never_faults pol ram w a hinv
    have ⟨hdev1, hpop1, hcomp1, hpub1⟩ :
        (stepPackedCoupled pol ram w a).1.dev = w.dev ∧
        (stepPackedCoupled pol ram w a).1.poppedSlots = w.poppedSlots ∧
        (stepPackedCoupled pol ram w a).1.completedSlots = w.completedSlots ∧
        w.publishedSlots ≤ (stepPackedCoupled pol ram w a).1.publishedSlots := by
      cases a <;> simp [isPackedDrvOnlyAction] at ha
      · dsimp only [stepPackedCoupled]
        cases packedDrvPublishDirect pol ram w.ring w.drv _ _ _ with
        | none => exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
        | some v => rcases v with ⟨_, _, _⟩; exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
      · dsimp only [stepPackedCoupled]
        cases packedDrvPublishIndirect pol ram w.ring w.drv _ _ _ _ with
        | none => exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
        | some v => rcases v with ⟨_, _, _⟩; exact ⟨rfl, rfl, rfl, Nat.le_add_right _ _⟩
      · dsimp only [stepPackedCoupled]
        cases packedDrvConsumeUsed w.ring w.drv <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
      · dsimp only [stepPackedCoupled]
        cases packedDrvSetEventSuppression w.ring w.drv _ _ <;> exact ⟨rfl, rfl, rfl, Nat.le_refl _⟩
    unfold runPackedCoupledTrace
    cases hs : stepPackedCoupled pol ram w a with
    | mk w1 out1 =>
      rw [hs] at hstep_all hdev1 hpop1 hcomp1 hpub1
      dsimp only at hdev1 hpop1 hcomp1 hpub1 ⊢
      obtain ⟨hinvF, hdevF, hpopF, hcompF, hpubF⟩ :=
        ih w1 (fun x hx => hdrv x (List.mem_cons_of_mem _ hx)) hstep_all.1
      exact ⟨hinvF, hdevF.trans hdev1, hpopF.trans hpop1, hcompF.trans hcomp1, Nat.le_trans hpub1 hpubF⟩

/-- **Packed §2.8.10 Device Dekker Disable-Drain-Enable-Recheck Kick Completeness Theorem**:
    Starting from any reachable `PackedCoupledInv` world `w0`, suppose Phase 1 drains `w0.ring` while
    the Driver concurrently executes **any** finite sequence of Driver actions `raceActs`
    (publishing additional descriptor chains during the race window before `DeviceEventSuppression`
    is re-enabled). Then `packedDevDrainAvailWithRecheck pol ram w0.ring wRace.ring w0.dev`:
    1. Drains **both** the initial pending chains and any concurrent race-window chains
       (`devFinal.inFlight = w0.dev.inFlight ++ popped`,
       `(popped.map PackedInFlightReq.slotCount).sum = wRace.publishedSlots - w0.poppedSlots`),
       synchronizing `devFinal.availCursor = wRace.drv.availCursor` (`.popAvail` returns `.noAvail`),
    2. Re-arms `finalRing.deviceEventMode` (`.Desc` under `VIRTIO_F_EVENT_IDX`, `.Enable` otherwise)
       and `finalRing.deviceEventOff = wRace.drv.availCursor` while preserving `PackedCoupledInv`, and
    3. Guarantees that after the Driver synchronizes `lastNotifiedAvail` (via `packedDrvCheckAvailNotify`),
       any subsequent `k > 0` published slots fire `shouldKick = true` with valid `(notifOff, notifWrap)`
       payload and **zero lost kicks**! -/
@[oasis_helper] theorem packedCoupled_drainAvailWithRecheck_complete_and_kick
    (pol : QueuePolicy) (ram : RamLayout) (w0 : PackedCoupledWorld)
    (raceActs : List PackedCoupledAction)
    (hinv0 : PackedCoupledInv pol ram w0)
    (hrace_drv : ∀ a ∈ raceActs, isPackedDrvOnlyAction a = true) :
    let (_, dev1, _) := packedDevDrainAllAvail w0.dev.cfg.size pol ram w0.ring w0.dev
    let w1 : PackedCoupledWorld := { w0 with dev := dev1, poppedSlots := w0.publishedSlots }
    let wRace := (runPackedCoupledTrace pol ram w1 raceActs).1
    let (finalRing, devFinal, popped) :=
      packedDevDrainAvailWithRecheck pol ram w0.ring wRace.ring w0.dev
    devFinal.inFlight = w0.dev.inFlight ++ popped ∧
    (popped.map PackedInFlightReq.slotCount).sum = wRace.publishedSlots - w0.poppedSlots ∧
    devFinal.availCursor = wRace.drv.availCursor ∧
    stepPackedDevice pol ram finalRing devFinal .popAvail = (finalRing, devFinal, .noAvail) ∧
    finalRing.deviceEventMode = (if w0.dev.cfg.features.eventIdx then .Desc else .Enable) ∧
    finalRing.deviceEventOff = wRace.drv.availCursor ∧
    PackedCoupledInv pol ram
      { wRace with ring := finalRing, dev := devFinal, poppedSlots := wRace.publishedSlots } ∧
    (∀ (drvAfter : PackedDriverState),
      let (drvSync, _, _, _) := packedDrvCheckAvailNotify finalRing wRace.drv
      drvAfter.cfg = drvSync.cfg →
      drvAfter.lastNotifiedAvail = drvSync.lastNotifiedAvail →
      drvAfter.publishedSlotsSinceNotify > 0 →
      drvAfter.availCursor = drvAfter.lastNotifiedAvail.advance drvAfter.cfg.size drvAfter.publishedSlotsSinceNotify →
      let (_, shouldKick, notifOff, notifWrap) := packedDrvCheckAvailNotify finalRing drvAfter
      shouldKick = true ∧
      packedDrvNotificationPayloadOk drvAfter.availCursor notifOff notifWrap = true) := by
  have hfuel1 : w0.publishedSlots - w0.poppedSlots ≤ w0.dev.cfg.size := by
    have := hinv0.c_le_u; have := hinv0.u_le_a; have := hinv0.p_le_cap; omega
  have hdrain1 := packedCoupled_drainAllAvail_drains_to_empty hinv0 hfuel1
  cases hd1 : packedDevDrainAllAvail w0.dev.cfg.size pol ram w0.ring w0.dev with
  | mk ring1 rest1 =>
    cases rest1 with
    | mk dev1 batch1 =>
      rw [hd1] at hdrain1
      dsimp only at hdrain1 ⊢
      rcases hdrain1 with ⟨_, hb1_inf, hb1_sum, hdev1_cfg, _, _, hinv1⟩
      let w1 : PackedCoupledWorld := { w0 with dev := dev1, poppedSlots := w0.publishedSlots }
      obtain ⟨hinvR, hdevR, hpopR, _, hpubR⟩ :=
        runPackedCoupledTrace_drv_preserves_dev pol ram w1 raceActs hrace_drv hinv1
      let wRace := (runPackedCoupledTrace pol ram w1 raceActs).1
      change PackedCoupledInv pol ram wRace at hinvR
      change wRace.dev = dev1 at hdevR
      change wRace.poppedSlots = w0.publishedSlots at hpopR
      change w0.publishedSlots ≤ wRace.publishedSlots at hpubR
      have ⟨hszR, _⟩ := packedWF_size_bounds hinvR.wf
      unfold packedDevDrainAvailWithRecheck
      rw [hd1]
      dsimp only
      let rearmMode : RingEventMode := if w0.dev.cfg.features.eventIdx then .Desc else .Enable
      have hrearm_param : ∀ (k : Nat),
          packedDevCheckEventParamsOk wRace.dev.cfg.features wRace.dev.cfg.size
            rearmMode (packedPos wRace.dev.cfg.size k) = true := by
        intro k
        have hfeat_eq : w0.dev.cfg.features = wRace.dev.cfg.features := by
          rw [← hdev1_cfg, ← hdevR]
        unfold packedDevCheckEventParamsOk packedEventModeCheck
        dsimp only [rearmMode]
        rw [hfeat_eq]
        cases wRace.dev.cfg.features.eventIdx
        · simp
        · simp [packedPos_index hszR, Nat.mod_lt _ hszR]
      have hdev1_cur : dev1.availCursor = packedPos wRace.dev.cfg.size wRace.poppedSlots := by
        rw [← hdevR]; exact hinvR.dev_avail_eq
      have hupd1 : stepPackedDevice pol ram wRace.ring dev1 (.updateDeviceEvent rearmMode dev1.availCursor) =
          ({ wRace.ring with deviceEventMode := rearmMode, deviceEventOff := dev1.availCursor },
           dev1, .spuriousKick) := by
        dsimp only [stepPackedDevice]
        have hnr1 : dev1.needsReset = false := by rw [← hdevR]; exact hinvR.no_fault.1
        have hp1 : packedDevCheckEventParamsOk dev1.cfg.features dev1.cfg.size rearmMode dev1.availCursor = true := by
          rw [← hdevR, hinvR.dev_avail_eq]; exact hrearm_param _
        simp [hnr1, hp1]
      rw [hupd1]
      dsimp only
      let reenabledRing : PackedSharedRing := {
        wRace.ring with
        deviceEventMode := rearmMode
        deviceEventOff  := dev1.availCursor
      }
      have hinv_reen : PackedCoupledInv pol ram { wRace with ring := reenabledRing, dev := dev1 } := by
        have hstep_u := stepPackedCoupled_preserves_inv_and_never_faults pol ram wRace
          (.devUpdateDeviceEvent rearmMode dev1.availCursor) hinvR
        dsimp only [stepPackedCoupled] at hstep_u
        rw [hdevR, hupd1] at hstep_u
        exact hstep_u.1
      have hfuel2 : ({ wRace with ring := reenabledRing, dev := dev1 }).publishedSlots -
          ({ wRace with ring := reenabledRing, dev := dev1 }).poppedSlots ≤ dev1.cfg.size := by
        dsimp only; rw [← hdevR]
        have := hinvR.c_le_u; have := hinvR.u_le_a; have := hinvR.p_le_cap; omega
      have hdrain2 := packedCoupled_drainAllAvail_drains_to_empty hinv_reen hfuel2
      dsimp only [reenabledRing] at hdrain2
      cases hd2 : packedDevDrainAllAvail dev1.cfg.size pol ram
          { wRace.ring with deviceEventMode := rearmMode, deviceEventOff := dev1.availCursor } dev1 with
      | mk ring2 rest2 =>
        cases rest2 with
        | mk dev2 batch2 =>
          rw [hd2] at hdrain2
          dsimp only at hdrain2 ⊢
          rcases hdrain2 with ⟨hring2_eq, hb2_inf, hb2_sum, hdev2_cfg, hdev2_cur, hna2, hinv2⟩
          by_cases hemp : batch2.isEmpty = true
          · rw [ite_eq_left hemp]
            have hb2_nil : batch2 = [] := List.isEmpty_iff.mp hemp
            subst hb2_nil
            simp only [List.append_nil] at hb2_inf
            simp only [List.map_nil, List.sum_nil] at hb2_sum
            have hno_race_pub : wRace.publishedSlots = wRace.poppedSlots := by
              have := hinvR.a_le_p; omega
            have hcur_eq : dev1.availCursor = wRace.drv.availCursor := by
              rw [hdev1_cur, ← hno_race_pub, ← hinvR.drv_avail_eq]
            refine ⟨by rw [hb2_inf, hb1_inf], ?_,
              hdev2_cur, hna2, ?_, ?_, ?_, ?_⟩
            · dsimp only
              rw [hb1_sum]
              dsimp only [wRace, w1] at hno_race_pub hpopR ⊢
              omega
            · rw [hring2_eq]
            · rw [hring2_eq]; exact hcur_eq
            · rw [hring2_eq]; exact hinv2
            · intro drvAfter hcfg_a hlast_a hpos_a hnext_a
              have hsync_cfg : (packedDrvCheckAvailNotify ring2 wRace.drv).1.cfg = wRace.drv.cfg := rfl
              have hsync_last : (packedDrvCheckAvailNotify ring2 wRace.drv).1.lastNotifiedAvail = wRace.drv.availCursor := rfl
              have hcfg_aR : drvAfter.cfg = wRace.dev.cfg := hcfg_a.trans (hsync_cfg.trans hinvR.cfg_eq)
              exact packedDrvCheckAvailNotify_armed_fires ring2 drvAfter
                (by rw [hlast_a, hsync_last, hinvR.drv_avail_eq, hcfg_aR]; exact packedPos_wf hszR _)
                hpos_a hnext_a
                (by
                  rw [hring2_eq]
                  dsimp only [rearmMode]
                  cases w0.dev.cfg.features.eventIdx
                  · exact Or.inl rfl
                  · exact Or.inr ⟨rfl, by rw [hcur_eq, ← hsync_last, ← hlast_a]⟩)
          · rw [ite_eq_right hemp]
            have hp2 : packedDevCheckEventParamsOk dev2.cfg.features dev2.cfg.size rearmMode dev2.availCursor = true := by
              rw [hdev2_cfg, ← hdevR, hdev2_cur, hinvR.drv_avail_eq]
              exact hrearm_param _
            have hupd2 : stepPackedDevice pol ram ring2 dev2 (.updateDeviceEvent rearmMode dev2.availCursor) =
                ({ ring2 with deviceEventMode := rearmMode, deviceEventOff := dev2.availCursor },
                 dev2, .spuriousKick) := by
              dsimp only [stepPackedDevice]
              have hnr2 : dev2.needsReset = false := hinv2.no_fault.1
              simp [hnr2, hp2]
            rw [hupd2]
            dsimp only
            let finalRing : PackedSharedRing := {
              ring2 with
              deviceEventMode := rearmMode
              deviceEventOff  := dev2.availCursor
            }
            have hna_final : stepPackedDevice pol ram finalRing dev2 .popAvail =
                (finalRing, dev2, .noAvail) := by
              dsimp only [stepPackedDevice, finalRing] at hna2 ⊢
              injection hna2 with _ hrest2
              rw [hrest2]
            have hinv_final : PackedCoupledInv pol ram
                { wRace with ring := finalRing, dev := dev2, poppedSlots := wRace.publishedSlots } := by
              have hstep_u2 := stepPackedCoupled_preserves_inv_and_never_faults pol ram
                { wRace with ring := reenabledRing, dev := dev2, poppedSlots := wRace.publishedSlots }
                (.devUpdateDeviceEvent rearmMode dev2.availCursor) hinv2
              dsimp only [stepPackedCoupled, reenabledRing] at hstep_u2
              rw [← hring2_eq, hupd2] at hstep_u2
              exact hstep_u2.1
            refine ⟨by rw [hb2_inf, hb1_inf, List.append_assoc], ?_, hdev2_cur, hna_final, rfl, hdev2_cur, hinv_final, ?_⟩
            · rw [List.map_append, List.sum_append, hb1_sum, hb2_sum, hpopR]
              dsimp only [wRace, w1] at hb2_sum hpopR hpubR ⊢
              have := hinv0.a_le_p; omega
            · intro drvAfter hcfg_a hlast_a hpos_a hnext_a
              have hsync_cfg : (packedDrvCheckAvailNotify finalRing wRace.drv).1.cfg = wRace.drv.cfg := rfl
              have hsync_last : (packedDrvCheckAvailNotify finalRing wRace.drv).1.lastNotifiedAvail = wRace.drv.availCursor := rfl
              have hcfg_aR : drvAfter.cfg = wRace.dev.cfg := hcfg_a.trans (hsync_cfg.trans hinvR.cfg_eq)
              exact packedDrvCheckAvailNotify_armed_fires finalRing drvAfter
                (by rw [hlast_a, hsync_last, hinvR.drv_avail_eq, hcfg_aR]; exact packedPos_wf hszR _)
                hpos_a hnext_a
                (by
                  dsimp only [finalRing, rearmMode]
                  cases w0.dev.cfg.features.eventIdx
                  · exact Or.inl rfl
                  · exact Or.inr ⟨rfl, by rw [hdev2_cur, ← hsync_last, ← hlast_a]⟩)

/-! ## 3. `VIRTIO_F_IN_ORDER` Multi-Buffer Batch Completion & Prefix Reclamation (§2.7.9, §2.8.8) -/

/-- Fuel-bounded Split Driver `VIRTIO_F_IN_ORDER` batched used-ring drain loop (§2.7.9, §2.7.14). -/
def splitDrvDrainAllUsedInOrder (fuel : Nat) (ring : SplitSharedRing) (drv : SplitDriverState) :
    SplitDriverState × List (UsedElem × List SplitDrvActiveReq) :=
  match fuel with
  | 0 => (drv, [])
  | fuel' + 1 =>
    match splitDrvConsumeUsedInOrder ring drv with
    | none => (drv, [])
    | some (drv1, elem, batch) =>
      let (drvFinal, rest) := splitDrvDrainAllUsedInOrder fuel' ring drv1
      (drvFinal, (elem, batch) :: rest)

/-- Fuel-bounded Packed Driver `VIRTIO_F_IN_ORDER` batched used-descriptor drain loop (§2.8.8, §2.8.22). -/
def packedDrvDrainAllUsedInOrder (fuel : Nat) (ring : PackedSharedRing) (drv : PackedDriverState) :
    PackedDriverState × List (Nat × Nat × List PackedDrvActiveReq) :=
  match fuel with
  | 0 => (drv, [])
  | fuel' + 1 =>
    match packedDrvConsumeUsedInOrder ring drv with
    | none => (drv, [])
    | some (drv1, bid, writtenLen, batch) =>
      let (drvFinal, rest) := packedDrvDrainAllUsedInOrder fuel' ring drv1
      (drvFinal, (bid, writtenLen, batch) :: rest)

/-- Exact index & prefix extraction via `List.findIdx?` over unique-keyed FIFO lists:
    when `key` is `Nodup` across `(init ++ [last]) ++ rest`, `findIdx? (fun r => key r == key last)`
    returns `some init.length`, `take (init.length + 1) = init ++ [last]`, and
    `drop (init.length + 1) = rest`. -/
@[oasis_helper] theorem findIdx?_key_eq
    {α : Type} (key : α → Nat) (init : List α) (last : α) (rest : List α)
    (hnd : (((init ++ [last]) ++ rest).map key).Nodup) :
    ((init ++ [last]) ++ rest).findIdx? (fun r => key r == key last) = some init.length ∧
    ((init ++ [last]) ++ rest).take (init.length + 1) = init ++ [last] ∧
    ((init ++ [last]) ++ rest).drop (init.length + 1) = rest := by
  induction init with
  | nil =>
    simp [List.findIdx?_cons]
  | cons x tl ih =>
    have hnd' := hnd
    simp only [List.cons_append, List.map_cons, List.nodup_cons, List.mem_map] at hnd'
    have hne : (key x == key last) = false := by
      apply beq_false_of_ne
      intro heq
      exact hnd'.1 ⟨last, by simp, heq.symm⟩
    have hih : (((tl ++ [last]) ++ rest).map key).Nodup := by
      simpa [List.cons_append] using hnd'.2
    obtain ⟨hf, ht, hd⟩ := ih hih
    have hcons : ((x :: tl ++ [last]) ++ rest) = x :: ((tl ++ [last]) ++ rest) := by
      simp [List.cons_append]
    rw [hcons]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.findIdx?_cons, hne, hf]
      simp
    · rw [List.length_cons, List.take_succ_cons, ht]
      rfl
    · rw [List.length_cons, List.drop_succ_cons, hd]

/-- Helper decomposing any non-empty `xs.take n` (`1 ≤ n ≤ xs.length`) into `init ++ [xs[n - 1]]`. -/
@[oasis_helper] theorem take_eq_init_append_getElem {α : Type} (xs : List α) (n : Nat)
    (hpos : 1 ≤ n) (hle : n ≤ xs.length) :
    ∃ init,
      xs.take n = init ++ [xs[n - 1]'(by omega)] ∧
      xs = (init ++ [xs[n - 1]'(by omega)]) ++ xs.drop n ∧
      (init ++ [xs[n - 1]'(by omega)]).length = n := by
  induction n generalizing xs with
  | zero => omega
  | succ n' ih =>
    cases xs with
    | nil => simp at hle
    | cons x tl =>
      cases n' with
      | zero =>
        exact ⟨[], rfl, rfl, rfl⟩
      | succ m =>
        obtain ⟨i', ht', hs', hlen'⟩ := ih tl (by omega) (by simp at hle; omega)
        simp only [Nat.add_sub_cancel] at ht' hs' hlen' ⊢
        refine ⟨x :: i', ?_, ?_, ?_⟩
        · simp [List.take_succ_cons, ht']
        · simp only [List.cons_append, List.drop_succ_cons, List.getElem_cons_succ]
          exact congrArg (x :: ·) hs'
        · simp only [List.cons_append, List.length_cons]
          exact congrArg Nat.succ hlen'

/-- **Why Single-Entry Split Consumption Fails on `VIRTIO_F_IN_ORDER` Batches (§2.7.9)**:
    When `VIRTIO_F_IN_ORDER` is negotiated and the Device completes a batch of `batchSize ≥ 2`
    requests via `stepSplitDeviceCompleteInOrderBatch` (writing a single `UsedElem` carrying
    `lastReq.headIdx` and advancing `used.idx` by `batchSize`), calling the non-batch consumer
    `splitDrvConsumeUsed`:
    1. Leaves `batchSize - 1 > 0` unconsumed entries in `(ring1.usedIdx - drvWrong.lastSeenUsed).toNat`
       pointing at an **unwritten skipped `used.ring` slot**, and
    2. Reclaims only `1` request instead of `batchSize`, leaking all `batchSize - 1 ≥ 1` skipped
       prefix requests in `drvWrong.activeReqs`! -/
@[oasis_helper] theorem splitDrvConsumeUsed_desyncs_on_inOrder_batch
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {batchSize lastBytesWritten : Nat}
    (hinv : SplitCoupledInv pol ram w)
    (hio : w.dev.cfg.features.inOrder = true)
    (hcu : w.totalCompleted = w.totalConsumed)
    (hb_ge2 : 2 ≤ batchSize)
    (hb_le : batchSize ≤ w.dev.inFlight.length)
    (hcap : lastBytesWritten ≤ (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) :
    let lastReq := w.dev.inFlight[batchSize - 1]'(by omega)
    let elem : UsedElem := {
      id  := lastReq.headIdx.zeroExtend 32
      len := BitVec.ofNat 32 lastBytesWritten
    }
    ∃ ring1 dev1 drvWrong reqLast,
      stepSplitDeviceCompleteInOrderBatch w.ring w.dev batchSize lastBytesWritten =
        some (ring1, dev1, elem) ∧
      splitDrvConsumeUsed ring1 w.drv = some (drvWrong, elem, reqLast) ∧
      (ring1.usedIdx - drvWrong.lastSeenUsed).toNat = batchSize - 1 ∧
      0 < (ring1.usedIdx - drvWrong.lastSeenUsed).toNat ∧
      drvWrong.activeReqs.length = w.drv.activeReqs.length - 1 ∧
      w.drv.activeReqs.length - batchSize < drvWrong.activeReqs.length := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  let lastReq := w.dev.inFlight[batchSize - 1]'(by omega)
  have hcap_lr : lastBytesWritten ≤ lastReq.writableCap := hcap
  have hlast_mem : lastReq ∈ w.dev.inFlight := List.getElem_mem (by omega)
  have hmem_map : lastReq ∈ wit.inFlightPairs.map Prod.snd := by rw [← wit.inflight_eq]; exact hlast_mem
  rcases List.mem_map.mp hmem_map with ⟨pair, hp_mem, hpair2⟩
  have hp1_act : pair.1 ∈ w.drv.activeReqs :=
    (wit.active_mem pair.1).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩)))
  obtain ⟨hin_s, _, hsbnd, hcap_u32⟩ := wit.heads_ok pair.1 hp1_act
  have hhead_lt_sz : lastReq.headIdx.toNat < w.dev.cfg.size := by
    rw [← hpair2, ← (wit.inflight_match pair hp_mem).1]
    exact hsbnd _ hin_s
  have hbw_u32 : lastBytesWritten < U32_MOD := by
    have hm := (wit.inflight_match pair hp_mem).2.2.2
    rw [hpair2] at hm; omega
  have hb_le_sz : batchSize ≤ w.dev.cfg.size := by
    have hinF_len := congrArg List.length wit.inflight_eq
    simp only [List.length_map, wit.inflight_len] at hinF_len
    have hc := hinv.c_le_u; have hu := hinv.u_le_a; have ha := hinv.a_le_p; have hp := hinv.p_le_cap
    omega
  let elem : UsedElem := { id := lastReq.headIdx.zeroExtend 32, len := BitVec.ofNat 32 lastBytesWritten }
  let usedSlot := w.dev.nextUsed.toNat % w.dev.cfg.size
  let ring1 : SplitSharedRing := {
    w.ring with
    usedRing := w.ring.usedRing.set usedSlot elem
    usedIdx  := w.dev.nextUsed + BitVec.ofNat 16 batchSize
  }
  let dev1 : SplitDevState := {
    w.dev with
    nextUsed            := w.dev.nextUsed + BitVec.ofNat 16 batchSize
    completedSinceCheck := w.dev.completedSinceCheck + batchSize
    inFlight            := w.dev.inFlight.drop batchSize
    usedRing            := (usedSlot, elem) :: w.dev.usedRing.filter (fun p => p.1 != usedSlot)
  }
  have hbatch_eq : stepSplitDeviceCompleteInOrderBatch w.ring w.dev batchSize lastBytesWritten =
      some (ring1, dev1, elem) := by
    unfold stepSplitDeviceCompleteInOrderBatch stepSplitDeviceCompleteInOrderBatchWithCommitEvents
    have hg_f : ¬ (w.dev.needsReset = true ∨ w.dev.cfg.features.inOrder = false ∨
        batchSize = 0 ∨ batchSize > w.dev.inFlight.length) := by
      simp [hinv.no_fault.1, hio]; omega
    have hsz0 : (w.dev.cfg.size == 0) = false := by simp; omega
    have hbw_ok : (decide (lastBytesWritten > (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) ||
        decide (lastBytesWritten ≥ U32_MOD)) = false := by
      have hng : ¬ (lastBytesWritten > (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) :=
        Nat.not_lt.mpr hcap
      simp [hng]; omega
    simp only [hg_f, ↓reduceDIte]
    rw [ite_eq_right (by simp [hbw_ok]), ite_eq_right (by simp [hsz0])]
    simp only [applySplitUsedCommit_emitSplitUsedCommit_eq]
    rfl
  have hpend1 : (ring1.usedIdx - w.drv.lastSeenUsed).toNat = batchSize := by
    dsimp only [ring1]
    have hnu : w.dev.nextUsed + BitVec.ofNat 16 batchSize = BitVec.ofNat 16 (w.totalConsumed + batchSize) := by
      rw [hinv.dev_used_eq, hcu, ← BitVec.ofNat_add]
    rw [hnu, hinv.drv_used_eq]
    have hle1 : w.totalConsumed ≤ w.totalConsumed + batchSize := Nat.le_add_right _ _
    have hlt1 : (w.totalConsumed + batchSize) - w.totalConsumed < U16_MOD := by
      unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; omega
    rw [mod16Sub_ofNat_eq_sub hle1 hlt1]
    omega
  have hslot_eq : w.drv.lastSeenUsed.toNat % w.drv.cfg.size = usedSlot := by
    dsimp only [usedSlot]
    rw [hinv.cfg_eq, hinv.drv_used_eq, hinv.dev_used_eq, hcu]
  have hget_elem : ring1.usedRing[usedSlot]? = some elem := by
    dsimp only [ring1]
    exact List.getElem?_set_self (by rw [hinv.used_len]; exact Nat.mod_lt _ hsz_pos)
  have helem_id : elem.id.toNat = pair.1.headIdx.toNat := by
    dsimp only [elem]
    rw [← hpair2, (wit.inflight_match pair hp_mem).1]
    simp; omega
  have hfind := find?_key_eq_some_of_mem (fun r => r.headIdx.toNat) wit.active_nodup hp1_act
  let drvWrong : SplitDriverState := {
    w.drv with
    lastSeenUsed := w.drv.lastSeenUsed + 1
    freeSlots    := w.drv.freeSlots ++ pair.1.slots
    activeReqs   := w.drv.activeReqs.erase pair.1
  }
  have hcons : splitDrvConsumeUsed ring1 w.drv = some (drvWrong, elem, pair.1) := by
    unfold splitDrvConsumeUsed
    have hc_f : (w.drv.cfg.size == 0 || (ring1.usedIdx - w.drv.lastSeenUsed).toNat == 0) = false := by
      rw [hinv.cfg_eq, hpend1]; simp; omega
    rw [ite_eq_right (by rw [hc_f]; decide)]
    dsimp only
    rw [hslot_eq, hget_elem]
    dsimp only
    rw [helem_id, hfind]
  have hrem_pend : (ring1.usedIdx - drvWrong.lastSeenUsed).toNat = batchSize - 1 := by
    dsimp only [ring1, drvWrong]
    have hnu : w.dev.nextUsed + BitVec.ofNat 16 batchSize = BitVec.ofNat 16 (w.totalConsumed + batchSize) := by
      rw [hinv.dev_used_eq, hcu, ← BitVec.ofNat_add]
    have hlu : w.drv.lastSeenUsed + 1 = BitVec.ofNat 16 (w.totalConsumed + 1) := by
      rw [hinv.drv_used_eq]
      exact (BitVec.ofNat_add w.totalConsumed 1).symm
    rw [hnu, hlu]
    have hle2 : w.totalConsumed + 1 ≤ w.totalConsumed + batchSize := by omega
    have hlt2 : (w.totalConsumed + batchSize) - (w.totalConsumed + 1) < U16_MOD := by
      unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; omega
    rw [mod16Sub_ofNat_eq_sub hle2 hlt2]
    omega
  have hact_ge : batchSize ≤ w.drv.activeReqs.length := by
    rw [wit.active_len]
    simp only [List.length_append, List.length_map]
    have hinF_eq := congrArg List.length wit.inflight_eq
    simp only [List.length_map] at hinF_eq
    omega
  refine ⟨ring1, dev1, drvWrong, pair.1, hbatch_eq, hcons, hrem_pend, by rw [hrem_pend]; omega, ?_, ?_⟩
  · dsimp only [drvWrong]; exact List.length_erase_of_mem hp1_act
  · dsimp only [drvWrong]; rw [List.length_erase_of_mem hp1_act]; omega

/-- **Why Single-Entry Packed Consumption Fails on `VIRTIO_F_IN_ORDER` Batches (§2.8.8)**:
    When `VIRTIO_F_IN_ORDER` is negotiated and the Device completes a batch of `batchSize ≥ 2`
    Packed requests via `stepPackedDeviceCompleteInOrderBatch` (writing a single used descriptor
    with `lastReq.bufferId` and advancing `dev.usedCursor` by `batchSlots`), calling the non-batch
    consumer `packedDrvConsumeUsed`:
    1. Advances `drvWrong.usedCursor` by only `lastReq.slotCount < batchSlots`, leaving
       `drvWrong.usedCursor ≠ dev1.usedCursor` (desynchronized onto an unwritten skipped descriptor!), and
    2. Reclaims only `1` request instead of `batchSize`, leaking all `batchSize - 1 ≥ 1` skipped
       prefix requests in `drvWrong.activeReqs`! -/
@[oasis_helper] theorem packedDrvConsumeUsed_desyncs_on_inOrder_batch
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {batchSize lastBytesWritten : Nat}
    (hinv : PackedCoupledInv pol ram w)
    (hio : w.dev.cfg.features.inOrder = true)
    (hcu : w.completedSlots = w.consumedSlots)
    (hb_ge2 : 2 ≤ batchSize)
    (hb_le : batchSize ≤ w.dev.inFlight.length)
    (hcap : lastBytesWritten ≤ (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) :
    let lastReq := w.dev.inFlight[batchSize - 1]'(by omega)
    let batchSlots := ((w.dev.inFlight.take batchSize).map PackedInFlightReq.slotCount).sum
    ∃ ring1 dev1 drvWrong reqLast,
      stepPackedDeviceCompleteInOrderBatch w.ring w.dev batchSize lastBytesWritten =
        some (ring1, dev1, lastReq.bufferId, packedPos w.dev.cfg.size w.completedSlots) ∧
      packedDrvConsumeUsed ring1 w.drv =
        some (drvWrong, lastReq.bufferId, lastBytesWritten, reqLast) ∧
      reqLast.slotCount < batchSlots ∧
      drvWrong.usedCursor ≠ dev1.usedCursor ∧
      drvWrong.activeReqs.length = w.drv.activeReqs.length - 1 ∧
      w.drv.activeReqs.length - batchSize < drvWrong.activeReqs.length := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  let lastReq := w.dev.inFlight[batchSize - 1]'(by omega)
  have hcap_lr : lastBytesWritten ≤ lastReq.writableCap := hcap
  obtain ⟨initR, htake_eq, _, hinit_len⟩ :=
    take_eq_init_append_getElem w.dev.inFlight batchSize (by omega) hb_le
  change w.dev.inFlight.take batchSize = initR ++ [lastReq] at htake_eq
  have hlast_mem : lastReq ∈ w.dev.inFlight := List.getElem_mem (by omega)
  have hmem_map : lastReq ∈ wit.inFlightPairs.map Prod.snd := by rw [← wit.inflight_eq]; exact hlast_mem
  rcases List.mem_map.mp hmem_map with ⟨pair, hp_mem, hpair2⟩
  have hp1_act : pair.1 ∈ w.drv.activeReqs :=
    (wit.active_mem pair.1).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩)))
  have ⟨hsc_pos1, _, hcap_u32⟩ := wit.reqs_valid pair.1 hp1_act
  have hmatch := wit.inflight_match pair hp_mem
  have hbw_u32 : lastBytesWritten < U32_MOD := by
    have hm := hmatch.2.2.2.2; rw [hpair2] at hm; omega
  -- `initR` is non-empty (`batchSize >= 2`), and its head has `slotCount > 0`
  have hinit_pos : 0 < (initR.map PackedInFlightReq.slotCount).sum := by
    cases hinit : initR with
    | nil => rw [hinit] at hinit_len; simp at hinit_len; omega
    | cons r0 restInit =>
      have hr0_take : r0 ∈ w.dev.inFlight.take batchSize := by rw [htake_eq, hinit]; simp
      have hr0_inF : r0 ∈ wit.inFlightPairs.map Prod.snd := by
        rw [← wit.inflight_eq]; exact List.mem_of_mem_take hr0_take
      rcases List.mem_map.mp hr0_inF with ⟨p0, hp0_mem, hp0_2⟩
      have hp0_act : p0.1 ∈ w.drv.activeReqs :=
        (wit.active_mem p0.1).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p0, hp0_mem, rfl⟩)))
      have hp0_pos : 0 < r0.slotCount := by
        rw [← hp0_2, ← (wit.inflight_match p0 hp0_mem).2.1]
        exact (wit.reqs_valid p0.1 hp0_act).1
      simp only [List.map_cons, List.sum_cons]; omega
  let batchSlots := ((w.dev.inFlight.take batchSize).map PackedInFlightReq.slotCount).sum
  have hsc_lt_batch : pair.1.slotCount < batchSlots := by
    dsimp only [batchSlots]
    rw [htake_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_cons, List.sum_nil,
        hmatch.2.1, hpair2]
    omega
  have hbatch_le_sz : batchSlots ≤ w.dev.cfg.size := by
    have htake_le : batchSlots ≤ (w.dev.inFlight.map PackedInFlightReq.slotCount).sum := by
      dsimp only [batchSlots]
      have hsplit := List.take_append_drop batchSize w.dev.inFlight
      conv => rhs; rw [← hsplit, List.map_append, List.sum_append]
      omega
    have hinF_sum : (w.dev.inFlight.map PackedInFlightReq.slotCount).sum = w.poppedSlots - w.completedSlots := by
      rw [wit.inflight_eq, List.map_map]
      have hsub : wit.inFlightPairs.map (Function.comp PackedInFlightReq.slotCount Prod.snd) =
          wit.inFlightPairs.map (fun p => p.1.slotCount) := by
        apply List.map_congr_left
        intro p hp; simp [Function.comp, (wit.inflight_match p hp).2.1]
      rw [hsub]; exact wit.inflight_span
    have hc := hinv.c_le_u; have hu := hinv.u_le_a; have ha := hinv.a_le_p; have hp := hinv.p_le_cap
    omega
  let usedAt := packedPos w.dev.cfg.size w.completedSlots
  let writeFlag := if lastBytesWritten > 0 then VIRTQ_DESC_F_WRITE else 0#16
  let usedDesc : PackedDesc := {
    addr  := 0#64
    len   := BitVec.ofNat 32 lastBytesWritten
    id    := BitVec.ofNat 16 lastReq.bufferId
    flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
  }
  let ring1 : PackedSharedRing := {
    w.ring with
    descRing := w.ring.descRing.set usedAt.index usedDesc
  }
  let releasedSlots := packedChainSlots w.dev.cfg.size usedAt.index batchSlots
  let dev1 : PackedDevState := {
    w.dev with
    usedCursor          := usedAt.advance w.dev.cfg.size batchSlots
    completedSinceCheck := w.dev.completedSinceCheck + batchSlots
    inFlight            := w.dev.inFlight.drop batchSize
    deviceOwnedSlots    := w.dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
  }
  have hbatch_eq : stepPackedDeviceCompleteInOrderBatch w.ring w.dev batchSize lastBytesWritten =
      some (ring1, dev1, lastReq.bufferId, usedAt) := by
    unfold stepPackedDeviceCompleteInOrderBatch
    have hg_f : ¬ (w.dev.needsReset = true ∨ w.dev.cfg.features.inOrder = false ∨
        batchSize = 0 ∨ batchSize > w.dev.inFlight.length) := by
      simp [hinv.no_fault.1, hio]; omega
    have hbw_ok : (decide (lastBytesWritten > (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) ||
        decide (lastBytesWritten ≥ U32_MOD)) = false := by
      have hng : ¬ (lastBytesWritten > (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) :=
        Nat.not_lt.mpr hcap
      simp [hng]; omega
    simp only [hg_f, ↓reduceDIte]
    rw [ite_eq_right (by simp [hbw_ok])]
    dsimp only [ring1, dev1, releasedSlots, usedDesc, writeFlag, usedAt, batchSlots, lastReq]
    rw [hinv.dev_used_eq]
    simp [PackedInFlightReq.bufferId]
  have hget_ud : ring1.descRing[w.drv.usedCursor.index]? = some usedDesc := by
    dsimp only [ring1, usedAt]
    rw [hinv.drv_used_eq, ← hcu, packedPos_index hsz]
    exact List.getElem?_set_self (by rw [hinv.ring_len]; exact Nat.mod_lt _ hsz)
  have hbid1 : pair.1.bufferId = lastReq.bufferId := by rw [hmatch.1, hpair2]
  have ⟨_, _, _, hcons_desc⟩ := packedEncodeUsedFlags_bits_and_write
    lastReq.bufferId lastBytesWritten (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
    (by rw [← hbid1]; exact (wit.reqs_valid pair.1 hp1_act).2.1) hbw_u32
  have hfind := find?_key_eq_some_of_mem (fun r => r.bufferId) wit.active_nodup hp1_act
  rw [hbid1] at hfind
  let drvWrong : PackedDriverState := {
    w.drv with
    usedCursor      := w.drv.usedCursor.advance w.drv.cfg.size pair.1.slotCount
    usedSlotsInRing := w.drv.usedSlotsInRing - pair.1.slotCount
    activeReqs      := w.drv.activeReqs.erase pair.1
  }
  have hcons : packedDrvConsumeUsed ring1 w.drv =
      some (drvWrong, lastReq.bufferId, lastBytesWritten, pair.1) := by
    unfold packedDrvConsumeUsed
    have hsz0 : (w.drv.cfg.size == 0) = false := by rw [hinv.cfg_eq]; simp; omega
    rw [ite_eq_right (by simp [hsz0]), hget_ud]
    dsimp only
    rw [hinv.drv_used_eq]
    dsimp only [usedDesc, usedAt]
    rw [hcu, hcons_desc]
    dsimp only [drvWrong]
    rw [hfind, hinv.drv_used_eq]
  have hcur_ne : drvWrong.usedCursor ≠ dev1.usedCursor := by
    dsimp only [drvWrong, dev1, usedAt]
    rw [hinv.cfg_eq, hinv.drv_used_eq, hcu]
    intro heq
    have hinj := PackedIndex.advance_injective_lt (packedPos_wf hsz w.consumedSlots)
      (by omega) (by omega) heq
    omega
  have hact_ge : batchSize ≤ w.drv.activeReqs.length := by
    rw [wit.active_len]
    simp only [List.length_append, List.length_map]
    have hinF_eq := congrArg List.length wit.inflight_eq
    simp only [List.length_map] at hinF_eq
    omega
  refine ⟨ring1, dev1, drvWrong, pair.1, hbatch_eq, hcons, hsc_lt_batch, hcur_ne, ?_, ?_⟩
  · dsimp only [drvWrong]; exact List.length_erase_of_mem hp1_act
  · dsimp only [drvWrong]; rw [List.length_erase_of_mem hp1_act]; omega

/-! ### 3.1 Split `VIRTIO_F_IN_ORDER` Multi-Batch Invariant & Round-Trip Theorems (§2.7.9) -/

/-- Recursive `used.ring` invariant for unconsumed `VIRTIO_F_IN_ORDER` Split batches starting at `cur`:
    each batch `(batch, elem)` writes ONLY `usedRing[cur % size]` with `lastReq.headIdx` and skips
    `batch.length - 1` used-ring slots! -/
def SplitInOrderCompletedOk (size : Nat) (usedRing : List UsedElem) :
    Nat → List (List SplitDrvActiveReq × UsedElem) → Prop
  | _, [] => True
  | cur, (batch, elem) :: rest =>
    ∃ init lastReq,
      batch = init ++ [lastReq] ∧
      usedRing[cur % size]? = some elem ∧
      elem.id = lastReq.headIdx.zeroExtend 32 ∧
      elem.len.toNat ≤ lastReq.writableCap ∧
      SplitInOrderCompletedOk size usedRing (cur + batch.length) rest

@[oasis_helper] theorem SplitInOrderCompletedOk_snoc {size : Nat} {usedRing : List UsedElem}
    {cur : Nat} {batches : List (List SplitDrvActiveReq × UsedElem)}
    {newBatch : List SplitDrvActiveReq} {init : List SplitDrvActiveReq}
    {lastReq : SplitDrvActiveReq} {newElem : UsedElem}
    (hsz : 0 < size) (hlen : usedRing.length = size)
    (hok : SplitInOrderCompletedOk size usedRing cur batches)
    (hbatch : newBatch = init ++ [lastReq])
    (hid : newElem.id = lastReq.headIdx.zeroExtend 32)
    (hcap : newElem.len.toNat ≤ lastReq.writableCap)
    (hwin : (batches.map (fun b => b.1.length)).sum + newBatch.length ≤ size) :
    let u := cur + (batches.map (fun b => b.1.length)).sum
    SplitInOrderCompletedOk size (usedRing.set (u % size) newElem) cur
      (batches ++ [(newBatch, newElem)]) := by
  induction batches generalizing cur with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Nat.add_zero, List.nil_append]
    refine ⟨init, lastReq, hbatch, ?_, hid, hcap, trivial⟩
    exact List.getElem?_set_self (by rw [hlen]; exact Nat.mod_lt _ hsz)
  | cons hd rest ih =>
    rcases hd with ⟨b0, e0⟩
    rcases hok with ⟨i0, l0, hb0, hget0, hid0, hcap0, hrest⟩
    have hb0_pos : 0 < b0.length := by rw [hb0]; simp
    simp only [List.map_cons, List.sum_cons] at hwin ⊢
    let u := cur + (b0.length + (rest.map (fun b => b.1.length)).sum)
    have hne : u % size ≠ cur % size := by
      apply Ne.symm
      exact mod_ne_of_lt_sub (by dsimp only [u]; omega)
        (by dsimp only [u]; have hnew_pos : 0 < newBatch.length := by rw [hbatch]; simp
            omega)
    refine ⟨i0, l0, hb0, ?_, hid0, hcap0, ?_⟩
    · rw [List.getElem?_set_ne hne]; exact hget0
    · have hu_eq : u = (cur + b0.length) + (rest.map (fun b => b.1.length)).sum := by
        dsimp only [u]; omega
      change SplitInOrderCompletedOk size (usedRing.set (u % size) newElem) (cur + b0.length)
        (rest ++ [(newBatch, newElem)])
      rw [hu_eq]
      exact ih hrest (by omega)

/-- Witnessed 3-stage pipeline state `(completedBatches, inFlightPairs, unpopped)` for Split
    Virtqueues operating under `VIRTIO_F_IN_ORDER` (§2.7.9), supporting arbitrary queued batches
    of sizes `b_i ≥ 1` directly on `w.ring`! -/
structure SplitInOrderWitness (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld) where
  completedBatches : List (List SplitDrvActiveReq × UsedElem)
  inFlightPairs    : List (SplitDrvActiveReq × SplitInFlightReq)
  unpopped         : List SplitUnpoppedEntry
  comp_span        : (completedBatches.map (fun b => b.1.length)).sum = w.totalCompleted - w.totalConsumed
  inflight_eq      : w.dev.inFlight = inFlightPairs.map Prod.snd
  inflight_len     : inFlightPairs.length = w.totalPopped - w.totalCompleted
  unpopped_len     : unpopped.length = w.totalPublished - w.totalPopped
  inflight_match   : ∀ p ∈ inFlightPairs,
    p.1.headIdx = p.2.headIdx ∧
    p.1.readable = p.2.readable ∧
    p.1.writable = p.2.writable ∧
    p.1.writableCap = p.2.writableCap
  active_fifo      :
    w.drv.activeReqs =
      completedBatches.flatMap Prod.fst ++ inFlightPairs.map Prod.fst ++ unpopped.map (·.req)
  active_nodup     : (w.drv.activeReqs.map (fun r => r.headIdx.toNat)).Nodup
  slots_free_disj  :
    ∀ r ∈ w.drv.activeReqs, ∀ s ∈ r.slots, s ∉ w.drv.freeSlots
  slots_pairwise_disj :
    ∀ r₁ ∈ w.drv.activeReqs, ∀ r₂ ∈ w.drv.activeReqs, r₁ ≠ r₂ →
      ∀ s ∈ r₁.slots, s ∉ r₂.slots
  heads_ok :
    ∀ r ∈ w.drv.activeReqs,
      r.headIdx.toNat ∈ r.slots ∧
      r.slots.Nodup ∧
      (∀ s ∈ r.slots, s < w.dev.cfg.size) ∧
      r.writableCap < U32_MOD
  avail_inflight_ok :
    ∀ (j : Nat) (hj : j < inFlightPairs.length),
      w.ring.availRing[(w.totalCompleted + j) % w.dev.cfg.size]? =
        some (inFlightPairs[j]'hj).2.headIdx
  unpopped_ok :
    ∀ (j : Nat) (hj : j < unpopped.length),
      let e := unpopped[j]'hj
      w.ring.availRing[(w.totalPopped + j) % w.dev.cfg.size]? = some e.req.headIdx ∧
      e.chainDescs.map Prod.fst = e.req.slots ∧
      (∀ p ∈ e.chainDescs, w.ring.descTable[p.1]? = some p.2) ∧
      lookupIndTable w.ring.indTables e.req.headIdx.toNat = e.indDescs ∧
      chainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
        (oracleOfSplitList e.chainDescs) (oracleOfSplitList e.indDescs) e.req.headIdx.toNat = .ok e.vc ∧
      e.req.readable = e.vc.readable ∧
      e.req.writable = e.vc.writable ∧
      e.req.writableCap = (e.vc.writable.map GuestRange.len).sum ∧
      e.req.indirectTableRange = e.vc.indirectTableRange ∧
      deviceChainLimitOk pol.maxChainDescriptors e.vc.stepsVisited = true ∧
      (pol.forbidBufferRingAliasing = true →
        splitChainRingDisjoint w.dev.cfg e.vc = true ∧
        splitIndirectTableRingDisjoint w.dev.cfg e.vc.indirectTableRange = true) ∧
      (pol.forbidBufferSelfAliasing = true →
        chainWritableNoSelfAlias e.vc.readable e.vc.writable = true ∧
        indirectTableWritableDisjoint e.vc.writable e.vc.indirectTableRange = true ∧
        indirectTableWritableDisjoint e.vc.readable e.vc.indirectTableRange = true ∧
        (∀ (k : Nat) (hk : k < j), splitPairNoAlias (unpopped[k]'(Nat.lt_trans hk hj)).req e.vc) ∧
        (∀ p ∈ inFlightPairs, splitPairNoAlias p.1 e.vc))
  completed_ok :
    SplitInOrderCompletedOk w.dev.cfg.size w.ring.usedRing w.totalConsumed completedBatches

/-- Closed-loop multi-batch invariant for Split Virtqueues with `VIRTIO_F_IN_ORDER` negotiated (§2.7.9). -/
structure SplitInOrderInv (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld) : Prop where
  in_order         : w.dev.cfg.features.inOrder = true
  cfg_eq           : w.drv.cfg = w.dev.cfg
  wf               : w.dev.cfg.splitWF ram = true
  desc_len         : w.ring.descTable.length = w.dev.cfg.size
  avail_len        : w.ring.availRing.length = w.dev.cfg.size
  used_len         : w.ring.usedRing.length = w.dev.cfg.size
  no_fault         : w.dev.needsReset = false ∧ w.dev.faultReason = none
  avail_flags_ok   : SplitDriverAvailFlagsOk w.dev.cfg.features w.ring.availFlags
  used_flags_ok    : SplitDeviceUsedFlagsOk w.dev.cfg.features w.ring.usedFlags
  free_nodup       : w.drv.freeSlots.Nodup
  free_bounds      : ∀ s ∈ w.drv.freeSlots, s < w.dev.cfg.size
  free_plus_active : w.drv.freeSlots.length +
                       (w.drv.activeReqs.map (fun r => r.slots.length)).sum = w.dev.cfg.size
  c_le_u           : w.totalConsumed ≤ w.totalCompleted
  u_le_a           : w.totalCompleted ≤ w.totalPopped
  a_le_p           : w.totalPopped ≤ w.totalPublished
  p_le_cap         : w.totalPublished ≤ w.totalConsumed + w.dev.cfg.size
  drv_avail_eq     : w.drv.availIdxShadow = BitVec.ofNat 16 w.totalPublished
  ring_avail_eq    : w.ring.availIdx = BitVec.ofNat 16 w.totalPublished
  dev_avail_eq     : w.dev.nextAvail = BitVec.ofNat 16 w.totalPopped
  dev_used_eq      : w.dev.nextUsed = BitVec.ofNat 16 w.totalCompleted
  ring_used_eq     : w.ring.usedIdx = BitVec.ofNat 16 w.totalCompleted
  drv_used_eq      : w.drv.lastSeenUsed = BitVec.ofNat 16 w.totalConsumed
  witness          : Nonempty (SplitInOrderWitness pol ram w)

/-- Initial Split Virtqueue world with `inOrder = true` satisfies `SplitInOrderInv`. -/
@[oasis_helper] theorem initSplitCoupledWorld_inOrderInv (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (hwf : cfg.splitWF ram = true) (hio : cfg.features.inOrder = true) :
    SplitInOrderInv pol ram (initSplitCoupledWorld cfg) := by
  have hbase := initSplitCoupledWorld_inv pol ram cfg hwf
  exact {
    in_order         := hio
    cfg_eq           := hbase.cfg_eq
    wf               := hbase.wf
    desc_len         := hbase.desc_len
    avail_len        := hbase.avail_len
    used_len         := hbase.used_len
    no_fault         := hbase.no_fault
    avail_flags_ok   := hbase.avail_flags_ok
    used_flags_ok    := hbase.used_flags_ok
    free_nodup       := hbase.free_nodup
    free_bounds      := hbase.free_bounds
    free_plus_active := hbase.free_plus_active
    c_le_u           := hbase.c_le_u
    u_le_a           := hbase.u_le_a
    a_le_p           := hbase.a_le_p
    p_le_cap         := hbase.p_le_cap
    drv_avail_eq     := hbase.drv_avail_eq
    ring_avail_eq    := hbase.ring_avail_eq
    dev_avail_eq     := hbase.dev_avail_eq
    dev_used_eq      := hbase.dev_used_eq
    ring_used_eq     := hbase.ring_used_eq
    drv_used_eq      := hbase.drv_used_eq
    witness          := ⟨{
      completedBatches    := []
      inFlightPairs       := []
      unpopped            := []
      comp_span           := rfl
      inflight_eq         := rfl
      inflight_len        := rfl
      unpopped_len        := rfl
      inflight_match      := by intro _ h; cases h
      active_fifo         := rfl
      active_nodup        := List.nodup_nil
      slots_free_disj     := by intro _ h; cases h
      slots_pairwise_disj := by intro _ h; cases h
      heads_ok            := by intro _ h; cases h
      avail_inflight_ok   := by intro _ h; simp at h
      unpopped_ok         := by intro _ h; simp at h
      completed_ok        := trivial
    }⟩
  }

/-- Whenever all queued `VIRTIO_F_IN_ORDER` batches have been drained (`w.totalCompleted = w.totalConsumed`),
    `SplitInOrderInv` immediately implies standard `SplitCoupledInv` (with FIFO `activeReqs` and
    `availRing` head alignment preserved for subsequent publish/pop waves)! -/
@[oasis_helper] theorem splitInOrderInv_empty_to_coupledInv
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    (hinv : SplitInOrderInv pol ram w)
    (hempty : w.totalCompleted = w.totalConsumed) :
    SplitCoupledInv pol ram w := by
  rcases hinv.witness with ⟨wit⟩
  have hcb_nil : wit.completedBatches = [] := by
    cases h : wit.completedBatches with
    | nil => rfl
    | cons b0 rb =>
      rcases b0 with ⟨reqs0, elem0⟩
      have hok := wit.completed_ok
      rw [h] at hok
      rcases hok with ⟨i0, l0, hb0, _⟩
      have hsp := wit.comp_span
      rw [h, hb0, hempty] at hsp; simp at hsp
  have hact_eq : w.drv.activeReqs = wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req) := by
    have hf := wit.active_fifo; rw [hcb_nil] at hf; simpa using hf
  exact {
    cfg_eq           := hinv.cfg_eq
    wf               := hinv.wf
    desc_len         := hinv.desc_len
    avail_len        := hinv.avail_len
    used_len         := hinv.used_len
    no_fault         := hinv.no_fault
    avail_flags_ok   := hinv.avail_flags_ok
    used_flags_ok    := hinv.used_flags_ok
    free_nodup       := hinv.free_nodup
    free_bounds      := hinv.free_bounds
    free_plus_active := hinv.free_plus_active
    c_le_u           := hinv.c_le_u
    u_le_a           := hinv.u_le_a
    a_le_p           := hinv.a_le_p
    p_le_cap         := hinv.p_le_cap
    drv_avail_eq     := hinv.drv_avail_eq
    ring_avail_eq    := hinv.ring_avail_eq
    dev_avail_eq     := hinv.dev_avail_eq
    dev_used_eq      := hinv.dev_used_eq
    ring_used_eq     := hinv.ring_used_eq
    drv_used_eq      := hinv.drv_used_eq
    witness          := ⟨{
      completedPairs      := []
      inFlightPairs       := wit.inFlightPairs
      unpopped            := wit.unpopped
      comp_len            := by simp [hempty]
      inflight_eq         := wit.inflight_eq
      inflight_len        := wit.inflight_len
      unpopped_len        := wit.unpopped_len
      inflight_match      := wit.inflight_match
      all_nodup           := by have hnd := wit.active_nodup; rw [hact_eq] at hnd; simpa using hnd
      active_nodup        := wit.active_nodup
      active_len          := by rw [hact_eq]; simp
      active_mem          := by intro r; rw [hact_eq]; simp
      slots_free_disj     := wit.slots_free_disj
      slots_pairwise_disj := wit.slots_pairwise_disj
      heads_ok            := wit.heads_ok
      unpopped_ok         := wit.unpopped_ok
      completed_ok        := by intro i hi; simp at hi
    }⟩
  }

/-- **Split `VIRTIO_F_IN_ORDER` Batch Completion, Live Offset Alignment, & Skipped-Offset `EVENT_IDX`
    Wakeup Theorem (§2.7.9, §2.7.7.2)**:
    In any `SplitInOrderInv` state `w`, completing any batch of `1 ≤ batchSize ≤ w.dev.inFlight.length`
    consecutive requests via `stepSplitDeviceCompleteInOrderBatch`:
    1. Returns `some (ring1, dev1, elem)` without faulting (`dev1.needsReset = false`),
    2. **Proves OASIS §2.7.9 Live Offset Alignment**: at `usedSlot = w.dev.nextUsed.toNat % w.dev.cfg.size`,
       `w.ring.availRing[usedSlot]? = some firstReq.headIdx` AND `ring1.usedRing[usedSlot]? = some elem`
       (the single used-ring entry is placed at the exact ring offset matching the batch's first
       available-ring entry!),
    3. Preserves `SplitInOrderInv` at `totalCompleted' = w.totalCompleted + batchSize` (supporting
       arbitrary multiple queued batches before Driver drain!), and
    4. **Skipped-Offset `EVENT_IDX` Notification Progress**: if `w.dev.lastCheckedUsed = w.dev.nextUsed`
       and `w.dev.completedSinceCheck = 0`, then whenever `(!eventIdx ∧ ring1.availFlags = 0)` or
       `(eventIdx ∧ ∃ j < batchSize, ring1.usedEvent = w.dev.nextUsed + BitVec.ofNat 16 j)` (even when
       `used_event` points to one of the `batchSize - 1` **skipped** indices!),
       `(stepSplitDevice pol ram ring1 dev1 .checkUsedNotify).2.2 = .notified true`! -/
@[oasis_helper] theorem stepSplitDeviceCompleteInOrderBatch_preserves_inv_and_offset
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (batchSize lastBytesWritten : Nat) (firstReq : SplitInFlightReq)
    (hinv : SplitInOrderInv pol ram w)
    (hb_pos : 1 ≤ batchSize)
    (hb_le : batchSize ≤ w.dev.inFlight.length)
    (hfirst : w.dev.inFlight.head? = some firstReq)
    (hcap : lastBytesWritten ≤ (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) :
    let lastReq := w.dev.inFlight[batchSize - 1]'(by omega)
    let elem : UsedElem := {
      id  := lastReq.headIdx.zeroExtend 32
      len := BitVec.ofNat 32 lastBytesWritten
    }
    let usedSlot := w.dev.nextUsed.toNat % w.dev.cfg.size
    ∃ ring1 dev1,
      stepSplitDeviceCompleteInOrderBatch w.ring w.dev batchSize lastBytesWritten =
        some (ring1, dev1, elem) ∧
      dev1.needsReset = false ∧
      w.ring.availRing[usedSlot]? = some firstReq.headIdx ∧
      ring1.usedRing[usedSlot]? = some elem ∧
      SplitInOrderInv pol ram
        { w with ring := ring1, dev := dev1, totalCompleted := w.totalCompleted + batchSize } ∧
      (w.dev.lastCheckedUsed = w.dev.nextUsed →
       w.dev.completedSinceCheck = 0 →
       (if w.dev.cfg.features.eventIdx then
          ∃ j < batchSize, ring1.usedEvent = w.dev.nextUsed + BitVec.ofNat 16 j
        else
          ring1.availFlags = 0) →
       (stepSplitDevice pol ram ring1 dev1 .checkUsedNotify).2.2 = .notified true) := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  let lastReq := w.dev.inFlight[batchSize - 1]'(by omega)
  have hcap_lr : lastBytesWritten ≤ lastReq.writableCap := hcap
  have hinF_len_eq : w.dev.inFlight.length = wit.inFlightPairs.length := by
    rw [wit.inflight_eq, List.length_map]
  let lastP := wit.inFlightPairs[batchSize - 1]'(by omega)
  obtain ⟨initP, htakeP, hsplitP, hlenP⟩ :=
    take_eq_init_append_getElem wit.inFlightPairs batchSize hb_pos (by omega)
  change wit.inFlightPairs.take batchSize = initP ++ [lastP] at htakeP
  change wit.inFlightPairs = (initP ++ [lastP]) ++ wit.inFlightPairs.drop batchSize at hsplitP
  change (initP ++ [lastP]).length = batchSize at hlenP
  have hlast_snd : lastP.2 = lastReq := by
    dsimp only [lastP, lastReq]
    simp [wit.inflight_eq]
  have hlastP_mem : lastP ∈ wit.inFlightPairs := List.getElem_mem (by omega)
  have hlastP1_act : lastP.1 ∈ w.drv.activeReqs := by
    rw [wit.active_fifo]
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨lastP, hlastP_mem, rfl⟩
  obtain ⟨hin_s, _, hsbnd, hcap_u32⟩ := wit.heads_ok lastP.1 hlastP1_act
  have hmatch_last := wit.inflight_match lastP hlastP_mem
  have hbw_u32 : lastBytesWritten < U32_MOD := by
    have hm := hmatch_last.2.2.2; rw [hlast_snd] at hm; omega
  have hnr : w.dev.needsReset = false := hinv.no_fault.1
  let elem : UsedElem := { id := lastReq.headIdx.zeroExtend 32, len := BitVec.ofNat 32 lastBytesWritten }
  let usedSlot := w.dev.nextUsed.toNat % w.dev.cfg.size
  let nextUsed := w.dev.nextUsed + BitVec.ofNat 16 batchSize
  let dev1 : SplitDevState := {
    w.dev with
    nextUsed            := nextUsed
    completedSinceCheck := w.dev.completedSinceCheck + batchSize
    inFlight            := w.dev.inFlight.drop batchSize
    usedRing            := (usedSlot, elem) :: w.dev.usedRing.filter (fun p => p.1 != usedSlot)
  }
  let ring1 : SplitSharedRing := {
    w.ring with
    usedRing := w.ring.usedRing.set usedSlot elem
    usedIdx  := nextUsed
  }
  have hbatch_eq : stepSplitDeviceCompleteInOrderBatch w.ring w.dev batchSize lastBytesWritten =
      some (ring1, dev1, elem) := by
    unfold stepSplitDeviceCompleteInOrderBatch stepSplitDeviceCompleteInOrderBatchWithCommitEvents
    have hg_f : ¬ (w.dev.needsReset = true ∨ w.dev.cfg.features.inOrder = false ∨
        batchSize = 0 ∨ batchSize > w.dev.inFlight.length) := by
      simp [hnr, hinv.in_order]; omega
    have hsz0 : (w.dev.cfg.size == 0) = false := by simp; omega
    have hbw_ok : (decide (lastBytesWritten > (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) ||
        decide (lastBytesWritten ≥ U32_MOD)) = false := by
      have hng : ¬ (lastBytesWritten > (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) :=
        Nat.not_lt.mpr hcap
      simp [hng]; omega
    simp only [hg_f, ↓reduceDIte]
    rw [ite_eq_right (by simp [hbw_ok]), ite_eq_right (by simp [hsz0])]
    simp only [applySplitUsedCommit_emitSplitUsedCommit_eq]
    rfl
  have hus_eq : usedSlot = w.totalCompleted % w.dev.cfg.size := by
    dsimp only [usedSlot]; rw [hinv.dev_used_eq]
    simp only [BitVec.toNat_ofNat]
    exact splitWF_free_running_idx hinv.wf _
  -- Live `availRing[usedSlot]` offset alignment with `firstReq.headIdx`
  have hav_first : w.ring.availRing[usedSlot]? = some firstReq.headIdx := by
    cases hps : wit.inFlightPairs with
    | nil => rw [wit.inflight_eq, hps] at hfirst; simp at hfirst
    | cons p0 restP =>
      have hf_eq : firstReq = p0.2 := by
        rw [wit.inflight_eq, hps] at hfirst; simp at hfirst; exact hfirst.symm
      have hav0 := wit.avail_inflight_ok 0 (by rw [hps]; simp)
      simp only [hps, List.getElem_cons_zero, Nat.add_zero] at hav0
      rw [hus_eq, hf_eq]; exact hav0
  have hur_set : ring1.usedRing[usedSlot]? = some elem := by
    dsimp only [ring1]
    exact List.getElem?_set_self (by rw [hinv.used_len]; exact Nat.mod_lt _ hsz_pos)
  have hb_le_sz : batchSize ≤ w.dev.cfg.size := by
    have hil := wit.inflight_len
    have hc := hinv.c_le_u; have hu := hinv.u_le_a; have ha := hinv.a_le_p; have hp := hinv.p_le_cap
    omega
  refine ⟨ring1, dev1, hbatch_eq, hnr, hav_first, hur_set, ?_, ?_⟩
  · -- `SplitInOrderInv` preservation
    let newBatch := (initP ++ [lastP]).map Prod.fst
    refine {
      in_order         := hinv.in_order
      cfg_eq           := hinv.cfg_eq
      wf               := hinv.wf
      desc_len         := hinv.desc_len
      avail_len        := hinv.avail_len
      used_len         := by dsimp only [ring1, dev1]; simp [hinv.used_len]
      no_fault         := hinv.no_fault
      avail_flags_ok   := hinv.avail_flags_ok
      used_flags_ok    := hinv.used_flags_ok
      free_nodup       := hinv.free_nodup
      free_bounds      := hinv.free_bounds
      free_plus_active := hinv.free_plus_active
      c_le_u           := by dsimp only; have hc := hinv.c_le_u; omega
      u_le_a           := by dsimp only; have hil := wit.inflight_len; omega
      a_le_p           := hinv.a_le_p
      p_le_cap         := hinv.p_le_cap
      drv_avail_eq     := hinv.drv_avail_eq
      ring_avail_eq    := hinv.ring_avail_eq
      dev_avail_eq     := hinv.dev_avail_eq
      dev_used_eq      := by
        dsimp only [dev1, nextUsed]
        rw [hinv.dev_used_eq, ← BitVec.ofNat_add]
      ring_used_eq     := by
        dsimp only [ring1, nextUsed]
        rw [hinv.dev_used_eq, ← BitVec.ofNat_add]
      drv_used_eq      := hinv.drv_used_eq
      witness          := ⟨{
        completedBatches    := wit.completedBatches ++ [(newBatch, elem)]
        inFlightPairs       := wit.inFlightPairs.drop batchSize
        unpopped            := wit.unpopped
        comp_span           := by
          have hnb_len : newBatch.length = batchSize := by
            dsimp only [newBatch]; rw [List.length_map, hlenP]
          dsimp only
          simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons,
            List.sum_nil, hnb_len, wit.comp_span]
          have hc := hinv.c_le_u; omega
        inflight_eq         := by
          dsimp only [dev1]
          rw [wit.inflight_eq, ← List.map_drop]
        inflight_len        := by
          dsimp only
          rw [List.length_drop, wit.inflight_len]
          omega
        unpopped_len        := wit.unpopped_len
        inflight_match      := by
          intro p hp; exact wit.inflight_match p (List.mem_of_mem_drop hp)
        active_fifo         := by
          dsimp only [newBatch]
          rw [wit.active_fifo, List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          congr 1
          rw [List.append_assoc]
          congr 1
          conv => lhs; rw [hsplitP, List.map_append]
        active_nodup        := wit.active_nodup
        slots_free_disj     := wit.slots_free_disj
        slots_pairwise_disj := wit.slots_pairwise_disj
        heads_ok            := wit.heads_ok
        avail_inflight_ok   := by
          intro j hj
          dsimp only [ring1, dev1] at hj ⊢
          rw [List.length_drop] at hj
          have hold := wit.avail_inflight_ok (batchSize + j) (by omega)
          simp only [List.getElem_drop]
          have hadd : w.totalCompleted + batchSize + j = w.totalCompleted + (batchSize + j) := by omega
          rw [hadd]; exact hold
        unpopped_ok         := by
          intro j hj
          dsimp only [ring1, dev1]
          have hold := wit.unpopped_ok j hj
          dsimp only at hold ⊢
          rcases hold with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
          refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ?_⟩
          intro hsp
          obtain ⟨s1, s2, s3, s4, s5⟩ := h12 hsp
          exact ⟨s1, s2, s3, s4, fun p hp => s5 p (List.mem_of_mem_drop hp)⟩
        completed_ok        := by
          dsimp only [ring1, dev1, newBatch]
          have hcu_eq : w.totalConsumed + (wit.completedBatches.map (fun b => b.1.length)).sum =
              w.totalCompleted := by
            rw [wit.comp_span]; have hc := hinv.c_le_u; omega
          have hid_eq : elem.id = lastP.1.headIdx.zeroExtend 32 := by
            dsimp only [elem]; rw [← hlast_snd, hmatch_last.1]
          have hcap_eq : elem.len.toNat ≤ lastP.1.writableCap := by
            dsimp only [elem]
            simp only [BitVec.toNat_ofNat]
            unfold U32_MOD at hbw_u32
            rw [Nat.mod_eq_of_lt hbw_u32, hmatch_last.2.2.2, hlast_snd]
            exact hcap
          have hwin : (wit.completedBatches.map (fun b => b.1.length)).sum +
              ((initP ++ [lastP]).map Prod.fst).length ≤ w.dev.cfg.size := by
            rw [wit.comp_span, List.length_map, hlenP]
            have hil := wit.inflight_len
            have hc := hinv.c_le_u; have ha := hinv.a_le_p; have hp := hinv.p_le_cap
            omega
          have hsnoc := SplitInOrderCompletedOk_snoc hsz_pos hinv.used_len wit.completed_ok
            (by rw [List.map_append, List.map_singleton]) hid_eq hcap_eq hwin
          dsimp only at hsnoc
          rw [hcu_eq, ← hus_eq] at hsnoc
          exact hsnoc
      }⟩
    }
  · -- Skipped-offset `EVENT_IDX` wakeup
    intro hlnu hcsn0 harmed
    dsimp only [ring1] at harmed
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents, dev1, ring1, nextUsed]
    unfold stepSplitQueue
    have hnotReset : (SplitQueueAction.checkUsedNotify w.ring.availFlags w.ring.usedEvent != .resetQueue) = true := rfl
    have hfl_ok : splitDevCheckAvailFlagsOk w.ring.availFlags = true :=
      splitDevCheckAvailFlagsOk_of_driverOk hinv.avail_flags_ok
    simp only [hnotReset, hnr, Bool.false_eq_true, ↓reduceIte, hfl_ok, Bool.not_true, Bool.and_false]
    congr 1
    unfold splitStatefulShouldNotify
    dsimp only
    rw [hcsn0, Nat.zero_add]
    have hbnz : (batchSize == 0) = false := by simp; omega
    rw [hbnz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hei : w.dev.cfg.features.eventIdx
    · simp only [hei, Bool.false_eq_true, ↓reduceIte] at harmed ⊢
      simp [harmed, VIRTQ_AVAIL_F_NO_INTERRUPT]
    · simp only [hei, ↓reduceIte] at harmed ⊢
      rcases harmed with ⟨j, hj, hue⟩
      have hb_u16 : batchSize < U16_MOD := by
        unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; omega
      rw [hlnu, hue]
      have hfire : virtqNeedEvent (w.dev.nextUsed + BitVec.ofNat 16 j)
          (w.dev.nextUsed + BitVec.ofNat 16 batchSize) w.dev.nextUsed = true := by
        rw [T5_virtqNeedEvent_iff_step_crossed _ _ _ hb_u16]
        exact ⟨j, hj, rfl⟩
      simp [hfire]

/-- Core helper preserving `SplitInOrderInv` across both direct and 1-level indirect Split Driver
    publications (§2.7.5, §2.7.5.3, §2.7.9). -/
private theorem splitPublishCore_preserves_inOrderInv
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {headSlot : Nat} {slots : List Nat}
    {chainDescs indDescs : List (Nat × SplitDesc)}
    {readable writable : List GuestRange} {indRegOpt : Option GuestRange}
    (hinv : SplitInOrderInv pol ram w)
    (hact_lt : w.drv.activeReqs.length < w.dev.cfg.size)
    (hhead_mem : headSlot ∈ slots)
    (hslots_nd : slots.Nodup)
    (hslots_free : ∀ s ∈ slots, s ∈ w.drv.freeSlots ∧ s < w.dev.cfg.size)
    (hcd_fst : chainDescs.map Prod.fst = slots)
    (hbuf : splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable indRegOpt = true)
    (hcs : chainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
             (oracleOfSplitList chainDescs) (oracleOfSplitList indDescs) headSlot =
             .ok {
               readable            := readable.filter (fun r => r.len > 0)
               writable            := writable.filter (fun w => w.len > 0)
               totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
               stepsVisited        := readable.length + writable.length
               indirectTableRange := indRegOpt
             }) :
    let effRead := readable.filter (fun r => r.len > 0)
    let effWrite := writable.filter (fun w => w.len > 0)
    let writableCap := (effWrite.map GuestRange.len).sum
    let headU16 := BitVec.ofNat 16 headSlot
    let availSlot := w.drv.availIdxShadow.toNat % w.drv.cfg.size
    let nextAvailIdx := w.drv.availIdxShadow + 1
    let ring' : SplitSharedRing := {
      w.ring with
      descTable := writeIndexedEntries w.ring.descTable chainDescs
      indTables := setIndTable w.ring.indTables headSlot indDescs
      availRing := w.ring.availRing.set availSlot headU16
      availIdx  := nextAvailIdx
    }
    let req0 : SplitDrvActiveReq := {
      headIdx             := headU16
      slots               := slots
      readable            := effRead
      writable            := effWrite
      writableCap         := writableCap
      indirectTableRange := indRegOpt
    }
    let drv' : SplitDriverState := {
      w.drv with
      availIdxShadow       := nextAvailIdx
      publishedSinceNotify := w.drv.publishedSinceNotify + 1
      freeSlots            := w.drv.freeSlots.filter (fun s => !slots.contains s)
      activeReqs           := w.drv.activeReqs ++ [req0]
    }
    SplitInOrderInv pol ram
      { w with ring := ring', drv := drv', totalPublished := w.totalPublished + 1 } := by
  intro effRead effWrite writableCap headU16 availSlot nextAvailIdx ring' req0 drv'
  rcases hinv.witness with ⟨wit⟩
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  obtain ⟨_, _, _, hcap_lt, hlim_ok, hring_ok, hself_ok⟩ := splitDrvBufferPolicyOk_unpack hbuf
  have hhead_lt : headSlot < w.dev.cfg.size := (hslots_free headSlot hhead_mem).2
  have hhead_u16 : headU16.toNat = headSlot := by
    dsimp only [headU16]; simp only [BitVec.toNat_ofNat]
    unfold MAX_QUEUE_SIZE at hsz_max; omega
  have hflat_len : ∀ (bs : List (List SplitDrvActiveReq × UsedElem)),
      (bs.flatMap Prod.fst).length = (bs.map (fun b => b.1.length)).sum := by
    intro bs; induction bs with
    | nil => rfl
    | cons b tl ih => simp [List.flatMap_cons, ih]
  have hact_len_eq : w.drv.activeReqs.length = w.totalPublished - w.totalConsumed := by
    rw [wit.active_fifo]
    simp only [List.length_append, List.length_map, hflat_len,
      wit.comp_span, wit.inflight_len, wit.unpopped_len]
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  have hp_lt_cap : w.totalPublished < w.totalConsumed + w.dev.cfg.size := by omega
  have hdisj_active : ∀ r ∈ w.drv.activeReqs, ∀ s ∈ slots, s ∉ r.slots := fun r hr s hs hsin =>
    wit.slots_free_disj r hr s hsin (hslots_free s hs).1
  have hhead_fresh : headSlot ∉ w.drv.activeReqs.map (fun r => r.headIdx.toNat) := by
    simp only [List.mem_map]
    rintro ⟨r, hr, hr_eq⟩
    obtain ⟨hr_in, _, _, _⟩ := wit.heads_ok r hr
    rw [hr_eq] at hr_in
    exact hdisj_active r hr headSlot hhead_mem hr_in
  have havail_slot_eq : w.drv.availIdxShadow.toNat % w.drv.cfg.size =
      w.totalPublished % w.dev.cfg.size := by
    rw [hinv.cfg_eq, hinv.drv_avail_eq]
    simp only [BitVec.toNat_ofNat]
    exact splitWF_free_running_idx hinv.wf _
  let vc : ValidatedChain := {
    readable            := effRead
    writable            := effWrite
    totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
    stepsVisited        := readable.length + writable.length
    indirectTableRange := indRegOpt
  }
  let newEntry : SplitUnpoppedEntry := {
    req        := req0
    vc         := vc
    chainDescs := chainDescs
    indDescs   := indDescs
  }
  refine {
    in_order         := hinv.in_order
    cfg_eq           := hinv.cfg_eq
    wf               := hinv.wf
    desc_len         := by dsimp only [ring']; simp [writeIndexedEntries_length, hinv.desc_len]
    avail_len        := by dsimp only [ring']; simp [hinv.avail_len]
    used_len         := hinv.used_len
    no_fault         := hinv.no_fault
    avail_flags_ok   := hinv.avail_flags_ok
    used_flags_ok    := hinv.used_flags_ok
    free_nodup       := hinv.free_nodup.filter _
    free_bounds      := fun s hs => hinv.free_bounds s (List.mem_filter.mp hs).1
    free_plus_active := by
      dsimp only [drv', req0]
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
      have hfilt := length_filter_not_contains_add hinv.free_nodup hslots_nd
        (fun s hs => (hslots_free s hs).1)
      have hsum := hinv.free_plus_active
      omega
    c_le_u           := hinv.c_le_u
    u_le_a           := hinv.u_le_a
    a_le_p           := by dsimp only; have := hinv.a_le_p; omega
    p_le_cap         := by dsimp only; omega
    drv_avail_eq     := by
      dsimp only [drv', nextAvailIdx]
      rw [hinv.drv_avail_eq]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    ring_avail_eq    := by
      dsimp only [ring', nextAvailIdx]
      rw [hinv.drv_avail_eq]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    dev_avail_eq     := hinv.dev_avail_eq
    dev_used_eq      := hinv.dev_used_eq
    ring_used_eq     := hinv.ring_used_eq
    drv_used_eq      := hinv.drv_used_eq
    witness          := ⟨{
      completedBatches    := wit.completedBatches
      inFlightPairs       := wit.inFlightPairs
      unpopped            := wit.unpopped ++ [newEntry]
      comp_span           := wit.comp_span
      inflight_eq         := wit.inflight_eq
      inflight_len        := wit.inflight_len
      unpopped_len        := by
        dsimp only
        simp only [List.length_append, List.length_singleton, wit.unpopped_len]
        have := hinv.a_le_p; omega
      inflight_match      := wit.inflight_match
      active_fifo         := by
        dsimp only [drv', newEntry]
        rw [wit.active_fifo]
        simp [List.append_assoc]
      active_nodup        := by
        dsimp only [drv', req0]
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨wit.active_nodup, by simp [List.Nodup], ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        rw [hhead_u16] at hx
        exact hhead_fresh hx
      slots_free_disj     := by
        dsimp only [drv', req0]
        intro r hr s hs hsin
        simp only [List.mem_filter, Bool.not_eq_true'] at hsin
        rcases List.mem_append.mp hr with hr_old | hr_new
        · exact wit.slots_free_disj r hr_old s hs hsin.1
        · simp only [List.mem_singleton] at hr_new
          subst hr_new
          have hcont : slots.contains s = true := List.contains_iff_mem.mpr hs
          rw [hcont] at hsin
          exact Bool.noConfusion hsin.2
      slots_pairwise_disj := by
        dsimp only [drv', req0]
        intro r1 hr1 r2 hr2 hne s hs1 hs2
        rcases List.mem_append.mp hr1 with hr1_old | hr1_new <;>
        rcases List.mem_append.mp hr2 with hr2_old | hr2_new
        · exact wit.slots_pairwise_disj r1 hr1_old r2 hr2_old hne s hs1 hs2
        · simp only [List.mem_singleton] at hr2_new
          subst hr2_new; exact hdisj_active r1 hr1_old s hs2 hs1
        · simp only [List.mem_singleton] at hr1_new
          subst hr1_new; exact hdisj_active r2 hr2_old s hs1 hs2
        · simp only [List.mem_singleton] at hr1_new hr2_new
          subst hr1_new; subst hr2_new; exact hne rfl
      heads_ok            := by
        dsimp only [drv', req0]
        intro r hr
        rcases List.mem_append.mp hr with hr_old | hr_new
        · exact wit.heads_ok r hr_old
        · simp only [List.mem_singleton] at hr_new
          subst hr_new
          exact ⟨by rw [hhead_u16]; exact hhead_mem, hslots_nd,
            fun s hs => (hslots_free s hs).2, hcap_lt⟩
      avail_inflight_ok   := by
        intro j hj
        dsimp only [ring', availSlot]
        rw [havail_slot_eq]
        have hne_mod : w.totalPublished % w.dev.cfg.size ≠
            (w.totalCompleted + j) % w.dev.cfg.size := by
          apply Ne.symm
          apply mod_ne_of_lt_sub
          · rw [wit.inflight_len] at hj; have := hinv.a_le_p; omega
          · have := hinv.c_le_u; omega
        rw [List.getElem?_set_ne hne_mod]
        exact wit.avail_inflight_ok j hj
      unpopped_ok         := by
        intro j hj
        dsimp only [ring', availSlot]
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt_u : j < wit.unpopped.length
        · rw [List.getElem_append_left hlt_u]
          have hold := wit.unpopped_ok j hlt_u
          dsimp only at hold ⊢
          rcases hold with ⟨ha_ring, hcd_slots, hcd_tbl, hind_tbl, hspec,
            hrd_eq, hwr_eq, hcap_eq, hireg_eq, hlim, hring_disj, hself_disj⟩
          have he_act : (wit.unpopped[j]'hlt_u).req ∈ w.drv.activeReqs := by
            rw [wit.active_fifo]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨wit.unpopped[j]'hlt_u, List.getElem_mem hlt_u, rfl⟩)
          refine ⟨?_, hcd_slots, ?_, ?_, hspec, hrd_eq, hwr_eq, hcap_eq,
            hireg_eq, hlim, hring_disj, ?_⟩
          · rw [havail_slot_eq]
            have hne_mod : w.totalPublished % w.dev.cfg.size ≠
                (w.totalPopped + j) % w.dev.cfg.size := by
              apply Ne.symm
              apply mod_ne_of_lt_sub
              · rw [wit.unpopped_len] at hlt_u; omega
              · have := hinv.c_le_u; have := hinv.u_le_a; omega
            rw [List.getElem?_set_ne hne_mod]
            exact ha_ring
          · intro p hp
            have hp_in_e : p.1 ∈ (wit.unpopped[j]'hlt_u).req.slots := by
              rw [← hcd_slots]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
            have hp_not_slots : p.1 ∉ chainDescs.map Prod.fst := by
              rw [hcd_fst]; exact fun hs => hdisj_active _ he_act p.1 hs hp_in_e
            rw [writeIndexedEntries_getElem?_not_mem _ _ p.1 hp_not_slots]
            exact hcd_tbl p hp
          · have hne_head : headSlot ≠ (wit.unpopped[j]'hlt_u).req.headIdx.toNat := by
              intro heq_h
              obtain ⟨hin_s, _, _, _⟩ := wit.heads_ok _ he_act
              rw [← heq_h] at hin_s
              exact hdisj_active _ he_act headSlot hhead_mem hin_s
            rw [setIndTable_lookup_ne _ _ _ _ hne_head]
            exact hind_tbl
          · intro hself_pol
            obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hself_disj hself_pol
            refine ⟨hs1, hs2, hs3, ?_, hs5⟩
            intro k hk
            rw [List.getElem_append_left (Nat.lt_trans hk hlt_u)]
            exact hs4 k hk
        · have hjeq : j = wit.unpopped.length := by omega
          subst hjeq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_singleton]
          dsimp only [newEntry, req0, vc]
          have hap_eq : w.totalPopped + wit.unpopped.length = w.totalPublished := by
            rw [wit.unpopped_len]; have := hinv.a_le_p; omega
          refine ⟨?_, hcd_fst, ?_, ?_, ?_, rfl, rfl, rfl, rfl, hlim_ok, ?_, ?_⟩
          · rw [havail_slot_eq, hap_eq]
            apply List.getElem?_set_self
            rw [hinv.avail_len]
            exact Nat.mod_lt _ hsz_pos
          · intro p hp
            apply writeIndexedEntries_getElem?_of_nodup w.ring.descTable
              chainDescs (by rw [hcd_fst]; exact hslots_nd)
            · intro q hq
              rw [hinv.desc_len]
              have hqin : q.1 ∈ slots := by rw [← hcd_fst]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
              exact (hslots_free q.1 hqin).2
            · exact hp
          · rw [hhead_u16, setIndTable_lookup_self]
          · rw [hhead_u16]; exact hcs
          · intro hring_pol
            obtain ⟨hd1, hd2, hd3, hd4⟩ := hring_ok hring_pol
            rw [hinv.cfg_eq] at hd1 hd2 hd3 hd4
            refine ⟨?_, hd4⟩
            unfold splitChainRingDisjoint
            dsimp only [effRead, effWrite]
            simp [hd1, hd2, hd3]
          · intro hself_pol
            obtain ⟨hs1, hs2, hcross⟩ := hself_ok hself_pol
            obtain ⟨hind_rd, hcross_all⟩ := splitDrvCrossActiveNoAlias_unpack (vc := vc) hcross
            refine ⟨hs1, hs2, hind_rd, ?_, ?_⟩
            · intro k hk
              rw [List.getElem_append_left hk]
              apply hcross_all
              rw [wit.active_fifo]
              exact List.mem_append_right _ (List.mem_map.mpr ⟨wit.unpopped[k]'hk, List.getElem_mem hk, rfl⟩)
            · intro p hp
              apply hcross_all
              rw [wit.active_fifo]
              exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
      completed_ok        := wit.completed_ok
    }⟩
  }

/-- **Single-Step `SplitInOrderInv` Preservation & Fault Freedom (§2.7.9)**:
    Every Driver or Device action `act ≠ .drvConsumeUsed` in `stepSplitCoupled` (including direct
    and 1-level indirect publishes, `.devPopAvail`, kicks, notify checks/hints, single-buffer
    completions, and `.resetAll`) preserves `SplitInOrderInv` and never triggers `DEVICE_NEEDS_RESET`
    — closing the full publish → pop → multi-batch complete → in-order drain → next-lap loop! -/
@[oasis_helper] theorem stepSplitCoupled_preserves_inOrderInv
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld) (act : SplitCoupledAction)
    (hinv : SplitInOrderInv pol ram w)
    (hact : act ≠ .drvConsumeUsed) :
    let (w', out) := stepSplitCoupled pol ram w act
    SplitInOrderInv pol ram w' ∧
    (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
    out ≠ .devStep .haltedNeedsReset ∧
    (∀ r, out ≠ .drvKickChecked true (some (.faultTriggered r))) ∧
    out ≠ .drvKickChecked true (some .haltedNeedsReset) := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  cases act with
  | drvReceiveUsedNotify =>
    refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | drvConsumeUsed => exact absurd rfl hact
  | drvPublishDirect readable writable =>
    dsimp only [stepSplitCoupled]
    cases hpub : splitDrvPublishDirectBuffer pol ram w.ring w.drv readable writable with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some val =>
      rcases val with ⟨ring', drv', req⟩
      unfold splitDrvPublishDirectBuffer at hpub
      let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
      let needed := segs.length
      have hneed_eq : needed = readable.length + writable.length := by simp [needed, segs]
      dsimp only at hpub
      by_cases hg1 : (w.drv.cfg.size == 0 || decide (w.drv.cfg.size > MAX_QUEUE_SIZE) ||
          needed == 0 || decide (needed > w.drv.cfg.size) ||
          decide (w.drv.activeReqs.length ≥ w.drv.cfg.size)) = true
      · rw [ite_eq_left hg1] at hpub; cases hpub
      · rw [ite_eq_right hg1] at hpub
        have hact_lt : w.drv.activeReqs.length < w.dev.cfg.size := by
          rw [← hinv.cfg_eq]; revert hg1; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        have hneed_pos : 0 < readable.length + writable.length := by
          rw [← hneed_eq]; revert hg1; simp only [Bool.or_eq_true, beq_iff_eq]; omega
        have hneed_le : readable.length + writable.length ≤ w.dev.cfg.size := by
          rw [← hneed_eq, ← hinv.cfg_eq]; revert hg1; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
        let chosenSlotsOpt : Option (List Nat) :=
          if w.drv.cfg.features.inOrder then
            match w.drv.freeSlots.find? (fun s0 =>
              decide (s0 < w.drv.cfg.size) &&
              (packedChainSlots w.drv.cfg.size s0 needed).all (fun s => w.drv.freeSlots.contains s)) with
            | none => none
            | some s0 => some (packedChainSlots w.drv.cfg.size s0 needed)
          else if w.drv.freeSlots.length < needed ||
              !(w.drv.freeSlots.take needed).all (fun s => decide (s < w.drv.cfg.size)) then
            none
          else
            some (w.drv.freeSlots.take needed)
        change (match chosenSlotsOpt with | none => _ | some [] => _ | some (_ :: _) => _) = _ at hpub
        cases hopt : chosenSlotsOpt with
        | none => rw [hopt] at hpub; cases hpub
        | some slots =>
          rw [hopt] at hpub
          have ⟨hslots_len, hslots_nd, hslots_free, hslots_inOrd⟩ :
              slots.length = readable.length + writable.length ∧
              slots.Nodup ∧
              (∀ s ∈ slots, s ∈ w.drv.freeSlots ∧ s < w.dev.cfg.size) ∧
              (w.dev.cfg.features.inOrder = true → ∀ k (hk : k + 1 < slots.length),
                slots[k + 1] = (if slots[k] + 1 = w.dev.cfg.size then 0 else slots[k] + 1)) := by
            dsimp only [chosenSlotsOpt] at hopt
            rw [hinv.cfg_eq, ite_eq_left hinv.in_order] at hopt
            cases hf : w.drv.freeSlots.find? _ with
            | none => rw [hf] at hopt; cases hopt
            | some s0 =>
              rw [hf] at hopt
              injection hopt with hs_eq; subst hs_eq
              have hp_s0 := List.find?_some hf
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                List.contains_iff_mem] at hp_s0
              refine ⟨by rw [packedChainSlots_length hsz_pos, hneed_eq],
                packedChainSlots_nodup hsz_pos (by rw [hneed_eq]; exact hneed_le),
                fun s hs => ⟨hp_s0.2 s hs, hinv.free_bounds s (hp_s0.2 s hs)⟩,
                fun _ k hk => packedChainSlots_inOrder_step hsz_pos hk⟩
          cases hsl : slots with
          | nil => rw [hsl] at hpub; cases hpub
          | cons headSlot tlSlots =>
            rw [hsl] at hpub hslots_len hslots_nd hslots_free hslots_inOrd
            dsimp only at hpub
            by_cases hg4 : (!splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs needed
                readable writable none) = true
            · rw [ite_eq_left hg4] at hpub; cases hpub
            · rw [ite_eq_right hg4] at hpub
              injection hpub with hp1
              injection hp1 with hring' hp2
              injection hp2 with hdrv' hreq'
              subst hring'; subst hdrv'; subst hreq'
              have hbuf : splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
                  (readable.length + writable.length) readable writable none = true := by
                rw [← hneed_eq]; revert hg4
                cases splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs needed readable writable none <;> simp
              obtain ⟨hram_r, hram_w, htot, _, _, _, _⟩ := splitDrvBufferPolicyOk_unpack hbuf
              obtain ⟨hfit_r, hfit_w⟩ := splitDrvBufferPolicyOk_descBounds hbuf
              have hsz_le : w.dev.cfg.size ≤ MAX_QUEUE_SIZE := by
                rw [← hinv.cfg_eq]; revert hg1
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              have hacc := splitDrvDirectChain_accepted pol w.dev.cfg ram (headSlot :: tlSlots)
                readable writable hneed_pos hslots_len hneed_le hsz_le hslots_nd
                (fun s hs => (hslots_free s hs).2) hslots_inOrd hram_r hram_w hfit_r hfit_w htot
              simp only [List.getElem_cons_zero] at hacc
              have hcd_fst : (splitDrvBuildDirectChainAux (headSlot :: tlSlots) segs).map Prod.fst =
                  headSlot :: tlSlots :=
                splitDrvBuildDirectChainAux_map_fst (hslots_len.trans hneed_eq.symm)
              refine ⟨splitPublishCore_preserves_inOrderInv hinv hact_lt List.mem_cons_self
                hslots_nd hslots_free hcd_fst hbuf hacc, ?_, ?_, ?_, ?_⟩ <;>
                intros <;> intro hc <;> cases hc
  | drvPublishIndirect indTableAddr readable writable =>
    dsimp only [stepSplitCoupled]
    cases hpub : splitDrvPublishIndirect pol ram w.ring w.drv indTableAddr readable writable with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some val =>
      rcases val with ⟨ring', drv', req⟩
      unfold splitDrvPublishIndirect at hpub
      let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
      let entryCount := segs.length
      let indReg : GuestRange := ⟨indTableAddr, 16 * entryCount⟩
      have hent_eq : entryCount = readable.length + writable.length := by simp [entryCount, segs]
      dsimp +instances only [splitDescStride_eq] at hpub
      by_cases hg1 : (!w.drv.cfg.features.indirectDesc || w.drv.cfg.size == 0 ||
          decide (w.drv.cfg.size > MAX_QUEUE_SIZE) || entryCount == 0 ||
          decide (entryCount > w.drv.cfg.size) ||
          decide (w.drv.activeReqs.length ≥ w.drv.cfg.size)) = true
      · rw [ite_eq_left hg1] at hpub; cases hpub
      · rw [ite_eq_right hg1] at hpub
        cases hfl : w.drv.freeSlots with
        | nil => rw [hfl] at hpub; cases hpub
        | cons headSlot restFree =>
          rw [hfl] at hpub; dsimp only at hpub
          by_cases hg2 : (decide (headSlot ≥ w.drv.cfg.size) ||
              w.drv.activeReqs.any (fun r => r.headIdx.toNat == headSlot)) = true
          · rw [ite_eq_left hg2] at hpub; cases hpub
          · rw [ite_eq_right hg2] at hpub
            by_cases hg3 : (!ram.validRange indReg ||
                !splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs entryCount
                  readable writable (some indReg)) = true
            · rw [ite_eq_left hg3] at hpub; cases hpub
            · rw [ite_eq_right hg3] at hpub
              injection hpub with hp1
              injection hp1 with hring' hp2
              injection hp2 with hdrv' hreq'
              subst hring'; subst hdrv'; subst hreq'
              have hfeat : w.dev.cfg.features.indirectDesc = true := by
                rw [← hinv.cfg_eq]; revert hg1; cases w.drv.cfg.features.indirectDesc <;> simp
              have hact_lt : w.drv.activeReqs.length < w.dev.cfg.size := by
                rw [← hinv.cfg_eq]; revert hg1; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              have hent_pos : 0 < readable.length + writable.length := by
                rw [← hent_eq]; revert hg1; simp only [Bool.or_eq_true, beq_iff_eq]; omega
              have hent_le : readable.length + writable.length ≤ w.dev.cfg.size := by
                rw [← hent_eq, ← hinv.cfg_eq]; revert hg1; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              have hhead_lt : headSlot < w.dev.cfg.size := by
                rw [← hinv.cfg_eq]; revert hg2; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              have hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true := by
                rw [← hent_eq]; revert hg3; cases ram.validRange indReg <;> simp
              have hbuf : splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
                  (readable.length + writable.length) readable writable
                  (some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩) = true := by
                rw [← hent_eq]; revert hg3
                cases ram.validRange indReg <;>
                  cases splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs entryCount
                    readable writable (some indReg) <;> simp
              obtain ⟨hram_r, hram_w, htot, _, _, _, _⟩ := splitDrvBufferPolicyOk_unpack hbuf
              obtain ⟨hfit_r, hfit_w⟩ := splitDrvBufferPolicyOk_descBounds hbuf
              have hsz_le : w.dev.cfg.size ≤ MAX_QUEUE_SIZE := by
                rw [← hinv.cfg_eq]; revert hg1
                simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
              have hacc := splitDrvIndirectChain_accepted pol w.dev.cfg ram headSlot indTableAddr
                readable writable hfeat hhead_lt hent_pos hent_le hsz_le hind_ram hram_r hram_w hfit_r hfit_w htot
              have hhead_in : headSlot ∈ w.drv.freeSlots := by rw [hfl]; exact List.mem_cons_self
              have hslots_free : ∀ s ∈ [headSlot], s ∈ w.drv.freeSlots ∧ s < w.dev.cfg.size := by
                intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact ⟨hhead_in, hhead_lt⟩
              have hinv' := splitPublishCore_preserves_inOrderInv hinv hact_lt List.mem_cons_self
                (by simp [List.Nodup]) hslots_free rfl hbuf (by simpa [hent_eq] using hacc)
              have hfilt_eq : (headSlot :: restFree).filter (fun s => s != headSlot) =
                  (headSlot :: restFree).filter (fun s => ![headSlot].contains s) := by
                apply List.filter_congr; intro s _; by_cases h : s = headSlot <;> simp [h]
              refine ⟨by rw [hfilt_eq]; simpa [hfl, hent_eq] using hinv', ?_, ?_, ?_, ?_⟩ <;>
                intros <;> intro hc <;> cases hc
  | drvCheckAndKick forceSpurious =>
    dsimp only [stepSplitCoupled, splitDrvCheckAvailNotify, stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have hkick_eq : stepSplitQueue pol ram w.dev (.kick w.ring.availIdx) = (w.dev, .spuriousKick) := by
      unfold stepSplitQueue
      have hnr : (SplitQueueAction.kick w.ring.availIdx != .resetQueue && w.dev.needsReset) = false := by
        simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]; dsimp only
      have hpend : (w.ring.availIdx - w.dev.nextAvail).toNat ≤ w.dev.cfg.size := by
        rw [hinv.ring_avail_eq, hinv.dev_avail_eq,
            mod16Sub_ofNat_eq_sub hinv.a_le_p
              (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max
                  have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega)]
        have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega
      have hcond : (pol.checkAvailIdxBounds &&
          decide ((w.ring.availIdx - w.dev.nextAvail).toNat > w.dev.cfg.size)) = false := by
        simp only [decide_eq_false (Nat.not_lt_of_le hpend), Bool.and_false]
      rw [ite_eq_right (by rw [hcond]; decide)]
    rcases hinv.witness with ⟨wit⟩
    by_cases hsend : (splitDrvStatefulShouldNotify w.drv w.ring.usedFlags w.ring.availEvent || forceSpurious) = true
    · simp only [hsend, ↓reduceIte, hkick_eq]
      refine ⟨{ hinv with witness := ⟨{ wit with
        active_fifo := wit.active_fifo
        active_nodup := wit.active_nodup
        slots_free_disj := wit.slots_free_disj
        slots_pairwise_disj := wit.slots_pairwise_disj
        heads_ok := wit.heads_ok }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
    · have hsend_f := Bool.eq_false_iff.mpr hsend
      simp only [hsend_f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨{ hinv with witness := ⟨{ wit with
        active_fifo := wit.active_fifo
        active_nodup := wit.active_nodup
        slots_free_disj := wit.slots_free_disj
        slots_pairwise_disj := wit.slots_pairwise_disj
        heads_ok := wit.heads_ok }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
  | drvSetUsedNotifyHints availFlags usedEvent =>
    dsimp only [stepSplitCoupled]
    cases h : splitDrvSetUsedNotifyHints w.ring w.drv availFlags usedEvent with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some ring' =>
      unfold splitDrvSetUsedNotifyHints at h
      by_cases hchk : (!splitDriverAvailFlagsCheck w.drv.cfg.features availFlags) = true
      · rw [ite_eq_left hchk] at h; cases h
      · rw [ite_eq_right hchk] at h
        injection h with hring'
        have hflags_ok : SplitDriverAvailFlagsOk w.dev.cfg.features availFlags := by
          rw [← hinv.cfg_eq, ← splitDriverAvailFlagsCheck_iff]
          revert hchk; cases splitDriverAvailFlagsCheck w.drv.cfg.features availFlags <;> simp
        rcases hinv.witness with ⟨wit⟩
        refine ⟨{ hinv with
          desc_len := by rw [← hring']; exact hinv.desc_len
          avail_len := by rw [← hring']; exact hinv.avail_len
          used_len := by rw [← hring']; exact hinv.used_len
          avail_flags_ok := by rw [← hring']; exact hflags_ok
          used_flags_ok := by rw [← hring']; exact hinv.used_flags_ok
          ring_avail_eq := by rw [← hring']; exact hinv.ring_avail_eq
          ring_used_eq := by rw [← hring']; exact hinv.ring_used_eq
          witness := ⟨{ wit with
            avail_inflight_ok := by intro j hj; rw [← hring']; exact wit.avail_inflight_ok j hj
            unpopped_ok := by intro j hj; rw [← hring']; exact wit.unpopped_ok j hj
            completed_ok := by rw [← hring']; exact wit.completed_ok }⟩
        }, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devPopAvail =>
    dsimp only [stepSplitCoupled, stepSplitDevice, stepSplitDeviceWithCommitEvents]
    rcases hinv.witness with ⟨wit⟩
    have hpend_eq : (w.ring.availIdx - w.dev.nextAvail).toNat =
        w.totalPublished - w.totalPopped := by
      rw [hinv.ring_avail_eq, hinv.dev_avail_eq]
      exact mod16Sub_ofNat_eq_sub hinv.a_le_p
        (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max
            have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega)
    have hpend_le : w.totalPublished - w.totalPopped ≤ w.dev.cfg.size := by
      have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega
    by_cases hap : w.totalPublished = w.totalPopped
    · have hp0 : ((w.ring.availIdx - w.dev.nextAvail).toNat == 0) = true := by
        rw [hpend_eq, hap, Nat.sub_self]; rfl
      rw [ite_eq_left hp0]
      have hstep0 : stepSplitQueue pol ram w.dev (.popAvail w.ring.availIdx 0 [] []) =
          (w.dev, .spuriousKick) := by
        unfold stepSplitQueue
        have hnr : (SplitQueueAction.popAvail w.ring.availIdx 0 [] [] != .resetQueue && w.dev.needsReset) = false := by
          simp [hinv.no_fault.1]
        rw [ite_eq_right (by rw [hnr]; decide)]; dsimp only
        rw [hpend_eq, hap, Nat.sub_self]; simp
      rw [hstep0]; dsimp only
      refine ⟨by simpa using hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · have ha_lt_p : w.totalPopped < w.totalPublished := by have := hinv.a_le_p; omega
      have hp_nz : ((w.ring.availIdx - w.dev.nextAvail).toNat == 0) = false := by
        rw [hpend_eq]; simp; omega
      rw [ite_eq_right (by rw [hp_nz]; decide)]
      cases hunp : wit.unpopped with
      | nil =>
        have hlen0 := wit.unpopped_len
        rw [hunp] at hlen0; simp at hlen0; omega
      | cons e0 restU =>
        have he0 := wit.unpopped_ok 0 (by rw [hunp]; simp)
        simp only [hunp, List.getElem_cons_zero, Nat.add_zero] at he0
        rcases he0 with ⟨ha_ring, hcd_slots, hcd_tbl, hind_tbl, hspec,
          hrd_eq, hwr_eq, hcap_eq, hireg_eq, hlim, hring_disj, hself_disj⟩
        have hsz_b : (w.dev.cfg.size == 0) = false := by simp; omega
        have havail_slot_eq : w.dev.nextAvail.toNat % w.dev.cfg.size =
            w.totalPopped % w.dev.cfg.size := by
          rw [hinv.dev_avail_eq]; simp only [BitVec.toNat_ofNat]
          exact splitWF_free_running_idx hinv.wf _
        rw [ite_eq_right (by simp [hsz_b]), havail_slot_eq, ha_ring]
        dsimp only [Option.getD]
        rw [hind_tbl]
        have he0_act : e0.req ∈ w.drv.activeReqs := by
          rw [wit.active_fifo, hunp]; simp
        obtain ⟨he0_hin, _, he0_sbnd, _⟩ := wit.heads_ok e0.req he0_act
        have he0_head_lt : e0.req.headIdx.toNat < w.dev.cfg.size := he0_sbnd _ he0_hin
        have hinF_lt : w.dev.inFlight.length < w.dev.cfg.size := by
          rw [wit.inflight_eq, List.length_map, wit.inflight_len]
          have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega
        have he0_not_inF : (w.dev.inFlight.any (fun r => r.headIdx == e0.req.headIdx)) = false := by
          rw [Bool.eq_false_iff]
          intro hany
          rcases List.any_eq_true.mp hany with ⟨ireq, hireq_mem, hbeq_h⟩
          rw [wit.inflight_eq, List.mem_map] at hireq_mem
          rcases hireq_mem with ⟨p, hp_in, rfl⟩
          have heq_h : p.1.headIdx.toNat = e0.req.headIdx.toNat := by
            rw [(wit.inflight_match p hp_in).1, beq_iff_eq.mp hbeq_h]
          have hnd := wit.active_nodup
          rw [wit.active_fifo, hunp] at hnd
          simp only [List.map_append, List.map_cons, List.nodup_append] at hnd
          have hp_in_l : p.1.headIdx.toNat ∈
              ((wit.completedBatches.flatMap Prod.fst).map (fun r => r.headIdx.toNat) ++
               (wit.inFlightPairs.map Prod.fst).map (fun r => r.headIdx.toNat)) :=
            List.mem_append_right _ (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp_in, rfl⟩, rfl⟩)
          exact hnd.2.2 _ hp_in_l _ List.mem_cons_self heq_h
        have hspec_tbl : chainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
            (oracleOfSplitList (indexedDescs w.ring.descTable)) (oracleOfSplitList e0.indDescs)
            e0.req.headIdx.toNat = .ok e0.vc := by
          apply chainSpecWithIndirect_mono_ok _ _ _ _ _ _ _ _ _ hspec
          intro s idx d hrd1
          rw [oracleOfSplitList_indexedDescs]
          exact hcd_tbl (idx, d) (oracleOfSplitList_mem hrd1)
        let ireq0 : SplitInFlightReq := {
          headIdx      := e0.req.headIdx
          readable     := e0.vc.readable
          writable     := e0.vc.writable
          writableCap  := (e0.vc.writable.map GuestRange.len).sum
          stepsVisited := e0.vc.stepsVisited
        }
        have hpop_eq : stepSplitQueue pol ram w.dev
            (.popAvail w.ring.availIdx e0.req.headIdx (indexedDescs w.ring.descTable) e0.indDescs) =
            ({ w.dev with
               nextAvail := w.dev.nextAvail + 1
               inFlight  := w.dev.inFlight ++ [ireq0] }, .popped ireq0) := by
          unfold stepSplitQueue
          have hnr : (SplitQueueAction.popAvail w.ring.availIdx e0.req.headIdx
              (indexedDescs w.ring.descTable) e0.indDescs != .resetQueue && w.dev.needsReset) = false := by
            simp [hinv.no_fault.1]
          rw [ite_eq_right (by simp [hnr])]; dsimp only
          have hjump_f : (pol.checkAvailIdxBounds &&
              decide ((w.ring.availIdx - w.dev.nextAvail).toNat > w.dev.cfg.size)) = false := by
            rw [hpend_eq]; cases pol.checkAvailIdxBounds <;> simp <;> omega
          rw [ite_eq_right (by rw [hjump_f]; decide), ite_eq_right (by rw [hp_nz]; decide), ite_eq_right (by omega)]
          have hcap_f : (pol.forbidInFlightCollision && decide (w.dev.inFlight.length ≥ w.dev.cfg.size)) = false := by
            cases pol.forbidInFlightCollision <;> simp <;> omega
          rw [ite_eq_right (by simp [hcap_f])]
          have hdup_f : (pol.forbidInFlightCollision &&
              w.dev.inFlight.any (fun r => r.headIdx == e0.req.headIdx)) = false := by
            rw [he0_not_inF]; simp
          rw [ite_eq_right (by simp [hdup_f]), hspec_tbl]; dsimp only
          rw [hlim]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hring_f : (pol.forbidBufferRingAliasing &&
              (!splitChainRingDisjoint w.dev.cfg e0.vc ||
               !splitIndirectTableRingDisjoint w.dev.cfg e0.vc.indirectTableRange)) = false := by
            cases hrb : pol.forbidBufferRingAliasing
            · simp
            · obtain ⟨hr1, hr2⟩ := hring_disj hrb; simp [hr1, hr2]
          rw [ite_eq_right (by simp [hring_f])]
          have hself_f : (pol.forbidBufferSelfAliasing &&
              (!chainWritableNoSelfAlias e0.vc.readable e0.vc.writable ||
               !indirectTableWritableDisjoint e0.vc.writable e0.vc.indirectTableRange ||
               !splitCrossReqNoAlias w.dev.inFlight e0.vc)) = false := by
            cases hsb : pol.forbidBufferSelfAliasing
            · simp
            · obtain ⟨hs1, hs2, hs3, _, hs5⟩ := hself_disj hsb
              have hcross : splitCrossReqNoAlias w.dev.inFlight e0.vc = true := by
                rw [wit.inflight_eq]
                exact splitCrossReqNoAlias_of_pairs hs3
                  (fun p hp => ⟨(wit.inflight_match p hp).2.1, (wit.inflight_match p hp).2.2.1⟩) hs5
              simp [hs1, hs2, hcross]
          rw [ite_eq_right (by simp [hself_f])]
        rw [hpop_eq]; dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine {
            in_order         := hinv.in_order
            cfg_eq           := hinv.cfg_eq
            wf               := hinv.wf
            desc_len         := hinv.desc_len
            avail_len        := hinv.avail_len
            used_len         := hinv.used_len
            no_fault         := hinv.no_fault
            avail_flags_ok   := hinv.avail_flags_ok
            used_flags_ok    := hinv.used_flags_ok
            free_nodup       := hinv.free_nodup
            free_bounds      := hinv.free_bounds
            free_plus_active := hinv.free_plus_active
            c_le_u           := hinv.c_le_u
            u_le_a           := by dsimp only; have := hinv.u_le_a; omega
            a_le_p           := by dsimp only; omega
            p_le_cap         := hinv.p_le_cap
            drv_avail_eq     := hinv.drv_avail_eq
            ring_avail_eq    := hinv.ring_avail_eq
            dev_avail_eq     := by
              dsimp only; rw [hinv.dev_avail_eq]
              apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
            dev_used_eq      := hinv.dev_used_eq
            ring_used_eq     := hinv.ring_used_eq
            drv_used_eq      := hinv.drv_used_eq
            witness          := ⟨{
              completedBatches    := wit.completedBatches
              inFlightPairs       := wit.inFlightPairs ++ [(e0.req, ireq0)]
              unpopped            := restU
              comp_span           := wit.comp_span
              inflight_eq         := by
                dsimp only; rw [wit.inflight_eq, List.map_append, List.map_singleton]
              inflight_len        := by
                dsimp only; simp only [List.length_append, List.length_singleton, wit.inflight_len]
                have := hinv.u_le_a; omega
              unpopped_len        := by
                dsimp only; have hlen := wit.unpopped_len; rw [hunp, List.length_cons] at hlen; omega
              inflight_match      := by
                intro p hp
                rcases List.mem_append.mp hp with hp_old | hp_new
                · exact wit.inflight_match p hp_old
                · simp only [List.mem_singleton] at hp_new; subst hp_new
                  exact ⟨rfl, hrd_eq, hwr_eq, hcap_eq⟩
              active_fifo         := by
                rw [wit.active_fifo, hunp]; simp [List.append_assoc]
              active_nodup        := wit.active_nodup
              slots_free_disj     := wit.slots_free_disj
              slots_pairwise_disj := wit.slots_pairwise_disj
              heads_ok            := wit.heads_ok
              avail_inflight_ok   := by
                intro j hj
                dsimp only at hj ⊢
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hlt : j < wit.inFlightPairs.length
                · rw [List.getElem_append_left hlt]
                  exact wit.avail_inflight_ok j hlt
                · have hjeq : j = wit.inFlightPairs.length := by omega
                  subst hjeq
                  simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
                  have hua_eq : w.totalCompleted + wit.inFlightPairs.length = w.totalPopped := by
                    rw [wit.inflight_len]; have := hinv.u_le_a; omega
                  rw [hua_eq]; exact ha_ring
              unpopped_ok         := by
                intro j hj; dsimp only
                have hold := wit.unpopped_ok (j + 1) (by rw [hunp, List.length_cons]; omega)
                simp only [hunp, List.getElem_cons_succ] at hold
                rcases hold with ⟨ha, hs, ht, hi, hsp, hrd', hwr', hcp', hir', hlm', hrdj', hsdj'⟩
                have hadd_eq : w.totalPopped + 1 + j = w.totalPopped + (j + 1) := by omega
                rw [hadd_eq]
                refine ⟨ha, hs, ht, hi, hsp, hrd', hwr', hcp', hir', hlm', hrdj', ?_⟩
                intro hspol
                obtain ⟨h1, h2, h3, h4, h5⟩ := hsdj' hspol
                refine ⟨h1, h2, h3, ?_, ?_⟩
                · intro k hk; simpa using h4 (k + 1) (by omega)
                · intro p hp
                  rcases List.mem_append.mp hp with hp_old | hp_new
                  · exact h5 p hp_old
                  · simp only [List.mem_singleton] at hp_new; subst hp_new
                    simpa using h4 0 (by omega)
              completed_ok        := wit.completed_ok
            }⟩
          }
        · intro _ hc; cases hc
        · intro hc; cases hc
        · intro _ hc; cases hc
        · intro hc; cases hc
  | devCompleteHead bytesWritten =>
    dsimp only [stepSplitCoupled]
    cases hinF : w.dev.inFlight with
    | nil =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | cons req0 restInF =>
      dsimp only
      let capped := min bytesWritten req0.writableCap
      obtain ⟨r1, d1, hbatch, _, _, _, hinv1, _⟩ :=
        stepSplitDeviceCompleteInOrderBatch_preserves_inv_and_offset
          pol ram w 1 capped req0 hinv (Nat.le_refl 1) (by rw [hinF]; simp)
          (by rw [hinF]; rfl) (by simp [hinF, capped, Nat.min_le_right])
      have hdev_eq : stepSplitDevice pol ram w.ring w.dev (.completeUsed req0.headIdx capped) =
          (r1, d1, .completed { id := req0.headIdx.zeroExtend 32, len := BitVec.ofNat 32 capped } true) := by
        rcases hinv.witness with ⟨wit⟩
        have hmem_map : req0 ∈ wit.inFlightPairs.map Prod.snd := by rw [← wit.inflight_eq, hinF]; simp
        rcases List.mem_map.mp hmem_map with ⟨p0, hp0_mem, hp0_2⟩
        have hp0_act : p0.1 ∈ w.drv.activeReqs := by
          rw [wit.active_fifo]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p0, hp0_mem, rfl⟩))
        obtain ⟨_, _, _, hcap_u32⟩ := wit.heads_ok p0.1 hp0_act
        have hm := (wit.inflight_match p0 hp0_mem).2.2.2
        have hc_le : capped ≤ req0.writableCap := Nat.min_le_right _ _
        have hc_u32 : capped < U32_MOD := by rw [hp0_2] at hm; omega
        have hsz0 : (w.dev.cfg.size == 0) = false := by simp; omega
        have hnr : w.dev.needsReset = false := hinv.no_fault.1
        unfold stepSplitDeviceCompleteInOrderBatch stepSplitDeviceCompleteInOrderBatchWithCommitEvents at hbatch
        have hg_f : ¬ (w.dev.needsReset = true ∨ w.dev.cfg.features.inOrder = false ∨
            (1 : Nat) = 0 ∨ 1 > w.dev.inFlight.length) := by
          simp [hnr, hinv.in_order, hinF]
        simp only [hg_f, ↓reduceDIte] at hbatch
        simp only [hinF, Nat.sub_self, List.getElem_cons_zero,
          List.drop_succ_cons, List.drop_zero, hsz0, Bool.false_eq_true, ↓reduceIte] at hbatch
        have hbw_ok : (decide (capped > req0.writableCap) || decide (capped ≥ U32_MOD)) = false := by
          simp; omega
        simp only [hbw_ok, Bool.false_eq_true, ↓reduceIte] at hbatch
        injection hbatch with hp
        injection hp with hr1 hp'
        injection hp' with hd1 _
        subst hr1; subst hd1
        dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
        unfold stepSplitQueue
        rw [ite_eq_right (by simp [hnr])]
        simp only [hinF, List.find?, beq_self_eq_true, ↓reduceIte, List.head?, Option.map_some,
          bne_self_eq_false, Bool.and_false, List.erase_cons_head, hsz0, Bool.false_eq_true]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        dsimp only
        simp only [applySplitUsedCommit_emitSplitUsedCommit_eq]
        rfl
      rw [hdev_eq]
      dsimp only
      refine ⟨hinv1, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devCompleteById headIdx bytesWritten =>
    dsimp only [stepSplitCoupled]
    rw [ite_eq_left hinv.in_order]
    cases hinF : w.dev.inFlight with
    | nil =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | cons req0 restInF =>
      dsimp only
      by_cases hcond : (req0.headIdx == headIdx && decide (bytesWritten ≤ req0.writableCap) &&
          decide (bytesWritten < U32_MOD)) = true
      · rw [ite_eq_left hcond]
        have hcond' := hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond'
        rcases hcond' with ⟨⟨rfl, hbw_cap⟩, hbw_u32⟩
        obtain ⟨r1, d1, hbatch, _, _, _, hinv1, _⟩ :=
          stepSplitDeviceCompleteInOrderBatch_preserves_inv_and_offset
            pol ram w 1 bytesWritten req0 hinv (Nat.le_refl 1) (by rw [hinF]; simp)
            (by rw [hinF]; rfl) (by simpa [hinF] using hbw_cap)
        have hdev_eq : stepSplitDevice pol ram w.ring w.dev (.completeUsed req0.headIdx bytesWritten) =
            (r1, d1, .completed { id := req0.headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten } true) := by
          have hsz0 : (w.dev.cfg.size == 0) = false := by simp; omega
          have hnr : w.dev.needsReset = false := hinv.no_fault.1
          unfold stepSplitDeviceCompleteInOrderBatch stepSplitDeviceCompleteInOrderBatchWithCommitEvents at hbatch
          have hg_f : ¬ (w.dev.needsReset = true ∨ w.dev.cfg.features.inOrder = false ∨
              (1 : Nat) = 0 ∨ 1 > w.dev.inFlight.length) := by
            simp [hnr, hinv.in_order, hinF]
          simp only [hg_f, ↓reduceDIte] at hbatch
          simp only [hinF, Nat.sub_self, List.getElem_cons_zero,
            List.drop_succ_cons, List.drop_zero, hsz0, Bool.false_eq_true, ↓reduceIte] at hbatch
          have hbw_ok : (decide (bytesWritten > req0.writableCap) || decide (bytesWritten ≥ U32_MOD)) = false := by
            simp; omega
          simp only [hbw_ok, Bool.false_eq_true, ↓reduceIte] at hbatch
          injection hbatch with hp
          injection hp with hr1 hp'
          injection hp' with hd1 _
          subst hr1; subst hd1
          dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
          unfold stepSplitQueue
          rw [ite_eq_right (by simp [hnr])]
          simp only [hinF, List.find?, beq_self_eq_true, ↓reduceIte, List.head?, Option.map_some,
            bne_self_eq_false, Bool.and_false, List.erase_cons_head, hsz0, Bool.false_eq_true]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          dsimp only
          simp only [applySplitUsedCommit_emitSplitUsedCommit_eq]
          rfl
        rw [hdev_eq]
        dsimp only
        refine ⟨hinv1, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
      · rw [ite_eq_right hcond]
        refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devCheckUsedNotify =>
    dsimp only [stepSplitCoupled, stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have hchk_ok : splitDevCheckAvailFlagsOk w.ring.availFlags = true :=
      splitDevCheckAvailFlagsOk_of_driverOk hinv.avail_flags_ok
    have hstep_n : stepSplitQueue pol ram w.dev (.checkUsedNotify w.ring.availFlags w.ring.usedEvent) =
        ({ w.dev with lastCheckedUsed := w.dev.nextUsed, completedSinceCheck := 0 },
         .notified (splitStatefulShouldNotify w.dev w.ring.availFlags w.ring.usedEvent)) := by
      unfold stepSplitQueue
      have hnr : (SplitQueueAction.checkUsedNotify w.ring.availFlags w.ring.usedEvent != .resetQueue &&
          w.dev.needsReset) = false := by simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]; dsimp only; rw [hchk_ok]; simp
    rw [hstep_n]; dsimp only
    rcases hinv.witness with ⟨wit⟩
    refine ⟨{ hinv with witness := ⟨{ wit with inflight_eq := wit.inflight_eq }⟩ },
      ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devUpdateAvailEvent usedFlags availEvent =>
    dsimp only [stepSplitCoupled]
    by_cases hbad : (!splitDeviceUsedFlagsCheck w.dev.cfg.features usedFlags) = true
    · rw [ite_eq_left hbad]
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · rw [ite_eq_right hbad]
      have hok : splitDeviceUsedFlagsCheck w.dev.cfg.features usedFlags = true := by
        revert hbad; cases splitDeviceUsedFlagsCheck w.dev.cfg.features usedFlags <;> simp
      have hok_prop : SplitDeviceUsedFlagsOk w.dev.cfg.features usedFlags :=
        (splitDeviceUsedFlagsCheck_iff _ _).mp hok
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
      have hstep_u : stepSplitQueue pol ram w.dev (.updateAvailEvent usedFlags availEvent) =
          ({ w.dev with usedFlags := usedFlags, availEvent := availEvent }, .eventIdxUpdated) := by
        unfold stepSplitQueue
        have hnr : (SplitQueueAction.updateAvailEvent usedFlags availEvent != .resetQueue &&
            w.dev.needsReset) = false := by simp [hinv.no_fault.1]
        rw [ite_eq_right (by simp [hnr])]; dsimp only; rw [hok]; simp
      rw [hstep_u]; dsimp only
      rcases hinv.witness with ⟨wit⟩
      refine ⟨{ hinv with
        desc_len := hinv.desc_len
        avail_len := hinv.avail_len
        used_len := hinv.used_len
        avail_flags_ok := hinv.avail_flags_ok
        used_flags_ok := hok_prop
        ring_avail_eq := hinv.ring_avail_eq
        ring_used_eq := hinv.ring_used_eq
        witness := ⟨{ wit with
          avail_inflight_ok := by intro j hj; exact wit.avail_inflight_ok j hj
          unpopped_ok := by intro j hj; exact wit.unpopped_ok j hj
          completed_ok := wit.completed_ok }⟩
      }, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | resetAll =>
    dsimp only [stepSplitCoupled]
    refine ⟨initSplitCoupledWorld_inOrderInv pol ram w.dev.cfg hinv.wf hinv.in_order,
      ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc

/-- Multi-step trace lifting of `stepSplitCoupled_preserves_inOrderInv` across any trace `tr`
    that uses `splitDrvDrainAllUsedInOrder` instead of single-entry `.drvConsumeUsed`. -/
@[oasis_helper] theorem runSplitCoupledTrace_preserves_inOrderInv
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (tr : List SplitCoupledAction)
    (hinv : SplitInOrderInv pol ram w)
    (htr : ∀ act ∈ tr, act ≠ .drvConsumeUsed) :
    SplitInOrderInv pol ram (runSplitCoupledTrace pol ram w tr).1 := by
  induction tr generalizing w with
  | nil => exact hinv
  | cons act rest ih =>
    have hstep := stepSplitCoupled_preserves_inOrderInv pol ram w act hinv
      (htr act List.mem_cons_self)
    unfold runSplitCoupledTrace
    cases hs : stepSplitCoupled pol ram w act with
    | mk w1 out1 =>
      rw [hs] at hstep
      exact ih w1 hstep.1 (fun a ha => htr a (List.mem_cons_of_mem _ ha))

/-- Helper proving `Nodup` and `< size` bounds for slots reclaimed across a consumed batch. -/
private theorem batchReclaimedSlots_props
    {size : Nat} {batch restActive : List SplitDrvActiveReq} {freeSlots : List Nat}
    (hfree_nd : freeSlots.Nodup)
    (hfree_bnd : ∀ s ∈ freeSlots, s < size)
    (hact_nd : ((batch ++ restActive).map (fun r => r.headIdx.toNat)).Nodup)
    (hsfree : ∀ r ∈ batch ++ restActive, ∀ s ∈ r.slots, s ∉ freeSlots)
    (hspair : ∀ r₁ ∈ batch ++ restActive, ∀ r₂ ∈ batch ++ restActive, r₁ ≠ r₂ →
      ∀ s ∈ r₁.slots, s ∉ r₂.slots)
    (hheads : ∀ r ∈ batch ++ restActive,
      r.headIdx.toNat ∈ r.slots ∧ r.slots.Nodup ∧ (∀ s ∈ r.slots, s < size) ∧ r.writableCap < U32_MOD) :
    let reclaimed := batch.foldr (fun r acc => r.slots ++ acc) []
    (freeSlots ++ reclaimed).Nodup ∧
    (∀ s ∈ freeSlots ++ reclaimed, s < size) ∧
    freeSlots.length + reclaimed.length +
      (restActive.map (fun r => r.slots.length)).sum =
      freeSlots.length + ((batch ++ restActive).map (fun r => r.slots.length)).sum ∧
    (∀ r ∈ restActive, ∀ s ∈ r.slots, s ∉ freeSlots ++ reclaimed) := by
  have hmem_rec : ∀ (bs : List SplitDrvActiveReq) (s : Nat),
      s ∈ bs.foldr (fun r acc => r.slots ++ acc) [] ↔ ∃ r ∈ bs, s ∈ r.slots := by
    intro bs s
    induction bs with
    | nil => simp
    | cons b tl ih =>
      simp only [List.foldr_cons, List.mem_append, List.mem_cons]
      rw [ih]
      constructor
      · rintro (hsb | ⟨r, hr, hsr⟩)
        · exact ⟨b, Or.inl rfl, hsb⟩
        · exact ⟨r, Or.inr hr, hsr⟩
      · rintro ⟨r, (rfl | hr), hsr⟩
        · exact Or.inl hsr
        · exact Or.inr ⟨r, hr, hsr⟩
  have hrec_len : ∀ (bs : List SplitDrvActiveReq),
      (bs.foldr (fun r acc => r.slots ++ acc) []).length =
        (bs.map (fun r => r.slots.length)).sum := by
    intro bs
    induction bs with
    | nil => rfl
    | cons b tl ih =>
      simp only [List.foldr_cons, List.length_append, List.map_cons, List.sum_cons, ih]
  have hrec_nd : ∀ (bs : List SplitDrvActiveReq),
      (bs.map (fun r => r.headIdx.toNat)).Nodup →
      (∀ r ∈ bs, r ∈ batch ++ restActive) →
      (bs.foldr (fun r acc => r.slots ++ acc) []).Nodup := by
    intro bs hb_nd hb_sub
    induction bs with
    | nil => exact List.nodup_nil
    | cons b tl ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hb_nd
      rw [List.foldr_cons, List.nodup_append]
      refine ⟨(hheads b (hb_sub b List.mem_cons_self)).2.1,
        ih hb_nd.2 (fun r hr => hb_sub r (List.mem_cons_of_mem _ hr)), ?_⟩
      intro x hx y hy hxy; subst hxy
      obtain ⟨r2, hr2_tl, hx_r2⟩ := (hmem_rec tl x).mp hy
      have hb_ne_r2 : b ≠ r2 := fun heq => hb_nd.1 ⟨r2, hr2_tl, heq ▸ rfl⟩
      exact hspair b (hb_sub b List.mem_cons_self) r2
        (hb_sub r2 (List.mem_cons_of_mem _ hr2_tl)) hb_ne_r2 x hx hx_r2
  have hb_nd : (batch.map (fun r => r.headIdx.toNat)).Nodup := by
    rw [List.map_append] at hact_nd
    exact (List.nodup_append.mp hact_nd).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hfree_nd, hrec_nd batch hb_nd (fun r hr => List.mem_append_left _ hr), ?_⟩
    intro x hx y hy hxy; subst hxy
    obtain ⟨r, hr_b, hx_r⟩ := (hmem_rec batch x).mp hy
    exact hsfree r (List.mem_append_left _ hr_b) x hx_r hx
  · intro s hs
    rcases List.mem_append.mp hs with hsf | hsr
    · exact hfree_bnd s hsf
    · obtain ⟨r, hr_b, hs_r⟩ := (hmem_rec batch s).mp hsr
      exact (hheads r (List.mem_append_left _ hr_b)).2.2.1 s hs_r
  · rw [hrec_len, List.map_append, List.sum_append]
    omega
  · intro r hr_rest s hs_r hsin
    rcases List.mem_append.mp hsin with hsf | hsr
    · exact hsfree r (List.mem_append_right _ hr_rest) s hs_r hsf
    · obtain ⟨r2, hr2_b, hs_r2⟩ := (hmem_rec batch s).mp hsr
      rw [List.map_append, List.nodup_append] at hact_nd
      have hr_ne_r2 : r ≠ r2 := by
        intro heq; subst heq
        exact hact_nd.2.2 _ (List.mem_map.mpr ⟨r, hr2_b, rfl⟩)
          _ (List.mem_map.mpr ⟨r, hr_rest, rfl⟩) rfl
      exact hspair r (List.mem_append_right _ hr_rest) r2
        (List.mem_append_left _ hr2_b) hr_ne_r2 s hs_r hs_r2

/-- Exact single-batch evaluation & invariant step for `splitDrvConsumeUsedInOrder` (§2.7.9). -/
@[oasis_helper] theorem splitInOrder_consumeUsed_head_of_witness
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {wit : SplitInOrderWitness pol ram w}
    {batch0 : List SplitDrvActiveReq} {elem0 : UsedElem}
    {restBatches : List (List SplitDrvActiveReq × UsedElem)}
    (hinv : SplitInOrderInv pol ram w)
    (hcb : wit.completedBatches = (batch0, elem0) :: restBatches) :
    let reclaimedSlots := batch0.foldr (fun r acc => r.slots ++ acc) []
    let drv1 : SplitDriverState := {
      w.drv with
      lastSeenUsed := w.drv.lastSeenUsed + BitVec.ofNat 16 batch0.length
      freeSlots    := w.drv.freeSlots ++ reclaimedSlots
      activeReqs   := restBatches.flatMap Prod.fst ++ wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req)
    }
    let w1 : SplitCoupledWorld :=
      { w with drv := drv1, totalConsumed := w.totalConsumed + batch0.length }
    0 < batch0.length ∧
    batch0.length ≤ w.totalCompleted - w.totalConsumed ∧
    splitDrvConsumeUsedInOrder w.ring w.drv = some (drv1, elem0, batch0) ∧
    SplitInOrderInv pol ram w1 ∧
    ∃ wit1 : SplitInOrderWitness pol ram w1, wit1.completedBatches = restBatches := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  have hcomp := wit.completed_ok
  rw [hcb] at hcomp
  rcases hcomp with ⟨init0, last0, hb0_eq, hget0, hid0, hcap0, hrest_ok⟩
  have hb0_pos : 0 < batch0.length := by rw [hb0_eq]; simp
  have hb0_le_pend : batch0.length ≤ w.totalCompleted - w.totalConsumed := by
    have hsp := wit.comp_span; rw [hcb] at hsp; simp at hsp; omega
  have hpend_eq : (w.ring.usedIdx - w.drv.lastSeenUsed).toNat =
      w.totalCompleted - w.totalConsumed := by
    rw [hinv.ring_used_eq, hinv.drv_used_eq]
    exact mod16Sub_ofNat_eq_sub hinv.c_le_u
      (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max
          have hu := hinv.u_le_a; have ha := hinv.a_le_p; have hp := hinv.p_le_cap; omega)
  have hslot_eq : w.drv.lastSeenUsed.toNat % w.drv.cfg.size = w.totalConsumed % w.dev.cfg.size := by
    rw [hinv.cfg_eq, hinv.drv_used_eq]
    simp only [BitVec.toNat_ofNat]
    exact splitWF_free_running_idx hinv.wf _
  let restActive := restBatches.flatMap Prod.fst ++ wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req)
  have hact_split : w.drv.activeReqs = batch0 ++ restActive := by
    rw [wit.active_fifo, hcb]
    simp [restActive, List.append_assoc]
  have hlast0_act : last0 ∈ w.drv.activeReqs := by
    rw [hact_split, hb0_eq]; simp
  obtain ⟨hin_l0, _, hsbnd_l0, _⟩ := wit.heads_ok last0 hlast0_act
  have hl0_lt_sz : last0.headIdx.toNat < w.dev.cfg.size := hsbnd_l0 _ hin_l0
  have helem0_id : elem0.id.toNat = last0.headIdx.toNat := by
    rw [hid0]; simp; omega
  have hnd_split : (((init0 ++ [last0]) ++ restActive).map (fun r => r.headIdx.toNat)).Nodup := by
    rw [← hb0_eq, ← hact_split]; exact wit.active_nodup
  obtain ⟨hfind_idx, htake_idx, hdrop_idx⟩ :=
    findIdx?_key_eq (fun r => r.headIdx.toNat) init0 last0 restActive hnd_split
  rw [← hb0_eq, ← hact_split] at hfind_idx htake_idx hdrop_idx
  have hb0_len_idx : init0.length + 1 = batch0.length := by rw [hb0_eq]; simp
  rw [hb0_len_idx] at htake_idx hdrop_idx
  have hcons : splitDrvConsumeUsedInOrder w.ring w.drv =
      some ({ w.drv with
              lastSeenUsed := w.drv.lastSeenUsed + BitVec.ofNat 16 batch0.length
              freeSlots    := w.drv.freeSlots ++ batch0.foldr (fun r acc => r.slots ++ acc) []
              activeReqs   := restActive }, elem0, batch0) := by
    unfold splitDrvConsumeUsedInOrder
    have hg_f : (!w.drv.cfg.features.inOrder || w.drv.cfg.size == 0 ||
        (w.ring.usedIdx - w.drv.lastSeenUsed).toNat == 0) = false := by
      rw [hinv.cfg_eq, hpend_eq]; simp [hinv.in_order]; omega
    rw [ite_eq_right (by rw [hg_f]; decide)]
    dsimp only
    rw [hslot_eq, hget0]
    dsimp only
    rw [helem0_id, hfind_idx]
    dsimp only
    rw [hb0_len_idx, hpend_eq, ite_eq_right (by omega), htake_idx, hdrop_idx]
  have hact_nd_b : ((batch0 ++ restActive).map (fun r => r.headIdx.toNat)).Nodup := by
    rw [← hact_split]; exact wit.active_nodup
  obtain ⟨hfree_nd', hfree_bnd', hfree_sum', hsfree'⟩ := batchReclaimedSlots_props
    hinv.free_nodup hinv.free_bounds hact_nd_b
    (by rw [← hact_split]; exact wit.slots_free_disj)
    (by rw [← hact_split]; exact wit.slots_pairwise_disj)
    (by rw [← hact_split]; exact wit.heads_ok)
  let wit1 : SplitInOrderWitness pol ram
      { w with
        drv := {
          w.drv with
          lastSeenUsed := w.drv.lastSeenUsed + BitVec.ofNat 16 batch0.length
          freeSlots    := w.drv.freeSlots ++ batch0.foldr (fun r acc => r.slots ++ acc) []
          activeReqs   := restActive }
        totalConsumed := w.totalConsumed + batch0.length } := {
    completedBatches    := restBatches
    inFlightPairs       := wit.inFlightPairs
    unpopped            := wit.unpopped
    comp_span           := by
      dsimp only
      have hsp := wit.comp_span; rw [hcb] at hsp; simp at hsp; omega
    inflight_eq         := wit.inflight_eq
    inflight_len        := wit.inflight_len
    unpopped_len        := wit.unpopped_len
    inflight_match      := wit.inflight_match
    active_fifo         := rfl
    active_nodup        := by
      dsimp only
      rw [List.map_append] at hact_nd_b
      exact (List.nodup_append.mp hact_nd_b).2.1
    slots_free_disj     := hsfree'
    slots_pairwise_disj := by
      dsimp only
      intro r1 hr1 r2 hr2 hne
      exact wit.slots_pairwise_disj r1 (by rw [hact_split]; exact List.mem_append_right _ hr1)
        r2 (by rw [hact_split]; exact List.mem_append_right _ hr2) hne
    heads_ok            := by
      dsimp only
      intro r hr
      exact wit.heads_ok r (by rw [hact_split]; exact List.mem_append_right _ hr)
    avail_inflight_ok   := wit.avail_inflight_ok
    unpopped_ok         := wit.unpopped_ok
    completed_ok        := hrest_ok
  }
  refine ⟨hb0_pos, hb0_le_pend, hcons, ?_, wit1, rfl⟩
  exact {
    in_order         := hinv.in_order
    cfg_eq           := hinv.cfg_eq
    wf               := hinv.wf
    desc_len         := hinv.desc_len
    avail_len        := hinv.avail_len
    used_len         := hinv.used_len
    no_fault         := hinv.no_fault
    avail_flags_ok   := hinv.avail_flags_ok
    used_flags_ok    := hinv.used_flags_ok
    free_nodup       := hfree_nd'
    free_bounds      := hfree_bnd'
    free_plus_active := by
      dsimp only
      rw [List.length_append, hfree_sum', ← hact_split]
      exact hinv.free_plus_active
    c_le_u           := by dsimp only; have hc := hinv.c_le_u; omega
    u_le_a           := hinv.u_le_a
    a_le_p           := hinv.a_le_p
    p_le_cap         := by dsimp only; have hp := hinv.p_le_cap; omega
    drv_avail_eq     := hinv.drv_avail_eq
    ring_avail_eq    := hinv.ring_avail_eq
    dev_avail_eq     := hinv.dev_avail_eq
    dev_used_eq      := hinv.dev_used_eq
    ring_used_eq     := hinv.ring_used_eq
    drv_used_eq      := by
      dsimp only
      rw [hinv.drv_used_eq, ← BitVec.ofNat_add]
    witness          := ⟨wit1⟩
  }

/-- **Split `VIRTIO_F_IN_ORDER` Used-Ring Polling Biconditional (§2.7.9, §2.7.14)**:
    In any reachable `SplitInOrderInv` state (across arbitrary multi-batch completions and `2^16`
    wraparounds), `splitDrvConsumeUsedInOrder w.ring w.drv` returns `some` iff
    `w.totalConsumed < w.totalCompleted`! -/
@[oasis_helper] theorem splitInOrder_consumeUsed_isSome_iff
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    (hinv : SplitInOrderInv pol ram w) :
    (splitDrvConsumeUsedInOrder w.ring w.drv).isSome = true ↔
      w.totalConsumed < w.totalCompleted := by
  rcases hinv.witness with ⟨wit⟩
  by_cases hlt : w.totalConsumed < w.totalCompleted
  · constructor
    · intro _; exact hlt
    · intro _
      cases hcb : wit.completedBatches with
      | nil =>
        have hsp := wit.comp_span; rw [hcb] at hsp; simp at hsp; omega
      | cons b0 restB =>
        rcases b0 with ⟨reqs0, elem0⟩
        have ⟨_, _, hcons, _, _⟩ := splitInOrder_consumeUsed_head_of_witness hinv hcb
        rw [hcons]; rfl
  · have hcu : w.totalCompleted = w.totalConsumed := by have hc := hinv.c_le_u; omega
    have hnone : splitDrvConsumeUsedInOrder w.ring w.drv = none := by
      unfold splitDrvConsumeUsedInOrder
      rw [hinv.ring_used_eq, hinv.drv_used_eq, hcu,
          mod16Sub_ofNat_eq_sub (Nat.le_refl _) (by unfold U16_MOD; omega)]
      simp
    rw [hnone]; simp [hlt]

/-- **Split `VIRTIO_F_IN_ORDER` Multi-Batch Drain & `SplitCoupledInv` Restoration Theorem (§2.7.9)**:
    In any `SplitInOrderInv` state `w` and any `fuel ≥ w.totalCompleted - w.totalConsumed`
    (in particular `fuel = w.drv.cfg.size`), `splitDrvDrainAllUsedInOrder fuel w.ring w.drv`:
    1. Returns the exact FIFO sequence of `(elem, batch)` pairs matching `wit.completedBatches`,
    2. Synchronizes `drvFinal.lastSeenUsed = w.ring.usedIdx` (skipping all unwritten `used.ring`
       slots across every batch),
    3. Leaves `splitDrvConsumeUsedInOrder w.ring drvFinal = none`, and
    4. Restores **both** `SplitInOrderInv` and standard `SplitCoupledInv` at
       `totalConsumed = w.totalCompleted`, reclaiming all descriptor slots of both skipped prefix
       requests and final requests! -/
@[oasis_helper] theorem splitInOrder_drainAllUsed_complete
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld} {fuel : Nat}
    (hinv : SplitInOrderInv pol ram w)
    (hfuel : w.totalCompleted - w.totalConsumed ≤ fuel) :
    let (drvFinal, batches) := splitDrvDrainAllUsedInOrder fuel w.ring w.drv
    (∀ wit : SplitInOrderWitness pol ram w,
      batches = wit.completedBatches.map (fun b => (b.2, b.1))) ∧
    drvFinal.lastSeenUsed = w.ring.usedIdx ∧
    splitDrvConsumeUsedInOrder w.ring drvFinal = none ∧
    SplitInOrderInv pol ram { w with drv := drvFinal, totalConsumed := w.totalCompleted } ∧
    SplitCoupledInv pol ram { w with drv := drvFinal, totalConsumed := w.totalCompleted } := by
  have hbatches_eq : ∀ {fuel : Nat} {w : SplitCoupledWorld}
      (wit : SplitInOrderWitness pol ram w),
      SplitInOrderInv pol ram w →
      w.totalCompleted - w.totalConsumed ≤ fuel →
      (splitDrvDrainAllUsedInOrder fuel w.ring w.drv).2 =
        wit.completedBatches.map (fun b => (b.2, b.1)) := by
    intro fuel0
    induction fuel0 with
    | zero =>
      intro w0 wit0 hinv0 hfuel0
      cases hcb : wit0.completedBatches with
      | nil => rfl
      | cons b0 rb =>
        rcases b0 with ⟨reqs0, elem0⟩
        have hok := wit0.completed_ok; rw [hcb] at hok
        rcases hok with ⟨i0, l0, hb0, _⟩
        have hsp := wit0.comp_span; rw [hcb, hb0] at hsp; simp at hsp; omega
    | succ fuel' ihb =>
      intro w0 wit0 hinv0 hfuel0
      unfold splitDrvDrainAllUsedInOrder
      cases hcb : wit0.completedBatches with
      | nil =>
        have hcu : w0.totalCompleted = w0.totalConsumed := by
          have hsp := wit0.comp_span; rw [hcb] at hsp; simp at hsp
          have hc := hinv0.c_le_u; omega
        have hnone : splitDrvConsumeUsedInOrder w0.ring w0.drv = none := by
          cases hc : splitDrvConsumeUsedInOrder w0.ring w0.drv with
          | none => rfl
          | some _ =>
            have hs : (splitDrvConsumeUsedInOrder w0.ring w0.drv).isSome = true := by simp [hc]
            have := (splitInOrder_consumeUsed_isSome_iff hinv0).mp hs
            omega
        rw [hnone]; rfl
      | cons b0 restB =>
        rcases b0 with ⟨reqs0, elem0⟩
        obtain ⟨hb0_pos, _, hcons, hinv1, wit1, hwit1_cb⟩ :=
          splitInOrder_consumeUsed_head_of_witness (wit := wit0) hinv0 hcb
        rw [hcons]; dsimp only
        have hih := ihb wit1 hinv1 (by dsimp only; omega)
        cases hd : splitDrvDrainAllUsedInOrder fuel' w0.ring
            { w0.drv with
              lastSeenUsed := w0.drv.lastSeenUsed + BitVec.ofNat 16 reqs0.length
              freeSlots := w0.drv.freeSlots ++ reqs0.foldr (fun r acc => r.slots ++ acc) []
              activeReqs := restB.flatMap Prod.fst ++ wit0.inFlightPairs.map Prod.fst ++ wit0.unpopped.map (·.req) } with
        | mk drvF restOut =>
          rw [hd] at hih
          dsimp only at hih ⊢
          rw [hih, hwit1_cb, List.map_cons]
  have hdr : ∀ {fuel : Nat} {w : SplitCoupledWorld},
      SplitInOrderInv pol ram w →
      w.totalCompleted - w.totalConsumed ≤ fuel →
      let (drvFinal, _) := splitDrvDrainAllUsedInOrder fuel w.ring w.drv
      drvFinal.lastSeenUsed = w.ring.usedIdx ∧
      splitDrvConsumeUsedInOrder w.ring drvFinal = none ∧
      SplitInOrderInv pol ram { w with drv := drvFinal, totalConsumed := w.totalCompleted } ∧
      SplitCoupledInv pol ram { w with drv := drvFinal, totalConsumed := w.totalCompleted } := by
    intro fuel0
    induction fuel0 with
    | zero =>
      intro w0 hinv0 hfuel0
      have hcu : w0.totalCompleted = w0.totalConsumed := by have hc := hinv0.c_le_u; omega
      unfold splitDrvDrainAllUsedInOrder; dsimp only
      have hnone : splitDrvConsumeUsedInOrder w0.ring w0.drv = none := by
        cases hc : splitDrvConsumeUsedInOrder w0.ring w0.drv with
        | none => rfl
        | some _ =>
          have hs : (splitDrvConsumeUsedInOrder w0.ring w0.drv).isSome = true := by simp [hc]
          have := (splitInOrder_consumeUsed_isSome_iff hinv0).mp hs
          omega
      have hw_eq : ({ w0 with drv := w0.drv, totalConsumed := w0.totalCompleted } : SplitCoupledWorld) = w0 := by
        cases w0; dsimp only at hcu ⊢; subst hcu; rfl
      refine ⟨by rw [hinv0.drv_used_eq, hinv0.ring_used_eq, hcu], hnone, ?_, ?_⟩
      · rw [hw_eq]; exact hinv0
      · rw [hw_eq]; exact splitInOrderInv_empty_to_coupledInv hinv0 hcu
    | succ fuel' ih =>
      intro w0 hinv0 hfuel0
      unfold splitDrvDrainAllUsedInOrder
      rcases hinv0.witness with ⟨wit0⟩
      cases hcb : wit0.completedBatches with
      | nil =>
        have hcu : w0.totalCompleted = w0.totalConsumed := by
          have hsp := wit0.comp_span; rw [hcb] at hsp; simp at hsp
          have hc := hinv0.c_le_u; omega
        have hnone : splitDrvConsumeUsedInOrder w0.ring w0.drv = none := by
          cases hc : splitDrvConsumeUsedInOrder w0.ring w0.drv with
          | none => rfl
          | some _ =>
            have hs : (splitDrvConsumeUsedInOrder w0.ring w0.drv).isSome = true := by simp [hc]
            have := (splitInOrder_consumeUsed_isSome_iff hinv0).mp hs
            omega
        rw [hnone]; dsimp only
        have hw_eq : ({ w0 with drv := w0.drv, totalConsumed := w0.totalCompleted } : SplitCoupledWorld) = w0 := by
          cases w0; dsimp only at hcu ⊢; subst hcu; rfl
        refine ⟨by rw [hinv0.drv_used_eq, hinv0.ring_used_eq, hcu], hnone, ?_, ?_⟩
        · rw [hw_eq]; exact hinv0
        · rw [hw_eq]; exact splitInOrderInv_empty_to_coupledInv hinv0 hcu
      | cons b0 restB =>
        rcases b0 with ⟨reqs0, elem0⟩
        obtain ⟨hb0_pos, _, hcons, hinv1, _⟩ := splitInOrder_consumeUsed_head_of_witness hinv0 hcb
        rw [hcons]; dsimp only
        have hih := ih hinv1 (by dsimp only; omega)
        dsimp only at hih
        cases hd : splitDrvDrainAllUsedInOrder fuel' w0.ring
            { w0.drv with
              lastSeenUsed := w0.drv.lastSeenUsed + BitVec.ofNat 16 reqs0.length
              freeSlots := w0.drv.freeSlots ++ reqs0.foldr (fun r acc => r.slots ++ acc) []
              activeReqs := restB.flatMap Prod.fst ++ wit0.inFlightPairs.map Prod.fst ++ wit0.unpopped.map (·.req) } with
        | mk drvFinal restOut =>
          rw [hd] at hih
          exact hih
  have hmain := hdr hinv hfuel
  cases hd : splitDrvDrainAllUsedInOrder fuel w.ring w.drv with
  | mk drvFinal batches =>
    rw [hd] at hmain
    dsimp only at hmain ⊢
    exact ⟨fun wit => by have hb := hbatches_eq wit hinv hfuel; rw [hd] at hb; exact hb, hmain⟩

/-! ### 3.2 Packed `VIRTIO_F_IN_ORDER` Multi-Batch & Multi-Lap Skipped-Slot Theorems (§2.8.8) -/

/-- Recursive descriptor-ring invariant for unconsumed `VIRTIO_F_IN_ORDER` Packed batches starting
    at `cur`: each batch `(batchReqs, writtenBytes)` writes ONLY `ring[cur % size]` with
    `lastReq.bufferId` and `wrap(cur)`, advancing `cur` by `(batchReqs.map slotCount).sum` and
    leaving all `batchSlots - 1` skipped descriptors untouched! -/
def PackedInOrderCompletedOk (size : Nat) (ring : List PackedDesc) :
    Nat → List (List PackedDrvActiveReq × Nat) → Prop
  | _, [] => True
  | cur, (batch, writtenBytes) :: rest =>
    ∃ init lastReq,
      batch = init ++ [lastReq] ∧
      writtenBytes ≤ lastReq.writableCap ∧
      ring[cur % size]? = some {
        addr  := 0#64
        len   := BitVec.ofNat 32 writtenBytes
        id    := BitVec.ofNat 16 lastReq.bufferId
        flags := packedEncodeUsedFlags (if writtenBytes > 0 then VIRTQ_DESC_F_WRITE else 0#16)
                   (packedPos size cur).wrapCounter
      } ∧
      PackedInOrderCompletedOk size ring (cur + (batch.map PackedDrvActiveReq.slotCount).sum) rest

/-- Total ring slots spanned by a list of Packed `VIRTIO_F_IN_ORDER` batches. -/
def packedInOrderBatchSpan (batches : List (List PackedDrvActiveReq × Nat)) : Nat :=
  (batches.map (fun b => (b.1.map PackedDrvActiveReq.slotCount).sum)).sum

@[oasis_helper] theorem PackedInOrderCompletedOk_snoc {size : Nat} {ring : List PackedDesc}
    {cur : Nat} {batches : List (List PackedDrvActiveReq × Nat)}
    {newBatch : List PackedDrvActiveReq} {init : List PackedDrvActiveReq}
    {lastReq : PackedDrvActiveReq} {writtenBytes : Nat}
    (hsz : 0 < size) (hlen : ring.length = size)
    (hok : PackedInOrderCompletedOk size ring cur batches)
    (hbatch : newBatch = init ++ [lastReq])
    (hlast_pos : 0 < lastReq.slotCount)
    (hpos_all : ∀ b ∈ batches, 0 < (b.1.map PackedDrvActiveReq.slotCount).sum)
    (hcap : writtenBytes ≤ lastReq.writableCap)
    (hwin : packedInOrderBatchSpan batches + (newBatch.map PackedDrvActiveReq.slotCount).sum ≤ size) :
    let u := cur + packedInOrderBatchSpan batches
    PackedInOrderCompletedOk size
      (ring.set (u % size) {
        addr  := 0#64
        len   := BitVec.ofNat 32 writtenBytes
        id    := BitVec.ofNat 16 lastReq.bufferId
        flags := packedEncodeUsedFlags (if writtenBytes > 0 then VIRTQ_DESC_F_WRITE else 0#16)
                   (packedPos size u).wrapCounter })
      cur (batches ++ [(newBatch, writtenBytes)]) := by
  induction batches generalizing cur with
  | nil =>
    unfold packedInOrderBatchSpan
    simp only [List.map_nil, List.sum_nil, Nat.add_zero, List.nil_append]
    refine ⟨init, lastReq, hbatch, hcap, ?_, trivial⟩
    exact List.getElem?_set_self (by rw [hlen]; exact Nat.mod_lt _ hsz)
  | cons hd rest ih =>
    rcases hd with ⟨b0, wb0⟩
    rcases hok with ⟨i0, l0, hb0, hcap0, hget0, hrest⟩
    have hb0_pos : 0 < (b0.map PackedDrvActiveReq.slotCount).sum :=
      hpos_all (b0, wb0) List.mem_cons_self
    have hnew_pos : 0 < (newBatch.map PackedDrvActiveReq.slotCount).sum := by
      rw [hbatch, List.map_append, List.sum_append, List.map_singleton, List.sum_cons, List.sum_nil]
      omega
    unfold packedInOrderBatchSpan at hwin ⊢
    simp only [List.map_cons, List.sum_cons] at hwin ⊢
    let b0Slots := (b0.map PackedDrvActiveReq.slotCount).sum
    let restSpan := (rest.map (fun b => (b.1.map PackedDrvActiveReq.slotCount).sum)).sum
    let u := cur + (b0Slots + restSpan)
    have hne : u % size ≠ cur % size := by
      apply Ne.symm
      exact mod_ne_of_lt_sub (by dsimp only [u, b0Slots]; omega) (by dsimp only [u]; omega)
    refine ⟨i0, l0, hb0, hcap0, ?_, ?_⟩
    · rw [List.getElem?_set_ne hne]; exact hget0
    · have hu_eq : cur + ((b0.map PackedDrvActiveReq.slotCount).sum +
          (rest.map (fun b => (b.1.map PackedDrvActiveReq.slotCount).sum)).sum) =
          (cur + b0Slots) + restSpan := by dsimp only [b0Slots, restSpan]; omega
      change PackedInOrderCompletedOk size _ (cur + b0Slots) (rest ++ [(newBatch, writtenBytes)])
      rw [hu_eq]
      exact ih hrest (fun b hb => hpos_all b (List.mem_cons_of_mem _ hb))
        (by unfold packedInOrderBatchSpan; omega)

@[oasis_helper] theorem PackedInOrderCompletedOk_congr {size : Nat} {ring ring' : List PackedDesc}
    {cur : Nat} {batches : List (List PackedDrvActiveReq × Nat)}
    (hok : PackedInOrderCompletedOk size ring cur batches)
    (hpos_all : ∀ b ∈ batches, 0 < (b.1.map PackedDrvActiveReq.slotCount).sum)
    (heq : ∀ q, cur ≤ q → q < cur + packedInOrderBatchSpan batches →
      ring'[q % size]? = ring[q % size]?) :
    PackedInOrderCompletedOk size ring' cur batches := by
  induction batches generalizing cur with
  | nil => trivial
  | cons hd rest ih =>
    rcases hd with ⟨b0, wb0⟩
    rcases hok with ⟨i0, l0, hb0, hcap0, hget0, hrest⟩
    have hb0_pos : 0 < (b0.map PackedDrvActiveReq.slotCount).sum :=
      hpos_all (b0, wb0) List.mem_cons_self
    unfold packedInOrderBatchSpan at heq
    simp only [List.map_cons, List.sum_cons] at heq
    refine ⟨i0, l0, hb0, hcap0, ?_, ?_⟩
    · rw [heq cur (Nat.le_refl _) (by omega)]; exact hget0
    · apply ih hrest (fun b hb => hpos_all b (List.mem_cons_of_mem _ hb))
      intro q hq_lo hq_hi
      unfold packedInOrderBatchSpan at hq_hi
      exact heq q (by omega) (by omega)

/-- Head-slot circular alignment of in-flight Packed requests starting at `cur` (§2.8.8). -/
def PackedInFlightHeadSlotsOk (size : Nat) :
    Nat → List (PackedDrvActiveReq × PackedInFlightReq) → Prop
  | _, [] => True
  | cur, p :: rest =>
    p.2.headSlot = cur % size ∧
    PackedInFlightHeadSlotsOk size (cur + p.2.slotCount) rest

@[oasis_helper] theorem PackedInFlightHeadSlotsOk_snoc {size : Nat}
    (cur : Nat) (ps : List (PackedDrvActiveReq × PackedInFlightReq))
    (pNew : PackedDrvActiveReq × PackedInFlightReq)
    (hok : PackedInFlightHeadSlotsOk size cur ps)
    (hmatch : ∀ p ∈ ps, p.1.slotCount = p.2.slotCount)
    (hhead : pNew.2.headSlot = (cur + packedInFlightSpan ps) % size) :
    PackedInFlightHeadSlotsOk size cur (ps ++ [pNew]) := by
  induction ps generalizing cur with
  | nil =>
    unfold packedInFlightSpan at hhead
    simp only [List.map_nil, List.sum_nil, Nat.add_zero] at hhead
    exact ⟨hhead, trivial⟩
  | cons p rest ih =>
    rcases hok with ⟨hp0, hrest⟩
    refine ⟨hp0, ?_⟩
    apply ih (cur + p.2.slotCount) hrest (fun q hq => hmatch q (List.mem_cons_of_mem _ hq))
    unfold packedInFlightSpan at hhead ⊢
    simp only [List.map_cons, List.sum_cons, hmatch p List.mem_cons_self] at hhead
    have hadd : (cur + p.2.slotCount) + (rest.map (fun q => q.1.slotCount)).sum =
        cur + (p.2.slotCount + (rest.map (fun q => q.1.slotCount)).sum) := by omega
    rw [hadd]; exact hhead

@[oasis_helper] theorem PackedInFlightHeadSlotsOk_drop {size : Nat}
    (n : Nat) (cur : Nat) (ps : List (PackedDrvActiveReq × PackedInFlightReq))
    (hok : PackedInFlightHeadSlotsOk size cur ps) :
    PackedInFlightHeadSlotsOk size
      (cur + (((ps.take n).map Prod.snd).map PackedInFlightReq.slotCount).sum)
      (ps.drop n) := by
  induction n generalizing cur ps with
  | zero => simp [hok]
  | succ n' ih =>
    cases ps with
    | nil => simp; exact hok
    | cons p rest =>
      rcases hok with ⟨_, hrest⟩
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.drop_succ_cons]
      have hadd : cur + (p.2.slotCount + (((rest.take n').map Prod.snd).map PackedInFlightReq.slotCount).sum) =
          (cur + p.2.slotCount) + (((rest.take n').map Prod.snd).map PackedInFlightReq.slotCount).sum := by omega
      rw [hadd]
      exact ih (cur + p.2.slotCount) rest hrest

/-- Witnessed 3-stage pipeline state `(completedBatches, inFlightPairs, unpopped)` for Packed
    Virtqueues operating under `VIRTIO_F_IN_ORDER` (§2.8.8). -/
structure PackedInOrderWitness (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld) where
  completedBatches : List (List PackedDrvActiveReq × Nat)
  inFlightPairs    : List (PackedDrvActiveReq × PackedInFlightReq)
  unpopped         : List PackedUnpoppedEntry
  batches_nonempty : ∀ b ∈ completedBatches, b.1 ≠ []
  comp_span        : packedInOrderBatchSpan completedBatches = w.completedSlots - w.consumedSlots
  inflight_eq      : w.dev.inFlight = inFlightPairs.map Prod.snd
  inflight_span    : packedInFlightSpan inFlightPairs = w.poppedSlots - w.completedSlots
  unpopped_span    : packedUnpoppedSpan unpopped = w.publishedSlots - w.poppedSlots
  inflight_match   : ∀ p ∈ inFlightPairs,
    p.1.bufferId = p.2.bufferId ∧
    p.1.slotCount = p.2.slotCount ∧
    p.1.readable = p.2.readable ∧
    p.1.writable = p.2.writable ∧
    p.1.writableCap = p.2.writableCap
  head_slots_ok    : PackedInFlightHeadSlotsOk w.dev.cfg.size w.completedSlots inFlightPairs
  active_fifo      :
    w.drv.activeReqs =
      completedBatches.flatMap Prod.fst ++ inFlightPairs.map Prod.fst ++ unpopped.map (·.req)
  active_nodup     : (w.drv.activeReqs.map (fun r => r.bufferId)).Nodup
  reqs_valid       :
    ∀ r ∈ w.drv.activeReqs,
      0 < r.slotCount ∧ r.bufferId < U16_MOD ∧ r.writableCap < U32_MOD
  completed_ok     :
    PackedInOrderCompletedOk w.dev.cfg.size w.ring.descRing w.consumedSlots completedBatches
  unpopped_ok      :
    PackedUnpoppedListOk pol ram w.dev.cfg inFlightPairs w.ring w.poppedSlots unpopped

/-- Closed-loop multi-batch & multi-lap invariant for Packed Virtqueues with `VIRTIO_F_IN_ORDER`
    negotiated (§2.8.8), maintaining `window_avail` and `uncompleted_used` directly on the real
    `w.ring` across unwritten skipped descriptors! -/
structure PackedInOrderInv (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld) : Prop where
  in_order         : w.dev.cfg.features.inOrder = true
  cfg_eq           : w.drv.cfg = w.dev.cfg
  wf               : w.dev.cfg.packedWF ram = true
  ring_len         : w.ring.descRing.length = w.dev.cfg.size
  no_fault         : w.dev.needsReset = false ∧ w.dev.faultReason = none
  drv_event_ok     : packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size
                       w.ring.driverEventMode w.ring.driverEventOff = true
  dev_event_ok     : packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size
                       w.ring.deviceEventMode w.ring.deviceEventOff = true
  c_le_u           : w.consumedSlots ≤ w.completedSlots
  u_le_a           : w.completedSlots ≤ w.poppedSlots
  a_le_p           : w.poppedSlots ≤ w.publishedSlots
  p_le_cap         : w.publishedSlots ≤ w.consumedSlots + w.dev.cfg.size
  drv_avail_eq     : w.drv.availCursor = packedPos w.dev.cfg.size w.publishedSlots
  dev_avail_eq     : w.dev.availCursor = packedPos w.dev.cfg.size w.poppedSlots
  dev_used_eq      : w.dev.usedCursor = packedPos w.dev.cfg.size w.completedSlots
  drv_used_eq      : w.drv.usedCursor = packedPos w.dev.cfg.size w.consumedSlots
  drv_slots_eq     : w.drv.usedSlotsInRing = w.publishedSlots - w.consumedSlots
  owned_slots_iff  : ∀ s, s ∈ w.dev.deviceOwnedSlots ↔
                       ∃ j < w.poppedSlots - w.completedSlots, s = (w.completedSlots + j) % w.dev.cfg.size
  untouched_avail  : ∀ s, w.publishedSlots ≤ s → s < w.dev.cfg.size →
                       (w.ring.descRing[s]?).map PackedDesc.availBit = some false
  window_avail     : ∀ q, w.publishedSlots ≤ q + w.dev.cfg.size → q < w.dev.cfg.size + w.publishedSlots →
                       q < w.publishedSlots →
                       (w.ring.descRing[q % w.dev.cfg.size]?).map PackedDesc.availBit =
                         some (packedPos w.dev.cfg.size q).wrapCounter
  uncompleted_used : ∀ q, w.completedSlots ≤ q → q < w.publishedSlots →
                       (w.ring.descRing[q % w.dev.cfg.size]?).map PackedDesc.usedBit =
                         some (!(packedPos w.dev.cfg.size q).wrapCounter)
  witness          : Nonempty (PackedInOrderWitness pol ram w)

/-- Derived boundary lemma for `PackedInOrderInv`: at the next publish position `P = w.publishedSlots`
    (even when `P = q + size` wraps onto an unwritten skipped descriptor!), `descRing[P % size]`
    has `availBit = !(packedPos size P).wrapCounter`. -/
@[oasis_helper] theorem PackedInOrderInv.availBit_at_published {pol : QueuePolicy} {ram : RamLayout}
    {w : PackedCoupledWorld} (hinv : PackedInOrderInv pol ram w) :
    ∃ d, w.ring.descRing[w.publishedSlots % w.dev.cfg.size]? = some d ∧
      d.availBit = !(packedPos w.dev.cfg.size w.publishedSlots).wrapCounter := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hmod_lt : w.publishedSlots % w.dev.cfg.size < w.ring.descRing.length := by
    rw [hinv.ring_len]; exact Nat.mod_lt _ hsz
  refine ⟨w.ring.descRing[w.publishedSlots % w.dev.cfg.size]'hmod_lt, List.getElem?_eq_getElem hmod_lt, ?_⟩
  by_cases hp_lt : w.publishedSlots < w.dev.cfg.size
  · have hunt := hinv.untouched_avail w.publishedSlots (Nat.le_refl _) hp_lt
    have hmod_eq : w.publishedSlots % w.dev.cfg.size = w.publishedSlots := Nat.mod_eq_of_lt hp_lt
    rw [← hmod_eq, List.getElem?_eq_getElem hmod_lt] at hunt
    dsimp only [Option.map] at hunt
    injection hunt with hab
    rw [hab, packedPos_wrap_lt_size hp_lt]
    rfl
  · have hq_lt : w.publishedSlots - w.dev.cfg.size < w.publishedSlots := by omega
    have hwin := hinv.window_avail (w.publishedSlots - w.dev.cfg.size) (by omega) (by omega) hq_lt
    have hp_split : w.publishedSlots = (w.publishedSlots - w.dev.cfg.size) + w.dev.cfg.size := by omega
    have hmod_eq : (w.publishedSlots - w.dev.cfg.size) % w.dev.cfg.size =
        w.publishedSlots % w.dev.cfg.size := by
      conv => rhs; rw [hp_split, Nat.add_mod_right]
    rw [hmod_eq, List.getElem?_eq_getElem hmod_lt] at hwin
    dsimp only [Option.map] at hwin
    injection hwin with hab
    rw [hab]
    conv => rhs; rw [hp_split, packedPos_wrap_shift_size hsz (w.publishedSlots - w.dev.cfg.size)]
    simp only [Bool.not_not]

/-- Initial Packed Virtqueue world with `inOrder = true` satisfies `PackedInOrderInv`. -/
@[oasis_helper] theorem initPackedCoupledWorld_inOrderInv (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (hwf : cfg.packedWF ram = true) (hio : cfg.features.inOrder = true) :
    PackedInOrderInv pol ram (initPackedCoupledWorld cfg) := by
  have hbase := initPackedCoupledWorld_inv pol ram cfg hwf
  exact {
    in_order         := hio
    cfg_eq           := hbase.cfg_eq
    wf               := hbase.wf
    ring_len         := hbase.ring_len
    no_fault         := hbase.no_fault
    drv_event_ok     := hbase.drv_event_ok
    dev_event_ok     := hbase.dev_event_ok
    c_le_u           := hbase.c_le_u
    u_le_a           := hbase.u_le_a
    a_le_p           := hbase.a_le_p
    p_le_cap         := hbase.p_le_cap
    drv_avail_eq     := hbase.drv_avail_eq
    dev_avail_eq     := hbase.dev_avail_eq
    dev_used_eq      := hbase.dev_used_eq
    drv_used_eq      := hbase.drv_used_eq
    drv_slots_eq     := hbase.drv_slots_eq
    owned_slots_iff  := hbase.owned_slots_iff
    untouched_avail  := hbase.untouched_avail
    window_avail     := hbase.window_avail
    uncompleted_used := hbase.uncompleted_used
    witness          := ⟨{
      completedBatches := []
      inFlightPairs    := []
      unpopped         := []
      batches_nonempty := by intro _ h; cases h
      comp_span        := rfl
      inflight_eq      := rfl
      inflight_span    := rfl
      unpopped_span    := rfl
      inflight_match   := by intro _ h; cases h
      head_slots_ok    := trivial
      active_fifo      := rfl
      active_nodup     := List.nodup_nil
      reqs_valid       := by intro _ h; cases h
      completed_ok     := trivial
      unpopped_ok      := trivial
    }⟩
  }

/-- Whenever all queued `VIRTIO_F_IN_ORDER` batches have been drained (`w.completedSlots = w.consumedSlots`),
    `PackedInOrderInv` immediately restores standard `PackedCoupledInv` on the real `w` (even with
    unwritten skipped descriptors from completed batches still in `w.ring.descRing`)! -/
@[oasis_helper] theorem packedInOrderInv_empty_to_coupledInv
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (hinv : PackedInOrderInv pol ram w)
    (hempty : w.completedSlots = w.consumedSlots) :
    PackedCoupledInv pol ram w := by
  rcases hinv.witness with ⟨wit⟩
  have hcb_nil : wit.completedBatches = [] := by
    cases h : wit.completedBatches with
    | nil => rfl
    | cons b0 rb =>
      have hne := wit.batches_nonempty b0 (by rw [h]; simp)
      cases hb0 : b0.1 with
      | nil => exact absurd hb0 hne
      | cons r0 rs0 =>
        have hr0_act : r0 ∈ w.drv.activeReqs := by
          rw [wit.active_fifo, h]
          apply List.mem_append_left; apply List.mem_append_left
          simp [hb0]
        have ⟨hsc0, _, _⟩ := wit.reqs_valid r0 hr0_act
        have hsp := wit.comp_span
        rw [h, hempty] at hsp
        unfold packedInOrderBatchSpan at hsp
        simp only [List.map_cons, List.sum_cons, hb0, Nat.sub_self] at hsp
        omega
  have hact_eq : w.drv.activeReqs = wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req) := by
    have hf := wit.active_fifo; rw [hcb_nil] at hf; simpa using hf
  exact {
    cfg_eq           := hinv.cfg_eq
    wf               := hinv.wf
    ring_len         := hinv.ring_len
    no_fault         := hinv.no_fault
    drv_event_ok     := hinv.drv_event_ok
    dev_event_ok     := hinv.dev_event_ok
    c_le_u           := hinv.c_le_u
    u_le_a           := hinv.u_le_a
    a_le_p           := hinv.a_le_p
    p_le_cap         := hinv.p_le_cap
    drv_avail_eq     := hinv.drv_avail_eq
    dev_avail_eq     := hinv.dev_avail_eq
    dev_used_eq      := hinv.dev_used_eq
    drv_used_eq      := hinv.drv_used_eq
    drv_slots_eq     := hinv.drv_slots_eq
    owned_slots_iff  := hinv.owned_slots_iff
    untouched_avail  := hinv.untouched_avail
    window_avail     := hinv.window_avail
    uncompleted_used := hinv.uncompleted_used
    witness          := ⟨{
      completedEntries := []
      inFlightPairs    := wit.inFlightPairs
      unpopped         := wit.unpopped
      comp_span        := by unfold packedCompletedSpan; simp [hempty]
      inflight_eq      := wit.inflight_eq
      inflight_span    := wit.inflight_span
      unpopped_span    := wit.unpopped_span
      inflight_match   := wit.inflight_match
      all_nodup        := by have hnd := wit.active_nodup; rw [hact_eq] at hnd; simpa using hnd
      active_nodup     := wit.active_nodup
      active_len       := by rw [hact_eq]; simp
      active_mem       := by intro r; rw [hact_eq]; simp
      reqs_valid       := wit.reqs_valid
      completed_ok     := trivial
      unpopped_ok      := wit.unpopped_ok
    }⟩
  }

/-- **Packed `VIRTIO_F_IN_ORDER` Batch Completion, First-Available Overwrite Alignment, &
    Skipped-Offset `.Desc` Wakeup Theorem (§2.8.8, §2.8.10)**:
    In any `PackedInOrderInv` state `w`, completing any batch of `1 ≤ batchSize ≤ w.dev.inFlight.length`
    consecutive requests via `stepPackedDeviceCompleteInOrderBatch`:
    1. Returns `some (ring1, dev1, lastReq.bufferId, packedPos w.dev.cfg.size w.completedSlots)`
       without faulting (`dev1.needsReset = false`),
    2. **Proves OASIS §2.8.8 Overwrite Alignment & Skipped-Slot Preservation**:
       `(packedPos w.dev.cfg.size w.completedSlots).index = firstReq.headSlot` (overwriting the
       first available descriptor in the batch!), while every skipped descriptor offset `1 ≤ j < batchSlots`
       remains completely untouched in `ring1.descRing`,
    3. Preserves `PackedInOrderInv` at `completedSlots' = w.completedSlots + batchSlots` (keeping
       `window_avail` intact across all unwritten skipped descriptors for future laps!), and
    4. **Skipped-Offset `.Desc` Event Suppression Progress**: if `w.dev.lastCheckedUsed = w.dev.usedCursor`
       and `w.dev.completedSinceCheck = 0`, then whenever `ring1.driverEventMode = .Enable` or
       `(ring1.driverEventMode = .Desc ∧ eventIdx ∧ ∃ j < batchSlots, ring1.driverEventOff = packedPos size (w.completedSlots + j))`
       (even when `driverEventOff` points to a **skipped** descriptor offset!),
       `(stepPackedDevice pol ram ring1 dev1 .checkUsedNotify).2.2 = .notified true`! -/
@[oasis_helper] theorem stepPackedDeviceCompleteInOrderBatch_preserves_inv_and_alignment
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (batchSize lastBytesWritten : Nat) (firstReq : PackedInFlightReq)
    (hinv : PackedInOrderInv pol ram w)
    (hb_pos : 1 ≤ batchSize)
    (hb_le : batchSize ≤ w.dev.inFlight.length)
    (hfirst : w.dev.inFlight.head? = some firstReq)
    (hcap : lastBytesWritten ≤ (w.dev.inFlight[batchSize - 1]'(by omega)).writableCap) :
    let lastReq := w.dev.inFlight[batchSize - 1]'(by omega)
    let batchSlots := ((w.dev.inFlight.take batchSize).map PackedInFlightReq.slotCount).sum
    let usedAt := packedPos w.dev.cfg.size w.completedSlots
    ∃ ring1 dev1,
      stepPackedDeviceCompleteInOrderBatch w.ring w.dev batchSize lastBytesWritten =
        some (ring1, dev1, lastReq.bufferId, usedAt) ∧
      dev1.needsReset = false ∧
      usedAt.index = firstReq.headSlot ∧
      (∀ j, 1 ≤ j → j < batchSlots →
        ring1.descRing[(w.completedSlots + j) % w.dev.cfg.size]? =
          w.ring.descRing[(w.completedSlots + j) % w.dev.cfg.size]?) ∧
      PackedInOrderInv pol ram
        { w with ring := ring1, dev := dev1, completedSlots := w.completedSlots + batchSlots } ∧
      (w.dev.lastCheckedUsed = w.dev.usedCursor →
       w.dev.completedSinceCheck = 0 →
       (ring1.driverEventMode = .Enable ∨
        (ring1.driverEventMode = .Desc ∧ w.dev.cfg.features.eventIdx = true ∧
         ∃ j < batchSlots, ring1.driverEventOff = packedPos w.dev.cfg.size (w.completedSlots + j))) →
       (stepPackedDevice pol ram ring1 dev1 .checkUsedNotify).2.2 = .notified true) := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  let lastReq := w.dev.inFlight[batchSize - 1]'(by omega)
  have hcap_lr : lastBytesWritten ≤ lastReq.writableCap := hcap
  have hinF_len_eq : w.dev.inFlight.length = wit.inFlightPairs.length := by
    rw [wit.inflight_eq, List.length_map]
  let lastP := wit.inFlightPairs[batchSize - 1]'(by omega)
  obtain ⟨initP, htakeP, hsplitP, hlenP⟩ :=
    take_eq_init_append_getElem wit.inFlightPairs batchSize hb_pos (by omega)
  change wit.inFlightPairs.take batchSize = initP ++ [lastP] at htakeP
  change wit.inFlightPairs = (initP ++ [lastP]) ++ wit.inFlightPairs.drop batchSize at hsplitP
  change (initP ++ [lastP]).length = batchSize at hlenP
  have hlast_snd : lastP.2 = lastReq := by
    dsimp only [lastP, lastReq]
    simp [wit.inflight_eq]
  have hlastP_mem : lastP ∈ wit.inFlightPairs := List.getElem_mem (by omega)
  have hlastP1_act : lastP.1 ∈ w.drv.activeReqs := by
    rw [wit.active_fifo]
    apply List.mem_append_left; apply List.mem_append_right
    exact List.mem_map.mpr ⟨lastP, hlastP_mem, rfl⟩
  have ⟨hsc_last1, _, hcap_u32⟩ := wit.reqs_valid lastP.1 hlastP1_act
  have hmatch_last := wit.inflight_match lastP hlastP_mem
  have hbw_u32 : lastBytesWritten < U32_MOD := by
    have hm := hmatch_last.2.2.2.2; rw [hlast_snd] at hm; omega
  let batchSlots := ((w.dev.inFlight.take batchSize).map PackedInFlightReq.slotCount).sum
  have hbatch_sum_fst : (((initP ++ [lastP]).map Prod.fst).map PackedDrvActiveReq.slotCount).sum =
      batchSlots := by
    dsimp only [batchSlots]
    rw [wit.inflight_eq, ← List.map_take, htakeP, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p hp
    have hp_in : p ∈ wit.inFlightPairs := by rw [hsplitP]; exact List.mem_append_left _ hp
    simp [Function.comp, (wit.inflight_match p hp_in).2.1]
  have hbatchSlots_pos : 0 < batchSlots := by
    rw [← hbatch_sum_fst, List.map_append, List.map_singleton, List.map_append,
        List.sum_append, List.map_singleton, List.sum_cons, List.sum_nil]
    omega
  have hbatchSlots_le_inF : batchSlots ≤ w.poppedSlots - w.completedSlots := by
    rw [← wit.inflight_span]
    unfold packedInFlightSpan
    have hmap_eq : (initP ++ [lastP]).map (fun p => p.1.slotCount) =
        ((initP ++ [lastP]).map Prod.fst).map PackedDrvActiveReq.slotCount := by
      rw [List.map_map]; rfl
    rw [hsplitP, List.map_append, List.sum_append, hmap_eq, hbatch_sum_fst]
    omega
  have hnr : w.dev.needsReset = false := hinv.no_fault.1
  let usedAt := packedPos w.dev.cfg.size w.completedSlots
  let nextUsed := usedAt.advance w.dev.cfg.size batchSlots
  let releasedSlots := packedChainSlots w.dev.cfg.size usedAt.index batchSlots
  let writeFlag := if lastBytesWritten > 0 then VIRTQ_DESC_F_WRITE else 0#16
  let usedDesc : PackedDesc := {
    addr  := 0#64
    len   := BitVec.ofNat 32 lastBytesWritten
    id    := BitVec.ofNat 16 lastReq.bufferId
    flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
  }
  let dev1 : PackedDevState := {
    w.dev with
    usedCursor          := nextUsed
    completedSinceCheck := w.dev.completedSinceCheck + batchSlots
    inFlight            := w.dev.inFlight.drop batchSize
    deviceOwnedSlots    := w.dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
  }
  let ring1 : PackedSharedRing := {
    w.ring with
    descRing := w.ring.descRing.set usedAt.index usedDesc
  }
  have hdu_eq : w.dev.usedCursor = usedAt := hinv.dev_used_eq
  have hbatch_eq : stepPackedDeviceCompleteInOrderBatch w.ring w.dev batchSize lastBytesWritten =
      some (ring1, dev1, lastReq.bufferId, usedAt) := by
    unfold stepPackedDeviceCompleteInOrderBatch
    have hg_f : ¬ (w.dev.needsReset = true ∨ w.dev.cfg.features.inOrder = false ∨
        batchSize = 0 ∨ batchSize > w.dev.inFlight.length) := by
      simp [hnr, hinv.in_order]; omega
    simp only [hg_f, ↓reduceDIte]
    have hbw_ok : (decide (lastBytesWritten > lastReq.writableCap) || decide (lastBytesWritten ≥ U32_MOD)) = false := by
      simp [lastReq]; omega
    change (if (decide (lastBytesWritten > lastReq.writableCap) || decide (lastBytesWritten ≥ U32_MOD)) = true then none else _) = _
    rw [ite_eq_right (by simp [hbw_ok])]
    dsimp only [ring1, dev1, nextUsed, releasedSlots, writeFlag, usedDesc]
    rw [hdu_eq]
    simp only [PackedInFlightReq.bufferId, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hhead_align : usedAt.index = firstReq.headSlot := by
    dsimp only [usedAt]
    rw [packedPos_index hsz]
    cases hps : wit.inFlightPairs with
    | nil => rw [wit.inflight_eq, hps] at hfirst; simp at hfirst
    | cons p0 restP =>
      have hf_eq : firstReq = p0.2 := by
        rw [wit.inflight_eq, hps] at hfirst; simp at hfirst; exact hfirst.symm
      have hh0 := wit.head_slots_ok
      rw [hps] at hh0
      rw [hf_eq, hh0.1]
  have hskip_untouched : ∀ j, 1 ≤ j → j < batchSlots →
      ring1.descRing[(w.completedSlots + j) % w.dev.cfg.size]? =
        w.ring.descRing[(w.completedSlots + j) % w.dev.cfg.size]? := by
    intro j hj1 hjb
    dsimp only [ring1, usedAt]
    rw [packedPos_index hsz]
    have hne : w.completedSlots % w.dev.cfg.size ≠ (w.completedSlots + j) % w.dev.cfg.size :=
      mod_ne_of_lt_sub (by omega)
        (by have hc := hinv.c_le_u; have ha := hinv.a_le_p; have hp := hinv.p_le_cap; omega)
    exact List.getElem?_set_ne hne
  have hus_bits := packedEncodeUsedFlags_bits_and_write lastReq.bufferId lastBytesWritten usedAt.wrapCounter
    (by rw [← hlast_snd, ← hmatch_last.1]; exact (wit.reqs_valid lastP.1 hlastP1_act).2.1) hbw_u32
  rw [hdu_eq]
  refine ⟨ring1, dev1, hbatch_eq, hnr, hhead_align, hskip_untouched, ?_, ?_⟩
  · -- `PackedInOrderInv` preservation
    dsimp only [ring1, dev1, nextUsed, releasedSlots, usedDesc, writeFlag]
    let newBatch := (initP ++ [lastP]).map Prod.fst
    refine {
      in_order        := hinv.in_order
      cfg_eq          := hinv.cfg_eq
      wf              := hinv.wf
      ring_len        := by dsimp only [ring1]; simp [hinv.ring_len]
      no_fault        := hinv.no_fault
      drv_event_ok    := hinv.drv_event_ok
      dev_event_ok    := hinv.dev_event_ok
      c_le_u          := by dsimp only; have hc := hinv.c_le_u; omega
      u_le_a          := by dsimp only; omega
      a_le_p          := hinv.a_le_p
      p_le_cap        := hinv.p_le_cap
      drv_avail_eq    := hinv.drv_avail_eq
      dev_avail_eq    := hinv.dev_avail_eq
      dev_used_eq     := by dsimp only [usedAt]; rw [packedPos_advance]
      drv_used_eq     := hinv.drv_used_eq
      drv_slots_eq    := hinv.drv_slots_eq
      owned_slots_iff := by
        intro s
        dsimp only [usedAt]
        simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
        constructor
        · rintro ⟨hmem_old, hs_not_rel⟩
          obtain ⟨j, hj, rfl⟩ := (hinv.owned_slots_iff s).mp hmem_old
          by_cases hj_lt : j < batchSlots
          · exfalso; apply hs_not_rel
            rw [packedPos_index hsz, mem_packedChainSlots_iff hsz]
            exact ⟨j, hj_lt, (Nat.mod_add_mod w.completedSlots w.dev.cfg.size j).symm⟩
          · refine ⟨j - batchSlots, by omega, ?_⟩
            have hadd : w.completedSlots + batchSlots + (j - batchSlots) = w.completedSlots + j := by omega
            rw [hadd]
        · rintro ⟨k, hk, rfl⟩
          refine ⟨(hinv.owned_slots_iff _).mpr ⟨batchSlots + k, by omega, ?_⟩, ?_⟩
          · have hadd : w.completedSlots + batchSlots + k = w.completedSlots + (batchSlots + k) := by omega
            rw [hadd]
          · rw [packedPos_index hsz, mem_packedChainSlots_iff hsz]
            rintro ⟨i, hi, hmod⟩
            rw [Nat.mod_add_mod] at hmod
            exact mod_ne_of_lt_sub (a := w.completedSlots + i)
              (b := w.completedSlots + batchSlots + k)
              (by omega)
              (by have hc := hinv.c_le_u; have ha := hinv.a_le_p; have hp := hinv.p_le_cap; omega)
              hmod.symm
      untouched_avail := by
        intro s hs_lo hs_hi
        dsimp only [usedAt] at hs_lo hs_hi ⊢
        rw [packedPos_index hsz]
        have hu_lt_p : w.completedSlots < w.publishedSlots := by
          have ha := hinv.a_le_p; omega
        have hne : w.completedSlots % w.dev.cfg.size ≠ s := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        rw [List.getElem?_set_ne hne]
        exact hinv.untouched_avail s hs_lo hs_hi
      window_avail    := by
        intro q hq_lo _ hq_hi
        dsimp only [usedAt] at hq_lo hq_hi ⊢
        rw [packedPos_index hsz]
        by_cases hqu : q = w.completedSlots
        · subst hqu
          rw [List.getElem?_set_self (by rw [hinv.ring_len]; exact Nat.mod_lt _ hsz)]
          dsimp only [Option.map]
          exact congrArg some hus_bits.1
        · have hne_mod : w.completedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size := by
            intro hmod
            by_cases hlt : w.completedSlots < q
            · exact mod_ne_of_lt_sub hlt
                (by have hc := hinv.c_le_u; have hp := hinv.p_le_cap; omega) hmod
            · exact mod_ne_of_lt_sub (by omega)
                (by have hu := hinv.u_le_a; have ha := hinv.a_le_p; omega) hmod.symm
          rw [List.getElem?_set_ne hne_mod]
          exact hinv.window_avail q hq_lo (by omega) hq_hi
      uncompleted_used := by
        intro q hq_lo hq_hi
        dsimp only [usedAt]
        rw [packedPos_index hsz]
        have hne_mod : w.completedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size :=
          mod_ne_of_lt_sub (by dsimp only at hq_lo; omega)
            (by dsimp only at hq_hi; have hc := hinv.c_le_u; have hp := hinv.p_le_cap; omega)
        rw [List.getElem?_set_ne hne_mod]
        exact hinv.uncompleted_used q (by dsimp only at hq_lo; omega) hq_hi
      witness         := ⟨{
        completedBatches := wit.completedBatches ++ [(newBatch, lastBytesWritten)]
        inFlightPairs    := wit.inFlightPairs.drop batchSize
        unpopped         := wit.unpopped
        batches_nonempty := by
          intro b hb
          rcases List.mem_append.mp hb with hb_old | hb_new
          · exact wit.batches_nonempty b hb_old
          · simp only [List.mem_singleton] at hb_new; subst hb_new
            dsimp only [newBatch]; simp
        comp_span        := by
          have hnb_sum : (newBatch.map PackedDrvActiveReq.slotCount).sum = batchSlots := hbatch_sum_fst
          dsimp only
          unfold packedInOrderBatchSpan
          have hsp := wit.comp_span; unfold packedInOrderBatchSpan at hsp
          simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons,
            List.sum_nil, hnb_sum, hsp]
          have hc := hinv.c_le_u; omega
        inflight_eq      := by
          dsimp only; rw [wit.inflight_eq, ← List.map_drop]
        inflight_span    := by
          dsimp only
          have htot := wit.inflight_span
          unfold packedInFlightSpan at htot ⊢
          have hmap_eq : (initP ++ [lastP]).map (fun p => p.1.slotCount) =
              ((initP ++ [lastP]).map Prod.fst).map PackedDrvActiveReq.slotCount := by
            rw [List.map_map]; rfl
          have hsplit_sum : (wit.inFlightPairs.map (fun p => p.1.slotCount)).sum =
              (((initP ++ [lastP]).map Prod.fst).map PackedDrvActiveReq.slotCount).sum +
              ((wit.inFlightPairs.drop batchSize).map (fun p => p.1.slotCount)).sum := by
            conv => lhs; rw [hsplitP, List.map_append, List.sum_append, hmap_eq]
          rw [hbatch_sum_fst] at hsplit_sum
          omega
        unpopped_span    := wit.unpopped_span
        inflight_match   := by
          intro p hp; exact wit.inflight_match p (List.mem_of_mem_drop hp)
        head_slots_ok    := by
          dsimp only
          have hdrop := PackedInFlightHeadSlotsOk_drop batchSize w.completedSlots
            wit.inFlightPairs wit.head_slots_ok
          have htake_snd : ((wit.inFlightPairs.take batchSize).map Prod.snd) =
              w.dev.inFlight.take batchSize := by
            rw [wit.inflight_eq, ← List.map_take]
          rw [htake_snd] at hdrop
          exact hdrop
        active_fifo      := by
          dsimp only [newBatch]
          rw [wit.active_fifo, List.flatMap_append]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
          congr 1
          rw [List.append_assoc]
          congr 1
          conv => lhs; rw [hsplitP, List.map_append]
        active_nodup     := wit.active_nodup
        reqs_valid       := wit.reqs_valid
        completed_ok     := by
          dsimp only [usedAt, newBatch]
          rw [packedPos_index hsz]
          have hcu_eq : w.consumedSlots + packedInOrderBatchSpan wit.completedBatches =
              w.completedSlots := by
            rw [wit.comp_span]; have hc := hinv.c_le_u; omega
          have hpos_all : ∀ b ∈ wit.completedBatches,
              0 < (b.1.map PackedDrvActiveReq.slotCount).sum := by
            intro b hb
            cases hb1 : b.1 with
            | nil => exact absurd hb1 (wit.batches_nonempty b hb)
            | cons r0 rs0 =>
              have hr0_act : r0 ∈ w.drv.activeReqs := by
                rw [wit.active_fifo]
                apply List.mem_append_left; apply List.mem_append_left
                exact List.mem_flatMap.mpr ⟨b, hb, by rw [hb1]; simp⟩
              have ⟨hsc0, _, _⟩ := wit.reqs_valid r0 hr0_act
              simp; omega
          have hcap1 : lastBytesWritten ≤ lastP.1.writableCap := by
            rw [hmatch_last.2.2.2.2, hlast_snd]; exact hcap
          have hwin : packedInOrderBatchSpan wit.completedBatches +
              (((initP ++ [lastP]).map Prod.fst).map PackedDrvActiveReq.slotCount).sum ≤
              w.dev.cfg.size := by
            rw [wit.comp_span, hbatch_sum_fst]
            have hc := hinv.c_le_u; have ha := hinv.a_le_p; have hp := hinv.p_le_cap
            omega
          have hsnoc := PackedInOrderCompletedOk_snoc hsz hinv.ring_len wit.completed_ok
            (by rw [List.map_append, List.map_singleton]) hsc_last1 hpos_all hcap1 hwin
          dsimp only at hsnoc
          have hbid_eq : lastP.1.bufferId = lastReq.bufferId := by rw [hmatch_last.1, hlast_snd]
          rw [hcu_eq, hbid_eq] at hsnoc
          exact hsnoc
        unpopped_ok      := by
          dsimp only [usedAt]
          apply PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok
          · intro p hp; exact List.mem_of_mem_drop hp
          · intro q hq_lo hq_hi
            rw [wit.unpopped_span] at hq_hi
            rw [packedPos_index hsz]
            have hne_mod : w.completedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size :=
              mod_ne_of_lt_sub (by omega)
                (by have hc := hinv.c_le_u; have hp := hinv.p_le_cap; omega)
            exact List.getElem?_set_ne hne_mod
          · intro _ _ _; rfl
      }⟩
    }
  · -- Skipped-offset `.Desc` wakeup
    dsimp only [ring1, dev1, nextUsed, releasedSlots, usedDesc, writeFlag]
    intro hlnu hcsn0 harmed
    dsimp only [stepPackedDevice]
    unfold stepPackedQueue
    have hnotReset : (PackedQueueAction.checkUsedNotify w.ring.driverEventMode w.ring.driverEventOff != .resetQueue) = true := rfl
    simp only [hnotReset, hnr, Bool.false_eq_true, ↓reduceIte,
      hinv.drv_event_ok, Bool.not_true, Bool.and_false]
    congr 1
    unfold packedStatefulShouldNotify
    dsimp only
    rw [hcsn0, Nat.zero_add]
    have hbnz : (batchSlots == 0) = false := by simp; omega
    rw [hbnz]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases harmed with hEn | ⟨hDesc, hei, j, hj, hoff⟩
    · simp [hEn]
    · rw [hDesc, hei, hlnu]
      simp only [↓reduceIte]
      have hbs_le_sz : batchSlots ≤ w.dev.cfg.size := by
        have hc := hinv.c_le_u; have ha := hinv.a_le_p; have hp := hinv.p_le_cap; omega
      have hoff_lt : w.ring.driverEventOff.index < w.dev.cfg.size := by
        rw [hoff, packedPos_index hsz]; exact Nat.mod_lt _ hsz
      have hfire : packedShouldSendNotify .Desc w.dev.cfg.size w.ring.driverEventOff
          usedAt (usedAt.advance w.dev.cfg.size batchSlots) = true := by
        rw [packedShouldSendNotify_desc_iff w.dev.cfg.size w.ring.driverEventOff
            usedAt batchSlots (packedPos_wf hsz _) hoff_lt hbs_le_sz]
        refine ⟨j, hj, ?_⟩
        dsimp only [usedAt]
        rw [packedPos_advance, hoff]
      dsimp only [batchSlots] at hfire
      rw [hfire, Bool.or_true]

/-- Core helper preserving `PackedInOrderInv` across both direct and 1-level indirect Packed Driver
    publications (§2.8.1, §2.8.7, §2.8.8, §2.8.21). -/
private theorem packedPublishCore_preserves_inOrderInv
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {pairs : List (Nat × PackedDesc)} {indDescs : List (Nat × PackedDesc)}
    {req : PackedDrvActiveReq} {vc : ValidatedPackedChain}
    (hinv : PackedInOrderInv pol ram w)
    (hsc_pos : 0 < req.slotCount)
    (hspace : w.drv.usedSlotsInRing + req.slotCount ≤ w.dev.cfg.size)
    (hbid_u16 : req.bufferId < U16_MOD)
    (hbid_fresh : req.bufferId ∉ w.drv.activeReqs.map (fun r => r.bufferId))
    (hpairs_slots : pairs.map Prod.fst =
      packedChainSlots w.dev.cfg.size (w.publishedSlots % w.dev.cfg.size) req.slotCount)
    (hpairs_bits : ∀ p ∈ pairs, ∃ i < req.slotCount,
      p.1 = (w.publishedSlots + i) % w.dev.cfg.size ∧
      p.2.availBit = (packedPos w.dev.cfg.size (w.publishedSlots + i)).wrapCounter ∧
      p.2.usedBit = !(packedPos w.dev.cfg.size (w.publishedSlots + i)).wrapCounter)
    (hspec : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
      (oracleOfPackedList pairs) (oracleOfPackedList indDescs)
      (packedPos w.dev.cfg.size w.publishedSlots) = .ok (some vc))
    (hvc_bid : vc.bufferId = req.bufferId)
    (hvc_next : vc.nextAvail = packedPos w.dev.cfg.size (w.publishedSlots + req.slotCount))
    (hreq_rd : req.readable = vc.readable)
    (hreq_wr : req.writable = vc.writable)
    (hreq_cap : req.writableCap = (vc.writable.map GuestRange.len).sum)
    (hreq_ireg : req.indirectTableRange = vc.indirectTableRange)
    (hcap_u32 : req.writableCap < U32_MOD)
    (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
    (hring_disj : pol.forbidBufferRingAliasing = true →
      packedChainRingDisjoint w.dev.cfg vc = true ∧
      packedIndirectTableRingDisjoint w.dev.cfg vc.indirectTableRange = true)
    (hself_disj : pol.forbidBufferSelfAliasing = true →
      chainWritableNoSelfAlias vc.readable vc.writable = true ∧
      indirectTableWritableDisjoint vc.writable vc.indirectTableRange = true ∧
      packedDrvCrossActiveNoAlias w.drv.activeReqs vc.readable vc.writable vc.indirectTableRange = true) :
    let ring' : PackedSharedRing := {
      w.ring with
      descRing  := writeIndexedEntries w.ring.descRing pairs
      indTables := setIndTable w.ring.indTables (w.publishedSlots % w.dev.cfg.size) indDescs
    }
    let drv' : PackedDriverState := {
      w.drv with
      availCursor               := packedPos w.dev.cfg.size (w.publishedSlots + req.slotCount)
      publishedSlotsSinceNotify := w.drv.publishedSlotsSinceNotify + req.slotCount
      usedSlotsInRing           := w.drv.usedSlotsInRing + req.slotCount
      activeReqs                := w.drv.activeReqs ++ [req]
    }
    PackedInOrderInv pol ram
      { w with ring := ring', drv := drv', publishedSlots := w.publishedSlots + req.slotCount } := by
  intro ring' drv'
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  rw [hinv.drv_slots_eq] at hspace
  have hp_cap : w.publishedSlots + req.slotCount ≤ w.consumedSlots + w.dev.cfg.size := by
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  have hsc_le : req.slotCount ≤ w.dev.cfg.size := by
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  have hpairs_nodup : (pairs.map Prod.fst).Nodup := by
    rw [hpairs_slots]; exact packedChainSlots_nodup hsz hsc_le
  have hpairs_bnd : ∀ p ∈ pairs, p.1 < w.ring.descRing.length := by
    intro p hp; rw [hinv.ring_len]
    obtain ⟨i, _, hp1, _, _⟩ := hpairs_bits p hp
    rw [hp1]; exact Nat.mod_lt _ hsz
  have hnew_slot_get : ∀ i < req.slotCount, ∃ d,
      ring'.descRing[(w.publishedSlots + i) % w.dev.cfg.size]? = some d ∧
      d.availBit = (packedPos w.dev.cfg.size (w.publishedSlots + i)).wrapCounter ∧
      d.usedBit = !(packedPos w.dev.cfg.size (w.publishedSlots + i)).wrapCounter := by
    intro i hi
    have hmem_slot : (w.publishedSlots + i) % w.dev.cfg.size ∈ pairs.map Prod.fst := by
      rw [hpairs_slots, mem_packedChainSlots_iff hsz]
      exact ⟨i, hi, (Nat.mod_add_mod w.publishedSlots w.dev.cfg.size i).symm⟩
    rcases List.mem_map.mp hmem_slot with ⟨p, hp_mem, hp_fst⟩
    have hget_p := writeIndexedEntries_getElem?_of_nodup w.ring.descRing pairs hpairs_nodup hpairs_bnd p hp_mem
    obtain ⟨i', hi', hp1', ha', hu'⟩ := hpairs_bits p hp_mem
    have hii' : w.publishedSlots + i' = w.publishedSlots + i :=
      eq_of_mod_eq_in_window (size := w.dev.cfg.size) (base := w.publishedSlots)
        (by omega) (by omega) (by omega) (by omega) (hp1'.symm.trans hp_fst)
    have ieq : i' = i := by omega
    subst ieq
    refine ⟨p.2, ?_, ha', hu'⟩
    dsimp only [ring']; rw [← hp_fst]; exact hget_p
  have hold_not_in_pairs : ∀ q, w.publishedSlots + req.slotCount ≤ q + w.dev.cfg.size →
      q < w.publishedSlots → q % w.dev.cfg.size ∉ pairs.map Prod.fst := by
    intro q hq_lo hq_hi hmem
    rw [hpairs_slots, mem_packedChainSlots_iff hsz] at hmem
    rcases hmem with ⟨i, hi, hmod⟩
    rw [Nat.mod_add_mod] at hmod
    exact mod_ne_of_lt_sub (a := q) (b := w.publishedSlots + i) (by omega) (by omega) hmod
  let newEntry : PackedUnpoppedEntry := {
    req        := req
    vc         := vc
    chainDescs := pairs
    indDescs   := indDescs
  }
  refine {
    in_order         := hinv.in_order
    cfg_eq           := hinv.cfg_eq
    wf               := hinv.wf
    ring_len         := by dsimp only [ring']; rw [writeIndexedEntries_length]; exact hinv.ring_len
    no_fault         := hinv.no_fault
    drv_event_ok     := hinv.drv_event_ok
    dev_event_ok     := hinv.dev_event_ok
    c_le_u           := hinv.c_le_u
    u_le_a           := hinv.u_le_a
    a_le_p           := by dsimp only; have := hinv.a_le_p; omega
    p_le_cap         := by dsimp only; exact hp_cap
    drv_avail_eq     := rfl
    dev_avail_eq     := hinv.dev_avail_eq
    dev_used_eq      := hinv.dev_used_eq
    drv_used_eq      := hinv.drv_used_eq
    drv_slots_eq     := by
      dsimp only [drv']; rw [hinv.drv_slots_eq]
      have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
    owned_slots_iff  := hinv.owned_slots_iff
    untouched_avail  := by
      intro s hs_lo hs_hi
      dsimp only [ring', drv'] at *
      have hs_not : s ∉ pairs.map Prod.fst := by
        intro hmem
        rw [hpairs_slots, mem_packedChainSlots_iff hsz] at hmem
        rcases hmem with ⟨i, hi, hmod⟩
        have hlt_sz : w.publishedSlots + i < w.dev.cfg.size := by omega
        rw [Nat.mod_add_mod, Nat.mod_eq_of_lt hlt_sz] at hmod; omega
      rw [writeIndexedEntries_getElem?_not_mem _ _ s hs_not]
      exact hinv.untouched_avail s (by omega) hs_hi
    window_avail     := by
      intro q hq_lo _ hq_hi
      dsimp only [ring', drv'] at *
      by_cases hqp : q < w.publishedSlots
      · have hnot := hold_not_in_pairs q hq_lo hqp
        rw [writeIndexedEntries_getElem?_not_mem _ _ (q % w.dev.cfg.size) hnot]
        exact hinv.window_avail q (by omega) (by omega) hqp
      · have hi_lt : q - w.publishedSlots < req.slotCount := by omega
        have hq_eq : w.publishedSlots + (q - w.publishedSlots) = q := by omega
        obtain ⟨d, hd_get, hd_ab, _⟩ := hnew_slot_get (q - w.publishedSlots) hi_lt
        rw [hq_eq] at hd_get hd_ab; rw [hd_get]; simp [hd_ab]
    uncompleted_used := by
      intro q hq_lo hq_hi
      dsimp only [ring', drv'] at *
      by_cases hqp : q < w.publishedSlots
      · have hnot := hold_not_in_pairs q (by have := hinv.c_le_u; omega) hqp
        rw [writeIndexedEntries_getElem?_not_mem _ _ (q % w.dev.cfg.size) hnot]
        exact hinv.uncompleted_used q hq_lo hqp
      · have hi_lt : q - w.publishedSlots < req.slotCount := by omega
        have hq_eq : w.publishedSlots + (q - w.publishedSlots) = q := by omega
        obtain ⟨d, hd_get, _, hd_ub⟩ := hnew_slot_get (q - w.publishedSlots) hi_lt
        rw [hq_eq] at hd_get hd_ub; rw [hd_get]; simp [hd_ub]
    witness          := ⟨{
      completedBatches := wit.completedBatches
      inFlightPairs    := wit.inFlightPairs
      unpopped         := wit.unpopped ++ [newEntry]
      batches_nonempty := wit.batches_nonempty
      comp_span        := wit.comp_span
      inflight_eq      := wit.inflight_eq
      inflight_span    := wit.inflight_span
      unpopped_span    := by
        have hsp := wit.unpopped_span
        unfold packedUnpoppedSpan at hsp ⊢
        dsimp only [newEntry]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
        have := hinv.a_le_p; omega
      inflight_match   := wit.inflight_match
      head_slots_ok    := wit.head_slots_ok
      active_fifo      := by
        dsimp only [drv', newEntry]
        rw [wit.active_fifo]; simp [List.append_assoc]
      active_nodup     := by
        dsimp only [drv']
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨wit.active_nodup, by simp [List.Nodup], ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy; subst hy; subst hxy
        exact hbid_fresh hx
      reqs_valid       := by
        dsimp only [drv']; intro r hr
        rcases List.mem_append.mp hr with hr_old | hr_new
        · exact wit.reqs_valid r hr_old
        · simp only [List.mem_singleton] at hr_new; subst hr_new
          exact ⟨hsc_pos, hbid_u16, hcap_u32⟩
      completed_ok     := by
        have hpos_all : ∀ b ∈ wit.completedBatches,
            0 < (b.1.map PackedDrvActiveReq.slotCount).sum := by
          intro b hb
          cases hb1 : b.1 with
          | nil => exact absurd hb1 (wit.batches_nonempty b hb)
          | cons r0 rs0 =>
            have hr0_act : r0 ∈ w.drv.activeReqs := by
              rw [wit.active_fifo]
              apply List.mem_append_left; apply List.mem_append_left
              exact List.mem_flatMap.mpr ⟨b, hb, by rw [hb1]; simp⟩
            have ⟨hsc0, _, _⟩ := wit.reqs_valid r0 hr0_act
            simp; omega
        apply PackedInOrderCompletedOk_congr wit.completed_ok hpos_all
        intro q hq_lo hq_hi
        rw [wit.comp_span] at hq_hi
        have hqp : q < w.publishedSlots := by
          have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
        have hnot := hold_not_in_pairs q (by omega) hqp
        dsimp only [ring']
        exact writeIndexedEntries_getElem?_not_mem w.ring.descRing pairs (q % w.dev.cfg.size) hnot
      unpopped_ok      := by
        have hspan_eq : w.poppedSlots + packedUnpoppedSpan wit.unpopped = w.publishedSlots := by
          rw [wit.unpopped_span]; have := hinv.a_le_p; omega
        apply PackedUnpoppedListOk_append_singleton hsz wit.unpopped_ok
        · intro q hq_lo hq_hi
          rw [hspan_eq] at hq_hi
          have hnot := hold_not_in_pairs q (by have := hinv.c_le_u; have := hinv.u_le_a; omega) hq_hi
          dsimp only [ring']
          exact writeIndexedEntries_getElem?_not_mem w.ring.descRing pairs (q % w.dev.cfg.size) hnot
        · intro q hq_lo hq_hi
          rw [hspan_eq] at hq_hi
          have hne_slot : w.publishedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size :=
            (mod_ne_of_lt_sub hq_hi (by have := hinv.c_le_u; have := hinv.u_le_a; omega)).symm
          dsimp only [ring']
          exact setIndTable_lookup_ne w.ring.indTables _ _ indDescs hne_slot
        · intro hspol e he
          obtain ⟨_, _, hcross⟩ := hself_disj hspol
          obtain ⟨_, hall_act⟩ := packedDrvCrossActiveNoAlias_unpack (vc := vc) hcross
          apply hall_act
          rw [wit.active_fifo]
          exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
        · rw [hspan_eq]
          dsimp only [newEntry]
          refine ⟨hsc_pos, hpairs_slots, ?_, ?_, hspec, hvc_bid, hvc_next,
            hreq_rd, hreq_wr, hreq_cap, hreq_ireg, hlim, hring_disj, ?_, trivial⟩
          · intro p hp; dsimp only [ring']
            exact writeIndexedEntries_getElem?_of_nodup w.ring.descRing pairs hpairs_nodup hpairs_bnd p hp
          · dsimp only [ring']
            exact setIndTable_lookup_self w.ring.indTables _ indDescs
          · intro hspol
            obtain ⟨hs1, hs2, hcross⟩ := hself_disj hspol
            obtain ⟨hind_rd, hall_act⟩ := packedDrvCrossActiveNoAlias_unpack (vc := vc) hcross
            refine ⟨hs1, hs2, hind_rd, ?_, fun _ h => False.elim (List.not_mem_nil h)⟩
            intro p hp
            apply hall_act
            rw [wit.active_fifo]
            exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
    }⟩
  }

/-- **Single-Step `PackedInOrderInv` Preservation & Fault Freedom (§2.8.8)**:
    Every Driver or Device action `act ≠ .drvConsumeUsed` in `stepPackedCoupled` (including direct
    and 1-level indirect publishes across arbitrary multi-lap wraparounds and unwritten skipped
    descriptors, `.devPopAvail`, kicks, event suppression updates, single-buffer completions, and
    `.resetAll`) preserves `PackedInOrderInv` and never triggers `DEVICE_NEEDS_RESET`! -/
@[oasis_helper] theorem stepPackedCoupled_preserves_inOrderInv
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld) (act : PackedCoupledAction)
    (hinv : PackedInOrderInv pol ram w)
    (hact : act ≠ .drvConsumeUsed) :
    let (w', out) := stepPackedCoupled pol ram w act
    PackedInOrderInv pol ram w' ∧
    (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
    out ≠ .devStep .haltedNeedsReset ∧
    (∀ nOff nWrap r, out ≠ .drvKickChecked true nOff nWrap (some (.faultTriggered r))) ∧
    (∀ nOff nWrap, out ≠ .drvKickChecked true nOff nWrap (some .haltedNeedsReset)) := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  cases act with
  | drvConsumeUsed => exact absurd rfl hact
  | drvPublishDirect bufferId readable writable =>
    dsimp only [stepPackedCoupled]
    cases h : packedDrvPublishDirect pol ram w.ring w.drv bufferId readable writable with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some val =>
      rcases val with ⟨ring', drv', req⟩
      unfold packedDrvPublishDirect at h
      let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
      let slotCount := segs.length
      have hslen : slotCount = readable.length + writable.length := by simp [slotCount, segs]
      dsimp only at h
      by_cases hg1 : (w.drv.cfg.size == 0 || decide (w.drv.cfg.size > MAX_QUEUE_SIZE) ||
          decide (w.drv.availCursor.index ≥ w.drv.cfg.size) || decide (bufferId ≥ U16_MOD)) = true
      · rw [ite_eq_left hg1] at h; cases h
      · rw [ite_eq_right hg1] at h
        by_cases hg2 : (!packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing slotCount) = true
        · rw [ite_eq_left hg2] at h; cases h
        · rw [ite_eq_right hg2] at h
          by_cases hg3 : (decide (w.drv.activeReqs.length ≥ w.drv.cfg.size) ||
              w.drv.activeReqs.any (fun r => r.bufferId == bufferId)) = true
          · rw [ite_eq_left hg3] at h; cases h
          · rw [ite_eq_right hg3] at h
            by_cases hg4 : (!packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs slotCount
                readable writable none) = true
            · rw [ite_eq_left hg4] at h; cases h
            · rw [ite_eq_right hg4] at h
              injection h with hp1
              injection hp1 with hring' hp2
              injection hp2 with hdrv' hreq'
              have hsp_ok : w.drv.usedSlotsInRing + slotCount ≤ w.dev.cfg.size ∧ 0 < slotCount := by
                have hok : packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing slotCount = true := by
                  revert hg2; cases packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing slotCount <;> simp
                unfold packedDrvSpaceBeforePublishOk at hok; rw [hinv.cfg_eq] at hok
                simpa [Bool.and_eq_true, decide_eq_true_eq] using hok
              have hbid_u16 : bufferId < U16_MOD := by revert hg1; simp
              have hbid_fresh : bufferId ∉ w.drv.activeReqs.map (fun r => r.bufferId) := by
                simp only [List.mem_map]
                rintro ⟨r, hr, rfl⟩
                apply hg3; apply Bool.or_eq_true_iff.mpr; right
                exact List.any_eq_true.mpr ⟨r, hr, beq_self_eq_true _⟩
              have hbuf : packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
                  (readable.length + writable.length) readable writable none = true := by
                rw [← hslen]; revert hg4
                cases packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs slotCount readable writable none <;> simp
              obtain ⟨hram_r, hram_w, hbounds_r, hbounds_w, hcap_u32, hlim, hring_pol, hself_pol⟩ :=
                packedDrvBufferPolicyOk_unpack hbuf
              let pairs := packedDrvBuildDirectListAux w.dev.cfg.size bufferId
                (packedPos w.dev.cfg.size w.publishedSlots) segs
              have hpairs_slots : pairs.map Prod.fst =
                  packedChainSlots w.dev.cfg.size (w.publishedSlots % w.dev.cfg.size) slotCount :=
                packedDrvBuildDirectListAux_slots hsz w.publishedSlots segs
              have hpairs_nd : (pairs.map Prod.fst).Nodup := by
                rw [hpairs_slots]; exact packedChainSlots_nodup hsz (by omega)
              have hacc := packedDrvDirectChain_accepted pol w.dev.cfg ram bufferId w.publishedSlots
                readable writable hsz hbid_u16 (by rw [← hslen]; exact hsp_ok.2) (by rw [← hslen]; omega)
                hbounds_r hbounds_w hram_r hram_w
              dsimp only at hacc
              let vc : ValidatedPackedChain := {
                wireId              := BitVec.ofNat 16 bufferId
                readable            := readable.filter (fun r => r.len > 0)
                writable            := writable.filter (fun w => w.len > 0)
                totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
                nextAvail           := packedPos w.dev.cfg.size (w.publishedSlots + (readable.length + writable.length))
                stepsVisited        := readable.length + writable.length
                indirectTableRange := none
              }
              have hsc_req : slotCount = req.slotCount := by rw [← hreq']
              have hring_eq : ring' = {
                  w.ring with
                  descRing := writeIndexedEntries w.ring.descRing pairs
                  indTables := setIndTable w.ring.indTables (w.publishedSlots % w.dev.cfg.size) [] } := by
                rw [← hring']; dsimp only [pairs]
                rw [hinv.cfg_eq, hinv.drv_avail_eq]
                rw [packedDrvWriteTailThenHead_eq_writeIndexedEntries _ _ hpairs_nd, packedPos_index hsz]
              have hdrv_eq : drv' = {
                  w.drv with
                  availCursor := packedPos w.dev.cfg.size (w.publishedSlots + req.slotCount)
                  publishedSlotsSinceNotify := w.drv.publishedSlotsSinceNotify + req.slotCount
                  usedSlotsInRing := w.drv.usedSlotsInRing + req.slotCount
                  activeReqs := w.drv.activeReqs ++ [req] } := by
                rw [← hdrv', ← hreq']; dsimp only
                rw [hinv.cfg_eq, hinv.drv_avail_eq, packedPos_advance]
              rw [hring_eq, hdrv_eq]
              refine ⟨packedPublishCore_preserves_inOrderInv hinv (pairs := pairs) (indDescs := [])
                (req := req) (vc := vc)
                (by rw [← hsc_req]; exact hsp_ok.2)
                (by rw [← hsc_req]; exact hsp_ok.1)
                (by rw [← hreq']; exact hbid_u16)
                (by rw [← hreq']; exact hbid_fresh)
                (by rw [← hsc_req]; exact hpairs_slots)
                (fun p hp => by
                  rw [← hsc_req]
                  exact packedDrvBuildDirectListAux_entry_props hsz w.publishedSlots segs p hp)
                hacc
                (by rw [← hreq']; dsimp only [vc, ValidatedPackedChain.bufferId]; simp [BitVec.toNat_ofNat]; unfold U16_MOD at hbid_u16; omega)
                (by dsimp only [vc]; rw [← hslen, hsc_req])
                (by rw [← hreq'])
                (by rw [← hreq'])
                (by rw [← hreq'])
                (by rw [← hreq'])
                (by rw [← hreq']; exact hcap_u32)
                hlim
                (fun hrb => by
                  obtain ⟨hd1, hd2, hd3, hd4⟩ := hring_pol hrb
                  rw [hinv.cfg_eq] at hd1 hd2 hd3 hd4
                  refine ⟨?_, hd4⟩
                  unfold packedChainRingDisjoint; dsimp only [vc]; simp [hd1, hd2, hd3])
                (fun hsb => hself_pol hsb), ?_, ?_, ?_, ?_⟩ <;>
                intros <;> intro hc <;> cases hc
  | drvPublishIndirect bufferId indTableAddr readable writable =>
    dsimp only [stepPackedCoupled]
    cases h : packedDrvPublishIndirect pol ram w.ring w.drv bufferId indTableAddr readable writable with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some val =>
      rcases val with ⟨ring', drv', req⟩
      unfold packedDrvPublishIndirect at h
      let indEntries := packedDrvBuildIndirectEntries readable writable
      let entryCount := indEntries.length
      let indReg : GuestRange := ⟨indTableAddr, 16 * entryCount⟩
      have hind_len : entryCount = readable.length + writable.length := by
        dsimp only [entryCount, indEntries, packedDrvBuildIndirectEntries]; simp
      dsimp +instances only [packedDescStride_eq] at h
      by_cases hg1 : (!w.drv.cfg.features.indirectDesc || w.drv.cfg.size == 0 ||
          decide (w.drv.cfg.size > MAX_QUEUE_SIZE) || decide (w.drv.availCursor.index ≥ w.drv.cfg.size)) = true
      · rw [ite_eq_left hg1] at h; cases h
      · rw [ite_eq_right hg1] at h
        by_cases hg2 : (decide (bufferId ≥ U16_MOD) || entryCount == 0 ||
            decide (entryCount > w.drv.cfg.size)) = true
        · rw [ite_eq_left hg2] at h; cases h
        · rw [ite_eq_right hg2] at h
          by_cases hg3 : (!packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing 1) = true
          · rw [ite_eq_left hg3] at h; cases h
          · rw [ite_eq_right hg3] at h
            by_cases hg4 : (decide (w.drv.activeReqs.length ≥ w.drv.cfg.size) ||
                w.drv.activeReqs.any (fun r => r.bufferId == bufferId)) = true
            · rw [ite_eq_left hg4] at h; cases h
            · rw [ite_eq_right hg4] at h
              by_cases hg5 : (!ram.validRange indReg ||
                  !packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs entryCount
                    readable writable (some indReg)) = true
              · rw [ite_eq_left hg5] at h; cases h
              · rw [ite_eq_right hg5] at h
                injection h with hp1
                injection hp1 with hring' hp2
                injection hp2 with hdrv' hreq'
                have hfeat : w.dev.cfg.features.indirectDesc = true := by
                  rw [← hinv.cfg_eq]
                  cases hf : w.drv.cfg.features.indirectDesc
                  · exfalso; apply hg1; simp [hf]
                  · rfl
                have hbid_u16 : bufferId < U16_MOD := by
                  revert hg2; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                have hcnt_pos : readable.length + writable.length > 0 := by
                  rw [← hind_len]; revert hg2; simp only [Bool.or_eq_true, beq_iff_eq]; omega
                have hcnt_le : readable.length + writable.length ≤ w.dev.cfg.size := by
                  rw [← hind_len, ← hinv.cfg_eq]; revert hg2; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
                have hsp_ok : w.drv.usedSlotsInRing + 1 ≤ w.dev.cfg.size := by
                  have hok : packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing 1 = true := by
                    revert hg3; cases packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing 1 <;> simp
                  unfold packedDrvSpaceBeforePublishOk at hok; rw [hinv.cfg_eq] at hok
                  exact (Bool.and_eq_true_iff.mp hok |>.1 |> decide_eq_true_eq.mp)
                have hbid_fresh : bufferId ∉ w.drv.activeReqs.map (fun r => r.bufferId) := by
                  simp only [List.mem_map]
                  rintro ⟨r, hr, rfl⟩
                  apply hg4; apply Bool.or_eq_true_iff.mpr; right
                  exact List.any_eq_true.mpr ⟨r, hr, beq_self_eq_true _⟩
                have hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true := by
                  rw [← hind_len]
                  cases hvr : ram.validRange indReg
                  · exfalso; apply hg5; rw [Bool.or_eq_true]; left; rw [hvr]; rfl
                  · rfl
                have hbuf : packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
                    (readable.length + writable.length) readable writable
                    (some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩) = true := by
                  rw [← hind_len]
                  cases hb : packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs entryCount
                      readable writable (some indReg)
                  · exfalso; apply hg5; rw [Bool.or_eq_true]; right; rw [hb]; rfl
                  · rfl
                obtain ⟨hram_r, hram_w, hbounds_r, hbounds_w, hcap_u32, hlim, hring_pol, hself_pol⟩ :=
                  packedDrvBufferPolicyOk_unpack hbuf
                have hind_addr : indTableAddr < U64_MOD := by
                  have hwf_ind := covers_wf_of_pos ((RamLayout.validRange_iff _ _).mp hind_ram) (by dsimp; omega)
                  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hcnt_pos)) hwf_ind
                have hsz_le := (packedWF_size_bounds hinv.wf).2
                have hacc := packedDrvIndirectChain_accepted pol w.dev.cfg ram bufferId w.publishedSlots
                  indTableAddr readable writable hfeat hsz hsz_le hbid_u16 hind_addr
                  hcnt_pos hcnt_le hind_ram hbounds_r hbounds_w hram_r hram_w
                dsimp only at hacc
                let ptrDesc : PackedDesc := {
                  addr  := BitVec.ofNat 64 indTableAddr
                  len   := BitVec.ofNat 32 (16 * indEntries.length)
                  id    := BitVec.ofNat 16 bufferId
                  flags := packedEncodeAvailFlags (VIRTQ_DESC_F_INDIRECT)
                             (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter
                }
                let vc : ValidatedPackedChain := {
                  wireId              := BitVec.ofNat 16 bufferId
                  readable            := readable.filter (fun r => r.len > 0)
                  writable            := writable.filter (fun w => w.len > 0)
                  totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
                  nextAvail           := packedPos w.dev.cfg.size (w.publishedSlots + 1)
                  stepsVisited        := readable.length + writable.length
                  indirectTableRange := some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩
                }
                have hsc_req : 1 = req.slotCount := by rw [← hreq']
                have hring_eq : ring' = {
                    w.ring with
                    descRing := writeIndexedEntries w.ring.descRing [(w.publishedSlots % w.dev.cfg.size, ptrDesc)]
                    indTables := setIndTable w.ring.indTables (w.publishedSlots % w.dev.cfg.size) (indexedDescs indEntries) } := by
                  rw [← hring']; unfold writeIndexedEntries; dsimp only [ptrDesc]
                  rw [hinv.drv_avail_eq, packedPos_index hsz]
                  rfl
                have hdrv_eq : drv' = {
                    w.drv with
                    availCursor := packedPos w.dev.cfg.size (w.publishedSlots + req.slotCount)
                    publishedSlotsSinceNotify := w.drv.publishedSlotsSinceNotify + req.slotCount
                    usedSlotsInRing := w.drv.usedSlotsInRing + req.slotCount
                    activeReqs := w.drv.activeReqs ++ [req] } := by
                  rw [← hdrv', ← hreq']; dsimp only
                  rw [hinv.cfg_eq, hinv.drv_avail_eq, packedPos_stepOne]
                rw [hring_eq, hdrv_eq]
                have hptr_bits := packedEncodeAvailFlags_bits (BitVec.ofNat 64 indTableAddr)
                  (BitVec.ofNat 32 (16 * indEntries.length)) (BitVec.ofNat 16 bufferId)
                  (VIRTQ_DESC_F_INDIRECT) (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter
                rw [packedPos_index hsz] at hacc
                refine ⟨packedPublishCore_preserves_inOrderInv hinv
                  (pairs := [(w.publishedSlots % w.dev.cfg.size, ptrDesc)])
                  (indDescs := indexedDescs indEntries)
                  (req := req) (vc := vc)
                  (by rw [← hsc_req]; decide)
                  (by rw [← hsc_req]; exact hsp_ok)
                  (by rw [← hreq']; exact hbid_u16)
                  (by rw [← hreq']; exact hbid_fresh)
                  (by
                    rw [← hsc_req]
                    unfold packedChainSlots
                    have hne : (w.dev.cfg.size == 0) = false := by simp; omega
                    simp [hne, List.range_succ])
                  (by
                    intro p hp
                    simp only [List.mem_singleton] at hp; subst hp
                    rw [← hsc_req]
                    exact ⟨0, by decide, by simp, hptr_bits.1, hptr_bits.2⟩)
                  hacc
                  (by rw [← hreq']; dsimp only [vc, ValidatedPackedChain.bufferId]; simp [BitVec.toNat_ofNat]; unfold U16_MOD at hbid_u16; omega)
                  (by rw [← hsc_req])
                  (by rw [← hreq'])
                  (by rw [← hreq'])
                  (by rw [← hreq'])
                  (by rw [← hreq']; dsimp only [vc, indReg]; dsimp only [entryCount, indEntries] at hind_len; rw [hind_len])
                  (by rw [← hreq']; exact hcap_u32)
                  hlim
                  (fun hrb => by
                    obtain ⟨hd1, hd2, hd3, hd4⟩ := hring_pol hrb
                    rw [hinv.cfg_eq] at hd1 hd2 hd3 hd4
                    refine ⟨?_, hd4⟩
                    unfold packedChainRingDisjoint; dsimp only [vc]; simp [hd1, hd2, hd3])
                  (fun hsb => hself_pol hsb), ?_, ?_, ?_, ?_⟩ <;>
                  intros <;> intro hc <;> cases hc
  | drvCheckAndKick forceSpurious =>
    dsimp only [stepPackedCoupled, packedDrvCheckAvailNotify, stepPackedDevice]
    have hoff_lt : w.drv.availCursor.index < w.dev.cfg.size := by
      rw [hinv.drv_avail_eq, packedPos_index hsz]; exact Nat.mod_lt _ hsz
    have hreach : packedKickPayloadReachable w.dev.cfg.size w.dev.usedCursor
        w.drv.availCursor.index w.drv.availCursor.wrapCounter = true := by
      unfold packedKickPayloadReachable
      rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
      refine ⟨hoff_lt, ?_⟩
      have hav_mk : (PackedIndex.mk w.drv.availCursor.index w.drv.availCursor.wrapCounter) =
          (packedPos w.dev.cfg.size w.completedSlots).advance w.dev.cfg.size
            (w.publishedSlots - w.completedSlots) := by
        rw [packedPos_advance]
        have hup : w.completedSlots + (w.publishedSlots - w.completedSlots) = w.publishedSlots := by
          have := hinv.u_le_a; have := hinv.a_le_p; omega
        rw [hup, ← hinv.drv_avail_eq]
      rw [hinv.dev_used_eq, hav_mk,
          packedRingDistance_advance_eq (packedPos_wf hsz w.completedSlots)
            (by have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap; omega)]
      have := hinv.c_le_u; have := hinv.p_le_cap; omega
    have hkick_eq : stepPackedQueue pol ram w.dev
        (.kick w.drv.availCursor.index w.drv.availCursor.wrapCounter) = (w.dev, .spuriousKick) := by
      unfold stepPackedQueue
      have hnr : (PackedQueueAction.kick w.drv.availCursor.index w.drv.availCursor.wrapCounter != .resetQueue &&
          w.dev.needsReset) = false := by simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]; dsimp only
      have hc1 : (pol.checkAvailIdxBounds && decide (w.drv.availCursor.index ≥ w.dev.cfg.size)) = false := by
        cases pol.checkAvailIdxBounds <;> simp <;> omega
      rw [ite_eq_right (by simp [hc1]), hreach]; simp
    rcases hinv.witness with ⟨wit⟩
    by_cases hsend : (packedDrvStatefulShouldNotify w.drv w.ring.deviceEventMode w.ring.deviceEventOff ||
        forceSpurious) = true
    · simp only [hsend, ↓reduceIte, hkick_eq]
      refine ⟨{ hinv with witness := ⟨{ wit with
        active_fifo := wit.active_fifo
        active_nodup := wit.active_nodup
        reqs_valid := wit.reqs_valid }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
    · have hsend_f := Bool.eq_false_iff.mpr hsend
      simp only [hsend_f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨{ hinv with witness := ⟨{ wit with
        active_fifo := wit.active_fifo
        active_nodup := wit.active_nodup
        reqs_valid := wit.reqs_valid }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
  | drvSetEventSuppression mode eventOff =>
    dsimp only [stepPackedCoupled]
    cases h : packedDrvSetEventSuppression w.ring w.drv mode eventOff with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some ring' =>
      unfold packedDrvSetEventSuppression at h
      by_cases hbad : (!packedDevCheckEventParamsOk w.drv.cfg.features w.drv.cfg.size mode eventOff) = true
      · rw [ite_eq_left hbad] at h; cases h
      · rw [ite_eq_right hbad] at h
        injection h with hring'; subst hring'
        have hok : packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size mode eventOff = true := by
          rw [← hinv.cfg_eq]
          revert hbad; cases packedDevCheckEventParamsOk w.drv.cfg.features w.drv.cfg.size mode eventOff <;> simp
        rcases hinv.witness with ⟨wit⟩
        refine ⟨{ hinv with
          ring_len := hinv.ring_len
          drv_event_ok := hok
          dev_event_ok := hinv.dev_event_ok
          untouched_avail := hinv.untouched_avail
          window_avail := hinv.window_avail
          uncompleted_used := hinv.uncompleted_used
          witness := ⟨{ wit with
            completed_ok := wit.completed_ok
            unpopped_ok := by
              apply PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok
              · intro p hp; exact hp
              · intro _ _ _; rfl
              · intro _ _ _; rfl }⟩
        }, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devPopAvail =>
    dsimp only [stepPackedCoupled, stepPackedDevice]
    rcases hinv.witness with ⟨wit⟩
    by_cases hap : w.poppedSlots = w.publishedSlots
    · obtain ⟨d, hd_get, hd_ab⟩ := hinv.availBit_at_published
      have hspec_none : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
          (oracleOfPackedList (indexedDescs w.ring.descRing))
          (oracleOfPackedList (lookupIndTable w.ring.indTables w.dev.availCursor.index))
          w.dev.availCursor = .ok none := by
        unfold packedChainSpecWithIndirect
        have hsz0 : (w.dev.cfg.size == 0) = false := by simp; omega
        have hav_lt : ¬ (w.dev.availCursor.index ≥ w.dev.cfg.size) := by
          rw [hinv.dev_avail_eq, packedPos_index hsz]; exact Nat.not_le_of_gt (Nat.mod_lt _ hsz)
        rw [ite_eq_right (by simp [hsz0]), ite_eq_right hav_lt,
            oracleOfPackedList_indexedDescs, hinv.dev_avail_eq, hap, packedPos_index hsz, hd_get]
        dsimp only
        have hnot_av : (!d.isAvailable (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter) = true := by
          unfold PackedDesc.isAvailable; rw [hd_ab]
          cases (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter <;> simp
        rw [ite_eq_left hnot_av]
      have hstep0 : stepPackedQueue pol ram w.dev
          (.popAvail (indexedDescs w.ring.descRing)
            (lookupIndTable w.ring.indTables w.dev.availCursor.index)) =
          (w.dev, .noAvail) := by
        unfold stepPackedQueue
        have hnr : (PackedQueueAction.popAvail (indexedDescs w.ring.descRing)
            (lookupIndTable w.ring.indTables w.dev.availCursor.index) != .resetQueue &&
            w.dev.needsReset) = false := by simp [hinv.no_fault.1]
        rw [ite_eq_right (by simp [hnr])]; dsimp only; rw [hspec_none]
      rw [hstep0]; dsimp only
      refine ⟨by simpa using hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · have ha_lt_p : w.poppedSlots < w.publishedSlots := by have := hinv.a_le_p; omega
      cases hunp : wit.unpopped with
      | nil =>
        have hsp := wit.unpopped_span; rw [hunp] at hsp
        unfold packedUnpoppedSpan at hsp; simp at hsp; omega
      | cons e0 restU =>
        have hunp_ok := wit.unpopped_ok; rw [hunp] at hunp_ok
        rcases hunp_ok with ⟨he0_pos, he0_slots, he0_tbl, he0_ind, he0_spec,
          he0_bid, he0_na, he0_rd, he0_wr, he0_cap, he0_ireg, he0_lim,
          he0_ring_d, he0_self_d, hrest_unp⟩
        have hspan_u : packedUnpoppedSpan (e0 :: restU) =
            e0.req.slotCount + packedUnpoppedSpan restU := by
          unfold packedUnpoppedSpan; simp
        have hsc_le_pa : e0.req.slotCount ≤ w.publishedSlots - w.poppedSlots := by
          have hsp := wit.unpopped_span; rw [hunp, hspan_u] at hsp; omega
        have hspec_tbl : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
            (oracleOfPackedList (indexedDescs w.ring.descRing))
            (oracleOfPackedList (lookupIndTable w.ring.indTables w.dev.availCursor.index))
            w.dev.availCursor = .ok (some e0.vc) := by
          rw [hinv.dev_avail_eq, packedPos_index hsz, he0_ind]
          apply packedChainSpecWithIndirect_mono_ok_some _ _ _ _ _ _ _ _ _ he0_spec
          intro s idx d hrd1
          rw [oracleOfPackedList_indexedDescs]
          exact he0_tbl (idx, d) (oracleOfPackedList_mem hrd1)
        have hdist_eq : packedRingDistance w.dev.cfg.size w.dev.availCursor e0.vc.nextAvail =
            e0.req.slotCount := by
          rw [hinv.dev_avail_eq, he0_na, ← packedPos_advance]
          exact packedRingDistance_advance_eq (packedPos_wf hsz w.poppedSlots)
            (by have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega)
        have hinF_lt : w.dev.inFlight.length < w.dev.cfg.size := by
          rw [wit.inflight_eq, List.length_map]
          have hlen_le := sum_pos_length_le (fun p => p.1.slotCount) wit.inFlightPairs
            (fun p hp => (wit.reqs_valid p.1 (by
              rw [wit.active_fifo]
              exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)))).1)
          have hsp_i : (wit.inFlightPairs.map (fun p => p.1.slotCount)).sum =
              w.poppedSlots - w.completedSlots := wit.inflight_span
          have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega
        have he0_not_inF : (w.dev.inFlight.any (fun r => r.bufferId == e0.vc.bufferId)) = false := by
          rw [Bool.eq_false_iff]; intro hany
          rcases List.any_eq_true.mp hany with ⟨ireq, hireq_mem, hbeq_b⟩
          rw [wit.inflight_eq, List.mem_map] at hireq_mem
          rcases hireq_mem with ⟨p, hp_in, rfl⟩
          have heq_b : p.1.bufferId = e0.req.bufferId := by
            rw [(wit.inflight_match p hp_in).1, beq_iff_eq.mp hbeq_b, he0_bid]
          have hnd := wit.active_nodup
          rw [wit.active_fifo, hunp] at hnd
          simp only [List.map_append, List.map_cons, List.nodup_append] at hnd
          have hp_in_l : p.1.bufferId ∈
              ((wit.completedBatches.flatMap Prod.fst).map (fun r => r.bufferId) ++
               (wit.inFlightPairs.map Prod.fst).map (fun r => r.bufferId)) :=
            List.mem_append_right _ (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp_in, rfl⟩, rfl⟩)
          exact hnd.2.2 _ hp_in_l _ List.mem_cons_self heq_b
        have hfind_owned_none :
            (packedChainSlots w.dev.cfg.size w.dev.availCursor.index e0.req.slotCount).find?
              (fun s => w.dev.deviceOwnedSlots.contains s) = none := by
          cases hf : (packedChainSlots w.dev.cfg.size w.dev.availCursor.index e0.req.slotCount).find?
              (fun s => w.dev.deviceOwnedSlots.contains s) with
          | none => rfl
          | some bad =>
            exfalso
            have hmem_new := List.mem_of_find?_eq_some hf
            have hcont : w.dev.deviceOwnedSlots.contains bad = true :=
              List.find?_some (p := fun s => w.dev.deviceOwnedSlots.contains s) hf
            rw [hinv.dev_avail_eq, packedPos_index hsz, mem_packedChainSlots_iff hsz] at hmem_new
            rcases hmem_new with ⟨i, hi, rfl⟩
            obtain ⟨j, hj, hmod⟩ := (hinv.owned_slots_iff _).mp (List.contains_iff_mem.mp hcont)
            rw [Nat.mod_add_mod] at hmod
            exact mod_ne_of_lt_sub (a := w.completedSlots + j) (b := w.poppedSlots + i)
              (by omega) (by have := hinv.c_le_u; have := hinv.p_le_cap; omega) hmod.symm
        let ireq0 : PackedInFlightReq := {
          wireId      := e0.vc.wireId
          headSlot    := w.dev.availCursor.index
          slotCount   := e0.req.slotCount
          readable    := e0.vc.readable
          writable    := e0.vc.writable
          writableCap := (e0.vc.writable.map GuestRange.len).sum
        }
        let newSlots := packedChainSlots w.dev.cfg.size w.dev.availCursor.index e0.req.slotCount
        have hpop_eq : stepPackedQueue pol ram w.dev
            (.popAvail (indexedDescs w.ring.descRing)
              (lookupIndTable w.ring.indTables w.dev.availCursor.index)) =
            ({ w.dev with
               availCursor      := e0.vc.nextAvail
               inFlight         := w.dev.inFlight ++ [ireq0]
               deviceOwnedSlots := w.dev.deviceOwnedSlots ++ newSlots }, .popped ireq0) := by
          unfold stepPackedQueue
          have hnr : (PackedQueueAction.popAvail (indexedDescs w.ring.descRing)
              (lookupIndTable w.ring.indTables w.dev.availCursor.index) != .resetQueue &&
              w.dev.needsReset) = false := by simp [hinv.no_fault.1]
          rw [ite_eq_right (by simp [hnr])]; dsimp only
          rw [hspec_tbl]; dsimp only; rw [hdist_eq, he0_lim]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hcap_f : (pol.forbidInFlightCollision && decide (w.dev.inFlight.length ≥ w.dev.cfg.size)) = false := by
            cases pol.forbidInFlightCollision <;> simp <;> omega
          rw [ite_eq_right (by simp [hcap_f])]
          have hdup_f : (pol.forbidInFlightCollision &&
              w.dev.inFlight.any (fun r => r.bufferId == e0.vc.bufferId)) = false := by
            rw [he0_not_inF]; simp
          rw [ite_eq_right (by simp [hdup_f])]
          have hown_opt : (if pol.forbidInFlightCollision then
              newSlots.find? (fun s => w.dev.deviceOwnedSlots.contains s) else none) = none := by
            cases pol.forbidInFlightCollision
            · rfl
            · exact hfind_owned_none
          rw [hown_opt]; dsimp only
          have hring_f : (pol.forbidBufferRingAliasing &&
              (!packedChainRingDisjoint w.dev.cfg e0.vc ||
               !packedIndirectTableRingDisjoint w.dev.cfg e0.vc.indirectTableRange)) = false := by
            cases hrb : pol.forbidBufferRingAliasing
            · simp
            · obtain ⟨hr1, hr2⟩ := he0_ring_d hrb; simp [hr1, hr2]
          rw [ite_eq_right (by simp [hring_f])]
          have hself_f : (pol.forbidBufferSelfAliasing &&
              (!chainWritableNoSelfAlias e0.vc.readable e0.vc.writable ||
               !indirectTableWritableDisjoint e0.vc.writable e0.vc.indirectTableRange ||
               !packedCrossReqNoAlias w.dev.inFlight e0.vc)) = false := by
            cases hsb : pol.forbidBufferSelfAliasing
            · simp
            · obtain ⟨hs1, hs2, hs3, hs4, _⟩ := he0_self_d hsb
              have hcross : packedCrossReqNoAlias w.dev.inFlight e0.vc = true := by
                rw [wit.inflight_eq]
                exact packedCrossReqNoAlias_of_pairs hs3
                  (fun p hp => ⟨(wit.inflight_match p hp).2.2.1, (wit.inflight_match p hp).2.2.2.1⟩) hs4
              simp [hs1, hs2, hcross]
          rw [ite_eq_right (by simp [hself_f])]
        rw [hpop_eq]; dsimp only [ireq0]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine {
            in_order         := hinv.in_order
            cfg_eq           := hinv.cfg_eq
            wf               := hinv.wf
            ring_len         := hinv.ring_len
            no_fault         := hinv.no_fault
            drv_event_ok     := hinv.drv_event_ok
            dev_event_ok     := hinv.dev_event_ok
            c_le_u           := hinv.c_le_u
            u_le_a           := by dsimp only; have := hinv.u_le_a; omega
            a_le_p           := by dsimp only; omega
            p_le_cap         := hinv.p_le_cap
            drv_avail_eq     := hinv.drv_avail_eq
            dev_avail_eq     := he0_na
            dev_used_eq      := hinv.dev_used_eq
            drv_used_eq      := hinv.drv_used_eq
            drv_slots_eq     := hinv.drv_slots_eq
            owned_slots_iff  := by
              intro s
              have := hinv.u_le_a
              dsimp only [newSlots]
              rw [List.mem_append, hinv.owned_slots_iff s, hinv.dev_avail_eq,
                  packedPos_index hsz, mem_packedChainSlots_iff hsz]
              constructor
              · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
                · exact ⟨j, by omega, rfl⟩
                · refine ⟨(w.poppedSlots - w.completedSlots) + i, by omega, ?_⟩
                  rw [Nat.mod_add_mod]
                  have : w.completedSlots + (w.poppedSlots - w.completedSlots + i) = w.poppedSlots + i := by omega
                  rw [this]
              · rintro ⟨j, hj, rfl⟩
                by_cases hj_lt : j < w.poppedSlots - w.completedSlots
                · exact Or.inl ⟨j, hj_lt, rfl⟩
                · refine Or.inr ⟨j - (w.poppedSlots - w.completedSlots), by omega, ?_⟩
                  rw [Nat.mod_add_mod]
                  have : w.poppedSlots + (j - (w.poppedSlots - w.completedSlots)) = w.completedSlots + j := by omega
                  rw [this]
            untouched_avail  := hinv.untouched_avail
            window_avail     := hinv.window_avail
            uncompleted_used := hinv.uncompleted_used
            witness          := ⟨{
              completedBatches := wit.completedBatches
              inFlightPairs    := wit.inFlightPairs ++ [(e0.req, ireq0)]
              unpopped         := restU
              batches_nonempty := wit.batches_nonempty
              comp_span        := wit.comp_span
              inflight_eq      := by
                dsimp only; rw [wit.inflight_eq, List.map_append, List.map_singleton]
              inflight_span    := by
                have hsp := wit.inflight_span
                unfold packedInFlightSpan at hsp ⊢; dsimp only
                simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
                have := he0_pos; have := hinv.u_le_a; omega
              unpopped_span    := by
                dsimp only; have hsp := wit.unpopped_span; rw [hunp, hspan_u] at hsp; omega
              inflight_match   := by
                intro p hp
                rcases List.mem_append.mp hp with hp_old | hp_new
                · exact wit.inflight_match p hp_old
                · simp only [List.mem_singleton] at hp_new; subst hp_new
                  exact ⟨he0_bid.symm, rfl, he0_rd, he0_wr, he0_cap⟩
              head_slots_ok    := by
                dsimp only
                apply PackedInFlightHeadSlotsOk_snoc w.completedSlots wit.inFlightPairs (e0.req, ireq0)
                  wit.head_slots_ok (fun p hp => (wit.inflight_match p hp).2.1)
                dsimp only [ireq0]
                rw [hinv.dev_avail_eq, packedPos_index hsz, wit.inflight_span]
                have hua : w.completedSlots + (w.poppedSlots - w.completedSlots) = w.poppedSlots := by
                  have := hinv.u_le_a; omega
                rw [hua]
              active_fifo      := by
                rw [wit.active_fifo, hunp]; simp [List.append_assoc]
              active_nodup     := wit.active_nodup
              reqs_valid       := wit.reqs_valid
              completed_ok     := wit.completed_ok
              unpopped_ok      := by
                dsimp only
                have hlift : ∀ (cur : Nat) (us : List PackedUnpoppedEntry),
                    (pol.forbidBufferSelfAliasing = true → ∀ e2 ∈ us, packedPairNoAlias e0.req e2.vc) →
                    PackedUnpoppedListOk pol ram w.dev.cfg wit.inFlightPairs w.ring cur us →
                    PackedUnpoppedListOk pol ram w.dev.cfg (wit.inFlightPairs ++ [(e0.req, ireq0)]) w.ring cur us := by
                  intro cur us hp_e0 hus
                  induction us generalizing cur with
                  | nil => trivial
                  | cons eu rsu ihu =>
                    rcases hus with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
                    refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ?_,
                      ihu _ (fun hsp e2 he2 => hp_e0 hsp e2 (List.mem_cons_of_mem _ he2)) h15⟩
                    intro hsp
                    obtain ⟨s1, s2, s3, s4, s5⟩ := h14 hsp
                    refine ⟨s1, s2, s3, ?_, s5⟩
                    intro p hp
                    rcases List.mem_append.mp hp with hp_old | hp_new
                    · exact s4 p hp_old
                    · simp only [List.mem_singleton] at hp_new; subst hp_new
                      exact hp_e0 hsp eu List.mem_cons_self
                exact hlift _ restU (fun hsp => (he0_self_d hsp).2.2.2.2) hrest_unp
            }⟩
          }
        · intro _ hc; cases hc
        · intro hc; cases hc
        · intro _ _ _ hc; cases hc
        · intro _ _ hc; cases hc
  | devCompleteHead bytesWritten =>
    dsimp only [stepPackedCoupled]
    cases hinF : w.dev.inFlight with
    | nil =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | cons req0 restInF =>
      dsimp only
      let capped := min bytesWritten req0.writableCap
      have hb1 := stepPackedDeviceCompleteInOrderBatch_preserves_inv_and_alignment
        pol ram w 1 capped req0 hinv (Nat.le_refl 1) (by rw [hinF]; simp)
        (by rw [hinF]; rfl) (by simp [hinF, capped, Nat.min_le_right])
      dsimp only at hb1
      have htake1_sum : (((w.dev.inFlight.take 1).map PackedInFlightReq.slotCount).sum) = req0.slotCount := by
        simp [hinF]
      rw [htake1_sum] at hb1
      obtain ⟨r1, d1, hbatch, _, _, _, hinv1, _⟩ := hb1
      have hdev_eq : stepPackedDevice pol ram w.ring w.dev (.completeUsed req0.bufferId capped) =
          (r1, d1, .completed req0.bufferId capped w.dev.usedCursor) := by
        rcases hinv.witness with ⟨wit⟩
        have hmem_map : req0 ∈ wit.inFlightPairs.map Prod.snd := by rw [← wit.inflight_eq, hinF]; simp
        rcases List.mem_map.mp hmem_map with ⟨p0, hp0_mem, hp0_2⟩
        have hp0_act : p0.1 ∈ w.drv.activeReqs := by
          rw [wit.active_fifo]
          exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p0, hp0_mem, rfl⟩))
        have ⟨_, _, hcap_u32⟩ := wit.reqs_valid p0.1 hp0_act
        have hm := (wit.inflight_match p0 hp0_mem).2.2.2.2
        have hc_le : capped ≤ req0.writableCap := Nat.min_le_right _ _
        have hc_u32 : capped < U32_MOD := by rw [hp0_2] at hm; omega
        have hnr : w.dev.needsReset = false := hinv.no_fault.1
        unfold stepPackedDeviceCompleteInOrderBatch at hbatch
        have hg_f : ¬ (w.dev.needsReset = true ∨ w.dev.cfg.features.inOrder = false ∨
            (1 : Nat) = 0 ∨ 1 > w.dev.inFlight.length) := by
          simp [hnr, hinv.in_order, hinF]
        simp only [hg_f, ↓reduceDIte] at hbatch
        simp only [hinF, Nat.sub_self, List.getElem_cons_zero,
          List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, List.drop_succ_cons, List.drop_zero] at hbatch
        have hbw_ok : (decide (capped > req0.writableCap) || decide (capped ≥ U32_MOD)) = false := by
          simp; omega
        simp only [hbw_ok, Bool.false_eq_true, ↓reduceIte] at hbatch
        injection hbatch with hp
        injection hp with hr1 hp'
        injection hp' with hd1 _
        subst hr1; subst hd1
        dsimp only [stepPackedDevice]
        unfold stepPackedQueue
        rw [ite_eq_right (by simp [hnr])]
        simp only [hinF, List.find?, beq_self_eq_true, ↓reduceIte, List.head?, Option.map_some,
          bne_self_eq_false, Bool.and_false, List.erase_cons_head, Bool.false_eq_true]
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        simp [PackedInFlightReq.bufferId]
      rw [hdev_eq]
      dsimp only
      refine ⟨hinv1, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devCompleteById bufferId bytesWritten =>
    dsimp only [stepPackedCoupled]
    rw [ite_eq_left hinv.in_order]
    cases hinF : w.dev.inFlight with
    | nil =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | cons req0 restInF =>
      dsimp only
      by_cases hcond : (req0.bufferId == bufferId && decide (bytesWritten ≤ req0.writableCap) &&
          decide (bytesWritten < U32_MOD)) = true
      · rw [ite_eq_left hcond]
        have hcond' := hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond'
        rcases hcond' with ⟨⟨rfl, hbw_cap⟩, hbw_u32⟩
        have hb1 := stepPackedDeviceCompleteInOrderBatch_preserves_inv_and_alignment
          pol ram w 1 bytesWritten req0 hinv (Nat.le_refl 1) (by rw [hinF]; simp)
          (by rw [hinF]; rfl) (by simpa [hinF] using hbw_cap)
        dsimp only at hb1
        have htake1_sum : (((w.dev.inFlight.take 1).map PackedInFlightReq.slotCount).sum) = req0.slotCount := by
          simp [hinF]
        rw [htake1_sum] at hb1
        obtain ⟨r1, d1, hbatch, _, _, _, hinv1, _⟩ := hb1
        have hdev_eq : stepPackedDevice pol ram w.ring w.dev (.completeUsed req0.bufferId bytesWritten) =
            (r1, d1, .completed req0.bufferId bytesWritten w.dev.usedCursor) := by
          have hnr : w.dev.needsReset = false := hinv.no_fault.1
          unfold stepPackedDeviceCompleteInOrderBatch at hbatch
          have hg_f : ¬ (w.dev.needsReset = true ∨ w.dev.cfg.features.inOrder = false ∨
              (1 : Nat) = 0 ∨ 1 > w.dev.inFlight.length) := by
            simp [hnr, hinv.in_order, hinF]
          simp only [hg_f, ↓reduceDIte] at hbatch
          simp only [hinF, Nat.sub_self, List.getElem_cons_zero,
            List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
            List.sum_cons, List.sum_nil, Nat.add_zero, List.drop_succ_cons, List.drop_zero] at hbatch
          have hbw_ok : (decide (bytesWritten > req0.writableCap) || decide (bytesWritten ≥ U32_MOD)) = false := by
            simp; omega
          simp only [hbw_ok, Bool.false_eq_true, ↓reduceIte] at hbatch
          injection hbatch with hp
          injection hp with hr1 hp'
          injection hp' with hd1 _
          subst hr1; subst hd1
          dsimp only [stepPackedDevice]
          unfold stepPackedQueue
          rw [ite_eq_right (by simp [hnr])]
          simp only [hinF, List.find?, beq_self_eq_true, ↓reduceIte, List.head?, Option.map_some,
            bne_self_eq_false, Bool.and_false, List.erase_cons_head, Bool.false_eq_true]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          simp [PackedInFlightReq.bufferId]
        rw [hdev_eq]
        dsimp only
        refine ⟨hinv1, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
      · rw [ite_eq_right hcond]
        refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devCheckUsedNotify =>
    dsimp only [stepPackedCoupled, stepPackedDevice]
    have hstep_n : stepPackedQueue pol ram w.dev
        (.checkUsedNotify w.ring.driverEventMode w.ring.driverEventOff) =
        ({ w.dev with lastCheckedUsed := w.dev.usedCursor, completedSinceCheck := 0 },
         .notified (packedStatefulShouldNotify w.dev w.ring.driverEventMode w.ring.driverEventOff)) := by
      unfold stepPackedQueue
      have hnr : (PackedQueueAction.checkUsedNotify w.ring.driverEventMode w.ring.driverEventOff != .resetQueue &&
          w.dev.needsReset) = false := by simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]; dsimp only; rw [hinv.drv_event_ok]; simp
    rw [hstep_n]
    rcases hinv.witness with ⟨wit⟩
    refine ⟨{ hinv with witness := ⟨{ wit with inflight_eq := wit.inflight_eq }⟩ },
      ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devUpdateDeviceEvent mode eventOff =>
    dsimp only [stepPackedCoupled, stepPackedDevice]
    rw [ite_eq_right (by simp [hinv.no_fault.1])]
    by_cases hbad : (!packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size mode eventOff) = true
    · simp only [hbad, ↓reduceIte]
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · have hbad_f := Bool.eq_false_iff.mpr hbad
      have hok : packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size mode eventOff = true := by
        revert hbad; cases packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size mode eventOff <;> simp
      simp only [hbad_f, Bool.false_eq_true, ↓reduceIte]
      rcases hinv.witness with ⟨wit⟩
      refine ⟨{ hinv with
        ring_len := hinv.ring_len
        drv_event_ok := hinv.drv_event_ok
        dev_event_ok := hok
        untouched_avail := hinv.untouched_avail
        window_avail := hinv.window_avail
        uncompleted_used := hinv.uncompleted_used
        witness := ⟨{ wit with
          completed_ok := wit.completed_ok
          unpopped_ok := by
            apply PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok
            · intro p hp; exact hp
            · intro _ _ _; rfl
            · intro _ _ _; rfl }⟩
      }, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | resetAll =>
    dsimp only [stepPackedCoupled]
    refine ⟨initPackedCoupledWorld_inOrderInv pol ram w.dev.cfg hinv.wf hinv.in_order,
      ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc

/-- Multi-step trace lifting of `stepPackedCoupled_preserves_inOrderInv` across any trace `tr`
    that uses `packedDrvDrainAllUsedInOrder` instead of single-entry `.drvConsumeUsed`. -/
@[oasis_helper] theorem runPackedCoupledTrace_preserves_inOrderInv
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (tr : List PackedCoupledAction)
    (hinv : PackedInOrderInv pol ram w)
    (htr : ∀ act ∈ tr, act ≠ .drvConsumeUsed) :
    PackedInOrderInv pol ram (runPackedCoupledTrace pol ram w tr).1 := by
  induction tr generalizing w with
  | nil => exact hinv
  | cons act rest ih =>
    have hstep := stepPackedCoupled_preserves_inOrderInv pol ram w act hinv
      (htr act List.mem_cons_self)
    unfold runPackedCoupledTrace
    cases hs : stepPackedCoupled pol ram w act with
    | mk w1 out1 =>
      rw [hs] at hstep
      exact ih w1 hstep.1 (fun a ha => htr a (List.mem_cons_of_mem _ ha))

/-- Exact single-batch evaluation & invariant step for `packedDrvConsumeUsedInOrder` (§2.8.8). -/
@[oasis_helper] theorem packedInOrder_consumeUsed_head_of_witness
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {wit : PackedInOrderWitness pol ram w}
    {batch0 : List PackedDrvActiveReq} {wb0 : Nat}
    {restBatches : List (List PackedDrvActiveReq × Nat)}
    (hinv : PackedInOrderInv pol ram w)
    (hcb : wit.completedBatches = (batch0, wb0) :: restBatches) :
    let batchSlots := (batch0.map PackedDrvActiveReq.slotCount).sum
    let bid0 := (batch0.getLast?.map PackedDrvActiveReq.bufferId).getD 0
    let drv1 : PackedDriverState := {
      w.drv with
      usedCursor      := w.drv.usedCursor.advance w.drv.cfg.size batchSlots
      usedSlotsInRing := w.drv.usedSlotsInRing - batchSlots
      activeReqs      := restBatches.flatMap Prod.fst ++ wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req)
    }
    let w1 : PackedCoupledWorld :=
      { w with drv := drv1, consumedSlots := w.consumedSlots + batchSlots }
    0 < batchSlots ∧
    batchSlots ≤ w.completedSlots - w.consumedSlots ∧
    packedDrvConsumeUsedInOrder w.ring w.drv = some (drv1, bid0, wb0, batch0) ∧
    PackedInOrderInv pol ram w1 ∧
    ∃ wit1 : PackedInOrderWitness pol ram w1, wit1.completedBatches = restBatches := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hcomp := wit.completed_ok
  rw [hcb] at hcomp
  rcases hcomp with ⟨init0, last0, hb0_eq, hcap0, hget0, hrest_ok⟩
  have hlast0_act : last0 ∈ w.drv.activeReqs := by
    rw [wit.active_fifo, hcb, hb0_eq]
    apply List.mem_append_left; apply List.mem_append_left; simp
  have ⟨hsc_l0, _, _⟩ := wit.reqs_valid last0 hlast0_act
  let batchSlots := (batch0.map PackedDrvActiveReq.slotCount).sum
  have hbs_pos : 0 < batchSlots := by
    dsimp only [batchSlots]
    rw [hb0_eq, List.map_append, List.sum_append, List.map_singleton, List.sum_cons, List.sum_nil]
    omega
  have hbs_le_pend : batchSlots ≤ w.completedSlots - w.consumedSlots := by
    have hsp := wit.comp_span
    rw [hcb] at hsp; unfold packedInOrderBatchSpan at hsp; simp at hsp
    dsimp only [batchSlots]; omega
  let restActive := restBatches.flatMap Prod.fst ++ wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req)
  have hact_split : w.drv.activeReqs = batch0 ++ restActive := by
    rw [wit.active_fifo, hcb]; simp [restActive, List.append_assoc]
  have hnd_split : (((init0 ++ [last0]) ++ restActive).map (fun r => r.bufferId)).Nodup := by
    rw [← hb0_eq, ← hact_split]; exact wit.active_nodup
  obtain ⟨hfind_idx, htake_idx, hdrop_idx⟩ :=
    findIdx?_key_eq (fun r => r.bufferId) init0 last0 restActive hnd_split
  rw [← hb0_eq, ← hact_split] at hfind_idx htake_idx hdrop_idx
  have hb0_len_idx : init0.length + 1 = batch0.length := by rw [hb0_eq]; simp
  rw [hb0_len_idx] at htake_idx hdrop_idx
  have ⟨_, _, _, hcons_desc⟩ := packedEncodeUsedFlags_bits_and_write
    last0.bufferId wb0 (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
    (wit.reqs_valid last0 hlast0_act).2.1
    (by have := (wit.reqs_valid last0 hlast0_act).2.2; omega)
  have hbs_le_used : batchSlots ≤ w.drv.usedSlotsInRing := by
    rw [hinv.drv_slots_eq]
    have hu := hinv.u_le_a; have ha := hinv.a_le_p; omega
  have hbid0_eq : (batch0.getLast?.map PackedDrvActiveReq.bufferId).getD 0 = last0.bufferId := by
    rw [hb0_eq, List.getLast?_concat]
    rfl
  have hcons : packedDrvConsumeUsedInOrder w.ring w.drv =
      some ({ w.drv with
              usedCursor      := w.drv.usedCursor.advance w.drv.cfg.size batchSlots
              usedSlotsInRing := w.drv.usedSlotsInRing - batchSlots
              activeReqs      := restActive },
            (batch0.getLast?.map PackedDrvActiveReq.bufferId).getD 0, wb0, batch0) := by
    rw [hbid0_eq]
    unfold packedDrvConsumeUsedInOrder
    have hg_f : (!w.drv.cfg.features.inOrder || w.drv.cfg.size == 0) = false := by
      rw [hinv.cfg_eq]; simp [hinv.in_order]; omega
    rw [ite_eq_right (by simp [hg_f]), hinv.drv_used_eq, packedPos_index hsz, hget0]
    dsimp only
    rw [hcons_desc]
    dsimp only
    rw [hfind_idx]
    dsimp only
    rw [hb0_len_idx, htake_idx, hdrop_idx]
    change (if (batchSlots > w.drv.usedSlotsInRing) then none else _) = _
    rw [ite_eq_right (by omega)]
  let wit1 : PackedInOrderWitness pol ram
      { w with
        drv := {
          w.drv with
          usedCursor      := w.drv.usedCursor.advance w.drv.cfg.size batchSlots
          usedSlotsInRing := w.drv.usedSlotsInRing - batchSlots
          activeReqs      := restActive }
        consumedSlots := w.consumedSlots + batchSlots } := {
    completedBatches := restBatches
    inFlightPairs    := wit.inFlightPairs
    unpopped         := wit.unpopped
    batches_nonempty := fun b hb => wit.batches_nonempty b (by rw [hcb]; exact List.mem_cons_of_mem _ hb)
    comp_span        := by
      dsimp only
      have hsp := wit.comp_span; rw [hcb] at hsp
      unfold packedInOrderBatchSpan at hsp ⊢; simp at hsp
      omega
    inflight_eq      := wit.inflight_eq
    inflight_span    := wit.inflight_span
    unpopped_span    := wit.unpopped_span
    inflight_match   := wit.inflight_match
    head_slots_ok    := wit.head_slots_ok
    active_fifo      := rfl
    active_nodup     := by
      dsimp only
      have hnd := wit.active_nodup
      rw [hact_split, List.map_append] at hnd
      exact (List.nodup_append.mp hnd).2.1
    reqs_valid       := by
      dsimp only; intro r hr
      exact wit.reqs_valid r (by rw [hact_split]; exact List.mem_append_right _ hr)
    completed_ok     := hrest_ok
    unpopped_ok      := wit.unpopped_ok
  }
  refine ⟨hbs_pos, hbs_le_pend, hcons, ?_, wit1, rfl⟩
  exact {
    in_order         := hinv.in_order
    cfg_eq           := hinv.cfg_eq
    wf               := hinv.wf
    ring_len         := hinv.ring_len
    no_fault         := hinv.no_fault
    drv_event_ok     := hinv.drv_event_ok
    dev_event_ok     := hinv.dev_event_ok
    c_le_u           := by dsimp only; have hc := hinv.c_le_u; omega
    u_le_a           := hinv.u_le_a
    a_le_p           := hinv.a_le_p
    p_le_cap         := by dsimp only; have hp := hinv.p_le_cap; omega
    drv_avail_eq     := hinv.drv_avail_eq
    dev_avail_eq     := hinv.dev_avail_eq
    dev_used_eq      := hinv.dev_used_eq
    drv_used_eq      := by
      dsimp only; rw [hinv.cfg_eq, hinv.drv_used_eq, packedPos_advance]
    drv_slots_eq     := by
      dsimp only; rw [hinv.drv_slots_eq]
      have hu := hinv.u_le_a; have ha := hinv.a_le_p; omega
    owned_slots_iff  := hinv.owned_slots_iff
    untouched_avail  := hinv.untouched_avail
    window_avail     := hinv.window_avail
    uncompleted_used := hinv.uncompleted_used
    witness          := ⟨wit1⟩
  }

/-- **Packed `VIRTIO_F_IN_ORDER` Polling Biconditional (§2.8.8, §2.8.22)**:
    In any `PackedInOrderInv` state (across arbitrary multi-lap wraparounds, non-power-of-two ring
    sizes, and unwritten skipped descriptors), `packedDrvConsumeUsedInOrder w.ring w.drv` returns
    `some` iff `w.consumedSlots < w.completedSlots`! -/
@[oasis_helper] theorem packedInOrder_consumeUsed_isSome_iff
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (hinv : PackedInOrderInv pol ram w) :
    (packedDrvConsumeUsedInOrder w.ring w.drv).isSome = true ↔
      w.consumedSlots < w.completedSlots := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  by_cases hlt : w.consumedSlots < w.completedSlots
  · constructor
    · intro _; exact hlt
    · intro _
      cases hcb : wit.completedBatches with
      | nil =>
        have hsp := wit.comp_span; rw [hcb] at hsp
        unfold packedInOrderBatchSpan at hsp; simp at hsp; omega
      | cons b0 restB =>
        rcases b0 with ⟨reqs0, wb0⟩
        obtain ⟨_, _, hcons, _, _⟩ := packedInOrder_consumeUsed_head_of_witness hinv hcb
        rw [hcons]; rfl
  · have hcu : w.completedSlots = w.consumedSlots := by have hc := hinv.c_le_u; omega
    constructor
    · intro hsome
      exfalso
      unfold packedDrvConsumeUsedInOrder at hsome
      have hg_f : (!w.drv.cfg.features.inOrder || w.drv.cfg.size == 0) = false := by
        rw [hinv.cfg_eq]; simp [hinv.in_order]; omega
      rw [ite_eq_right (by simp [hg_f]), hinv.drv_used_eq, packedPos_index hsz] at hsome
      by_cases hup : w.completedSlots < w.publishedSlots
      · have huncomp := hinv.uncompleted_used w.completedSlots (Nat.le_refl _) hup
        rw [hcu] at huncomp
        cases hd : w.ring.descRing[w.consumedSlots % w.dev.cfg.size]? with
        | none => rw [hd] at hsome; simp at hsome
        | some d =>
          rw [hd] at huncomp hsome
          dsimp only [Option.map] at huncomp
          injection huncomp with hused_b
          have ⟨_, _, _, hus_san⟩ := packedDrvIgnoreUsedNextFlag_preserves_status
            d (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
          unfold packedDrvConsumeUsedDesc at hsome
          dsimp only at hus_san hsome
          have hnot_used : packedDescIsUsed d (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter = false := by
            unfold packedDescIsUsed; rw [hused_b]
            cases (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter <;> simp
          rw [hus_san, hnot_used] at hsome; simp at hsome
      · have hup_eq : w.publishedSlots = w.consumedSlots := by
          have hu := hinv.u_le_a; have ha := hinv.a_le_p; omega
        obtain ⟨d, hd_get, hd_ab⟩ := hinv.availBit_at_published
        rw [hup_eq] at hd_get hd_ab
        rw [hd_get] at hsome; dsimp only at hsome
        have ⟨_, _, _, hus_san⟩ := packedDrvIgnoreUsedNextFlag_preserves_status
          d (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
        unfold packedDrvConsumeUsedDesc at hsome
        dsimp only at hus_san hsome
        have hnot_used : packedDescIsUsed d (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter = false := by
          unfold packedDescIsUsed; rw [hd_ab]
          cases (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter <;> simp
        rw [hus_san, hnot_used] at hsome; simp at hsome
    · intro hc; exact absurd hc hlt

/-- **Packed `VIRTIO_F_IN_ORDER` Multi-Batch Drain & Next-Lap Skipped-Descriptor Wrap Safety
    Theorem (§2.8.8, §2.8.1, §2.8.22)**:
    In any `PackedInOrderInv` state `w` and any `fuel ≥ w.completedSlots - w.consumedSlots`
    (in particular `fuel = w.drv.cfg.size`), `packedDrvDrainAllUsedInOrder fuel w.ring w.drv`:
    1. Returns the exact FIFO sequence of `(lastBufferId, writtenBytes, batchReqs)` matching `wit.completedBatches`,
    2. Synchronizes `drvFinal.usedCursor = w.dev.usedCursor` across all skipped descriptors,
    3. Leaves `packedDrvConsumeUsedInOrder w.ring drvFinal = none`,
    4. Restores **both** `PackedInOrderInv` and standard `PackedCoupledInv` at
       `consumedSlots = w.completedSlots`, and
    5. **Next-Lap Skipped-Descriptor Wrap Safety**: at the next publish position `P = w.publishedSlots`
       (including when `P = q + w.dev.cfg.size` wraps around one lap later onto a descriptor `q`
       that was **skipped unwritten** during a previous `VIRTIO_F_IN_ORDER` batch completion!),
       the descriptor `d` at `w.ring.descRing[P % size]` satisfies BOTH
       `d.isAvailable (packedPos size P).wrapCounter = false` AND
       `packedDescIsUsed d (packedPos size P).wrapCounter = false`! -/
@[oasis_helper] theorem packedInOrder_drainAllUsed_complete_and_next_lap_safe
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld} {fuel : Nat}
    (hinv : PackedInOrderInv pol ram w)
    (hfuel : w.completedSlots - w.consumedSlots ≤ fuel) :
    let (drvFinal, batches) := packedDrvDrainAllUsedInOrder fuel w.ring w.drv
    let wDrained : PackedCoupledWorld :=
      { w with drv := drvFinal, consumedSlots := w.completedSlots }
    (∀ wit : PackedInOrderWitness pol ram w,
      batches = wit.completedBatches.map (fun b =>
        ((b.1.getLast?.map PackedDrvActiveReq.bufferId).getD 0, b.2, b.1))) ∧
    drvFinal.usedCursor = w.dev.usedCursor ∧
    packedDrvConsumeUsedInOrder w.ring drvFinal = none ∧
    PackedInOrderInv pol ram wDrained ∧
    PackedCoupledInv pol ram wDrained ∧
    (∃ d, w.ring.descRing[w.publishedSlots % w.dev.cfg.size]? = some d ∧
      d.isAvailable (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter = false ∧
      packedDescIsUsed d (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter = false) := by
  have hbatches_eq : ∀ {fuel : Nat} {w : PackedCoupledWorld}
      (wit : PackedInOrderWitness pol ram w),
      PackedInOrderInv pol ram w →
      w.completedSlots - w.consumedSlots ≤ fuel →
      (packedDrvDrainAllUsedInOrder fuel w.ring w.drv).2 =
        wit.completedBatches.map (fun b =>
          ((b.1.getLast?.map PackedDrvActiveReq.bufferId).getD 0, b.2, b.1)) := by
    intro fuel0
    induction fuel0 with
    | zero =>
      intro w0 wit0 hinv0 hfuel0
      cases hcb : wit0.completedBatches with
      | nil => rfl
      | cons b0 rb =>
        have hne := wit0.batches_nonempty b0 (by rw [hcb]; simp)
        cases hb0 : b0.1 with
        | nil => exact absurd hb0 hne
        | cons r0 rs0 =>
          have hr0_act : r0 ∈ w0.drv.activeReqs := by
            rw [wit0.active_fifo, hcb]
            apply List.mem_append_left; apply List.mem_append_left; simp [hb0]
          have ⟨hsc0, _, _⟩ := wit0.reqs_valid r0 hr0_act
          have hsp := wit0.comp_span; rw [hcb] at hsp
          unfold packedInOrderBatchSpan at hsp
          simp only [List.map_cons, List.sum_cons, hb0] at hsp
          omega
    | succ fuel' ihb =>
      intro w0 wit0 hinv0 hfuel0
      unfold packedDrvDrainAllUsedInOrder
      cases hcb : wit0.completedBatches with
      | nil =>
        have hcu : w0.completedSlots = w0.consumedSlots := by
          have hsp := wit0.comp_span; rw [hcb] at hsp
          unfold packedInOrderBatchSpan at hsp; simp at hsp
          have hc := hinv0.c_le_u; omega
        have hnone : packedDrvConsumeUsedInOrder w0.ring w0.drv = none := by
          cases hc : packedDrvConsumeUsedInOrder w0.ring w0.drv with
          | none => rfl
          | some _ =>
            have hs : (packedDrvConsumeUsedInOrder w0.ring w0.drv).isSome = true := by simp [hc]
            have := (packedInOrder_consumeUsed_isSome_iff hinv0).mp hs
            omega
        rw [hnone]; rfl
      | cons b0 restB =>
        rcases b0 with ⟨reqs0, wb0⟩
        obtain ⟨hbs_pos, _, hcons, hinv1, wit1, hwit1_cb⟩ :=
          packedInOrder_consumeUsed_head_of_witness (wit := wit0) hinv0 hcb
        rw [hcons]; dsimp only
        have hih := ihb wit1 hinv1 (by dsimp only; omega)
        cases hd : packedDrvDrainAllUsedInOrder fuel' w0.ring
            { w0.drv with
              usedCursor := w0.drv.usedCursor.advance w0.drv.cfg.size (reqs0.map PackedDrvActiveReq.slotCount).sum
              usedSlotsInRing := w0.drv.usedSlotsInRing - (reqs0.map PackedDrvActiveReq.slotCount).sum
              activeReqs := restB.flatMap Prod.fst ++ wit0.inFlightPairs.map Prod.fst ++ wit0.unpopped.map (·.req) } with
        | mk drvF restOut =>
          rw [hd] at hih
          dsimp only at hih ⊢
          rw [hih, hwit1_cb, List.map_cons]
  have hdr : ∀ {fuel : Nat} {w : PackedCoupledWorld},
      PackedInOrderInv pol ram w →
      w.completedSlots - w.consumedSlots ≤ fuel →
      let (drvFinal, _) := packedDrvDrainAllUsedInOrder fuel w.ring w.drv
      let wDrained : PackedCoupledWorld :=
        { w with drv := drvFinal, consumedSlots := w.completedSlots }
      drvFinal.usedCursor = w.dev.usedCursor ∧
      packedDrvConsumeUsedInOrder w.ring drvFinal = none ∧
      PackedInOrderInv pol ram wDrained ∧
      PackedCoupledInv pol ram wDrained := by
    intro fuel0
    induction fuel0 with
    | zero =>
      intro w0 hinv0 hfuel0
      have hcu : w0.completedSlots = w0.consumedSlots := by have hc := hinv0.c_le_u; omega
      unfold packedDrvDrainAllUsedInOrder; dsimp only
      have hnone : packedDrvConsumeUsedInOrder w0.ring w0.drv = none := by
        cases hc : packedDrvConsumeUsedInOrder w0.ring w0.drv with
        | none => rfl
        | some _ =>
          have hs : (packedDrvConsumeUsedInOrder w0.ring w0.drv).isSome = true := by simp [hc]
          have := (packedInOrder_consumeUsed_isSome_iff hinv0).mp hs
          omega
      have hw_eq : ({ w0 with drv := w0.drv, consumedSlots := w0.completedSlots } : PackedCoupledWorld) = w0 := by
        cases w0; dsimp only at hcu ⊢; subst hcu; rfl
      refine ⟨by rw [hinv0.drv_used_eq, hinv0.dev_used_eq, hcu], hnone, ?_, ?_⟩
      · rw [hw_eq]; exact hinv0
      · rw [hw_eq]; exact packedInOrderInv_empty_to_coupledInv hinv0 hcu
    | succ fuel' ih =>
      intro w0 hinv0 hfuel0
      unfold packedDrvDrainAllUsedInOrder
      rcases hinv0.witness with ⟨wit0⟩
      cases hcb : wit0.completedBatches with
      | nil =>
        have hcu : w0.completedSlots = w0.consumedSlots := by
          have hsp := wit0.comp_span; rw [hcb] at hsp
          unfold packedInOrderBatchSpan at hsp; simp at hsp
          have hc := hinv0.c_le_u; omega
        have hnone : packedDrvConsumeUsedInOrder w0.ring w0.drv = none := by
          cases hc : packedDrvConsumeUsedInOrder w0.ring w0.drv with
          | none => rfl
          | some _ =>
            have hs : (packedDrvConsumeUsedInOrder w0.ring w0.drv).isSome = true := by simp [hc]
            have := (packedInOrder_consumeUsed_isSome_iff hinv0).mp hs
            omega
        rw [hnone]; dsimp only
        have hw_eq : ({ w0 with drv := w0.drv, consumedSlots := w0.completedSlots } : PackedCoupledWorld) = w0 := by
          cases w0; dsimp only at hcu ⊢; subst hcu; rfl
        refine ⟨by rw [hinv0.drv_used_eq, hinv0.dev_used_eq, hcu], hnone, ?_, ?_⟩
        · rw [hw_eq]; exact hinv0
        · rw [hw_eq]; exact packedInOrderInv_empty_to_coupledInv hinv0 hcu
      | cons b0 restB =>
        rcases b0 with ⟨reqs0, wb0⟩
        obtain ⟨hbs_pos, _, hcons, hinv1, _⟩ :=
          packedInOrder_consumeUsed_head_of_witness hinv0 hcb
        rw [hcons]; dsimp only
        have hih := ih hinv1 (by dsimp only; omega)
        dsimp only at hih
        cases hd : packedDrvDrainAllUsedInOrder fuel' w0.ring
            { w0.drv with
              usedCursor := w0.drv.usedCursor.advance w0.drv.cfg.size (reqs0.map PackedDrvActiveReq.slotCount).sum
              usedSlotsInRing := w0.drv.usedSlotsInRing - (reqs0.map PackedDrvActiveReq.slotCount).sum
              activeReqs := restB.flatMap Prod.fst ++ wit0.inFlightPairs.map Prod.fst ++ wit0.unpopped.map (·.req) } with
        | mk drvFinal restOut =>
          rw [hd] at hih
          exact hih
  have hmain := hdr hinv hfuel
  cases hd : packedDrvDrainAllUsedInOrder fuel w.ring w.drv with
  | mk drvFinal outBatches =>
    rw [hd] at hmain
    dsimp only at hmain ⊢
    rcases hmain with ⟨hcur, hnone, hinvIO, hinvStd⟩
    obtain ⟨d, hd_get, hd_ab⟩ := hinvIO.availBit_at_published
    refine ⟨fun wit => by have hb := hbatches_eq wit hinv hfuel; rw [hd] at hb; exact hb,
      hcur, hnone, hinvIO, hinvStd, d, hd_get, ?_, ?_⟩
    · unfold PackedDesc.isAvailable; rw [hd_ab]
      cases (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter <;> simp
    · unfold packedDescIsUsed; rw [hd_ab]
      cases (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter <;> simp

/-! ## 4. Packed §2.8.9 Multi-Buffer Requests (Deferred First-Descriptor Used-Flag Atomicity) -/

/-- Exact slot-index bounds and `Nodup` property of `packedBuildMultiBufferUsedList` (§2.8.9). -/
@[oasis_helper] theorem packedBuildMultiBufferUsedList_indices_and_nodup
    {size : Nat} (hsz : 0 < size) (cur : Nat)
    (pairs : List (PackedInFlightReq × Nat))
    (hpos : ∀ q ∈ pairs, 0 < q.1.slotCount)
    (hwin : (pairs.map (fun q => q.1.slotCount)).sum ≤ size) :
    (∀ p ∈ packedBuildMultiBufferUsedList size (packedPos size cur) pairs,
      ∃ offset < (pairs.map (fun q => q.1.slotCount)).sum, p.1 = (cur + offset) % size) ∧
    ((packedBuildMultiBufferUsedList size (packedPos size cur) pairs).map Prod.fst).Nodup := by
  induction pairs generalizing cur with
  | nil =>
    simp [packedBuildMultiBufferUsedList]
  | cons hd rest ih =>
    rcases hd with ⟨req0, wb0⟩
    have hsc0 : 0 < req0.slotCount := hpos (req0, wb0) List.mem_cons_self
    simp only [List.map_cons, List.sum_cons] at hwin
    have hih := ih (cur + req0.slotCount)
      (fun q hq => hpos q (List.mem_cons_of_mem _ hq)) (by omega)
    unfold packedBuildMultiBufferUsedList
    rw [packedPos_advance]
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hp with rfl | htail
      · exact ⟨0, by omega, by simp [packedPos_index hsz]⟩
      · obtain ⟨off', hoff', hp1⟩ := hih.1 p htail
        refine ⟨req0.slotCount + off', by omega, ?_⟩
        have hadd : cur + req0.slotCount + off' = cur + (req0.slotCount + off') := by omega
        rw [← hadd]; exact hp1
    · simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, hih.2⟩
      rintro ⟨p, hp_tail, hp_eq⟩
      obtain ⟨off', hoff', hp1⟩ := hih.1 p hp_tail
      rw [packedPos_index hsz] at hp_eq
      have hmod : (cur + req0.slotCount + off') % size = cur % size := hp1.symm.trans hp_eq
      exact mod_ne_of_lt_sub (a := cur) (b := cur + req0.slotCount + off')
        (by omega) (by omega) hmod.symm

/-- Sequential multi-step `.devCompleteHead` helper matching `PackedMultiBufferStep` / `packedMultiBufferWrites` (§2.8.9). -/
def runPackedCompleteHeadSeq (pol : QueuePolicy) (ram : RamLayout)
    (w : PackedCoupledWorld) : List Nat → PackedCoupledWorld
  | [] => w
  | wb :: rest =>
    let (w1, _) := stepPackedCoupled pol ram w (.devCompleteHead wb)
    runPackedCompleteHeadSeq pol ram w1 rest

@[oasis_helper] theorem runPackedCompleteHeadSeq_characterization
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (bytesWrittenList : List Nat)
    (hinv : PackedCoupledInv pol ram w)
    (hm_le : bytesWrittenList.length ≤ w.dev.inFlight.length)
    (hcaps : ∀ p ∈ (w.dev.inFlight.take bytesWrittenList.length).zip bytesWrittenList,
      p.2 ≤ p.1.writableCap) :
    let m := bytesWrittenList.length
    let pairs := (w.dev.inFlight.take m).zip bytesWrittenList
    let writes := packedBuildMultiBufferUsedList w.dev.cfg.size w.dev.usedCursor pairs
    let totalSlots := ((w.dev.inFlight.take m).map PackedInFlightReq.slotCount).sum
    let releasedSlots := packedChainSlots w.dev.cfg.size w.dev.usedCursor.index totalSlots
    let wSeq := runPackedCompleteHeadSeq pol ram w bytesWrittenList
    let (_, priorElems) := packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv
    let (drvFinal, allElems) := packedDrvDrainAllUsed wSeq.drv.cfg.size wSeq.ring wSeq.drv
    PackedCoupledInv pol ram wSeq ∧
    wSeq.ring = { w.ring with descRing := writeIndexedEntries w.ring.descRing writes } ∧
    wSeq.drv = w.drv ∧
    wSeq.dev = {
      w.dev with
      usedCursor          := w.dev.usedCursor.advance w.dev.cfg.size totalSlots
      completedSinceCheck := w.dev.completedSinceCheck + totalSlots
      inFlight            := w.dev.inFlight.drop m
      deviceOwnedSlots    := w.dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
    } ∧
    wSeq.completedSlots = w.completedSlots + totalSlots ∧
    wSeq.consumedSlots = w.consumedSlots ∧
    allElems = priorElems ++ pairs.map (fun p => (p.1.bufferId, p.2)) ∧
    drvFinal.usedCursor = wSeq.dev.usedCursor ∧
    packedDrvConsumeUsed wSeq.ring drvFinal = none := by
  induction bytesWrittenList generalizing w with
  | nil =>
    have hfuel0 : w.completedSlots - w.consumedSlots ≤ w.drv.cfg.size := by
      rw [hinv.cfg_eq]
      have hu := hinv.u_le_a; have ha := hinv.a_le_p; have hp := hinv.p_le_cap; omega
    have hdr0 := packedCoupled_drainAllUsed_drains_to_empty hinv hfuel0
    have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
    have hrel_nil : packedChainSlots w.dev.cfg.size w.dev.usedCursor.index 0 = [] := by
      unfold packedChainSlots; have hne : (w.dev.cfg.size == 0) = false := by simp; omega
      simp [hne]
    have hadv0 : w.dev.usedCursor.advance w.dev.cfg.size 0 = w.dev.usedCursor := by
      simp [PackedIndex.advance]
    have hsum0 : (([].map PackedInFlightReq.slotCount)).sum = 0 := rfl
    have hmap0 : ([].map (fun p : PackedInFlightReq × Nat => (p.1.bufferId, p.2))) = [] := rfl
    unfold runPackedCompleteHeadSeq
    dsimp only [List.length_nil, List.take_zero, List.zip_nil_left,
      List.drop_zero, packedBuildMultiBufferUsedList, writeIndexedEntries]
    rw [hsum0, Nat.add_zero, Nat.add_zero, hadv0, hrel_nil, hmap0, List.append_nil]
    have hf : w.dev.deviceOwnedSlots.filter (fun s => ![].contains s) = w.dev.deviceOwnedSlots := by simp
    rw [hf]
    cases hd0 : packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv with
    | mk drv0 elems0 =>
      rw [hd0] at hdr0
      dsimp only at hdr0 ⊢
      refine ⟨hinv, ?_, rfl, ?_, rfl, rfl, rfl, hdr0.2.1, hdr0.2.2.1⟩
      · cases w.ring; rfl
      · cases w.dev; rfl
  | cons wb0 rest ih =>
    have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
    cases hinF : w.dev.inFlight with
    | nil => rw [hinF] at hm_le; simp at hm_le
    | cons req0 restInF =>
      have hcap0 : wb0 ≤ req0.writableCap :=
        hcaps (req0, wb0) (by rw [hinF]; simp)
      have hmin0 : min wb0 req0.writableCap = wb0 := Nat.min_eq_left hcap0
      have hinF_nodup : ((req0 :: restInF).map (fun r => r.bufferId)).Nodup := by
        rcases hinv.witness with ⟨wit⟩
        have hall := wit.all_nodup
        simp only [List.map_append, List.map_map] at hall
        have hinF1 := (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1
        rw [← hinF, wit.inflight_eq, List.map_map]
        have hsub : wit.inFlightPairs.map (Function.comp (fun r => r.bufferId) Prod.snd) =
            wit.inFlightPairs.map (fun p => p.1.bufferId) := by
          apply List.map_congr_left
          intro p hp; simp [Function.comp, (wit.inflight_match p hp).1]
        rw [hsub]; exact hinF1
      have herase_req0 : (req0 :: restInF).erase req0 = restInF := by
        simp [List.erase_cons_head]
      -- Note `.devCompleteHead wb0` is identical to `.devCompleteById req0.bufferId wb0`!
      have hhead_eq_byId : stepPackedCoupled pol ram w (.devCompleteHead wb0) =
          stepPackedCoupled pol ram w (.devCompleteById req0.bufferId wb0) := by
        rcases hinv.witness with ⟨wit⟩
        have hmem_map : req0 ∈ wit.inFlightPairs.map Prod.snd := by
          rw [← wit.inflight_eq, hinF]; simp
        rcases List.mem_map.mp hmem_map with ⟨p0, hp0_mem, hp0_2⟩
        have hp0_act : p0.1 ∈ w.drv.activeReqs :=
          (wit.active_mem p0.1).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p0, hp0_mem, rfl⟩)))
        have hbw_u32 : wb0 < U32_MOD := by
          have hm := (wit.inflight_match p0 hp0_mem).2.2.2.2
          have h32 := (wit.reqs_valid p0.1 hp0_act).2.2
          rw [hp0_2] at hm; omega
        dsimp only [stepPackedCoupled]
        rw [hinF]
        dsimp only
        rw [hmin0]
        by_cases hio : w.dev.cfg.features.inOrder = true
        · rw [ite_eq_left hio]
          simp [hcap0, hbw_u32]
        · rw [ite_eq_right hio]
          have hf : (req0 :: restInF).find? (fun r => r.bufferId == req0.bufferId) = some req0 := by
            simp [List.find?]
          rw [hf]; simp [hcap0, hbw_u32]
      have hfifo1 := packedCoupled_completeById_fifo_consumption pol ram w req0 wb0 hinv
        (by rw [hinF]; simp) (fun _ => by rw [hinF]; rfl) hcap0
      -- Also extract exact `(w1.ring, w1.dev, w1.completedSlots)`
      rcases hinv.witness with ⟨wit⟩
      have hmem_map : req0 ∈ wit.inFlightPairs.map Prod.snd := by
        rw [← wit.inflight_eq, hinF]; simp
      rcases List.mem_map.mp hmem_map with ⟨p0, hp0_mem, hp0_2⟩
      have hp0_act : p0.1 ∈ w.drv.activeReqs :=
        (wit.active_mem p0.1).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p0, hp0_mem, rfl⟩)))
      have hbw_u32 : wb0 < U32_MOD := by
        have hm := (wit.inflight_match p0 hp0_mem).2.2.2.2
        have h32 := (wit.reqs_valid p0.1 hp0_act).2.2
        rw [hp0_2] at hm; omega
      have hsc_le_inF : req0.slotCount ≤ w.poppedSlots - w.completedSlots := by
        rw [← hp0_2, ← (wit.inflight_match p0 hp0_mem).2.1, ← wit.inflight_span]
        unfold packedInFlightSpan
        have hms : ∀ {xs : List (PackedDrvActiveReq × PackedInFlightReq)}, p0 ∈ xs →
            p0.1.slotCount ≤ (xs.map (fun p => p.1.slotCount)).sum := by
          intro xs hx; induction xs with
          | nil => cases hx
          | cons hd tl iht =>
            simp only [List.map_cons, List.sum_cons]
            rcases List.mem_cons.mp hx with rfl | htl
            · omega
            · have h := iht htl; omega
        exact hms hp0_mem
      let usedAt0 := w.dev.usedCursor
      let rel0 := packedChainSlots w.dev.cfg.size usedAt0.index req0.slotCount
      let ud0 : PackedDesc := {
        addr  := 0#64
        len   := BitVec.ofNat 32 wb0
        id    := BitVec.ofNat 16 req0.bufferId
        flags := packedEncodeUsedFlags (if wb0 > 0 then VIRTQ_DESC_F_WRITE else 0#16) usedAt0.wrapCounter
      }
      let ring1 : PackedSharedRing := { w.ring with descRing := w.ring.descRing.set usedAt0.index ud0 }
      let dev1 : PackedDevState := {
        w.dev with
        usedCursor          := usedAt0.advance w.dev.cfg.size req0.slotCount
        completedSinceCheck := w.dev.completedSinceCheck + req0.slotCount
        inFlight            := restInF
        deviceOwnedSlots    := w.dev.deviceOwnedSlots.filter (fun s => !rel0.contains s)
      }
      let w1 : PackedCoupledWorld := {
        w with ring := ring1, dev := dev1, completedSlots := w.completedSlots + req0.slotCount
      }
      have hw1_step : stepPackedCoupled pol ram w (.devCompleteHead wb0) =
          (w1, .devStep (.completed req0.bufferId wb0 usedAt0)) := by
        dsimp only [stepPackedCoupled]
        rw [hinF]; dsimp only; rw [hmin0]
        dsimp only [stepPackedDevice]
        unfold stepPackedQueue
        have hnr : (PackedQueueAction.completeUsed req0.bufferId wb0 != .resetQueue &&
            w.dev.needsReset) = false := by simp [hinv.no_fault.1]
        rw [ite_eq_right (by simp [hnr])]; dsimp only
        rw [hinF]
        have hf : (req0 :: restInF).find? (fun r => r.bufferId == req0.bufferId) = some req0 := by
          simp [List.find?]
        rw [hf]; dsimp only
        rw [ite_eq_right (by simp), ite_eq_right (by omega), ite_eq_right (by omega)]
        dsimp only [w1, ring1, dev1, usedAt0, rel0, ud0]
        rw [herase_req0]
      rw [← hhead_eq_byId, hw1_step] at hfifo1
      dsimp only at hfifo1
      rcases hfifo1 with ⟨hinv1, _, _, hel1, _, _⟩
      unfold runPackedCompleteHeadSeq
      rw [hw1_step]; dsimp only
      have hm_le1 : rest.length ≤ w1.dev.inFlight.length := by
        dsimp only [w1, dev1]; rw [hinF] at hm_le; simp at hm_le; omega
      have hcaps1 : ∀ p ∈ (w1.dev.inFlight.take rest.length).zip rest, p.2 ≤ p.1.writableCap := by
        intro p hp
        dsimp only [w1, dev1] at hp
        exact hcaps p (by rw [hinF]; simp [hp])
      have hih := ih w1 hinv1 hm_le1 hcaps1
      dsimp only [w1, dev1, ring1] at hih
      rcases hih with ⟨hinvF, hringF, hdrvF, hdevF, hcompF, hconsF, helF, hcurF, hnoneF⟩
      let wSeq := runPackedCompleteHeadSeq pol ram w1 rest
      change PackedCoupledInv pol ram wSeq at hinvF
      simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons,
        List.map_cons, List.sum_cons, List.drop_succ_cons]
      refine ⟨hinvF, ?_, hdrvF, ?_, by rw [hcompF]; omega, hconsF, ?_, hcurF, hnoneF⟩
      · rw [hringF]
        simp [packedBuildMultiBufferUsedList, writeIndexedEntries, ud0, usedAt0, PackedInFlightReq.bufferId]
      · rw [hdevF]
        dsimp only [usedAt0, rel0]
        have hadv_eq : (w.dev.usedCursor.advance w.dev.cfg.size req0.slotCount).advance w.dev.cfg.size
            ((restInF.take rest.length).map PackedInFlightReq.slotCount).sum =
            w.dev.usedCursor.advance w.dev.cfg.size
              (req0.slotCount + ((restInF.take rest.length).map PackedInFlightReq.slotCount).sum) :=
          (PackedIndex.advance_add _ _ _ _).symm
        have hcsc_eq : w.dev.completedSinceCheck + req0.slotCount +
            ((restInF.take rest.length).map PackedInFlightReq.slotCount).sum =
            w.dev.completedSinceCheck +
              (req0.slotCount + ((restInF.take rest.length).map PackedInFlightReq.slotCount).sum) := by omega
        -- Combine the two `deviceOwnedSlots.filter` passes into one `packedChainSlots` filter!
        let restSlots := ((restInF.take rest.length).map PackedInFlightReq.slotCount).sum
        have hfilt_eq :
            (w.dev.deviceOwnedSlots.filter
              (fun s => !(packedChainSlots w.dev.cfg.size w.dev.usedCursor.index req0.slotCount).contains s)).filter
              (fun s => !(packedChainSlots w.dev.cfg.size
                (w.dev.usedCursor.advance w.dev.cfg.size req0.slotCount).index restSlots).contains s) =
            w.dev.deviceOwnedSlots.filter
              (fun s => !(packedChainSlots w.dev.cfg.size w.dev.usedCursor.index (req0.slotCount + restSlots)).contains s) := by
          rw [List.filter_filter]
          apply List.filter_congr
          intro s _
          rw [hinv.dev_used_eq, packedPos_advance, packedPos_index hsz, packedPos_index hsz]
          apply Bool.eq_iff_iff.mpr
          simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not, mem_packedChainSlots_iff hsz, Nat.mod_add_mod]
          constructor
          · rintro ⟨h_rest, h_req0⟩ ⟨k, hk, rfl⟩
            by_cases hk0 : k < req0.slotCount
            · exact h_req0 ⟨k, hk0, rfl⟩
            · apply h_rest ⟨k - req0.slotCount, by omega, ?_⟩
              have hadd : w.completedSlots + req0.slotCount + (k - req0.slotCount) =
                  w.completedSlots + k := by omega
              rw [hadd]
          · intro hall
            refine ⟨fun ⟨k, hk, hmod⟩ => hall ⟨req0.slotCount + k, by omega, ?_⟩,
              fun ⟨k, hk, hmod⟩ => hall ⟨k, by omega, hmod⟩⟩
            have hadd : w.completedSlots + (req0.slotCount + k) =
                w.completedSlots + req0.slotCount + k := by omega
            rw [hadd]; exact hmod
        rw [hadv_eq, hcsc_eq, hfilt_eq]
      · cases hd0 : packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv with
        | mk drv0 prior0 =>
          cases hd1 : packedDrvDrainAllUsed w.drv.cfg.size ring1 w.drv with
          | mk drv1_d mid0 =>
            cases hdF : packedDrvDrainAllUsed wSeq.drv.cfg.size wSeq.ring wSeq.drv with
            | mk drvF all0 =>
              rw [hd0, hd1] at hel1
              rw [hd1, hdF] at helF
              dsimp only at hel1 helF ⊢
              rw [helF, hel1, List.append_assoc, List.singleton_append]

/-- Writing a duplicate-free list of `(slot, val)` updates into `tbl` yields the exact same
    table under any permutation `l₁.Perm l₂` (§2.8.12 descriptor-write reordering invariance). -/
@[oasis_helper] theorem writeIndexedEntries_perm_of_nodup {α : Type} {l₁ l₂ : List (Nat × α)}
    (hperm : l₁.Perm l₂) (hnd : (l₁.map Prod.fst).Nodup) :
    ∀ tbl : List α, writeIndexedEntries tbl l₁ = writeIndexedEntries tbl l₂ := by
  induction hperm with
  | nil => intro _; rfl
  | cons x _ ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    intro tbl
    rcases x with ⟨idx, v⟩
    exact ih hnd.2 (tbl.set idx v)
  | swap x y l =>
    intro tbl
    rcases x with ⟨ix, vx⟩
    rcases y with ⟨iy, vy⟩
    have hne : ix ≠ iy := by
      intro h
      simp [h] at hnd
    have hcomm : (tbl.set iy vy).set ix vx = (tbl.set ix vx).set iy vy := by
      apply List.ext_getElem?
      intro k
      simp only [List.getElem?_set, List.length_set]
      by_cases hx : ix = k <;> by_cases hy : iy = k <;> simp_all
    dsimp only [writeIndexedEntries]
    rw [hcomm]
  | trans hp₁ _ ih₁ ih₂ =>
    intro tbl
    have hnd₂ := ((hp₁.map Prod.fst).nodup_iff).mp hnd
    exact (ih₁ hnd tbl).trans (ih₂ hnd₂ tbl)

/-- **Packed §2.8.9 + §2.8.12 Multi-Buffer Request Atomicity, Arbitrary-Order Partial-Write
    Invisibility, & Reordering Invariance Theorem**:
    In any reachable `PackedCoupledInv` state `w`, suppose the Device combines `m ≥ 2` consecutive
    in-flight buffers (`m = bytesWrittenList.length ≤ w.dev.inFlight.length`) into a single
    multi-buffer completion (`packedMultiBufferWrites` / `PackedMultiBufferStep`):
    1. `packedMultiBufferWrites w.dev bytesWrittenList` succeeds (`some (headWrite, tailWrites, devFinal)`),
       and the canonical transition satisfies `PackedMultiBufferStep`.
    2. **Arbitrary-Subset / Arbitrary-Order Partial-Request Invisibility (§2.8.9 + §2.8.12)**:
       when no earlier completions are unconsumed (`w.completedSlots = w.consumedSlots`), for
       **every** partial or reordered subset `partialTail` of `tailWrites`
       (`∀ p ∈ partialTail, p ∈ tailWrites`) written into `w.ring.descRing` before buffer `0` is
       marked used, `packedDrvConsumeUsed { w.ring with descRing := writeIndexedEntries w.ring.descRing partialTail } w.drv = none`
       — the Driver **never** observes a partial multi-buffer request in the ring under any write
       reordering!
    3. **Universal Reordering Invariance & Atomic Full-Request Visibility (`PackedMultiBufferStep`,
       §2.8.9 + §2.8.12)**: for **every** `ringAfterTail` and `ringFinal` realizing
       `PackedMultiBufferStep w.ring w.dev bytesWrittenList ringAfterTail ringFinal devFinal`
       (across **all** permutations `tailPerm.Perm tailWrites`):
       - `(w.completedSlots = w.consumedSlots → packedDrvConsumeUsed ringAfterTail w.drv = none)`,
       - `(ringFinal, devFinal)` preserves `PackedCoupledInv` at `completedSlots = w.completedSlots + totalSlots`, and
       - `packedDrvDrainAllUsed` atomically consumes **all `m` buffers**
         `((w.dev.inFlight.take m).map (·.bufferId)).zip bytesWrittenList` in exact ring order
         and synchronizes `drvFinal.usedCursor = devFinal.usedCursor`! -/
@[oasis_helper] theorem packedMultiBuffer_tail_invisible_and_head_atomic
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (bytesWrittenList : List Nat)
    (hinv : PackedCoupledInv pol ram w)
    (hm_ge2 : 2 ≤ bytesWrittenList.length)
    (hm_le : bytesWrittenList.length ≤ w.dev.inFlight.length)
    (hcaps : ∀ p ∈ (w.dev.inFlight.take bytesWrittenList.length).zip bytesWrittenList,
      p.2 ≤ p.1.writableCap) :
    let m := bytesWrittenList.length
    let pairs := (w.dev.inFlight.take m).zip bytesWrittenList
    let totalSlots := ((w.dev.inFlight.take m).map PackedInFlightReq.slotCount).sum
    ∃ headWrite tailWrites devFinal,
      packedMultiBufferWrites w.dev bytesWrittenList = some (headWrite, tailWrites, devFinal) ∧
      PackedMultiBufferStep w.ring w.dev bytesWrittenList
        { w.ring with descRing := writeIndexedEntries w.ring.descRing tailWrites }
        { w.ring with descRing := writeIndexedEntries (writeIndexedEntries w.ring.descRing tailWrites) [headWrite] }
        devFinal ∧
      (∀ partialTail : List (Nat × PackedDesc),
        (∀ p ∈ partialTail, p ∈ tailWrites) →
        w.completedSlots = w.consumedSlots →
        packedDrvConsumeUsed { w.ring with descRing := writeIndexedEntries w.ring.descRing partialTail } w.drv = none) ∧
      (∀ ringAfterTail ringFinal,
        PackedMultiBufferStep w.ring w.dev bytesWrittenList ringAfterTail ringFinal devFinal →
        (w.completedSlots = w.consumedSlots → packedDrvConsumeUsed ringAfterTail w.drv = none) ∧
        PackedCoupledInv pol ram
          { w with ring := ringFinal, dev := devFinal, completedSlots := w.completedSlots + totalSlots } ∧
        (let (_, priorElems) := packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv
         let (drvFinal, allElems) := packedDrvDrainAllUsed w.drv.cfg.size ringFinal w.drv
         allElems = priorElems ++ pairs.map (fun p => (p.1.bufferId, p.2)) ∧
         drvFinal.usedCursor = devFinal.usedCursor ∧
         packedDrvConsumeUsed ringFinal drvFinal = none)) := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  let m := bytesWrittenList.length
  let pairs := (w.dev.inFlight.take m).zip bytesWrittenList
  have hpairs_inF : ∀ p ∈ pairs, p.1 ∈ w.dev.inFlight.take m := by
    have hmem_z : ∀ {α β : Type} {xs : List α} {ys : List β} {p : α × β},
        p ∈ xs.zip ys → p.1 ∈ xs := by
      intro α β xs ys p hp
      induction xs generalizing ys with
      | nil => simp at hp
      | cons x tl ihx =>
        cases ys with
        | nil => simp at hp
        | cons y tly =>
          rcases List.mem_cons.mp hp with rfl | htl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (ihx htl)
    exact fun _ hp => hmem_z hp
  have hpairs_pos_u32 : ∀ p ∈ pairs, 0 < p.1.slotCount ∧ p.2 < U32_MOD := by
    intro p hp
    have hinF_m : p.1 ∈ wit.inFlightPairs.map Prod.snd := by
      rw [← wit.inflight_eq]; exact List.mem_of_mem_take (hpairs_inF p hp)
    rcases List.mem_map.mp hinF_m with ⟨q, hq_mem, hq2⟩
    have hq_act : q.1 ∈ w.drv.activeReqs :=
      (wit.active_mem q.1).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q, hq_mem, rfl⟩)))
    obtain ⟨hsc_q, _, hcap_q⟩ := wit.reqs_valid q.1 hq_act
    have hm_q := wit.inflight_match q hq_mem
    have hcap_p := hcaps p hp
    refine ⟨by rw [← hq2, ← hm_q.2.1]; exact hsc_q, ?_⟩
    rw [hq2] at hm_q
    have hc_eq := hm_q.2.2.2.2
    omega
  have hany_f : (pairs.any (fun p => decide (p.2 > p.1.writableCap) || decide (p.2 ≥ U32_MOD))) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    rcases List.any_eq_true.mp hany with ⟨p, hp, hbad⟩
    have hc_p := hcaps p hp
    have hu_p := (hpairs_pos_u32 p hp).2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbad
    omega
  have hpairs_fst_eq : pairs.map Prod.fst = w.dev.inFlight.take m := by
    dsimp only [pairs]
    exact List.map_fst_zip (by rw [List.length_take, Nat.min_eq_left hm_le]; exact Nat.le_refl _)
  let totalSlots := ((w.dev.inFlight.take m).map PackedInFlightReq.slotCount).sum
  have htot_le_sz : totalSlots ≤ w.dev.cfg.size := by
    have hsub_sum : totalSlots ≤ (w.dev.inFlight.map PackedInFlightReq.slotCount).sum := by
      dsimp only [totalSlots]
      have hsp := List.take_append_drop m w.dev.inFlight
      conv => rhs; rw [← hsp, List.map_append, List.sum_append]
      omega
    have hinF_sum : (w.dev.inFlight.map PackedInFlightReq.slotCount).sum = w.poppedSlots - w.completedSlots := by
      rw [wit.inflight_eq, List.map_map]
      have hsub : wit.inFlightPairs.map (Function.comp PackedInFlightReq.slotCount Prod.snd) =
          wit.inFlightPairs.map (fun p => p.1.slotCount) := by
        apply List.map_congr_left
        intro p hp; simp [Function.comp, (wit.inflight_match p hp).2.1]
      rw [hsub]; exact wit.inflight_span
    have hc := hinv.c_le_u; have hu := hinv.u_le_a; have ha := hinv.a_le_p; have hp := hinv.p_le_cap
    omega
  have hpair_sum_eq : (pairs.map (fun q => q.1.slotCount)).sum = totalSlots := by
    have hmap : pairs.map (fun q => q.1.slotCount) = (pairs.map Prod.fst).map PackedInFlightReq.slotCount := by
      rw [List.map_map]; rfl
    rw [hmap, hpairs_fst_eq]
  have ⟨_, hwrites_nd⟩ := packedBuildMultiBufferUsedList_indices_and_nodup hsz w.completedSlots pairs
    (fun q hq => (hpairs_pos_u32 q hq).1) (by rw [hpair_sum_eq]; exact htot_le_sz)
  rw [← hinv.dev_used_eq] at hwrites_nd
  have hpairs_len : pairs.length = m := by
    dsimp only [pairs]
    rw [List.length_zip, List.length_take, Nat.min_eq_left hm_le, Nat.min_self]
  cases hps_list : pairs with
  | nil => rw [hps_list] at hpairs_len; simp at hpairs_len; omega
  | cons p0 restP =>
    cases hrestP : restP with
    | nil => rw [hps_list, hrestP] at hpairs_len; simp at hpairs_len; omega
    | cons p1 restP2 =>
      rcases p0 with ⟨req0, wb0⟩
      let allWrites := packedBuildMultiBufferUsedList w.dev.cfg.size w.dev.usedCursor pairs
      have hallW_eq : ∃ headWrite tailWrites,
          allWrites = headWrite :: tailWrites ∧
          headWrite.1 = w.dev.usedCursor.index ∧
          tailWrites ≠ [] := by
        dsimp only [allWrites]
        rw [hps_list, hrestP]
        unfold packedBuildMultiBufferUsedList
        exact ⟨_, _, rfl, rfl, List.cons_ne_nil _ _⟩
      rcases hallW_eq with ⟨headWrite, tailWrites, hallW, hhw_idx, htail_ne⟩
      let ringAfterTail₀ : PackedSharedRing := {
        w.ring with
        descRing := writeIndexedEntries w.ring.descRing tailWrites
      }
      let ringFinal₀ : PackedSharedRing := {
        ringAfterTail₀ with
        descRing := writeIndexedEntries ringAfterTail₀.descRing [headWrite]
      }
      let releasedSlots := packedChainSlots w.dev.cfg.size w.dev.usedCursor.index totalSlots
      let devFinal : PackedDevState := {
        w.dev with
        usedCursor          := w.dev.usedCursor.advance w.dev.cfg.size totalSlots
        completedSinceCheck := w.dev.completedSinceCheck + totalSlots
        inFlight            := w.dev.inFlight.drop m
        deviceOwnedSlots    := w.dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
      }
      have hmb_eq : packedMultiBufferWrites w.dev bytesWrittenList =
          some (headWrite, tailWrites, devFinal) := by
        unfold packedMultiBufferWrites
        have hg_f : (w.dev.needsReset || decide (bytesWrittenList.length < 2) ||
            decide (bytesWrittenList.length > w.dev.inFlight.length)) = false := by
          simp [hinv.no_fault.1]; omega
        rw [ite_eq_right (by simp [hg_f])]
        dsimp only
        have hany_f' : (((w.dev.inFlight.take bytesWrittenList.length).zip bytesWrittenList).any
            (fun p => decide (p.2 > p.1.writableCap) || decide (p.2 ≥ U32_MOD))) = false := hany_f
        rw [ite_eq_right (by simp [hany_f'])]
        have hallW' : packedBuildMultiBufferUsedList w.dev.cfg.size w.dev.usedCursor
            ((w.dev.inFlight.take bytesWrittenList.length).zip bytesWrittenList) =
            headWrite :: tailWrites := hallW
        rw [hallW']
      have hnd_hw : ((headWrite :: tailWrites).map Prod.fst).Nodup := by
        rw [← hallW]; exact hwrites_nd
      simp only [List.map_cons, List.nodup_cons] at hnd_hw
      have hpartial_invis : ∀ partialTail : List (Nat × PackedDesc),
          (∀ p ∈ partialTail, p ∈ tailWrites) →
          w.completedSlots = w.consumedSlots →
          packedDrvConsumeUsed { w.ring with descRing := writeIndexedEntries w.ring.descRing partialTail } w.drv = none := by
        intro partialTail hsub hcu
        have hnot_in_tail : w.drv.usedCursor.index ∉ tailWrites.map Prod.fst := by
          rw [hinv.drv_used_eq, ← hcu, ← hinv.dev_used_eq, ← hhw_idx]
          exact hnd_hw.1
        have hnot_in_partial : w.drv.usedCursor.index ∉ partialTail.map Prod.fst := by
          rintro hmem
          rcases List.mem_map.mp hmem with ⟨p, hp, hp_idx⟩
          exact hnot_in_tail (List.mem_map.mpr ⟨p, hsub p hp, hp_idx⟩)
        have hsame_head : (writeIndexedEntries w.ring.descRing partialTail)[w.drv.usedCursor.index]? =
            w.ring.descRing[w.drv.usedCursor.index]? :=
          writeIndexedEntries_getElem?_not_mem w.ring.descRing partialTail _ hnot_in_partial
        have hnone_orig : packedDrvConsumeUsed w.ring w.drv = none := by
          cases hc : packedDrvConsumeUsed w.ring w.drv with
          | none => rfl
          | some _ =>
            have hs : (packedDrvConsumeUsed w.ring w.drv).isSome = true := by simp [hc]
            have := (packedCoupled_consumeUsed_isSome_iff hinv).mp hs
            omega
        unfold packedDrvConsumeUsed at hnone_orig ⊢
        dsimp only
        rw [hsame_head]
        exact hnone_orig
      have hstep₀ : PackedMultiBufferStep w.ring w.dev bytesWrittenList ringAfterTail₀ ringFinal₀ devFinal :=
        ⟨headWrite, tailWrites, tailWrites, hmb_eq, List.Perm.refl _, rfl, rfl⟩
      refine ⟨headWrite, tailWrites, devFinal, hmb_eq, hstep₀, hpartial_invis, ?_⟩
      intro ringAfterTail ringFinal hstep
      rcases hstep with ⟨hw', tw', tailPerm, hmb', hperm, hrat_eq, hrf_eq⟩
      rw [hmb_eq] at hmb'
      injection hmb' with htuple
      rcases Prod.mk.inj htuple with ⟨rfl, htuple2⟩
      rcases Prod.mk.inj htuple2 with ⟨rfl, _⟩
      have hperm_desc : writeIndexedEntries w.ring.descRing tailPerm =
          writeIndexedEntries w.ring.descRing tailWrites :=
        writeIndexedEntries_perm_of_nodup hperm (((hperm.map Prod.fst).nodup_iff).mpr hnd_hw.2) w.ring.descRing
      have hrat_eq₀ : ringAfterTail = ringAfterTail₀ := by
        rw [hrat_eq, hperm_desc]
      have hrf_eq₀ : ringFinal = ringFinal₀ := by
        rw [hrf_eq, hrat_eq₀]
      rw [hrat_eq₀, hrf_eq₀]
      refine ⟨hpartial_invis tailWrites (fun _ hp => hp), ?_⟩
      -- Sequential Equivalence (`ringFinal₀ = wSeq.ring`, `devFinal = wSeq.dev`) & Full Drain!
      have hseq := runPackedCompleteHeadSeq_characterization pol ram w bytesWrittenList
        hinv hm_le hcaps
      dsimp only at hseq
      rcases hseq with ⟨hinvSeq, hringSeq, hdrvSeq, hdevSeq, hcompSeq, hconsSeq, helSeq, hcurSeq, hnoneSeq⟩
      have hringFinal_eq : ringFinal₀ = (runPackedCompleteHeadSeq pol ram w bytesWrittenList).ring := by
        rw [hringSeq]
        dsimp only [ringFinal₀, ringAfterTail₀]
        congr 1
        have htw_eq : writeIndexedEntries (writeIndexedEntries w.ring.descRing tailWrites) [headWrite] =
            packedDrvWriteTailThenHead w.ring.descRing (headWrite :: tailWrites) := by
          cases htw : tailWrites with
          | nil => exact absurd htw htail_ne
          | cons tw0 twRest =>
            rcases headWrite with ⟨i0, d0⟩
            rfl
        rw [htw_eq, ← hallW]
        exact packedDrvWriteTailThenHead_eq_writeIndexedEntries w.ring.descRing allWrites hwrites_nd
      have hworld_eq : ({ w with ring := ringFinal₀, dev := devFinal, completedSlots := w.completedSlots + totalSlots } : PackedCoupledWorld) =
          runPackedCompleteHeadSeq pol ram w bytesWrittenList := by
        cases hws : runPackedCompleteHeadSeq pol ram w bytesWrittenList
        rw [hws] at hringFinal_eq hdrvSeq hdevSeq hcompSeq hconsSeq
        dsimp only at hringFinal_eq hdrvSeq hdevSeq hcompSeq hconsSeq
        have hpub_pop : ∀ (wA : PackedCoupledWorld) (bs : List Nat),
            (runPackedCompleteHeadSeq pol ram wA bs).publishedSlots = wA.publishedSlots ∧
            (runPackedCompleteHeadSeq pol ram wA bs).poppedSlots = wA.poppedSlots := by
          intro wA bs; induction bs generalizing wA with
          | nil => exact ⟨rfl, rfl⟩
          | cons b bs' ihb =>
            unfold runPackedCompleteHeadSeq
            have h1 : (stepPackedCoupled pol ram wA (.devCompleteHead b)).1.publishedSlots = wA.publishedSlots ∧
                (stepPackedCoupled pol ram wA (.devCompleteHead b)).1.poppedSlots = wA.poppedSlots := by
              dsimp only [stepPackedCoupled]
              cases wA.dev.inFlight <;> exact ⟨rfl, rfl⟩
            cases hs : stepPackedCoupled pol ram wA (.devCompleteHead b) with
            | mk wB _ =>
              rw [hs] at h1; dsimp only at h1 ⊢
              exact ⟨(ihb wB).1.trans h1.1, (ihb wB).2.trans h1.2⟩
        obtain ⟨hpubS, hpopS⟩ := hpub_pop w bytesWrittenList
        rw [hws] at hpubS hpopS
        dsimp only at hpubS hpopS
        subst hringFinal_eq; subst hdrvSeq; subst hdevSeq; subst hcompSeq; subst hconsSeq
        subst hpubS; subst hpopS; rfl
      refine ⟨by rw [hworld_eq]; exact hinvSeq, ?_⟩
      have hdevFinal_eq : devFinal = (runPackedCompleteHeadSeq pol ram w bytesWrittenList).dev :=
        hdevSeq.symm
      rw [hdrvSeq] at helSeq hcurSeq hnoneSeq
      rw [hringFinal_eq, hdevFinal_eq]
      cases hd0 : packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv with
      | mk drv0 prior0 =>
        cases hdF : packedDrvDrainAllUsed w.drv.cfg.size
            (runPackedCompleteHeadSeq pol ram w bytesWrittenList).ring w.drv with
        | mk drvF all0 =>
          rw [hd0] at helSeq
          rw [hdF] at helSeq hcurSeq hnoneSeq
          dsimp only at helSeq hcurSeq hnoneSeq ⊢
          exact ⟨helSeq, hcurSeq, hnoneSeq⟩

/-! ## 5. End-to-End `GuestByteMem` Scatter-Gather Payload Fidelity, `T3` Framing Independence, & Packed §2.8.14 Byte Coupling -/

/-- Writing `vals` along duplicate-free addresses `addrs` (`vals.length ≤ addrs.length`) and reading
    back along `addrs` yields `vals` as its exact `vals.length`-byte prefix. -/
@[oasis_helper] theorem writeBytes_read_prefix_of_nodup
    (mem : GuestByteMem) (addrs : List Nat) (vals : List UInt8)
    (hnd : addrs.Nodup) (hle : vals.length ≤ addrs.length) :
    (addrs.map (writeBytes mem addrs vals)).take vals.length = vals := by
  induction addrs generalizing mem vals with
  | nil =>
    cases vals with
    | nil => rfl
    | cons _ _ => simp at hle
  | cons a as ih =>
    cases vals with
    | nil => simp
    | cons v vs =>
      simp only [List.nodup_cons] at hnd
      simp only [List.length_cons] at hle
      simp only [writeBytes, List.map_cons, List.length_cons, List.take_succ_cons]
      have hhead : writeBytes (writeByte mem a v) as vs a = v := by
        rw [writeBytes_frame _ _ _ _ hnd.1]
        simp [writeByte]
      rw [hhead, ih (writeByte mem a v) vs hnd.2 (by omega)]

/-- Every individual `GuestRange` flattens to a duplicate-free sequence of byte addresses. -/
@[oasis_helper] theorem GuestRange.flat_nodup (r : GuestRange) : r.flat.Nodup := by
  unfold GuestRange.flat
  have hinj : ∀ x ∈ List.range r.len, ∀ y ∈ List.range r.len, r.addr + x = r.addr + y → x = y := by
    intro x _ y _ heq; omega
  have haux : ∀ (xs : List Nat), xs.Nodup →
      (∀ x ∈ xs, ∀ y ∈ xs, r.addr + x = r.addr + y → x = y) →
      (xs.map (fun i => r.addr + i)).Nodup := by
    intro xs hnd hi
    induction xs with
    | nil => exact List.nodup_nil
    | cons a tl iht =>
      simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
      refine ⟨?_, iht hnd.2 (fun x hx y hy => hi x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
      rintro ⟨b, hb, hba⟩
      have hab : a = b := hi a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hba.symm
      subst hab; exact hnd.1 hb
  exact haux (List.range r.len) List.nodup_range hinj

/-- Any pairwise `GuestRange.disjoint` scatter-gather range list flattens to a duplicate-free
    sequence of byte addresses (`(flatRanges rs).Nodup`). -/
@[oasis_helper] theorem flatRanges_nodup_of_pairwise_disjoint {rs : List GuestRange}
    (hpw : rs.Pairwise GuestRange.disjoint) : (flatRanges rs).Nodup := by
  induction rs with
  | nil => simp [flatRanges_nil]
  | cons r rest ih =>
    simp only [List.pairwise_cons] at hpw
    rw [flatRanges_cons, List.nodup_append]
    refine ⟨GuestRange.flat_nodup r, ih hpw.2, ?_⟩
    intro a har b hbrest hab
    subst hab
    have hdisj := (T2_pairwise_disjoint_iff_flatRanges_disjoint [r] rest).mp
      (fun x hx y hy => by simp only [List.mem_singleton] at hx; subst hx; exact hpw.1 y hy)
    exact hdisj a (by simp [flatRanges_cons, flatRanges_nil, har]) hbrest

/-- Total byte length across `rs` equals `(rs.map GuestRange.len).sum`. -/
@[oasis_helper] theorem totalRangeBytes_eq_sum_len (rs : List GuestRange) :
    totalRangeBytes rs = (rs.map GuestRange.len).sum := by
  induction rs with
  | nil => rfl
  | cons r rest ih =>
    unfold totalRangeBytes at ih ⊢
    simp [ih]

/-- **Scatter-Gather Payload Round-Trip & `FramingEquiv` (`T3`) Representation Independence (§2.7.4.1)**:
    Writing `payload` (`payload.length ≤ totalRangeBytes rs`) along `flatRanges rs` for any pairwise
    disjoint scatter-gather list `rs` yields `payload` as the exact `payload.length`-byte prefix of
    `readByteStream` — both under `rs` and under **any** re-segmented framing `altRs` satisfying
    `FramingEquiv altRs rs`. -/
@[oasis_helper] theorem readByteStream_writeBytes_exact_and_framingIndependent
    (mem : GuestByteMem) {rs altRs : List GuestRange} (payload : List UInt8)
    (hpw : rs.Pairwise GuestRange.disjoint)
    (hlen : payload.length ≤ totalRangeBytes rs)
    (hframe : FramingEquiv altRs rs) :
    let mem' := writeBytes mem (flatRanges rs) payload
    (readByteStream mem' rs).take payload.length = payload ∧
    (readByteStream mem' altRs).take payload.length = payload ∧
    readByteStream (writeBytes mem (flatRanges altRs) payload) altRs =
      readByteStream mem' rs := by
  have hnd := flatRanges_nodup_of_pairwise_disjoint hpw
  have hlen_flat : payload.length ≤ (flatRanges rs).length := by
    rw [flatRanges_length]; exact hlen
  have hexact : (readByteStream (writeBytes mem (flatRanges rs) payload) rs).take payload.length = payload := by
    unfold readByteStream
    exact writeBytes_read_prefix_of_nodup mem (flatRanges rs) payload hnd hlen_flat
  refine ⟨hexact, ?_, ?_⟩
  · have hfi := readByteStream_take_framingIndependent payload.length altRs rs
      (writeBytes mem (flatRanges rs) payload) hframe
    dsimp only at hfi
    rw [hfi]
    exact hexact
  · unfold FramingEquiv at hframe
    unfold readByteStream
    rw [hframe]

/-- Contiguous span writes (`writeSpan mem base vals`) leave `readByteStream mem rs` completely
    unchanged whenever `⟨base, vals.length⟩` is disjoint from every segment in `rs`. -/
@[oasis_helper] theorem writeSpan_preserves_readByteStream_disjoint
    (mem : GuestByteMem) (base : Nat) (vals : List UInt8) (rs : List GuestRange)
    (hdisj : ∀ r ∈ rs, GuestRange.disjoint ⟨base, vals.length⟩ r) :
    readByteStream (writeSpan mem base vals) rs = readByteStream mem rs := by
  unfold readByteStream
  apply List.map_congr_left
  intro a ha
  rw [mem_flatRanges_iff] at ha
  rcases ha with ⟨r, hr, ha_r⟩
  rw [GuestRange.mem_flat_iff] at ha_r
  have hd := hdisj r hr
  unfold writeSpan
  have hout : ¬ (base ≤ a ∧ a < base + vals.length) := by
    intro hin
    exact GuestRange.disjoint_not_both_contain hd hin ha_r
  simp [hout]

/-- **Multi-Step Coupled Split Trace In-Flight Non-Interference & Capacity Exactness (`AMB-07`)**:
    Under `pol.forbidBufferRingAliasing = true` and `pol.forbidBufferSelfAliasing = true`
    (in particular `QueuePolicy.oasisStrict`), across **every** finite trace `tr` from
    `initSplitCoupledWorld cfg`, every in-flight request `ireq ∈ w.dev.inFlight` satisfies
    `SplitReqNonInterfering w.dev.cfg ireq` AND `ireq.writableCap = totalRangeBytes ireq.writable`. -/
@[oasis_helper] theorem runSplitCoupledTrace_inFlight_nonInterfering_and_cap
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    (hring : pol.forbidBufferRingAliasing = true)
    (hself : pol.forbidBufferSelfAliasing = true)
    (tr : List SplitCoupledAction) :
    let w := (runSplitCoupledTrace pol ram (initSplitCoupledWorld cfg) tr).1
    w.dev.cfg = cfg ∧
    ∀ ireq ∈ w.dev.inFlight,
      SplitReqNonInterfering w.dev.cfg ireq ∧
      ireq.writableCap = totalRangeBytes ireq.writable := by
  have hsq_cap : ∀ {st st' : SplitDevState} {act : SplitQueueAction} {out : SplitStepOutcome},
      (∀ r ∈ st.inFlight, SplitReqNonInterfering st.cfg r ∧ r.writableCap = totalRangeBytes r.writable) →
      stepSplitQueue pol ram st act = (st', out) →
      st'.cfg = st.cfg ∧
      ∀ r ∈ st'.inFlight, SplitReqNonInterfering st'.cfg r ∧ r.writableCap = totalRangeBytes r.writable := by
    intro st st' act out hst hstep
    have ⟨hcfg, hnonint'⟩ := stepSplitQueue_preserves_nonInterfering hring hself (fun r hr => (hst r hr).1) hstep
    refine ⟨hcfg, fun r hr => ⟨hnonint' r hr, ?_⟩⟩
    have hrel := (stepSplitQueue_iff_rel pol ram st act st' out).mp hstep
    cases hrel with
    | reset => simp [initSplitDevState] at hr
    | @popAvail_ok _ _ _ _ vc _ _ _ _ _ _ _ _ _ _ =>
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with hold | rfl
      · exact (hst r hold).2
      · exact (totalRangeBytes_eq_sum_len vc.writable).symm
    | completeUsed_ok => exact (hst r (mem_of_mem_erase hr)).2
    | _ => exact (hst r hr).2
  have hsdev : ∀ (ring : SplitSharedRing) (st : SplitDevState) (act : SplitDeviceAction),
      (∀ r ∈ st.inFlight, SplitReqNonInterfering st.cfg r ∧ r.writableCap = totalRangeBytes r.writable) →
      (stepSplitDevice pol ram ring st act).2.1.cfg = st.cfg ∧
      ∀ r ∈ (stepSplitDevice pol ram ring st act).2.1.inFlight,
        SplitReqNonInterfering (stepSplitDevice pol ram ring st act).2.1.cfg r ∧
        r.writableCap = totalRangeBytes r.writable := by
    intro ring st act hst
    cases act with
    | kick =>
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
      cases hq : stepSplitQueue pol ram st (.kick ring.availIdx) with
      | mk st' out => exact hsq_cap hst hq
    | popAvail =>
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
      split
      · cases hq : stepSplitQueue pol ram st _ with
        | mk st' out => exact hsq_cap hst hq
      · cases hq : stepSplitQueue pol ram st _ with
        | mk st' out => exact hsq_cap hst hq
    | completeUsed headIdx bw =>
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
      cases hq : stepSplitQueue pol ram st (.completeUsed headIdx bw) with
      | mk st' out =>
        have h := hsq_cap hst hq
        cases out <;> exact h
    | checkUsedNotify =>
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
      cases hq : stepSplitQueue pol ram st (.checkUsedNotify ring.availFlags ring.usedEvent) with
      | mk st' out => exact hsq_cap hst hq
    | updateAvailEvent uf ae =>
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
      cases hq : stepSplitQueue pol ram st (.updateAvailEvent uf ae) with
      | mk st' out =>
        have h := hsq_cap hst hq
        cases out <;> exact h
  have hstep_w : ∀ (w0 : SplitCoupledWorld) (act : SplitCoupledAction),
      (∀ r ∈ w0.dev.inFlight, SplitReqNonInterfering w0.dev.cfg r ∧ r.writableCap = totalRangeBytes r.writable) →
      (stepSplitCoupled pol ram w0 act).1.dev.cfg = w0.dev.cfg ∧
      ∀ r ∈ (stepSplitCoupled pol ram w0 act).1.dev.inFlight,
        SplitReqNonInterfering (stepSplitCoupled pol ram w0 act).1.dev.cfg r ∧
        r.writableCap = totalRangeBytes r.writable := by
    intro w0 act hw0
    cases act with
    | drvPublishDirect rd wr =>
      dsimp only [stepSplitCoupled]
      cases splitDrvPublishDirectBuffer pol ram w0.ring w0.drv rd wr <;> exact ⟨rfl, hw0⟩
    | drvPublishIndirect ia rd wr =>
      dsimp only [stepSplitCoupled]
      cases splitDrvPublishIndirect pol ram w0.ring w0.drv ia rd wr <;> exact ⟨rfl, hw0⟩
    | drvCheckAndKick f =>
      dsimp only [stepSplitCoupled]
      cases hkick : (splitDrvCheckAvailNotify w0.ring w0.drv).2 || f
      · rw [ite_eq_right (by simp)]; exact ⟨rfl, hw0⟩
      · rw [ite_eq_left rfl]; exact hsdev w0.ring w0.dev .kick hw0
    | drvReceiveUsedNotify => exact ⟨rfl, hw0⟩
    | drvConsumeUsed =>
      dsimp only [stepSplitCoupled]
      cases splitDrvConsumeUsed w0.ring w0.drv <;> exact ⟨rfl, hw0⟩
    | drvSetUsedNotifyHints af ue =>
      dsimp only [stepSplitCoupled]
      cases splitDrvSetUsedNotifyHints w0.ring w0.drv af ue <;> exact ⟨rfl, hw0⟩
    | devPopAvail =>
      dsimp only [stepSplitCoupled]
      have h := hsdev w0.ring w0.dev .popAvail hw0
      cases (stepSplitDevice pol ram w0.ring w0.dev .popAvail).2.2 <;> exact h
    | devCompleteHead bw =>
      dsimp only [stepSplitCoupled]
      cases w0.dev.inFlight with
      | nil => exact ⟨rfl, hw0⟩
      | cons req0 _ =>
        dsimp only
        have h := hsdev w0.ring w0.dev (.completeUsed req0.headIdx (min bw req0.writableCap)) hw0
        cases (stepSplitDevice pol ram w0.ring w0.dev (.completeUsed req0.headIdx (min bw req0.writableCap))).2.2 <;> exact h
    | devCompleteById hid bw =>
      dsimp only [stepSplitCoupled]
      split
      · cases w0.dev.inFlight with
        | nil => exact ⟨rfl, hw0⟩
        | cons req0 _ =>
          dsimp only
          split
          · have h := hsdev w0.ring w0.dev (.completeUsed hid bw) hw0
            cases (stepSplitDevice pol ram w0.ring w0.dev (.completeUsed hid bw)).2.2 <;> exact h
          · exact ⟨rfl, hw0⟩
      · cases w0.dev.inFlight.find? _ with
        | none => exact ⟨rfl, hw0⟩
        | some _ =>
          dsimp only
          split
          · have h := hsdev w0.ring w0.dev (.completeUsed hid bw) hw0
            cases (stepSplitDevice pol ram w0.ring w0.dev (.completeUsed hid bw)).2.2 <;> exact h
          · exact ⟨rfl, hw0⟩
    | devCheckUsedNotify =>
      dsimp only [stepSplitCoupled]
      exact hsdev w0.ring w0.dev .checkUsedNotify hw0
    | devUpdateAvailEvent uf ae =>
      dsimp only [stepSplitCoupled]
      split
      · exact ⟨rfl, hw0⟩
      · exact hsdev w0.ring w0.dev (.updateAvailEvent uf ae) hw0
    | resetAll =>
      dsimp only [stepSplitCoupled, initSplitCoupledWorld, initSplitDevState]
      exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  have htr : ∀ (w0 : SplitCoupledWorld),
      (∀ r ∈ w0.dev.inFlight, SplitReqNonInterfering w0.dev.cfg r ∧ r.writableCap = totalRangeBytes r.writable) →
      (runSplitCoupledTrace pol ram w0 tr).1.dev.cfg = w0.dev.cfg ∧
      ∀ r ∈ (runSplitCoupledTrace pol ram w0 tr).1.dev.inFlight,
        SplitReqNonInterfering (runSplitCoupledTrace pol ram w0 tr).1.dev.cfg r ∧
        r.writableCap = totalRangeBytes r.writable := by
    induction tr with
    | nil => intro w0 hw0; exact ⟨rfl, hw0⟩
    | cons act rest ih =>
      intro w0 hw0
      have h1 := hstep_w w0 act hw0
      unfold runSplitCoupledTrace
      cases hs : stepSplitCoupled pol ram w0 act with
      | mk w1 out1 =>
        rw [hs] at h1
        dsimp only
        have h2 := ih w1 h1.2
        cases hr : runSplitCoupledTrace pol ram w1 rest with
        | mk wF outs =>
          rw [hr] at h2
          dsimp only at h2 ⊢
          exact ⟨h2.1.trans h1.1, h2.2⟩
  exact htr (initSplitCoupledWorld cfg) (fun _ h => False.elim (List.not_mem_nil h))

/-- **Multi-Step Coupled Packed Trace In-Flight Non-Interference & Capacity Exactness (`AMB-07`)**:
    Under `pol.forbidBufferRingAliasing = true` and `pol.forbidBufferSelfAliasing = true`
    (in particular `QueuePolicy.oasisStrict`), across **every** finite trace `tr` from
    `initPackedCoupledWorld cfg`, every in-flight request `ireq ∈ w.dev.inFlight` satisfies
    `PackedReqNonInterfering w.dev.cfg ireq` AND `ireq.writableCap = totalRangeBytes ireq.writable`. -/
@[oasis_helper] theorem runPackedCoupledTrace_inFlight_nonInterfering_and_cap
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    (hring : pol.forbidBufferRingAliasing = true)
    (hself : pol.forbidBufferSelfAliasing = true)
    (tr : List PackedCoupledAction) :
    let w := (runPackedCoupledTrace pol ram (initPackedCoupledWorld cfg) tr).1
    w.dev.cfg = cfg ∧
    ∀ ireq ∈ w.dev.inFlight,
      PackedReqNonInterfering w.dev.cfg ireq ∧
      ireq.writableCap = totalRangeBytes ireq.writable := by
  have hpq_cap : ∀ {st st' : PackedDevState} {act : PackedQueueAction} {out : PackedStepOutcome},
      (∀ r ∈ st.inFlight, PackedReqNonInterfering st.cfg r ∧ r.writableCap = totalRangeBytes r.writable) →
      stepPackedQueue pol ram st act = (st', out) →
      st'.cfg = st.cfg ∧
      ∀ r ∈ st'.inFlight, PackedReqNonInterfering st'.cfg r ∧ r.writableCap = totalRangeBytes r.writable := by
    intro st st' act out hst hstep
    have ⟨hcfg, hnonint'⟩ := stepPackedQueue_preserves_nonInterfering hring hself (fun r hr => (hst r hr).1) hstep
    refine ⟨hcfg, fun r hr => ⟨hnonint' r hr, ?_⟩⟩
    have hrel := (stepPackedQueue_iff_rel pol ram st act st' out).mp hstep
    cases hrel with
    | reset => simp [initPackedDevState] at hr
    | @popAvail_ok _ _ vc _ _ _ _ _ _ _ _ =>
      rw [List.mem_append, List.mem_singleton] at hr
      rcases hr with hold | rfl
      · exact (hst r hold).2
      · exact (totalRangeBytes_eq_sum_len vc.writable).symm
    | completeUsed_ok => exact (hst r (mem_of_mem_erase hr)).2
    | _ => exact (hst r hr).2
  have hpdev : ∀ (ring : PackedSharedRing) (st : PackedDevState) (act : PackedDeviceAction),
      (∀ r ∈ st.inFlight, PackedReqNonInterfering st.cfg r ∧ r.writableCap = totalRangeBytes r.writable) →
      (stepPackedDevice pol ram ring st act).2.1.cfg = st.cfg ∧
      ∀ r ∈ (stepPackedDevice pol ram ring st act).2.1.inFlight,
        PackedReqNonInterfering (stepPackedDevice pol ram ring st act).2.1.cfg r ∧
        r.writableCap = totalRangeBytes r.writable := by
    intro ring st act hst
    cases act with
    | kick no nw =>
      dsimp only [stepPackedDevice]
      cases hq : stepPackedQueue pol ram st (.kick no nw) with
      | mk st' out => exact hpq_cap hst hq
    | popAvail =>
      dsimp only [stepPackedDevice]
      cases hq : stepPackedQueue pol ram st _ with
      | mk st' out => exact hpq_cap hst hq
    | completeUsed bid bw =>
      dsimp only [stepPackedDevice]
      cases hq : stepPackedQueue pol ram st (.completeUsed bid bw) with
      | mk st' out =>
        have h := hpq_cap hst hq
        cases out <;> exact h
    | checkUsedNotify =>
      dsimp only [stepPackedDevice]
      cases hq : stepPackedQueue pol ram st (.checkUsedNotify ring.driverEventMode ring.driverEventOff) with
      | mk st' out => exact hpq_cap hst hq
    | updateDeviceEvent m eo =>
      dsimp only [stepPackedDevice]
      split
      · exact ⟨rfl, hst⟩
      · split <;> exact ⟨rfl, hst⟩
  have hstep_w : ∀ (w0 : PackedCoupledWorld) (act : PackedCoupledAction),
      (∀ r ∈ w0.dev.inFlight, PackedReqNonInterfering w0.dev.cfg r ∧ r.writableCap = totalRangeBytes r.writable) →
      (stepPackedCoupled pol ram w0 act).1.dev.cfg = w0.dev.cfg ∧
      ∀ r ∈ (stepPackedCoupled pol ram w0 act).1.dev.inFlight,
        PackedReqNonInterfering (stepPackedCoupled pol ram w0 act).1.dev.cfg r ∧
        r.writableCap = totalRangeBytes r.writable := by
    intro w0 act hw0
    cases act with
    | drvPublishDirect bid rd wr =>
      dsimp only [stepPackedCoupled]
      cases packedDrvPublishDirect pol ram w0.ring w0.drv bid rd wr <;> exact ⟨rfl, hw0⟩
    | drvPublishIndirect bid ia rd wr =>
      dsimp only [stepPackedCoupled]
      cases packedDrvPublishIndirect pol ram w0.ring w0.drv bid ia rd wr <;> exact ⟨rfl, hw0⟩
    | drvCheckAndKick f =>
      dsimp only [stepPackedCoupled]
      cases hkick : (packedDrvCheckAvailNotify w0.ring w0.drv).2.1 || f
      · rw [ite_eq_right (by simp)]; exact ⟨rfl, hw0⟩
      · rw [ite_eq_left rfl]
        exact hpdev w0.ring w0.dev
          (.kick (packedDrvCheckAvailNotify w0.ring w0.drv).2.2.1 (packedDrvCheckAvailNotify w0.ring w0.drv).2.2.2) hw0
    | drvConsumeUsed =>
      dsimp only [stepPackedCoupled]
      cases packedDrvConsumeUsed w0.ring w0.drv <;> exact ⟨rfl, hw0⟩
    | drvSetEventSuppression m eo =>
      dsimp only [stepPackedCoupled]
      cases packedDrvSetEventSuppression w0.ring w0.drv m eo <;> exact ⟨rfl, hw0⟩
    | devPopAvail =>
      dsimp only [stepPackedCoupled]
      have h := hpdev w0.ring w0.dev .popAvail hw0
      cases (stepPackedDevice pol ram w0.ring w0.dev .popAvail).2.2 <;> exact h
    | devCompleteHead bw =>
      dsimp only [stepPackedCoupled]
      cases w0.dev.inFlight with
      | nil => exact ⟨rfl, hw0⟩
      | cons req0 _ =>
        dsimp only
        have h := hpdev w0.ring w0.dev (.completeUsed req0.bufferId (min bw req0.writableCap)) hw0
        cases (stepPackedDevice pol ram w0.ring w0.dev (.completeUsed req0.bufferId (min bw req0.writableCap))).2.2 <;> exact h
    | devCompleteById bid bw =>
      dsimp only [stepPackedCoupled]
      split
      · cases w0.dev.inFlight with
        | nil => exact ⟨rfl, hw0⟩
        | cons _ _ =>
          dsimp only
          split
          · have h := hpdev w0.ring w0.dev (.completeUsed bid bw) hw0
            cases (stepPackedDevice pol ram w0.ring w0.dev (.completeUsed bid bw)).2.2 <;> exact h
          · exact ⟨rfl, hw0⟩
      · cases w0.dev.inFlight.find? _ with
        | none => exact ⟨rfl, hw0⟩
        | some _ =>
          dsimp only
          split
          · have h := hpdev w0.ring w0.dev (.completeUsed bid bw) hw0
            cases (stepPackedDevice pol ram w0.ring w0.dev (.completeUsed bid bw)).2.2 <;> exact h
          · exact ⟨rfl, hw0⟩
    | devCheckUsedNotify =>
      dsimp only [stepPackedCoupled]
      exact hpdev w0.ring w0.dev .checkUsedNotify hw0
    | devUpdateDeviceEvent m eo =>
      dsimp only [stepPackedCoupled]
      exact hpdev w0.ring w0.dev (.updateDeviceEvent m eo) hw0
    | resetAll =>
      dsimp only [stepPackedCoupled, initPackedCoupledWorld, initPackedDevState]
      exact ⟨rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
  have htr : ∀ (w0 : PackedCoupledWorld),
      (∀ r ∈ w0.dev.inFlight, PackedReqNonInterfering w0.dev.cfg r ∧ r.writableCap = totalRangeBytes r.writable) →
      (runPackedCoupledTrace pol ram w0 tr).1.dev.cfg = w0.dev.cfg ∧
      ∀ r ∈ (runPackedCoupledTrace pol ram w0 tr).1.dev.inFlight,
        PackedReqNonInterfering (runPackedCoupledTrace pol ram w0 tr).1.dev.cfg r ∧
        r.writableCap = totalRangeBytes r.writable := by
    induction tr with
    | nil => intro w0 hw0; exact ⟨rfl, hw0⟩
    | cons act rest ih =>
      intro w0 hw0
      have h1 := hstep_w w0 act hw0
      unfold runPackedCoupledTrace
      cases hs : stepPackedCoupled pol ram w0 act with
      | mk w1 out1 =>
        rw [hs] at h1
        dsimp only
        have h2 := ih w1 h1.2
        cases hr : runPackedCoupledTrace pol ram w1 rest with
        | mk wF outs =>
          rw [hr] at h2
          dsimp only at h2 ⊢
          exact ⟨h2.1.trans h1.1, h2.2⟩
  exact htr (initPackedCoupledWorld cfg) (fun _ h => False.elim (List.not_mem_nil h))

/-- **Split End-to-End `GuestByteMem` Scatter-Gather Request/Response Payload Fidelity,
    Ring/Readable Non-Interference, & `FramingEquiv` (`T3`) Invariance (§2.7.4.1, §2.7.5.1, §2.7.8)**:
    Along **any** trace `tr` from `initSplitCoupledWorld cfg` (`cfg.splitWF ram = true`) under
    `pol.forbidBufferRingAliasing = true` and `pol.forbidBufferSelfAliasing = true` (such as
    `QueuePolicy.oasisStrict`), for any matched in-flight pair `(dreq, ireq) ∈ wit.inFlightPairs`:
    1. **Driver → Device Request Fidelity & Framing Independence**:
       `ireq.readable = dreq.readable`, `ireq.writable = dreq.writable`,
       `SplitReqNonInterfering w.dev.cfg ireq`, and `ireq.writableCap = totalRangeBytes dreq.writable`.
       Whenever `mem0` carries `reqPayload` written along `flatRanges dreq.readable` and
       `memRing := writeSpan mem0 ringBase ringBytes` writes anywhere inside `splitDescArea`,
       `splitAvailArea`, or `splitUsedArea`, `(readByteStream memRing altReadable).take reqPayload.length = reqPayload`
       for **every** framing `altReadable` satisfying `FramingEquiv altReadable ireq.readable`.
    2. **Device → Driver Response Conservation, Readable/Ring Preservation, & FIFO Reclamation**:
       For any `respPayload` (`respPayload.length ≤ ireq.writableCap`) written by the Device into
       `mem1 := writeBytes memRing (flatRanges ireq.writable) respPayload`, completing `ireq` via
       `stepSplitCoupled pol ram w (.devCompleteById ireq.headIdx respPayload.length)`:
       - Preserves `readByteStream mem1 dreq.readable = readByteStream memRing dreq.readable` (§2.7.5.1),
       - Preserves every byte in `splitDescArea`, `splitAvailArea`, and `splitUsedArea` (`AMB-07`),
       - Delivers `splitDrvConsumeUsedBytes elem (readByteStream mem1 altWritable) = respPayload`
         for **every** framing `altWritable` with `FramingEquiv altWritable dreq.writable` (§2.7.4.1, §2.7.8.3), and
       - Appends `elem` (`elem.id.toNat = dreq.headIdx.toNat`, `elem.len.toNat = respPayload.length`)
         to the Driver's drained completions (`allElems = priorElems ++ [elem]`). -/
@[oasis_helper] theorem splitCoupled_payload_request_and_response_fidelity
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    {tr : List SplitCoupledAction} {w : SplitCoupledWorld}
    (hwf : cfg.splitWF ram = true)
    (hring_pol : pol.forbidBufferRingAliasing = true)
    (hself_pol : pol.forbidBufferSelfAliasing = true)
    (htrace : (runSplitCoupledTrace pol ram (initSplitCoupledWorld cfg) tr).1 = w)
    {wit : SplitCoupledWitness pol ram w}
    {dreq : SplitDrvActiveReq} {ireq : SplitInFlightReq}
    (hp_mem : (dreq, ireq) ∈ wit.inFlightPairs)
    (horder : w.dev.cfg.features.inOrder = false ∨ w.dev.inFlight.head? = some ireq)
    (baseMem : GuestByteMem)
    (reqPayload respPayload : List UInt8)
    (hrd_pw : dreq.readable.Pairwise GuestRange.disjoint)
    (hreq_len : reqPayload.length ≤ totalRangeBytes dreq.readable)
    (hresp_len : respPayload.length ≤ ireq.writableCap)
    (ringBase : Nat) (ringBytes : List UInt8)
    (hring_span : w.dev.cfg.splitDescArea.containsRange ⟨ringBase, ringBytes.length⟩ ∨
                  w.dev.cfg.splitAvailArea.containsRange ⟨ringBase, ringBytes.length⟩ ∨
                  w.dev.cfg.splitUsedArea.containsRange ⟨ringBase, ringBytes.length⟩) :
    let mem0 := writeBytes baseMem (flatRanges dreq.readable) reqPayload
    let memRing := writeSpan mem0 ringBase ringBytes
    let mem1 := writeBytes memRing (flatRanges ireq.writable) respPayload
    let (w1, out) := stepSplitCoupled pol ram w (.devCompleteById ireq.headIdx respPayload.length)
    let elem : UsedElem := {
      id  := ireq.headIdx.zeroExtend 32
      len := BitVec.ofNat 32 respPayload.length
    }
    SplitReqNonInterfering w.dev.cfg ireq ∧
    ireq.readable = dreq.readable ∧
    ireq.writable = dreq.writable ∧
    ireq.writableCap = totalRangeBytes dreq.writable ∧
    (∀ altReadable, FramingEquiv altReadable ireq.readable →
      (readByteStream memRing altReadable).take reqPayload.length = reqPayload) ∧
    out = .devStep (.completed elem true) ∧
    elem.id.toNat = dreq.headIdx.toNat ∧
    elem.len.toNat = respPayload.length ∧
    readByteStream mem1 dreq.readable = readByteStream memRing dreq.readable ∧
    (∀ a, (w.dev.cfg.splitDescArea.containsAddr a ∨
           w.dev.cfg.splitAvailArea.containsAddr a ∨
           w.dev.cfg.splitUsedArea.containsAddr a) → mem1 a = memRing a) ∧
    (∀ altWritable, FramingEquiv altWritable dreq.writable →
      splitDrvConsumeUsedBytes elem (readByteStream mem1 altWritable) = respPayload) ∧
    (let (_, priorElems) := splitDrvDrainAllUsed w.drv.cfg.size w.ring w.drv
     let (_, allElems) := splitDrvDrainAllUsed w1.drv.cfg.size w1.ring w1.drv
     allElems = priorElems ++ [elem]) := by
  have hinv : SplitCoupledInv pol ram w := by
    have htr_inv := runSplitCoupledTrace_no_spurious_needsReset_and_cursor_sync pol ram cfg hwf tr
    cases hr : runSplitCoupledTrace pol ram (initSplitCoupledWorld cfg) tr with
    | mk wF outs =>
      rw [hr] at htr_inv htrace
      dsimp only at htr_inv htrace
      subst htrace
      exact htr_inv.1
  have hni_tr := runSplitCoupledTrace_inFlight_nonInterfering_and_cap
    (ram := ram) (cfg := cfg) hring_pol hself_pol tr
  dsimp only at hni_tr
  rw [htrace] at hni_tr
  have ⟨_, hsz_max⟩ := splitWF_size_bounds hinv.wf
  have hmatch := wit.inflight_match (dreq, ireq) hp_mem
  dsimp only at hmatch
  rcases hmatch with ⟨hhead_eq, hrd_eq, hwr_eq, _⟩
  have hireq_inF : ireq ∈ w.dev.inFlight := by
    rw [wit.inflight_eq]; exact List.mem_map.mpr ⟨(dreq, ireq), hp_mem, rfl⟩
  obtain ⟨hnonint, hcap_def⟩ := hni_tr.2 ireq hireq_inF
  rcases hnonint with ⟨hring_disj, hwr_pw, hwr_rd_disj⟩
  have hdreq_act : dreq ∈ w.drv.activeReqs :=
    (wit.active_mem dreq).mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨(dreq, ireq), hp_mem, rfl⟩)))
  obtain ⟨hin_s, _, hsbnd, hcap_u32⟩ := wit.heads_ok dreq hdreq_act
  have hresp_u32 : respPayload.length < U32_MOD := by
    have hm := (wit.inflight_match (dreq, ireq) hp_mem).2.2.2; dsimp only at hm; omega
  let mem0 := writeBytes baseMem (flatRanges dreq.readable) reqPayload
  let memRing := writeSpan mem0 ringBase ringBytes
  let mem1 := writeBytes memRing (flatRanges ireq.writable) respPayload
  -- Ring write does not disturb `dreq.readable`
  have hring_pres_rd : readByteStream memRing dreq.readable = readByteStream mem0 dreq.readable := by
    apply writeSpan_preserves_readByteStream_disjoint
    intro r hr
    have hr_all : r ∈ ireq.readable ++ ireq.writable := by rw [← hrd_eq]; exact List.mem_append_left _ hr
    obtain ⟨hdd, hda, hdu⟩ := hring_disj r hr_all
    rcases hring_span with hcd | hca | hcu
    · exact disjoint_of_containsRange (GuestRange.disjoint_symm hdd) hcd (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact disjoint_of_containsRange (GuestRange.disjoint_symm hda) hca (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact disjoint_of_containsRange (GuestRange.disjoint_symm hdu) hcu (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  -- `.devCompleteById` FIFO completion characterization
  have hinOrd : w.dev.cfg.features.inOrder = true → w.dev.inFlight.head? = some ireq := by
    intro hio; rcases horder with hnf | hh
    · rw [hio] at hnf; cases hnf
    · exact hh
  have hcomp := splitCoupled_completeById_fifo_consumption pol ram w ireq respPayload.length
    hinv hireq_inF hinOrd hresp_len
  let elem : UsedElem := { id := ireq.headIdx.zeroExtend 32, len := BitVec.ofNat 32 respPayload.length }
  have hel_id : elem.id.toNat = dreq.headIdx.toNat := by
    dsimp only [elem]; rw [← hhead_eq]; simp; omega
  have hel_len : elem.len.toNat = respPayload.length := by
    dsimp only [elem]; simp only [BitVec.toNat_ofNat]
    unfold U32_MOD at hresp_u32; exact Nat.mod_eq_of_lt hresp_u32
  cases hd0 : splitDrvDrainAllUsed w.drv.cfg.size w.ring w.drv with
  | mk d0 prior0 =>
    cases hsc : stepSplitCoupled pol ram w (.devCompleteById ireq.headIdx respPayload.length) with
    | mk w1 out1 =>
      cases hd1 : splitDrvDrainAllUsed w1.drv.cfg.size w1.ring w1.drv with
      | mk d1 all0 =>
        rw [hd0, hsc] at hcomp
        dsimp only at hcomp ⊢
        rw [hd1] at hcomp ⊢
        dsimp only at hcomp ⊢
        rcases hcomp with ⟨_, hout, _, hdrain_eq, _, _⟩
        refine ⟨⟨hring_disj, hwr_pw, hwr_rd_disj⟩, hrd_eq.symm, hwr_eq.symm,
          by rw [hcap_def, hwr_eq], ?_, hout, hel_id, hel_len, ?_, ?_, ?_, hdrain_eq⟩
        · intro altReadable hframe
          rw [← hrd_eq] at hframe
          have hfi := readByteStream_take_framingIndependent reqPayload.length altReadable dreq.readable memRing hframe
          dsimp only at hfi
          rw [hfi, hring_pres_rd]
          exact (readByteStream_writeBytes_exact_and_framingIndependent baseMem reqPayload hrd_pw hreq_len rfl).1
        · exact T2_writeBytes_preserves_readable_stream memRing dreq.readable ireq.writable
            (flatRanges ireq.writable) respPayload
            (fun r hr w0 hw0 => hwr_rd_disj w0 hw0 r (by rw [← hrd_eq]; exact hr)) (fun _ ha => ha)
        · intro a ha_ring
          apply writeBytes_frame
          rw [mem_flatRanges_iff]
          rintro ⟨wseg, hwseg, ha_w⟩
          rw [GuestRange.mem_flat_iff] at ha_w
          have hw_all : wseg ∈ ireq.readable ++ ireq.writable := List.mem_append_right _ hwseg
          obtain ⟨hdd, hda, hdu⟩ := hring_disj wseg hw_all
          rcases ha_ring with hd | ha | hu
          · exact GuestRange.disjoint_not_both_contain hdd ha_w hd
          · exact GuestRange.disjoint_not_both_contain hda ha_w ha
          · exact GuestRange.disjoint_not_both_contain hdu ha_w hu
        · intro altWritable hframe
          unfold splitDrvConsumeUsedBytes
          rw [hel_len]
          rw [hwr_eq] at hframe
          have hcap_wr : respPayload.length ≤ totalRangeBytes ireq.writable := by
            rw [← hcap_def]; exact hresp_len
          exact (readByteStream_writeBytes_exact_and_framingIndependent memRing respPayload
            hwr_pw hcap_wr hframe).2.1

/-- **Packed End-to-End `GuestByteMem` Scatter-Gather Request/Response Payload Fidelity,
    Ring/Readable Non-Interference, & `FramingEquiv` (`T3`) Invariance (§2.7.4.1, §2.8.4, §2.8.15)**:
    Along **any** trace `tr` from `initPackedCoupledWorld cfg` (`cfg.packedWF ram = true`) under
    `pol.forbidBufferRingAliasing = true` and `pol.forbidBufferSelfAliasing = true` (such as
    `QueuePolicy.oasisStrict`), for any matched in-flight pair `(dreq, ireq) ∈ wit.inFlightPairs`:
    1. **Driver → Device Request Fidelity & Framing Independence**:
       `ireq.readable = dreq.readable`, `ireq.writable = dreq.writable`,
       `PackedReqNonInterfering w.dev.cfg ireq`, and `ireq.writableCap = totalRangeBytes dreq.writable`.
       Across any ring write `memRing := writeSpan mem0 ringBase ringBytes` inside `packedDescArea`,
       `packedDriverArea`, or `packedDeviceArea`, `(readByteStream memRing altReadable).take reqPayload.length = reqPayload`
       for **every** framing `altReadable` satisfying `FramingEquiv altReadable ireq.readable`.
    2. **Device → Driver Response Conservation, Readable/Ring Preservation, & FIFO Reclamation**:
       For any `respPayload` (`respPayload.length ≤ ireq.writableCap`) written into
       `mem1 := writeBytes memRing (flatRanges ireq.writable) respPayload`, completing `ireq` via
       `stepPackedCoupled pol ram w (.devCompleteById ireq.bufferId respPayload.length)`:
       - Preserves `readByteStream mem1 dreq.readable = readByteStream memRing dreq.readable` (§2.8.15),
       - Preserves every byte in `packedDescArea`, `packedDriverArea`, and `packedDeviceArea` (`AMB-07`),
       - Delivers `(readByteStream mem1 altWritable).take respPayload.length = respPayload` for
         **every** framing `altWritable` with `FramingEquiv altWritable dreq.writable`, and
       - Appends `(dreq.bufferId, respPayload.length)` to the Driver's drained completions. -/
@[oasis_helper] theorem packedCoupled_payload_request_and_response_fidelity
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    {tr : List PackedCoupledAction} {w : PackedCoupledWorld}
    (hwf : cfg.packedWF ram = true)
    (hring_pol : pol.forbidBufferRingAliasing = true)
    (hself_pol : pol.forbidBufferSelfAliasing = true)
    (htrace : (runPackedCoupledTrace pol ram (initPackedCoupledWorld cfg) tr).1 = w)
    {wit : PackedCoupledWitness pol ram w}
    {dreq : PackedDrvActiveReq} {ireq : PackedInFlightReq}
    (hp_mem : (dreq, ireq) ∈ wit.inFlightPairs)
    (horder : w.dev.cfg.features.inOrder = false ∨ w.dev.inFlight.head? = some ireq)
    (baseMem : GuestByteMem)
    (reqPayload respPayload : List UInt8)
    (hrd_pw : dreq.readable.Pairwise GuestRange.disjoint)
    (hreq_len : reqPayload.length ≤ totalRangeBytes dreq.readable)
    (hresp_len : respPayload.length ≤ ireq.writableCap)
    (ringBase : Nat) (ringBytes : List UInt8)
    (hring_span : w.dev.cfg.packedDescArea.containsRange ⟨ringBase, ringBytes.length⟩ ∨
                  w.dev.cfg.packedDriverArea.containsRange ⟨ringBase, ringBytes.length⟩ ∨
                  w.dev.cfg.packedDeviceArea.containsRange ⟨ringBase, ringBytes.length⟩) :
    let mem0 := writeBytes baseMem (flatRanges dreq.readable) reqPayload
    let memRing := writeSpan mem0 ringBase ringBytes
    let mem1 := writeBytes memRing (flatRanges ireq.writable) respPayload
    let (w1, out) := stepPackedCoupled pol ram w (.devCompleteById ireq.bufferId respPayload.length)
    PackedReqNonInterfering w.dev.cfg ireq ∧
    ireq.readable = dreq.readable ∧
    ireq.writable = dreq.writable ∧
    ireq.writableCap = totalRangeBytes dreq.writable ∧
    (∀ altReadable, FramingEquiv altReadable ireq.readable →
      (readByteStream memRing altReadable).take reqPayload.length = reqPayload) ∧
    out = .devStep (.completed ireq.bufferId respPayload.length w.dev.usedCursor) ∧
    readByteStream mem1 dreq.readable = readByteStream memRing dreq.readable ∧
    (∀ a, (w.dev.cfg.packedDescArea.containsAddr a ∨
           w.dev.cfg.packedDriverArea.containsAddr a ∨
           w.dev.cfg.packedDeviceArea.containsAddr a) → mem1 a = memRing a) ∧
    (∀ altWritable, FramingEquiv altWritable dreq.writable →
      (readByteStream mem1 altWritable).take respPayload.length = respPayload) ∧
    (let (_, priorElems) := packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv
     let (_, allElems) := packedDrvDrainAllUsed w1.drv.cfg.size w1.ring w1.drv
     allElems = priorElems ++ [(dreq.bufferId, respPayload.length)]) := by
  have hinv : PackedCoupledInv pol ram w := by
    have htr_inv := runPackedCoupledTrace_no_spurious_needsReset_and_cursor_sync pol ram cfg hwf tr
    cases hr : runPackedCoupledTrace pol ram (initPackedCoupledWorld cfg) tr with
    | mk wF outs =>
      rw [hr] at htr_inv htrace
      dsimp only at htr_inv htrace
      subst htrace
      exact htr_inv.1
  have hni_tr := runPackedCoupledTrace_inFlight_nonInterfering_and_cap
    (ram := ram) (cfg := cfg) hring_pol hself_pol tr
  dsimp only at hni_tr
  rw [htrace] at hni_tr
  have hmatch := wit.inflight_match (dreq, ireq) hp_mem
  dsimp only at hmatch
  rcases hmatch with ⟨hbid_eq, _, hrd_eq, hwr_eq, _⟩
  have hireq_inF : ireq ∈ w.dev.inFlight := by
    rw [wit.inflight_eq]; exact List.mem_map.mpr ⟨(dreq, ireq), hp_mem, rfl⟩
  obtain ⟨hnonint, hcap_def⟩ := hni_tr.2 ireq hireq_inF
  rcases hnonint with ⟨hring_disj, hwr_pw, hwr_rd_disj⟩
  let mem0 := writeBytes baseMem (flatRanges dreq.readable) reqPayload
  let memRing := writeSpan mem0 ringBase ringBytes
  let mem1 := writeBytes memRing (flatRanges ireq.writable) respPayload
  have hring_pres_rd : readByteStream memRing dreq.readable = readByteStream mem0 dreq.readable := by
    apply writeSpan_preserves_readByteStream_disjoint
    intro r hr
    have hr_all : r ∈ ireq.readable ++ ireq.writable := by rw [← hrd_eq]; exact List.mem_append_left _ hr
    obtain ⟨hdd, hda, hdu⟩ := hring_disj r hr_all
    rcases hring_span with hcd | hca | hcu
    · exact disjoint_of_containsRange (GuestRange.disjoint_symm hdd) hcd (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact disjoint_of_containsRange (GuestRange.disjoint_symm hda) hca (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
    · exact disjoint_of_containsRange (GuestRange.disjoint_symm hdu) hcu (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  have hinOrd : w.dev.cfg.features.inOrder = true → w.dev.inFlight.head? = some ireq := by
    intro hio; rcases horder with hnf | hh
    · rw [hio] at hnf; cases hnf
    · exact hh
  have hcomp := packedCoupled_completeById_fifo_consumption pol ram w ireq respPayload.length
    hinv hireq_inF hinOrd hresp_len
  cases hd0 : packedDrvDrainAllUsed w.drv.cfg.size w.ring w.drv with
  | mk d0 prior0 =>
    cases hsc : stepPackedCoupled pol ram w (.devCompleteById ireq.bufferId respPayload.length) with
    | mk w1 out1 =>
      cases hd1 : packedDrvDrainAllUsed w1.drv.cfg.size w1.ring w1.drv with
      | mk d1 all0 =>
        rw [hd0, hsc] at hcomp
        dsimp only at hcomp ⊢
        rw [hd1] at hcomp ⊢
        dsimp only at hcomp ⊢
        rcases hcomp with ⟨_, hout, _, hdrain_eq, _, _⟩
        rw [← hinv.dev_used_eq] at hout
        rw [← hbid_eq] at hdrain_eq
        refine ⟨⟨hring_disj, hwr_pw, hwr_rd_disj⟩, hrd_eq.symm, hwr_eq.symm,
          by rw [hcap_def, hwr_eq], ?_, hout, ?_, ?_, ?_, hdrain_eq⟩
        · intro altReadable hframe
          rw [← hrd_eq] at hframe
          have hfi := readByteStream_take_framingIndependent reqPayload.length altReadable dreq.readable memRing hframe
          dsimp only at hfi
          rw [hfi, hring_pres_rd]
          exact (readByteStream_writeBytes_exact_and_framingIndependent baseMem reqPayload hrd_pw hreq_len rfl).1
        · exact T2_writeBytes_preserves_readable_stream memRing dreq.readable ireq.writable
            (flatRanges ireq.writable) respPayload
            (fun r hr w0 hw0 => hwr_rd_disj w0 hw0 r (by rw [← hrd_eq]; exact hr)) (fun _ ha => ha)
        · intro a ha_ring
          apply writeBytes_frame
          rw [mem_flatRanges_iff]
          rintro ⟨wseg, hwseg, ha_w⟩
          rw [GuestRange.mem_flat_iff] at ha_w
          have hw_all : wseg ∈ ireq.readable ++ ireq.writable := List.mem_append_right _ hwseg
          obtain ⟨hdd, hda, hdu⟩ := hring_disj wseg hw_all
          rcases ha_ring with hd | ha | hu
          · exact GuestRange.disjoint_not_both_contain hdd ha_w hd
          · exact GuestRange.disjoint_not_both_contain hda ha_w ha
          · exact GuestRange.disjoint_not_both_contain hdu ha_w hu
        · intro altWritable hframe
          rw [hwr_eq] at hframe
          have hcap_wr : respPayload.length ≤ totalRangeBytes ireq.writable := by
            rw [← hcap_def]; exact hresp_len
          exact (readByteStream_writeBytes_exact_and_framingIndependent memRing respPayload
            hwr_pw hcap_wr hframe).2.1

/-! ### Packed §2.8.14 Raw 4-Byte LE `struct pvirtq_event_suppress` Round-Trip & `PackedByteMemMatches` Non-Interference -/

@[simp, oasis_helper]
theorem encodePackedEventSuppressLE_length (mode : RingEventMode) (off : PackedIndex) :
    (encodePackedEventSuppressLE mode off).length = 4 := rfl

/-- **Exact Round-Trip Decoding & Reserved-Zero Theorem for Raw 4-Byte LE
    `struct pvirtq_event_suppress` (§2.8.14)**:
    For every `mode : RingEventMode` and `off : PackedIndex` with `off.index < MAX_QUEUE_SIZE`
    (`32768`, fitting in the 15-bit `desc_event_off` field), `encodePackedEventSuppressLE mode off`
    satisfies the writer-side `packedEventSuppressReservedZeroCheck` (`reserved : 14 = 0`) and
    `decodePackedEventSuppressLE` recovers `some (mode, off)` with zero bitfield cross-talk. -/
@[oasis_helper] theorem decodePackedEventSuppressLE_encodePackedEventSuppressLE
    (mode : RingEventMode) (off : PackedIndex) (hoff : off.index < MAX_QUEUE_SIZE) :
    decodePackedEventSuppressLE (encodePackedEventSuppressLE mode off) = some (mode, off) ∧
    packedEventSuppressReservedZeroCheck (encodePackedEventSuppressLE mode off) = true := by
  rcases off with ⟨oi, ow⟩
  dsimp only at hoff
  let descWord : BitVec 16 := (if ow then 1#1 else 0#1) ++ BitVec.ofNat 15 oi
  let flagsWord : BitVec 16 := 0#14 ++ ringEventModeCode mode
  have h1 := decodeLE16_encodeLE16 descWord
  have h2 := decodeLE16_encodeLE16 flagsWord
  unfold encodePackedEventSuppressLE decodePackedEventSuppressLE packedEventSuppressReservedZeroCheck
  simp only [encodeLE16, List.cons_append, List.nil_append] at h1 h2 ⊢
  rw [h1, h2]
  refine ⟨?_, ?_⟩
  · have hoi : (descWord.extractLsb' 0 15).toNat = oi := by
      have heq : descWord.extractLsb' 0 15 = BitVec.ofNat 15 oi := by
        dsimp only [descWord]; cases ow <;> bv_normalize
      rw [heq, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hoff
    have how : descWord.getLsbD 15 = ow := by
      dsimp only [descWord]; cases ow <;> bv_normalize
    have hmode : flagsWord.extractLsb' 0 2 = ringEventModeCode mode := by
      dsimp only [flagsWord]; cases mode <;> bv_normalize
    rw [hoi, how, hmode]
    cases mode <;> rfl
  · dsimp only [flagsWord]
    cases mode <;> bv_normalize

/-- **Architectural 2-Bit Extraction & Writer Reserved-Zero Characterization for
    `struct pvirtq_event_suppress` (§2.8.14, §2.8.10.1)**:
    1. Reader-side `decodePackedEventSuppressLE [b0, b1, b2, b3]` unconditionally extracts the
       architectural 2-bit `desc_event_flags` (`(decodeLE16 b2 b3).extractLsb' 0 2`) without
       imposing a non-OASIS reader-side fault on the upper 14 `reserved` bits; in particular,
       `(decodeLE16 b2 b3).extractLsb' 0 2 = 3#2` decodes to `.Reserved` (subsequently rejected by
       `packedDevCheckEventParamsOk` per §2.8.10.1).
    2. Writer-side `packedEventSuppressReservedZeroCheck [b0, b1, b2, b3] = true` holds iff the
       upper 14 `reserved` bits are zero (`(decodeLE16 b2 b3).extractLsb' 2 14 = 0#14`, §2.8.14). -/
@[oasis_helper] theorem decodePackedEventSuppressLE_reserved_characterization (b0 b1 b2 b3 : UInt8) :
    (∃ mode off, decodePackedEventSuppressLE [b0, b1, b2, b3] = some (mode, off)) ∧
    ((decodeLE16 b2 b3).extractLsb' 0 2 = 3#2 →
      (decodePackedEventSuppressLE [b0, b1, b2, b3]).map Prod.fst = some .Reserved) ∧
    (packedEventSuppressReservedZeroCheck [b0, b1, b2, b3] = true ↔
      (decodeLE16 b2 b3).extractLsb' 2 14 = 0#14) := by
  refine ⟨⟨_, _, rfl⟩, ?_, ?_⟩
  · intro h3
    unfold decodePackedEventSuppressLE
    dsimp only
    rw [h3]
    rfl
  · unfold packedEventSuppressReservedZeroCheck
    simp

@[oasis_helper] theorem readPackedDescAt_writeSpan_eq (mem : GuestByteMem)
    (table idx : Nat) (d : PackedDesc) :
    readPackedDescAt
      (writeSpan mem (table + 16 * idx) (encodePackedDescLE d)) table idx = some d := by
  have hLen : (encodePackedDescLE d).length = 16 := encodePackedDescLE_length d
  unfold readPackedDescAt
  dsimp only [packedDescStride_eq]
  have hRead := readBytesAt_writeSpan_eq mem (table + 16 * idx) (encodePackedDescLE d)
  rw [hLen] at hRead
  rw [hRead]
  exact decodePackedDescLE_encodePackedDescLE d

@[oasis_helper] theorem readPackedDescAt_writeSpan_disjoint (mem : GuestByteMem)
    (base table idx : Nat) (vals : List UInt8)
    (hDisj : GuestRange.disjoint ⟨base, vals.length⟩ ⟨table + 16 * idx, 16⟩) :
    readPackedDescAt (writeSpan mem base vals) table idx =
      readPackedDescAt mem table idx := by
  unfold readPackedDescAt
  dsimp only [packedDescStride_eq]
  rw [readBytesAt_writeSpan_disjoint mem base (table + 16 * idx) 16 vals hDisj]

private theorem packedEventBytes_eq : packedEventBytes = 4 := rfl

private example : packedEventLayout.offsetOf .desc (by decide) = 0 ∧
    packedEventLayout.offsetOf .flags (by decide) = 2 :=
  ⟨rfl, rfl⟩

@[oasis_helper] theorem readPackedEventSuppressAt_writeSpan_eq (mem : GuestByteMem)
    (addr : Addr) (mode : RingEventMode) (off : PackedIndex)
    (hoff : off.index < MAX_QUEUE_SIZE) :
    readPackedEventSuppressAt
      (writeSpan mem addr (encodePackedEventSuppressLE mode off)) addr = some (mode, off) := by
  have hLen : (encodePackedEventSuppressLE mode off).length = 4 := rfl
  unfold readPackedEventSuppressAt
  dsimp only [packedEventBytes_eq]
  have hRead := readBytesAt_writeSpan_eq mem addr (encodePackedEventSuppressLE mode off)
  rw [hLen] at hRead
  rw [hRead]
  exact (decodePackedEventSuppressLE_encodePackedEventSuppressLE mode off hoff).1

@[oasis_helper] theorem readPackedEventSuppressAt_writeSpan_disjoint (mem : GuestByteMem)
    (base addr : Addr) (vals : List UInt8)
    (hDisj : GuestRange.disjoint ⟨base, vals.length⟩ ⟨addr, 4⟩) :
    readPackedEventSuppressAt (writeSpan mem base vals) addr =
      readPackedEventSuppressAt mem addr := by
  unfold readPackedEventSuppressAt
  dsimp only [packedEventBytes_eq]
  rw [readBytesAt_writeSpan_disjoint mem base addr 4 vals hDisj]

@[oasis_helper] theorem packedDescEntry_within (cfg : VqConfig) {idx : Nat} (hIdx : idx < cfg.size) :
    cfg.packedDescArea.containsRange ⟨cfg.descAddr + 16 * idx, 16⟩ := by
  unfold VqConfig.packedDescArea GuestRange.containsRange
  right; dsimp only [packedDescStride_eq]; omega

/-- **Byte-Level Non-Interference Across All Three Packed Virtqueue Areas (`PackedByteMemMatches`,
    §2.8.11, §2.8.13, §2.8.14)**:
    On any well-formed Packed Virtqueue (`cfg.packedWF ram = true`) whose guest byte memory `mem`
    realizes `ring` (`PackedByteMemMatches cfg mem ring`):
    1. Writing a 16-byte LE descriptor `encodePackedDescLE d` to slot `slot < cfg.size` updates
       `descRing[slot] := d` while leaving all other descriptor slots and both 4-byte Event
       Suppression structures untouched (`PackedByteMemMatches`).
    2. Writing a 4-byte LE `encodePackedEventSuppressLE mode off` (`off.index < MAX_QUEUE_SIZE`) at
       `cfg.driverEventAddr` updates `(driverEventMode, driverEventOff)` while leaving the entire
       descriptor ring and `deviceEventAddr` untouched.
    3. Writing a 4-byte LE `encodePackedEventSuppressLE mode off` (`off.index < MAX_QUEUE_SIZE`) at
       `cfg.deviceEventAddr` updates `(deviceEventMode, deviceEventOff)` while leaving the entire
       descriptor ring and `driverEventAddr` untouched. -/
@[oasis_helper] theorem packedByteMem_write_nonInterference
    {cfg : VqConfig} {ram : RamLayout} {mem : GuestByteMem} {ring : PackedSharedRing}
    (hwf : cfg.packedWF ram = true)
    (hmatch : PackedByteMemMatches cfg mem ring) :
    (∀ (slot : Nat) (d : PackedDesc),
      slot < cfg.size →
      PackedByteMemMatches cfg
        (writeSpan mem (cfg.descAddr + 16 * slot) (encodePackedDescLE d))
        { ring with descRing := ring.descRing.set slot d }) ∧
    (∀ (mode : RingEventMode) (off : PackedIndex),
      off.index < MAX_QUEUE_SIZE →
      PackedByteMemMatches cfg
        (writeSpan mem cfg.driverEventAddr (encodePackedEventSuppressLE mode off))
        { ring with driverEventMode := mode, driverEventOff := off }) ∧
    (∀ (mode : RingEventMode) (off : PackedIndex),
      off.index < MAX_QUEUE_SIZE →
      PackedByteMemMatches cfg
        (writeSpan mem cfg.deviceEventAddr (encodePackedEventSuppressLE mode off))
        { ring with deviceEventMode := mode, deviceEventOff := off }) := by
  obtain ⟨_, _, _, _, _, _, _, _, hda, hdu, hau⟩ := (packedWF_iff cfg ram).mp hwf
  refine ⟨?_, ?_, ?_⟩
  · intro slot d hslot
    have hslot_in := packedDescEntry_within cfg hslot
    refine {
      descRing_len := by simp [List.length_set, hmatch.descRing_len]
      descs_match  := fun i hi => by
        by_cases his : i = slot
        · subst his
          rw [readPackedDescAt_writeSpan_eq mem cfg.descAddr i d]
          simp
        · have hdisj_i : GuestRange.disjoint
              ⟨cfg.descAddr + 16 * slot, (encodePackedDescLE d).length⟩
              ⟨cfg.descAddr + 16 * i, 16⟩ := by
            rw [encodePackedDescLE_length]
            rcases Nat.lt_or_gt_of_ne his with hlt | hgt
            · right; right; right; dsimp only; omega
            · right; right; left; dsimp only; omega
          rw [readPackedDescAt_writeSpan_disjoint _ _ _ _ _ hdisj_i, hmatch.descs_match i hi]
          congr 1
          have hget : (ring.descRing.set slot d)[i]'(by rw [List.length_set, hmatch.descRing_len]; exact hi) =
              ring.descRing[i]'(by rw [hmatch.descRing_len]; exact hi) :=
            List.getElem_set_ne (Ne.symm his) (by rw [List.length_set, hmatch.descRing_len]; exact hi)
          exact hget.symm
      drvEvent_match := by
        have hdisj := disjoint_of_containsRange hda hslot_in (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
        rw [readPackedEventSuppressAt_writeSpan_disjoint _ _ _ _ (by rw [encodePackedDescLE_length]; exact hdisj)]
        exact hmatch.drvEvent_match
      devEvent_match := by
        have hdisj := disjoint_of_containsRange hdu hslot_in (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
        rw [readPackedEventSuppressAt_writeSpan_disjoint _ _ _ _ (by rw [encodePackedDescLE_length]; exact hdisj)]
        exact hmatch.devEvent_match
    }
  · intro mode off hoff
    refine {
      descRing_len := hmatch.descRing_len
      descs_match  := fun i hi => by
        have hi_in := packedDescEntry_within cfg hi
        have hdisj := disjoint_of_containsRange (GuestRange.disjoint_symm hda)
          (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) hi_in
        rw [readPackedDescAt_writeSpan_disjoint _ _ _ _ _
              (by rw [encodePackedEventSuppressLE_length]; exact hdisj)]
        exact hmatch.descs_match i hi
      drvEvent_match := readPackedEventSuppressAt_writeSpan_eq mem cfg.driverEventAddr mode off hoff
      devEvent_match := by
        rw [readPackedEventSuppressAt_writeSpan_disjoint _ _ _ _
              (by rw [encodePackedEventSuppressLE_length]; exact hau)]
        exact hmatch.devEvent_match
    }
  · intro mode off hoff
    refine {
      descRing_len := hmatch.descRing_len
      descs_match  := fun i hi => by
        have hi_in := packedDescEntry_within cfg hi
        have hdisj := disjoint_of_containsRange (GuestRange.disjoint_symm hdu)
          (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩) hi_in
        rw [readPackedDescAt_writeSpan_disjoint _ _ _ _ _
              (by rw [encodePackedEventSuppressLE_length]; exact hdisj)]
        exact hmatch.descs_match i hi
      drvEvent_match := by
        rw [readPackedEventSuppressAt_writeSpan_disjoint _ _ _ _
              (by rw [encodePackedEventSuppressLE_length]; exact GuestRange.disjoint_symm hau)]
        exact hmatch.drvEvent_match
      devEvent_match := readPackedEventSuppressAt_writeSpan_eq mem cfg.deviceEventAddr mode off hoff
    }

/-! ## 6. Constructive Closed-Loop `decide` Execution Witnesses -/

/-- **Constructive Split Closed-Loop Witness (`VIRTIO_F_IN_ORDER` Multi-Batch Completion,
    Skipped-Offset `EVENT_IDX` Wakeup, & Symmetric Device Dekker Drain-Recheck)**:
    Exercises a `size = 8` Split queue (`inOrder = true`, `eventIdx = true`) under
    `QueuePolicy.oasisStrict`:
    1. Driver publishes 2 initial 2-descriptor requests (`headIdx = 0, 2`), then concurrently
       publishes a 3rd 2-descriptor request (`headIdx = 4`) during the Device's Dekker race window;
       `splitDevDrainAvailWithRecheck` captures all 3 requests (`popped.length = 3`, updating
       `avail_event := 3`), and a subsequent 4th Driver publish triggers `kickNeeded = true`.
    2. Driver arms `usedEvent = 1` (a **skipped** interior offset!) while Device completes the first
       3 requests as a single `VIRTIO_F_IN_ORDER` batch (`batchSize = 3`, `lastBytesWritten = 96`),
       writing only `used.ring[0] = { id := 4, len := 96 }`, advancing `used.idx` from `0` to `3`,
       and firing `.notified true` across the skipped `usedEvent = 1` offset.
    3. `splitDrvDrainAllUsedInOrder` reclaims all 3 prefix requests (`activeReqs = []`,
       `freeSlots.length = 8`, `lastSeenUsed = 3`). -/
@[oasis_helper] theorem witness_split_inOrder_batch_and_dev_dekker :
    let cfg : VqConfig := {
      size := 8
      features := { inOrder := true, eventIdx := true }
      descAddr := 0x1000
      driverAreaAddr := 0x2000
      deviceAreaAddr := 0x3000
    }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let pol := QueuePolicy.oasisStrict
    let w0 := initSplitCoupledWorld cfg
    let (w2, _) := runSplitCoupledTrace pol ram w0 [
      .drvPublishDirect [⟨0x10000, 32⟩] [⟨0x20000, 64⟩],
      .drvPublishDirect [⟨0x30000, 32⟩] [⟨0x40000, 64⟩]
    ]
    let (wRace, _) := stepSplitCoupled pol ram w2
      (.drvPublishDirect [⟨0x50000, 32⟩] [⟨0x60000, 128⟩])
    let (ringAfterDrain, devAfterDrain, popped) :=
      splitDevDrainAvailWithRecheck pol ram w2.ring wRace.ring w2.dev
    let (drvSync, _) := splitDrvCheckAvailNotify ringAfterDrain wRace.drv
    let wPostDrain : SplitCoupledWorld := {
      wRace with ring := ringAfterDrain, drv := drvSync, dev := devAfterDrain, totalPopped := 3
    }
    let (wPostPub4, _) := stepSplitCoupled pol ram wPostDrain
      (.drvPublishDirect [⟨0x70000, 32⟩] [⟨0x80000, 64⟩])
    let (_, kickNeeded) := splitDrvCheckAvailNotify wPostPub4.ring wPostPub4.drv
    let ringArmed : SplitSharedRing := { ringAfterDrain with availFlags := 0, usedEvent := 1 }
    cfg.splitWF ram = true ∧
    popped.length = 3 ∧
    kickNeeded = true ∧
    (match stepSplitDeviceCompleteInOrderBatch ringArmed devAfterDrain 3 96 with
     | none => false
     | some (ringBatch, devBatch, elemBatch) =>
       let (_, _, outNotify) := stepSplitDevice pol ram ringBatch devBatch .checkUsedNotify
       let (drvDrained, batches) := splitDrvDrainAllUsedInOrder 8 ringBatch wRace.drv
       decide (elemBatch = { id := 4, len := 96 }) &&
       decide (outNotify = .notified true) &&
       decide (batches.length = 1) &&
       decide (batches.map (fun b => b.2.length) = [3]) &&
       decide (drvDrained.lastSeenUsed = 3) &&
       decide (drvDrained.activeReqs = []) &&
       decide (drvDrained.freeSlots.length = 8)) = true := by
  decide

/-- **Constructive Non-Power-of-Two (`size = 3`) Packed Closed-Loop Witness (`VIRTIO_F_IN_ORDER`
    Multi-Lap Skipped-Slot Wrap Safety & §2.8.9 + §2.8.12 Multi-Buffer Reordered Atomicity)**:
    1. **Part A (`VIRTIO_F_IN_ORDER` Multi-Lap Skipped-Slot Safety)**: On a `size = 3` Packed queue
       (`ringPacked = true`, `inOrder = true`, `eventIdx = true`), publishes 2 single-descriptor
       requests (`id = 10, 11` at slots `0, 1`), drains them on the Device, completes both in a
       single `batchSize = 2` `VIRTIO_F_IN_ORDER` write at slot `0` (leaving slot `1` untouched with
       lap-0 `availBit = true`), drains the batch via `packedDrvDrainAllUsedInOrder`, then publishes
       2 more requests (`id = 12, 13` at slot `2` lap 0 and slot `0` lap 1), leaving
       `availCursor = ⟨1, false⟩` pointing directly at the unwritten skipped slot `1` — and verifies
       `stepPackedDevice .popAvail` returns `.noAvail` (never misreading stale lap-0
       `availBit = true` as available on lap 1!).
    2. **Part B (Symmetric Packed Device Dekker Drain-Recheck & §2.8.9 + §2.8.12 Multi-Buffer
       Reordered Atomicity)**: On a `size = 3` Packed queue, publishes `id = 20` initially and
       `id = 21` during the Device's Dekker race window; `packedDevDrainAvailWithRecheck` drains
       both (`[20, 21]`), re-arms `deviceEventOff = ⟨2, true⟩`, and triggers `kickNeededB = true`
       on a 3rd publish (`id = 22`). Popping `22` as well and completing all 3 (`[20, 21, 22]`)
       via `packedMultiBufferWrites` (`[24, 32, 64]`) with **reversed** tail writes
       (`tailWrites.reverse`, exercising §2.8.12 reordering!) yields `packedDrvConsumeUsed = none`
       both after a partial single-tail write and after `ringAfterTail`, and atomically yields
       `[(20, 24), (21, 32), (22, 64)]` after `ringFinal`. -/
@[oasis_helper] theorem witness_packed_non_pow2_inOrder_multilap_and_multibuffer :
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let pol := QueuePolicy.oasisStrict
    -- Part A: `size = 3` non-power-of-two `VIRTIO_F_IN_ORDER` multi-lap wrap over skipped slot 1
    let cfgInOrd : VqConfig := {
      size := 3
      features := { ringPacked := true, inOrder := true, eventIdx := true }
      descAddr := 0x1000
      driverAreaAddr := 0x2000
      deviceAreaAddr := 0x3000
    }
    let (wA1, _) := runPackedCoupledTrace pol ram (initPackedCoupledWorld cfgInOrd) [
      .drvPublishDirect 10 [] [⟨0x20000, 64⟩],
      .drvPublishDirect 11 [] [⟨0x40000, 64⟩],
      .devPopAvail,
      .devPopAvail
    ]
    -- Part B: `size = 3` Device Dekker drain-recheck + §2.8.9 + §2.8.12 reordered multi-buffer atomicity
    let cfgMB : VqConfig := {
      size := 3
      features := { ringPacked := true, eventIdx := true }
      descAddr := 0x1000
      driverAreaAddr := 0x2000
      deviceAreaAddr := 0x3000
    }
    let (wB1, _) := stepPackedCoupled pol ram (initPackedCoupledWorld cfgMB)
      (.drvPublishDirect 20 [] [⟨0x20000, 64⟩])
    let (wBRace, _) := stepPackedCoupled pol ram wB1
      (.drvPublishDirect 21 [] [⟨0x40000, 128⟩])
    let (ringBDrain, devBDrain, poppedB) :=
      packedDevDrainAvailWithRecheck pol ram wB1.ring wBRace.ring wB1.dev
    let (drvBSync, _) := packedDrvCheckAvailNotify ringBDrain wBRace.drv
    let wBPostDrain : PackedCoupledWorld := {
      wBRace with ring := ringBDrain, drv := drvBSync, dev := devBDrain, poppedSlots := 2
    }
    let (wBPub3, _) := stepPackedCoupled pol ram wBPostDrain
      (.drvPublishDirect 22 [] [⟨0x60000, 64⟩])
    let (_, kickNeededB, _, _) := packedDrvCheckAvailNotify wBPub3.ring wBPub3.drv
    let (wBPop3, _) := stepPackedCoupled pol ram wBPub3 .devPopAvail
    cfgInOrd.packedWF ram = true ∧
    isPowerOfTwo cfgInOrd.size = false ∧
    (match stepPackedDeviceCompleteInOrderBatch wA1.ring wA1.dev 2 48 with
     | none => false
     | some (ringBatch, devBatch, bidBatch, usedAtBatch) =>
       let (drvAfterBatch, batchesA) := packedDrvDrainAllUsedInOrder 3 ringBatch wA1.drv
       let wA2 : PackedCoupledWorld := {
         ring := ringBatch, drv := drvAfterBatch, dev := devBatch,
         publishedSlots := 2, poppedSlots := 2, completedSlots := 2, consumedSlots := 2
       }
       let (wA3, _) := runPackedCoupledTrace pol ram wA2 [
         .drvPublishDirect 12 [] [⟨0x60000, 64⟩],
         .drvPublishDirect 13 [] [⟨0x80000, 64⟩],
         .devPopAvail,
         .devPopAvail
       ]
       let (_, _, outNextLapPoll) := stepPackedDevice pol ram wA3.ring wA3.dev .popAvail
       decide (bidBatch = 11) &&
       decide (usedAtBatch = { index := 0, wrapCounter := true }) &&
       decide (batchesA.map (fun b => (b.1, b.2.1, b.2.2.length)) = [(11, 48, 2)]) &&
       decide (wA3.dev.availCursor = { index := 1, wrapCounter := false }) &&
       decide ((wA3.ring.descRing[1]?.map PackedDesc.availBit) = some true) &&
       decide (outNextLapPoll = .noAvail)) = true ∧
    poppedB.map PackedInFlightReq.bufferId = [20, 21] ∧
    kickNeededB = true ∧
    (match packedMultiBufferWrites wBPop3.dev [24, 32, 64] with
     | none => false
     | some (headWrite, tailWrites, _) =>
       let ringPartial := { wBPop3.ring with descRing := writeIndexedEntries wBPop3.ring.descRing (tailWrites.drop 1) }
       let ringAfterTail := { wBPop3.ring with descRing := writeIndexedEntries wBPop3.ring.descRing tailWrites.reverse }
       let ringFinal := { ringAfterTail with descRing := writeIndexedEntries ringAfterTail.descRing [headWrite] }
       decide (tailWrites.length = 2) &&
       decide (packedDrvConsumeUsed ringPartial wBPop3.drv = none) &&
       decide (packedDrvConsumeUsed ringAfterTail wBPop3.drv = none) &&
       decide ((packedDrvDrainAllUsed 3 ringFinal wBPop3.drv).2 = [(20, 24), (21, 32), (22, 64)])) = true := by
  decide

end LeanVirtio.Strong
