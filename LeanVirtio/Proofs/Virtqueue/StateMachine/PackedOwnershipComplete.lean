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
Device completion (`devCompleteHead`, `devCompleteById`, including out-of-order completion)
simulation proofs for `PackedOwnership.step` over `stepPackedCoupled` (§2.8.15–16).
-/

module

public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipCoupling
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipCoupling
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedReplay
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedReplay
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
public import LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
import all LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
public import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import LeanVirtio.Spec.Basic
import LeanVirtio.Spec.Features
import LeanVirtio.Spec.Virtqueue.Common
import LeanVirtio.Spec.Virtqueue.Packed
import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import LeanVirtio.Spec.Virtqueue.StateMachine.Device

public section

namespace LeanVirtio.PackedOwnership

private theorem step_devIdle_simulates
    {pol : QueuePolicy} {ram : RamLayout} {s : State} {act : PackedCoupledAction}
    (h : Coupled pol ram s)
    (hnot_reset : act ≠ .resetAll)
    (hnot_consume : act ≠ .drvConsumeUsed)
    (hidle : stepPackedCoupled pol ram s.world act = (s.world, .devIdle)) :
    ∃ t, step pol ram s act = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world act).1 := by
  refine ⟨s, ?_, h, by rw [hidle]⟩
  cases act <;> simp_all [step, guard]

private theorem mem_inFlightPairs_slotCount_le
    {ps : List (PackedDrvActiveReq × PackedInFlightReq)}
    {pair : PackedDrvActiveReq × PackedInFlightReq} (hp : pair ∈ ps) :
    pair.1.slotCount ≤ Strong.packedInFlightSpan ps := by
  induction ps with
  | nil => cases hp
  | cons hd tl ih =>
    unfold Strong.packedInFlightSpan at *
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hp with rfl | htl
    · omega
    · have := ih htl
      omega

private theorem step_completeUsed_simulates
    {pol : QueuePolicy} {ram : RamLayout} {s : State}
    {wit : Strong.PackedCoupledWitness pol ram s.world}
    {pair : PackedDrvActiveReq × PackedInFlightReq} {bytesWritten : Nat}
    {act : PackedCoupledAction}
    (hinv : Strong.PackedCoupledInv pol ram s.world)
    (hph : s.PhasesOk wit)
    (hfifo : s.world.dev.cfg.features.inOrder = true →
      s.world.drv.activeReqs =
        wit.completedEntries.map (·.req) ++
        wit.inFlightPairs.map Prod.fst ++
        wit.unpopped.map (·.req))
    (hp_mem : pair ∈ wit.inFlightPairs)
    (hinOrd : s.world.dev.cfg.features.inOrder = true → wit.inFlightPairs.head? = some pair)
    (hbw_cap : bytesWritten ≤ pair.2.writableCap)
    (hbw_u32 : bytesWritten < U32_MOD)
    (hstep_act : ∀ ring' dev' usedAt,
      stepPackedDevice pol ram s.world.ring s.world.dev (.completeUsed pair.2.bufferId bytesWritten) =
        (ring', dev', .completed pair.2.bufferId bytesWritten usedAt) →
      stepPackedCoupled pol ram s.world act =
        ({ s.world with
           ring := ring'
           dev := dev'
           completedSlots := s.world.completedSlots + pair.2.slotCount },
         .devStep (.completed pair.2.bufferId bytesWritten usedAt)))
    (hstep_own : ∀ target usedAt,
      stepPackedCoupled pol ram s.world act =
        (target, .devStep (.completed pair.2.bufferId bytesWritten usedAt)) →
      step pol ram s act = finish s [usedAt.index] target) :
    ∃ t, step pol ram s act = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world act).1 := by
  cases s with | mk w phases =>
  dsimp only at hinv hph hfifo hstep_act hstep_own ⊢
  let size := w.dev.cfg.size
  let C := w.consumedSlots
  let U := w.completedSlots
  let A := w.poppedSlots
  let P := w.publishedSlots
  have available : ∀ q, U ≤ q → q < P → phases[q % size]? = some .available := hph.available
  have ⟨hsz, _⟩ := Strong.packedWF_size_bounds hinv.wf
  have hinF1_nodup : (wit.inFlightPairs.map (fun p => p.1.bufferId)).Nodup := by
    have hall := wit.all_nodup
    simp only [List.map_append, List.map_map] at hall
    exact (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1
  have hinF_nodup : (w.dev.inFlight.map (fun r => r.bufferId)).Nodup := by
    rw [wit.inflight_eq, List.map_map]
    have hsub : wit.inFlightPairs.map (Function.comp (fun r => r.bufferId) Prod.snd) =
        wit.inFlightPairs.map (fun p => p.1.bufferId) := by
      apply List.map_congr_left
      intro p hp
      simp [Function.comp, (wit.inflight_match p hp).1]
    rw [hsub]
    exact hinF1_nodup
  have hp2_mem : pair.2 ∈ w.dev.inFlight := by
    rw [wit.inflight_eq]
    exact List.mem_map.mpr ⟨pair, hp_mem, rfl⟩
  have hfind_eq : w.dev.inFlight.find? (fun r => r.bufferId == pair.2.bufferId) = some pair.2 :=
    Strong.find?_key_eq_some_of_mem (fun r => r.bufferId) hinF_nodup hp2_mem
  have hinOrd_chk : (w.dev.cfg.features.inOrder &&
      (w.dev.inFlight.head?.map PackedInFlightReq.bufferId != some pair.2.bufferId)) = false := by
    cases hio : w.dev.cfg.features.inOrder
    · simp
    · have hh := hinOrd hio
      rw [wit.inflight_eq]
      cases hps : wit.inFlightPairs with
      | nil => rw [hps] at hh; cases hh
      | cons first rest =>
        rw [hps] at hh
        injection hh with hfeq
        subst hfeq
        simp
  have hp_match := wit.inflight_match pair hp_mem
  have hp1_act : pair.1 ∈ w.drv.activeReqs := witness_mem_inFlight wit hp_mem
  have ⟨hsc_pos1, hbid_u16, _⟩ := wit.reqs_valid pair.1 hp1_act
  have hsc_pos : 0 < pair.2.slotCount := by rw [← hp_match.2.1]; exact hsc_pos1
  have hsc_le_inF : pair.2.slotCount ≤ A - U := by
    have hle := mem_inFlightPairs_slotCount_le hp_mem
    rw [wit.inflight_span, hp_match.2.1] at hle
    exact hle
  have hC_le_U : C ≤ U := hinv.c_le_u
  have hU_le_A : U ≤ A := hinv.u_le_a
  have hA_le_P : A ≤ P := hinv.a_le_p
  have hP_le_cap : P ≤ C + size := hinv.p_le_cap
  let usedAt := Strong.packedPos size U
  let nextUsed := Strong.packedPos size (U + pair.2.slotCount)
  let releasedSlots := packedChainSlots size (U % size) pair.2.slotCount
  let dev' : PackedDevState := {
    w.dev with
    usedCursor          := nextUsed
    completedSinceCheck := w.dev.completedSinceCheck + pair.2.slotCount
    inFlight            := w.dev.inFlight.erase pair.2
    deviceOwnedSlots    := w.dev.deviceOwnedSlots.filter (fun i => !releasedSlots.contains i)
  }
  let writeFlag := if bytesWritten > 0 then VIRTQ_DESC_F_WRITE else 0#16
  let usedDesc : PackedDesc := {
    addr  := 0#64
    len   := BitVec.ofNat 32 bytesWritten
    id    := BitVec.ofNat 16 pair.2.bufferId
    flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
  }
  let ring' : PackedSharedRing := {
    w.ring with
    descRing := w.ring.descRing.set (U % size) usedDesc
  }
  let target : PackedCoupledWorld := {
    w with ring := ring', dev := dev', completedSlots := U + pair.2.slotCount
  }
  have hstep_q : stepPackedQueue pol ram w.dev (.completeUsed pair.2.bufferId bytesWritten) =
      (dev', .completed pair.2.bufferId bytesWritten usedAt) := by
    unfold stepPackedQueue
    have hnr : (PackedQueueAction.completeUsed pair.2.bufferId bytesWritten != .resetQueue &&
        w.dev.needsReset) = false := by simp [hinv.no_fault.1]
    rw [ite_eq_right (by simp [hnr])]
    dsimp only
    rw [hfind_eq]
    dsimp only
    rw [ite_eq_right (by simp [hinOrd_chk])]
    rw [ite_eq_right (by omega)]
    rw [ite_eq_right (by omega)]
    dsimp only [dev', usedAt, nextUsed, releasedSlots]
    rw [hinv.dev_used_eq, Strong.packedPos_advance, Strong.packedPos_index hsz U]
  have hdev_eq : stepPackedDevice pol ram w.ring w.dev (.completeUsed pair.2.bufferId bytesWritten) =
      (ring', dev', .completed pair.2.bufferId bytesWritten usedAt) := by
    dsimp only [stepPackedDevice]
    rw [hstep_q]
    dsimp only [ring', usedDesc, writeFlag, usedAt]
    rw [Strong.packedPos_index hsz U]
  have hcoupled_eq : stepPackedCoupled pol ram w act =
      (target, .devStep (.completed pair.2.bufferId bytesWritten usedAt)) :=
    hstep_act ring' dev' usedAt hdev_eq
  have hinv' : Strong.PackedCoupledInv pol ram target := by
    have hp := Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram w act hinv
    rw [hcoupled_eq] at hp
    exact hp.1
  have hused_idx : usedAt.index = U % size := Strong.packedPos_index hsz U
  have hhead_lt_ring : U % size < w.ring.descRing.length := by
    rw [hinv.ring_len]
    exact Nat.mod_lt _ hsz
  have hhead_lt_ph : U % size < phases.length := by
    rw [hph.len]
    exact Nat.mod_lt _ hsz
  have hus_bits := Strong.packedEncodeUsedFlags_bits_and_write
    pair.2.bufferId bytesWritten usedAt.wrapCounter (by rw [← hp_match.1]; exact hbid_u16) hbw_u32
  have hcommit : commit { world := w, phases := phases } .device [U % size] target =
      some { world := target, phases := phases.set (U % size) .used } := by
    have h := commit_eq_some (s := { world := w, phases := phases })
      (writer := .device) (slots := [U % size]) (target := target)
      (by simp [List.Nodup])
      (by simp [target, ring'])
      (by
        intro i hi
        simp only [List.mem_singleton] at hi
        subst hi
        simpa [target, ring'] using hhead_lt_ring)
      (by
        intro i hi
        simp only [List.mem_singleton] at hi
        subst hi
        exact hhead_lt_ph)
      (by
        intro j hj
        simp only [List.mem_singleton] at hj
        dsimp only [target, ring']
        rw [List.getElem?_set_ne (Ne.symm hj)])
      (by
        intro i hi
        simp only [List.mem_singleton] at hi
        subst hi
        simpa using available U (Nat.le_refl _) (by omega))
      (by
        intro i hi dOld dNew hOld hNew
        simp only [List.mem_singleton] at hi
        subst hi
        simp only [reduceCtorEq, ↓reduceIte]
        have huncomp := hinv.uncompleted_used U (Nat.le_refl _) (by omega)
        rw [hOld] at huncomp
        injection huncomp with hOld_used
        dsimp only [target, ring'] at hNew
        rw [List.getElem?_set_self hhead_lt_ring] at hNew
        injection hNew with hNew_eq
        subst hNew_eq
        rw [hus_bits.2.1, hOld_used]
        cases usedAt.wrapCounter <;> decide)
    simpa [List.foldl_cons, List.foldl_nil] using h
  let skipped := (packedChainSlots size (U % size) pair.2.slotCount).filter
    (fun i => ![U % size].contains i)
  have hmem_skipped : ∀ i, i ∈ skipped ↔
      ∃ j, 1 ≤ j ∧ j < pair.2.slotCount ∧ i = (U + j) % size := by
    intro i
    dsimp only [skipped]
    rw [List.mem_filter, Strong.mem_packedChainSlots_iff hsz]
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
      List.mem_singleton]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hne⟩
      rw [Nat.mod_add_mod] at hne ⊢
      by_cases hj0 : j = 0
      · subst hj0
        exact False.elim (hne (by simp))
      · exact ⟨j, by omega, hj, rfl⟩
    · rintro ⟨j, hj1, hj2, rfl⟩
      refine ⟨⟨j, hj2, (Nat.mod_add_mod U size j).symm⟩, ?_⟩
      exact (Strong.mod_ne_of_lt_sub (a := U) (b := U + j) (by omega) (by omega)).symm
  have hhead_not_skipped : U % size ∉ skipped := by
    rw [hmem_skipped]
    rintro ⟨j, hj1, hj2, hmod⟩
    exact Strong.mod_ne_of_lt_sub (a := U) (b := U + j) (by omega) (by omega) hmod
  have hskip_guard : skipped.all (fun i =>
      (phases.set (U % size) .used)[i]? == some .available) = true := by
    rw [List.all_eq_true]
    intro i hi
    obtain ⟨j, hj1, hj2, rfl⟩ := (hmem_skipped i).mp hi
    have hne : U % size ≠ (U + j) % size :=
      Strong.mod_ne_of_lt_sub (a := U) (b := U + j) (by omega) (by omega)
    rw [List.getElem?_set_ne hne, available (U + j) (by omega) (by omega)]
    rfl
  let phases' := skipped.foldl (fun ps i => ps.set i .skipped) (phases.set (U % size) .used)
  let t : State := { world := target, phases := phases' }
  have hfinish : finish { world := w, phases := phases } [usedAt.index] target = some t := by
    unfold finish
    simp only [bind, Option.bind, pure, guard]
    have hspan_eq : target.completedSlots - w.completedSlots = pair.2.slotCount := by
      dsimp only [target]
      omega
    rw [hused_idx, hcommit, hspan_eq, hinv.dev_used_eq, Strong.packedPos_index hsz U]
    rw [show (List.filter (fun i => ![U % size].contains i)
        (packedChainSlots size (U % size) pair.2.slotCount)) = skipped from rfl]
    simp only [hskip_guard, ↓reduceIte, t, phases', skipped]
  have hcomp_span : Strong.packedCompletedSpan wit.completedEntries = U - C := wit.comp_span
  have hunp_span : Strong.packedUnpoppedSpan wit.unpopped = P - A := wit.unpopped_span
  have hinF_eq_wit : w.dev.inFlight = wit.inFlightPairs.map Prod.snd := wit.inflight_eq
  refine ⟨t, ?_, ?_, by rw [hcoupled_eq]⟩
  · rw [hstep_own target usedAt hcoupled_eq, hfinish]
  · let newComp : Strong.PackedCompletedEntry := { req := pair.1, writtenBytes := bytesWritten }
    let cs' := wit.completedEntries ++ [newComp]
    let inF' := wit.inFlightPairs.erase pair
    have hnot_old : ∀ q, C ≤ q → q < U → q % size ≠ U % size ∧ q % size ∉ skipped := by
      intro q hlo hhi
      refine ⟨Strong.mod_ne_of_lt_sub hhi (by omega), ?_⟩
      rw [hmem_skipped]
      rintro ⟨j, hj1, hj2, hmod⟩
      exact Strong.mod_ne_of_lt_sub (a := q) (b := U + j) (by omega) (by omega) hmod
    have hnot_rem : ∀ q, U + pair.2.slotCount ≤ q → q < P →
        q % size ≠ U % size ∧ q % size ∉ skipped := by
      intro q hlo hhi
      refine ⟨(Strong.mod_ne_of_lt_sub (a := U) (b := q) (by omega) (by omega)).symm, ?_⟩
      rw [hmem_skipped]
      rintro ⟨j, hj1, hj2, hmod⟩
      exact Strong.mod_ne_of_lt_sub (a := U + j) (b := q) (by omega) (by omega) hmod.symm
    have hnot_free : ∀ x, x < size → (∀ q, C ≤ q → q < P → x ≠ q % size) →
        x ≠ U % size ∧ x ∉ skipped := by
      intro x _ hfree
      refine ⟨hfree U hC_le_U (by omega), ?_⟩
      rw [hmem_skipped]
      rintro ⟨j, hj1, hj2, rfl⟩
      exact hfree (U + j) (by omega) (by omega) rfl
    have hph_eq_old : ∀ x, x ≠ U % size → x ∉ skipped → phases'[x]? = phases[x]? := by
      intro x hne hns
      dsimp only [phases']
      rw [foldl_set_getElem?, List.length_set, ite_eq_right (by intro hc; exact hns hc.1),
        List.getElem?_set_ne hne.symm]
    have hph' : ∀ next : Strong.PackedCoupledWitness pol ram t.world,
        next.completedEntries = cs' → t.PhasesOk next := by
      intro next entries
      refine {
        len := by
          dsimp only [t, phases']
          rw [foldl_set_length, List.length_set, hph.len]
        completed := by
          have hcu_eq : C + Strong.packedCompletedSpan wit.completedEntries = U := by
            rw [hcomp_span]
            omega
          rw [entries]
          refine completedPhasesOk_append (s := ⟨w, phases⟩) (t := t) (cur := C)
            (cs := wit.completedEntries) (extra := [newComp]) hph.completed rfl
            (fun c hc => (wit.reqs_valid c.req (witness_mem_completed wit hc)).1) ?_ ?_
          · intro q hlo hhi
            rw [hcu_eq] at hhi
            obtain ⟨hne, hns⟩ := hnot_old q hlo hhi
            exact hph_eq_old (q % size) hne hns
          refine ⟨?_, ?_, ?_⟩
          · dsimp only [t, phases', target]
            rw [foldl_set_getElem?, List.length_set,
              ite_eq_right (by intro hc; exact hhead_not_skipped hc.1),
              List.getElem?_set_self hhead_lt_ph]
          · intro j hj1 hj2
            dsimp only [newComp] at hj2
            rw [hp_match.2.1] at hj2
            have hmem_sk : (U + j) % size ∈ skipped :=
              (hmem_skipped _).mpr ⟨j, hj1, hj2, rfl⟩
            have hlt_ph : (U + j) % size < phases.length := by
              rw [hph.len]
              exact Nat.mod_lt _ hsz
            dsimp only [t, phases', target]
            rw [foldl_set_getElem?, List.length_set, ite_eq_left ⟨hmem_sk, hlt_ph⟩]
          · change U + pair.1.slotCount = U + pair.2.slotCount
            rw [hp_match.2.1]
        available := by
          intro q hlo hhi
          obtain ⟨hne, hns⟩ := hnot_rem q hlo hhi
          rw [hph_eq_old (q % size) hne hns]
          exact available q (Nat.le_trans (Nat.le_add_right U pair.2.slotCount) hlo) hhi
        free := by
          intro x hx hfree
          obtain ⟨hne, hns⟩ := hnot_free x hx hfree
          rw [hph_eq_old x hne hns]
          exact hph.free x hx hfree
      }
    refine coupled_of_expected hinv' (cs := cs') (inF := inF') (unp := wit.unpopped)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ hph' ?_
    · have hcu_eq : C + Strong.packedCompletedSpan wit.completedEntries = U := by
        rw [hcomp_span]
        omega
      have hwin : Strong.packedCompletedSpan wit.completedEntries + newComp.req.slotCount ≤ size := by
        rw [hcomp_span]
        dsimp only [newComp]
        rw [hp_match.2.1]
        omega
      have hsnoc := Strong.PackedCompletedListOk_snoc (cNew := newComp) hsz hinv.ring_len
        wit.completed_ok hsc_pos1
        (by dsimp only [newComp]; rw [hp_match.2.2.2.2]; exact hbw_cap) hwin
      dsimp only [newComp] at hsnoc
      rw [hcu_eq, hp_match.1] at hsnoc
      exact hsnoc
    · dsimp only [t, target, cs', newComp]
      unfold Strong.packedCompletedSpan
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
      unfold Strong.packedCompletedSpan at hcomp_span
      rw [hp_match.2.1]
      omega
    · intro c hc
      rcases List.mem_append.mp hc with hc_old | hc_new
      · exact witness_mem_completed wit hc_old
      · simp only [List.mem_singleton] at hc_new
        subst hc_new
        exact hp1_act
    · dsimp only [t, target, dev', inF']
      rw [hinF_eq_wit]
      exact (Strong.map_snd_erase_of_nodup_pair
        (fun r => r.bufferId) (fun r => r.bufferId)
        (fun p hp => (wit.inflight_match p hp).1)
        hinF1_nodup hp_mem).symm
    · intro p hp
      have hp' := (Strong.mem_erase_iff_of_nodup_key
        (fun q => q.1.bufferId) hinF1_nodup pair p).mp hp
      exact (wit.inflight_match p hp'.1).1
    · intro p hp
      have hp' := (Strong.mem_erase_iff_of_nodup_key
        (fun q => q.1.bufferId) hinF1_nodup pair p).mp hp
      exact witness_mem_inFlight wit hp'.1
    · dsimp only [t, target, ring', dev', inF']
      apply Strong.PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok
      · intro q hq
        exact ((Strong.mem_erase_iff_of_nodup_key
          (fun z => z.1.bufferId) hinF1_nodup pair q).mp hq).1
      · intro q hlo hhi
        dsimp only at hlo hhi
        rw [hunp_span] at hhi
        have hne_mod : U % size ≠ q % size :=
          Strong.mod_ne_of_lt_sub (by omega) (by omega)
        exact List.getElem?_set_ne hne_mod
      · intro _ _ _; rfl
    · exact hunp_span
    · intro e he
      exact witness_mem_unpopped wit he
    · intro hio
      have hh := hinOrd hio
      cases hps : wit.inFlightPairs with
      | nil => rw [hps] at hh; cases hh
      | cons first rest =>
        rw [hps] at hh
        injection hh with hfeq
        subst hfeq
        have hord := hfifo hio
        rw [hps] at hord
        dsimp only [target, cs', inF', newComp]
        rw [hps, List.erase_cons_head]
        simpa [List.append_assoc] using hord

/-- Single-step simulation of `devCompleteHead` under `Coupled`, covering both empty-queue
    rejection (`.devIdle`) and head completion (with `bytesWritten` capped to `writableCap`). -/
@[oasis_helper]
theorem step_devCompleteHead_simulates
    {pol : QueuePolicy} {ram : RamLayout} {s : State}
    (bytesWritten : Nat) (h : Coupled pol ram s) :
    ∃ t, step pol ram s (.devCompleteHead bytesWritten) = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world (.devCompleteHead bytesWritten)).1 := by
  rcases h with ⟨hinv, wit, hph, hfifo⟩
  cases hps : wit.inFlightPairs with
  | nil =>
    have hinF_nil : s.world.dev.inFlight = [] := by
      rw [wit.inflight_eq, hps]
      rfl
    exact step_devIdle_simulates ⟨hinv, wit, hph, hfifo⟩
      (by intro hc; cases hc) (by intro hc; cases hc)
      (by simp [stepPackedCoupled, hinF_nil])
  | cons first rest =>
    have hfirst_mem : first ∈ wit.inFlightPairs := by rw [hps]; simp
    have hinF_cons : s.world.dev.inFlight = first.2 :: rest.map Prod.snd := by
      rw [wit.inflight_eq, hps]
      rfl
    have hmatch := wit.inflight_match first hfirst_mem
    have ⟨_, _, hcap_u32⟩ := wit.reqs_valid first.1 (witness_mem_inFlight wit hfirst_mem)
    have hcapped_cap : min bytesWritten first.2.writableCap ≤ first.2.writableCap :=
      Nat.min_le_right _ _
    have hcapped_u32 : min bytesWritten first.2.writableCap < U32_MOD := by
      rw [← hmatch.2.2.2.2] at hcapped_cap
      omega
    refine step_completeUsed_simulates hinv hph hfifo hfirst_mem
      (fun _ => by rw [hps]; rfl) hcapped_cap hcapped_u32 ?_ ?_
    · intro ring' dev' usedAt hdev
      simp [stepPackedCoupled, hinF_cons, hdev]
    · intro target usedAt hsc
      simp [step, hsc]

/-- Single-step simulation of `devCompleteById` under `Coupled`, covering `VIRTIO_F_IN_ORDER`
    head enforcement, out-of-order completion, and all rejection (`.devIdle`) paths. -/
@[oasis_helper]
theorem step_devCompleteById_simulates
    {pol : QueuePolicy} {ram : RamLayout} {s : State}
    (bufferId bytesWritten : Nat) (h : Coupled pol ram s) :
    ∃ t, step pol ram s (.devCompleteById bufferId bytesWritten) = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world (.devCompleteById bufferId bytesWritten)).1 := by
  rcases h with ⟨hinv, wit, hph, hfifo⟩
  by_cases hio : s.world.dev.cfg.features.inOrder = true
  · cases hps : wit.inFlightPairs with
    | nil =>
      have hinF_nil : s.world.dev.inFlight = [] := by
        rw [wit.inflight_eq, hps]
        rfl
      exact step_devIdle_simulates ⟨hinv, wit, hph, hfifo⟩
        (by intro hc; cases hc) (by intro hc; cases hc)
        (by simp [stepPackedCoupled, hio, hinF_nil])
    | cons first rest =>
      have hinF_cons : s.world.dev.inFlight = first.2 :: rest.map Prod.snd := by
        rw [wit.inflight_eq, hps]
        rfl
      by_cases hcond : (first.2.bufferId == bufferId &&
          decide (bytesWritten ≤ first.2.writableCap) &&
          decide (bytesWritten < U32_MOD)) = true
      · have hcond' := hcond
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond'
        rcases hcond' with ⟨⟨hbid, hbw_cap⟩, hbw_u32⟩
        have hfirst_mem : first ∈ wit.inFlightPairs := by rw [hps]; simp
        refine step_completeUsed_simulates hinv hph hfifo hfirst_mem
          (fun _ => by rw [hps]; rfl) hbw_cap hbw_u32 ?_ ?_
        · intro ring' dev' usedAt hdev
          dsimp only [stepPackedCoupled]
          rw [hio, ite_eq_left rfl, hinF_cons]
          dsimp only
          rw [ite_eq_left hcond, ← hbid, hdev]
        · intro target usedAt hsc
          simp [step, hsc]
      · exact step_devIdle_simulates ⟨hinv, wit, hph, hfifo⟩
          (by intro hc; cases hc) (by intro hc; cases hc)
          (by simp [stepPackedCoupled, hio, hinF_cons, hcond])
  · cases hf : s.world.dev.inFlight.find? (fun r => r.bufferId == bufferId) with
    | none =>
      exact step_devIdle_simulates ⟨hinv, wit, hph, hfifo⟩
        (by intro hc; cases hc) (by intro hc; cases hc)
        (by simp [stepPackedCoupled, hio, hf])
    | some ireq =>
      by_cases hcond : (decide (bytesWritten ≤ ireq.writableCap) &&
          decide (bytesWritten < U32_MOD)) = true
      · have hcond' := hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
        have hireq_mem : ireq ∈ s.world.dev.inFlight := List.mem_of_find?_eq_some hf
        have hbeq : (ireq.bufferId == bufferId) = true :=
          List.find?_some (p := fun r : PackedInFlightReq => r.bufferId == bufferId) hf
        have hbid : ireq.bufferId = bufferId := beq_iff_eq.mp hbeq
        rw [wit.inflight_eq, List.mem_map] at hireq_mem
        rcases hireq_mem with ⟨pair, hp_mem, hp2_eq⟩
        subst hp2_eq
        refine step_completeUsed_simulates hinv hph hfifo hp_mem
          (fun h' => absurd h' hio) hcond'.1 hcond'.2 ?_ ?_
        · intro ring' dev' usedAt hdev
          dsimp only [stepPackedCoupled]
          rw [ite_eq_right hio, hf]
          dsimp only
          rw [ite_eq_left hcond, ← hbid, hdev]
        · intro target usedAt hsc
          simp [step, hsc]
      · exact step_devIdle_simulates ⟨hinv, wit, hph, hfifo⟩
          (by intro hc; cases hc) (by intro hc; cases hc)
          (by simp [stepPackedCoupled, hio, hf, hcond])

section Nonvacuity

private def testRam : RamLayout := { ranges := [⟨0, 0x100000⟩] }

private def testCfg (sz : Nat) (inOrder : Bool) : VqConfig := {
  size := sz, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000
  features := { ringPacked := true, indirectDesc := true, inOrder }
}

private def testAdvance (s : State) (act : PackedCoupledAction) : Option State :=
  step {} testRam s act

-- Non-power-of-two size 3: out-of-order completion of a 2-slot wrap-spanning request (slots 2, 0).
private example :
    (do
      let s0 := init (testCfg 3 false)
      let s1 ← testAdvance s0 (.drvPublishDirect 10 [] [⟨0x4000, 8⟩])
      let s2 ← testAdvance s1 .devPopAvail
      let s3 ← testAdvance s2 (.devCompleteHead 4)
      let s4 ← testAdvance s3 .drvConsumeUsed
      let s5 ← testAdvance s4 (.drvPublishDirect 11 [] [⟨0x4000, 8⟩])
      let s6 ← testAdvance s5 (.drvPublishDirect 22 [⟨0x5000, 4⟩] [⟨0x6000, 12⟩])
      let s7 ← testAdvance s6 .devPopAvail
      let s8 ← testAdvance s7 .devPopAvail
      let s9 ← testAdvance s8 (.devCompleteById 22 9)
      let s10 ← testAdvance s9 (.devCompleteHead 99)
      pure (s9.phases, s9.world.completedSlots,
            s9.world = (stepPackedCoupled {} testRam s8.world (.devCompleteById 22 9)).1,
            s10.phases, s10.world.completedSlots,
            s10.world = (stepPackedCoupled {} testRam s9.world (.devCompleteHead 99)).1)) =
    some ([.available, .used, .skipped], 3, true, [.used, .used, .skipped], 4, true) := by decide

-- IN_ORDER: out-of-order devCompleteById is rejected (state unchanged); head completion succeeds.
private example :
    (do
      let s0 := init (testCfg 3 true)
      let s1 ← testAdvance s0 (.drvPublishDirect 11 [] [⟨0x4000, 8⟩])
      let s2 ← testAdvance s1 (.drvPublishDirect 22 [] [⟨0x5000, 12⟩])
      let s3 ← testAdvance s2 .devPopAvail
      let s4 ← testAdvance s3 .devPopAvail
      let sRej ← testAdvance s4 (.devCompleteById 22 4)
      let sOk ← testAdvance s4 (.devCompleteById 11 4)
      let sEmpty ← testAdvance (init (testCfg 1 false)) (.devCompleteHead 4)
      pure (sRej = s4, sOk.phases, sOk.world.completedSlots, sEmpty = init (testCfg 1 false))) =
    some (true, [.used, .available, .driver], 1, true) := by decide

end Nonvacuity

end LeanVirtio.PackedOwnership
