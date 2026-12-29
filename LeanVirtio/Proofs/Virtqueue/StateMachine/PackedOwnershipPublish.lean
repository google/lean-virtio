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
Coupled simulation theorems for Packed driver publication transitions
(`drvPublishDirect` and `drvPublishIndirect`, §2.8.6, §2.8.7, §2.8.16–17, §2.8.21).
-/

module

public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipCoupling
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipCoupling
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedReplay
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedReplay
import LeanVirtio.Proofs.Basic
import LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
import LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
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

private theorem packedDescStride_eq : packedDescStride = 16 := rfl

/-- Generalization of `Strong.PackedCoupledInv.availBit_at_published` to every free slot
    `k ∈ [P .. P + size)` ahead of the driver's publish cursor. -/
private theorem availBit_at_free_slot {pol : QueuePolicy} {ram : RamLayout}
    {w : PackedCoupledWorld} (hinv : Strong.PackedCoupledInv pol ram w)
    {k : Nat} (hlo : w.publishedSlots ≤ k) (hhi : k < w.publishedSlots + w.dev.cfg.size) :
    ∃ d, w.ring.descRing[k % w.dev.cfg.size]? = some d ∧
      d.availBit = !(Strong.packedPos w.dev.cfg.size k).wrapCounter := by
  have ⟨hsz, _⟩ := Strong.packedWF_size_bounds hinv.wf
  have hmod_lt : k % w.dev.cfg.size < w.ring.descRing.length := by
    rw [hinv.ring_len]
    exact Nat.mod_lt _ hsz
  refine ⟨w.ring.descRing[k % w.dev.cfg.size]'hmod_lt, List.getElem?_eq_getElem hmod_lt, ?_⟩
  by_cases hk_lt : k < w.dev.cfg.size
  · have hunt := hinv.untouched_avail k hlo hk_lt
    have hmod_eq : k % w.dev.cfg.size = k := Nat.mod_eq_of_lt hk_lt
    rw [← hmod_eq, List.getElem?_eq_getElem hmod_lt] at hunt
    dsimp only [Option.map] at hunt
    injection hunt with hab
    rw [hab, Strong.packedPos_wrap_lt_size hk_lt]
    rfl
  · have hwin := hinv.window_avail (k - w.dev.cfg.size) (by omega) (by omega) (by omega)
    have hk_split : k = (k - w.dev.cfg.size) + w.dev.cfg.size := by omega
    have hmod_eq : (k - w.dev.cfg.size) % w.dev.cfg.size = k % w.dev.cfg.size := by
      conv => rhs; rw [hk_split, Nat.add_mod_right]
    rw [hmod_eq, List.getElem?_eq_getElem hmod_lt] at hwin
    dsimp only [Option.map] at hwin
    injection hwin with hab
    rw [hab]
    conv => rhs; rw [hk_split, Strong.packedPos_wrap_shift_size hsz (k - w.dev.cfg.size)]
    simp only [Bool.not_not]

/-- Shared simulation core for accepted direct and indirect Packed publications. -/
private theorem publish_core_simulates {pol : QueuePolicy} {ram : RamLayout} {s : State}
    {pairs indDescs : List (Nat × PackedDesc)}
    {req : PackedDrvActiveReq} {vc : ValidatedPackedChain}
    {ring' : PackedSharedRing} {drv' : PackedDriverState}
    (h : Coupled pol ram s)
    (hring_eq : ring' = {
      s.world.ring with
      descRing := writeIndexedEntries s.world.ring.descRing pairs
      indTables := setIndTable s.world.ring.indTables
        (s.world.publishedSlots % s.world.dev.cfg.size) indDescs
    })
    (hdrv_eq : drv' = {
      s.world.drv with
      availCursor := Strong.packedPos s.world.dev.cfg.size (s.world.publishedSlots + req.slotCount)
      publishedSlotsSinceNotify := s.world.drv.publishedSlotsSinceNotify + req.slotCount
      usedSlotsInRing := s.world.drv.usedSlotsInRing + req.slotCount
      activeReqs := s.world.drv.activeReqs ++ [req]
    })
    (hinv' : Strong.PackedCoupledInv pol ram
      { s.world with ring := ring', drv := drv', publishedSlots := s.world.publishedSlots + req.slotCount })
    (hsc_pos : 0 < req.slotCount)
    (hspace : s.world.drv.usedSlotsInRing + req.slotCount ≤ s.world.dev.cfg.size)
    (hpairs_slots : pairs.map Prod.fst =
      packedChainSlots s.world.dev.cfg.size
        (s.world.publishedSlots % s.world.dev.cfg.size) req.slotCount)
    (hpairs_bits : ∀ p ∈ pairs, ∃ i < req.slotCount,
      p.1 = (s.world.publishedSlots + i) % s.world.dev.cfg.size ∧
      p.2.availBit = (Strong.packedPos s.world.dev.cfg.size (s.world.publishedSlots + i)).wrapCounter ∧
      p.2.usedBit = !(Strong.packedPos s.world.dev.cfg.size (s.world.publishedSlots + i)).wrapCounter)
    (hspec : packedChainSpecWithIndirect pol.chainPolicy s.world.dev.cfg ram
      (oracleOfPackedList pairs) (oracleOfPackedList indDescs)
      (Strong.packedPos s.world.dev.cfg.size s.world.publishedSlots) = .ok (some vc))
    (hvc_bid : vc.bufferId = req.bufferId)
    (hvc_next : vc.nextAvail =
      Strong.packedPos s.world.dev.cfg.size (s.world.publishedSlots + req.slotCount))
    (hreq_rd : req.readable = vc.readable)
    (hreq_wr : req.writable = vc.writable)
    (hreq_cap : req.writableCap = (vc.writable.map GuestRange.len).sum)
    (hreq_ireg : req.indirectTableRange = vc.indirectTableRange)
    (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
    (hring_disj : pol.forbidBufferRingAliasing = true →
      packedChainRingDisjoint s.world.dev.cfg vc = true ∧
      packedIndirectTableRingDisjoint s.world.dev.cfg vc.indirectTableRange = true)
    (hself_disj : pol.forbidBufferSelfAliasing = true →
      chainWritableNoSelfAlias vc.readable vc.writable = true ∧
      indirectTableWritableDisjoint vc.writable vc.indirectTableRange = true ∧
      packedDrvCrossActiveNoAlias s.world.drv.activeReqs vc.readable vc.writable vc.indirectTableRange = true) :
    let target : PackedCoupledWorld :=
      { s.world with ring := ring', drv := drv', publishedSlots := s.world.publishedSlots + req.slotCount }
    ∃ t,
      commit s .driver
        ((packedChainSlots s.world.drv.cfg.size s.world.drv.availCursor.index req.slotCount).rotateLeft 1)
        target = some t ∧
      Coupled pol ram t ∧
      t.world = target := by
  intro target
  rcases h with ⟨hinv, wit, hph, hfifo⟩
  have ⟨hsz, _⟩ := Strong.packedWF_size_bounds hinv.wf
  have hslots_eq :
      packedChainSlots s.world.drv.cfg.size s.world.drv.availCursor.index req.slotCount =
        packedChainSlots s.world.dev.cfg.size
          (s.world.publishedSlots % s.world.dev.cfg.size) req.slotCount := by
    rw [hinv.cfg_eq, hinv.drv_avail_eq, Strong.packedPos_index hsz]
  let slots := packedChainSlots s.world.dev.cfg.size
    (s.world.publishedSlots % s.world.dev.cfg.size) req.slotCount
  rw [hinv.drv_slots_eq] at hspace
  have hsc_le : req.slotCount ≤ s.world.dev.cfg.size := by
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  have hp_cap : s.world.publishedSlots + req.slotCount ≤
      s.world.consumedSlots + s.world.dev.cfg.size := by
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  have hslots_nodup : slots.Nodup := Strong.packedChainSlots_nodup hsz hsc_le
  have hrot_perm : (slots.rotateLeft 1).Perm slots := by
    unfold List.rotateLeft
    dsimp only
    split
    · exact List.Perm.refl _
    · exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  have hrot_mem : ∀ j, j ∈ slots.rotateLeft 1 ↔ j ∈ slots := fun _ => hrot_perm.mem_iff
  have hrot_nodup : (slots.rotateLeft 1).Nodup := hrot_perm.nodup_iff.mpr hslots_nodup
  have hpairs_nodup : (pairs.map Prod.fst).Nodup := by
    rw [hpairs_slots]
    exact hslots_nodup
  have hslot_unfold : ∀ i ∈ slots, ∃ j < req.slotCount, i = (s.world.publishedSlots + j) % s.world.dev.cfg.size := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := (Strong.mem_packedChainSlots_iff hsz).mp hi
    exact ⟨j, hj, Nat.mod_add_mod s.world.publishedSlots s.world.dev.cfg.size j⟩
  have hold_not_in_slots : ∀ q, s.world.consumedSlots ≤ q → q < s.world.publishedSlots →
      q % s.world.dev.cfg.size ∉ slots := by
    intro q hq_lo hq_hi hmem
    obtain ⟨j, hj, hmod⟩ := hslot_unfold _ hmem
    exact Strong.mod_ne_of_lt_sub (a := q) (b := s.world.publishedSlots + j)
      (by omega) (by omega) hmod
  have hpairs_bnd : ∀ p ∈ pairs, p.1 < s.world.ring.descRing.length := by
    intro p hp
    rw [hinv.ring_len]
    obtain ⟨j, _, hp1, _, _⟩ := hpairs_bits p hp
    rw [hp1]
    exact Nat.mod_lt _ hsz
  have hcommit : commit s .driver (slots.rotateLeft 1) target =
      some {
        world := target
        phases := (slots.rotateLeft 1).foldl (fun ps i => ps.set i .available) s.phases
      } := by
    apply commit_eq_some hrot_nodup
    · dsimp only [target]
      rw [hring_eq, Strong.writeIndexedEntries_length]
    · intro i hi
      obtain ⟨j, _, rfl⟩ := hslot_unfold i ((hrot_mem i).mp hi)
      rw [hinv'.ring_len]
      exact Nat.mod_lt _ hsz
    · intro i hi
      obtain ⟨j, _, rfl⟩ := hslot_unfold i ((hrot_mem i).mp hi)
      rw [hph.len]
      exact Nat.mod_lt _ hsz
    · intro j hj
      have hj_not : j ∉ pairs.map Prod.fst := by
        rw [hpairs_slots]
        exact fun hmem => hj ((hrot_mem j).mpr hmem)
      dsimp only [target]
      rw [hring_eq]
      exact (Strong.writeIndexedEntries_getElem?_not_mem s.world.ring.descRing pairs j hj_not).symm
    · intro i hi
      obtain ⟨j, hj, rfl⟩ := hslot_unfold i ((hrot_mem i).mp hi)
      apply hph.free _ (Nat.mod_lt _ hsz)
      intro q hq_lo hq_hi hmod
      exact Strong.mod_ne_of_lt_sub (a := q) (b := s.world.publishedSlots + j)
        (by omega) (by omega) hmod.symm
    · intro i hi dOld dNew hOld hNew
      obtain ⟨j, hj, hi_eq⟩ := hslot_unfold i ((hrot_mem i).mp hi)
      have hfree := availBit_at_free_slot hinv (k := s.world.publishedSlots + j) (by omega) (by omega)
      obtain ⟨dOld', hOld', hOld_ab⟩ := hfree
      rw [← hi_eq] at hOld'
      have hdOld_eq : dOld = dOld' := Option.some.inj (hOld.symm.trans hOld')
      subst hdOld_eq
      have hi_pairs : i ∈ pairs.map Prod.fst := by
        rw [hpairs_slots]
        exact (hrot_mem i).mp hi
      rcases List.mem_map.mp hi_pairs with ⟨p, hp_mem, hp_fst⟩
      obtain ⟨j', hj', hp1', hp_ab, _⟩ := hpairs_bits p hp_mem
      have hjj' : s.world.publishedSlots + j' = s.world.publishedSlots + j :=
        Strong.eq_of_mod_eq_in_window (size := s.world.dev.cfg.size) (base := s.world.publishedSlots)
          (by omega) (by omega) (by omega) (by omega) (hp1'.symm.trans (hp_fst.trans hi_eq))
      have hj_eq : j' = j := by omega
      subst hj_eq
      have hget_p := Strong.writeIndexedEntries_getElem?_of_nodup
        s.world.ring.descRing pairs hpairs_nodup hpairs_bnd p hp_mem
      rw [hp_fst] at hget_p
      dsimp only [target] at hNew
      rw [hring_eq] at hNew
      have hdNew_eq : dNew = p.2 := Option.some.inj (hNew.symm.trans hget_p)
      subst hdNew_eq
      simp [hp_ab, hOld_ab]
  let phases' := (slots.rotateLeft 1).foldl (fun ps i => ps.set i .available) s.phases
  let t : State := { world := target, phases := phases' }
  refine ⟨t, ?_, ?_, rfl⟩
  · rw [hslots_eq]
    exact hcommit
  let newEntry : Strong.PackedUnpoppedEntry := {
    req := req
    vc := vc
    chainDescs := pairs
    indDescs := indDescs
  }
  apply coupled_of_expected hinv'
    (cs := wit.completedEntries)
    (inF := wit.inFlightPairs)
    (unp := wit.unpopped ++ [newEntry])
  · apply Strong.PackedCompletedListOk_congr wit.completed_ok
    intro q hq_lo hq_hi
    rw [wit.comp_span] at hq_hi
    have hqp : q < s.world.publishedSlots := by
      have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
    have hnot : q % s.world.dev.cfg.size ∉ pairs.map Prod.fst := by
      rw [hpairs_slots]
      exact hold_not_in_slots q hq_lo hqp
    dsimp only [t, target]
    rw [hring_eq]
    exact Strong.writeIndexedEntries_getElem?_not_mem _ _ _ hnot
  · exact wit.comp_span
  · intro c hc
    dsimp only [t, target]
    rw [hdrv_eq]
    exact List.mem_append_left [req] (witness_mem_completed wit hc)
  · exact wit.inflight_eq
  · intro p hp
    exact (wit.inflight_match p hp).1
  · intro p hp
    dsimp only [t, target]
    rw [hdrv_eq]
    exact List.mem_append_left [req] (witness_mem_inFlight wit hp)
  · have hspan_eq : s.world.poppedSlots + Strong.packedUnpoppedSpan wit.unpopped =
        s.world.publishedSlots := by
      rw [wit.unpopped_span]
      have := hinv.a_le_p
      omega
    dsimp only [t, target]
    rw [hring_eq]
    apply Strong.PackedUnpoppedListOk_append_singleton hsz wit.unpopped_ok
    · intro q hq_lo hq_hi
      rw [hspan_eq] at hq_hi
      have hnot : q % s.world.dev.cfg.size ∉ pairs.map Prod.fst := by
        rw [hpairs_slots]
        exact hold_not_in_slots q (by have := hinv.c_le_u; have := hinv.u_le_a; omega) hq_hi
      exact Strong.writeIndexedEntries_getElem?_not_mem _ _ _ hnot
    · intro q hq_lo hq_hi
      rw [hspan_eq] at hq_hi
      have hne_slot : s.world.publishedSlots % s.world.dev.cfg.size ≠ q % s.world.dev.cfg.size :=
        (Strong.mod_ne_of_lt_sub hq_hi (by have := hinv.c_le_u; have := hinv.u_le_a; omega)).symm
      exact Strong.setIndTable_lookup_ne _ _ _ indDescs hne_slot
    · intro hspol e he
      obtain ⟨_, _, hcross⟩ := hself_disj hspol
      obtain ⟨_, hall_act⟩ := Strong.packedDrvCrossActiveNoAlias_unpack (vc := vc) hcross
      exact hall_act e.req (witness_mem_unpopped wit he)
    · rw [hspan_eq]
      dsimp only [newEntry]
      refine ⟨hsc_pos, hpairs_slots, ?_, ?_, hspec, hvc_bid, hvc_next,
        hreq_rd, hreq_wr, hreq_cap, hreq_ireg, hlim, hring_disj, ?_, trivial⟩
      · intro p hp
        exact Strong.writeIndexedEntries_getElem?_of_nodup
          s.world.ring.descRing pairs hpairs_nodup hpairs_bnd p hp
      · exact Strong.setIndTable_lookup_self _ _ indDescs
      · intro hspol
        obtain ⟨hs1, hs2, hcross⟩ := hself_disj hspol
        obtain ⟨hind_rd, hall_act⟩ := Strong.packedDrvCrossActiveNoAlias_unpack (vc := vc) hcross
        refine ⟨hs1, hs2, hind_rd, ?_, fun _ hmem => False.elim (List.not_mem_nil hmem)⟩
        intro p hp
        exact hall_act p.1 (witness_mem_inFlight wit hp)
  · have hsp := wit.unpopped_span
    unfold Strong.packedUnpoppedSpan at hsp ⊢
    dsimp only [t, target, newEntry]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
    have := hinv.a_le_p
    omega
  · intro e he
    dsimp only [t, target]
    rw [hdrv_eq]
    rcases List.mem_append.mp he with he_old | he_new
    · exact List.mem_append_left [req] (witness_mem_unpopped wit he_old)
    · simp only [List.mem_singleton] at he_new
      subst he_new
      exact List.mem_append_right _ (by simp [newEntry])
  · intro next entries
    refine {
      len := by
        dsimp only [t, phases']
        rw [foldl_set_length]
        exact hph.len
      completed := by
        rw [entries]
        apply completedPhasesOk_congr (s := s) (t := t) hph.completed rfl rfl
        · intro c hc
          exact (wit.reqs_valid c.req (witness_mem_completed wit hc)).1
        · intro q hq_lo hq_hi
          rw [wit.comp_span] at hq_hi
          have hqp : q < s.world.publishedSlots := by
            have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
          have hnot : q % s.world.dev.cfg.size ∉ slots.rotateLeft 1 :=
            fun hmem => hold_not_in_slots q hq_lo hqp ((hrot_mem _).mp hmem)
          dsimp only [t, phases']
          rw [foldl_set_getElem?]
          simp [hnot]
      available := by
        intro q hq_lo hq_hi
        dsimp only [t, target, phases'] at *
        rw [foldl_set_getElem?]
        by_cases hqp : q < s.world.publishedSlots
        · have hnot : q % s.world.dev.cfg.size ∉ slots.rotateLeft 1 :=
            fun hmem => hold_not_in_slots q (by have := hinv.c_le_u; omega) hqp ((hrot_mem _).mp hmem)
          simp only [hnot, false_and, ↓reduceIte]
          exact hph.available q hq_lo hqp
        · have hj : q - s.world.publishedSlots < req.slotCount := by omega
          have hmem_slots : q % s.world.dev.cfg.size ∈ slots := by
            rw [Strong.mem_packedChainSlots_iff hsz]
            refine ⟨q - s.world.publishedSlots, hj, ?_⟩
            rw [Nat.mod_add_mod]
            congr 1
            omega
          have hmem : q % s.world.dev.cfg.size ∈ slots.rotateLeft 1 := (hrot_mem _).mpr hmem_slots
          have hlt_ph : q % s.world.dev.cfg.size < s.phases.length := by
            rw [hph.len]; exact Nat.mod_lt _ hsz
          simp [hmem, hlt_ph]
      free := by
        intro m hm hall
        dsimp only [t, target, phases'] at *
        have hnot : m ∉ slots.rotateLeft 1 := by
          intro hmem
          obtain ⟨j, hj, hm_eq⟩ := hslot_unfold m ((hrot_mem m).mp hmem)
          exact hall (s.world.publishedSlots + j)
            (by have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega)
            (by omega) hm_eq
        rw [foldl_set_getElem?]
        simp only [hnot, false_and, ↓reduceIte]
        exact hph.free m hm (fun q hq_lo hq_hi => hall q hq_lo (by omega))
    }
  · intro hio
    dsimp only [t, target, newEntry]
    rw [hdrv_eq]
    simp only [List.map_append, List.map_singleton, ← List.append_assoc, hfifo hio]

/-- Single-step coupled simulation for `.drvPublishDirect`, covering both rejection and
    accepted scatter-gather publication across arbitrary sizes, policies, and wraps. -/
@[oasis_helper]
theorem step_drvPublishDirect_simulates {pol : QueuePolicy} {ram : RamLayout} {s : State}
    (bufferId : Nat) (readable writable : List GuestRange)
    (h : Coupled pol ram s) :
    ∃ t,
      step pol ram s (.drvPublishDirect bufferId readable writable) = some t ∧
      Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world (.drvPublishDirect bufferId readable writable)).1 := by
  have hstep := Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    (.drvPublishDirect bufferId readable writable) h.1
  dsimp only [stepPackedCoupled] at hstep
  cases hpub : packedDrvPublishDirect pol ram s.world.ring s.world.drv bufferId readable writable with
  | none =>
    exact ⟨s, by simp [step, stepPackedCoupled, hpub, guard], h, by simp [stepPackedCoupled, hpub]⟩
  | some val =>
    rcases val with ⟨ring', drv', req⟩
    have hinv' : Strong.PackedCoupledInv pol ram
        { s.world with ring := ring', drv := drv', publishedSlots := s.world.publishedSlots + req.slotCount } := by
      simpa [hpub] using hstep.1
    have hinv := h.1
    have ⟨hsz, _⟩ := Strong.packedWF_size_bounds hinv.wf
    have hpub0 := hpub
    unfold packedDrvPublishDirect at hpub
    let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
    let slotCount := segs.length
    have hslen : slotCount = readable.length + writable.length := by simp [slotCount, segs]
    dsimp only at hpub
    split at hpub
    · cases hpub
    rename_i hg1
    split at hpub
    · cases hpub
    rename_i hg2
    split at hpub
    · cases hpub
    rename_i hg3
    split at hpub
    · cases hpub
    rename_i hg4
    injection hpub with hp1
    injection hp1 with hring' hp2
    injection hp2 with hdrv' hreq'
    have hsp_ok : s.world.drv.usedSlotsInRing + slotCount ≤ s.world.dev.cfg.size ∧ 0 < slotCount := by
      have hok : packedDrvSpaceBeforePublishOk s.world.drv.cfg.size s.world.drv.usedSlotsInRing slotCount = true := by
        revert hg2
        cases packedDrvSpaceBeforePublishOk s.world.drv.cfg.size s.world.drv.usedSlotsInRing slotCount <;> simp
      unfold packedDrvSpaceBeforePublishOk at hok
      rw [hinv.cfg_eq] at hok
      simpa [Bool.and_eq_true, decide_eq_true_eq] using hok
    have hbid_u16 : bufferId < U16_MOD := by
      revert hg1
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    have hbuf : packedDrvBufferPolicyOk pol ram s.world.drv.cfg s.world.drv.activeReqs
        (readable.length + writable.length) readable writable none = true := by
      rw [← hslen]
      revert hg4
      cases packedDrvBufferPolicyOk pol ram s.world.drv.cfg s.world.drv.activeReqs slotCount readable writable none <;> simp
    obtain ⟨hram_r, hram_w, hbounds_r, hbounds_w, _, hlim, hring_pol, hself_pol⟩ :=
      Strong.packedDrvBufferPolicyOk_unpack hbuf
    let pairs := packedDrvBuildDirectListAux s.world.dev.cfg.size bufferId
      (Strong.packedPos s.world.dev.cfg.size s.world.publishedSlots) segs
    have hpairs_slots : pairs.map Prod.fst =
        packedChainSlots s.world.dev.cfg.size (s.world.publishedSlots % s.world.dev.cfg.size) slotCount :=
      Strong.packedDrvBuildDirectListAux_slots hsz s.world.publishedSlots segs
    have hsc_req : slotCount = req.slotCount := by rw [← hreq']
    have hsc_le : slotCount ≤ s.world.dev.cfg.size := by
      rw [hinv.drv_slots_eq] at hsp_ok
      have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
    have hpairs_nd : (pairs.map Prod.fst).Nodup := by
      rw [hpairs_slots]
      exact Strong.packedChainSlots_nodup hsz hsc_le
    have hacc := Strong.packedDrvDirectChain_accepted pol s.world.dev.cfg ram bufferId
      s.world.publishedSlots readable writable hsz hbid_u16
      (by rw [← hslen]; exact hsp_ok.2) (by rw [← hslen]; exact hsc_le)
      hbounds_r hbounds_w hram_r hram_w
    dsimp only at hacc
    let vc : ValidatedPackedChain := {
      wireId := BitVec.ofNat 16 bufferId
      readable := readable.filter (fun r => r.len > 0)
      writable := writable.filter (fun w => w.len > 0)
      totalBytes := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
      nextAvail := Strong.packedPos s.world.dev.cfg.size (s.world.publishedSlots + (readable.length + writable.length))
      stepsVisited := readable.length + writable.length
      indirectTableRange := none
    }
    have hring_eq : ring' = {
        s.world.ring with
        descRing := writeIndexedEntries s.world.ring.descRing pairs
        indTables := setIndTable s.world.ring.indTables
          (s.world.publishedSlots % s.world.dev.cfg.size) [] } := by
      rw [← hring']
      dsimp only [pairs]
      rw [hinv.cfg_eq, hinv.drv_avail_eq]
      rw [Strong.packedDrvWriteTailThenHead_eq_writeIndexedEntries _ _ hpairs_nd,
          Strong.packedPos_index hsz]
    have hdrv_eq : drv' = {
        s.world.drv with
        availCursor := Strong.packedPos s.world.dev.cfg.size (s.world.publishedSlots + req.slotCount)
        publishedSlotsSinceNotify := s.world.drv.publishedSlotsSinceNotify + req.slotCount
        usedSlotsInRing := s.world.drv.usedSlotsInRing + req.slotCount
        activeReqs := s.world.drv.activeReqs ++ [req] } := by
      rw [← hdrv', ← hreq']
      dsimp only
      rw [hinv.cfg_eq, hinv.drv_avail_eq, Strong.packedPos_advance]
    obtain ⟨t, hcommit, ht_coup, ht_world⟩ := publish_core_simulates h hring_eq hdrv_eq hinv'
      (pairs := pairs) (indDescs := []) (req := req) (vc := vc)
      (by rw [← hsc_req]; exact hsp_ok.2)
      (by rw [← hsc_req]; exact hsp_ok.1)
      (by rw [← hsc_req]; exact hpairs_slots)
      (by
        intro p hp
        rw [← hsc_req]
        exact Strong.packedDrvBuildDirectListAux_entry_props hsz s.world.publishedSlots segs p hp)
      hacc
      (by
        rw [← hreq']
        dsimp only [vc, ValidatedPackedChain.bufferId]
        simp [BitVec.toNat_ofNat]
        unfold U16_MOD at hbid_u16
        omega)
      (by dsimp only [vc]; rw [← hslen, hsc_req])
      (by rw [← hreq'])
      (by rw [← hreq'])
      (by rw [← hreq'])
      (by rw [← hreq'])
      hlim
      (fun hrb => by
        obtain ⟨hd1, hd2, hd3, hd4⟩ := hring_pol hrb
        rw [hinv.cfg_eq] at hd1 hd2 hd3 hd4
        refine ⟨?_, hd4⟩
        unfold packedChainRingDisjoint
        dsimp only [vc]
        simp [hd1, hd2, hd3])
      (fun hsb => hself_pol hsb)
    refine ⟨t, ?_, ht_coup, ?_⟩
    · simpa [step, stepPackedCoupled, hpub0] using hcommit
    · simpa [stepPackedCoupled, hpub0] using ht_world

/-- Single-step coupled simulation for `.drvPublishIndirect`, covering both rejection and
    accepted 1-level indirect publication across arbitrary sizes, policies, and wraps. -/
@[oasis_helper]
theorem step_drvPublishIndirect_simulates {pol : QueuePolicy} {ram : RamLayout} {s : State}
    (bufferId : Nat) (indTableAddr : Addr) (readable writable : List GuestRange)
    (h : Coupled pol ram s) :
    ∃ t,
      step pol ram s (.drvPublishIndirect bufferId indTableAddr readable writable) = some t ∧
      Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world
        (.drvPublishIndirect bufferId indTableAddr readable writable)).1 := by
  have hstep := Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    (.drvPublishIndirect bufferId indTableAddr readable writable) h.1
  dsimp only [stepPackedCoupled] at hstep
  cases hpub : packedDrvPublishIndirect pol ram s.world.ring s.world.drv bufferId indTableAddr readable writable with
  | none =>
    exact ⟨s, by simp [step, stepPackedCoupled, hpub, guard], h, by simp [stepPackedCoupled, hpub]⟩
  | some val =>
    rcases val with ⟨ring', drv', req⟩
    have hinv' : Strong.PackedCoupledInv pol ram
        { s.world with ring := ring', drv := drv', publishedSlots := s.world.publishedSlots + req.slotCount } := by
      simpa [hpub] using hstep.1
    have hinv := h.1
    have ⟨hsz, hsz_le⟩ := Strong.packedWF_size_bounds hinv.wf
    have hpub0 := hpub
    unfold packedDrvPublishIndirect at hpub
    let indEntries := packedDrvBuildIndirectEntries readable writable
    let entryCount := indEntries.length
    let indReg : GuestRange := ⟨indTableAddr, 16 * entryCount⟩
    have hind_len : entryCount = readable.length + writable.length := by
      dsimp only [entryCount, indEntries, packedDrvBuildIndirectEntries]
      simp
    dsimp +instances only [packedDescStride_eq] at hpub
    split at hpub
    · cases hpub
    rename_i hg1
    split at hpub
    · cases hpub
    rename_i hg2
    split at hpub
    · cases hpub
    rename_i hg3
    split at hpub
    · cases hpub
    rename_i hg4
    split at hpub
    · cases hpub
    rename_i hg5
    injection hpub with hp1
    injection hp1 with hring' hp2
    injection hp2 with hdrv' hreq'
    have hfeat : s.world.dev.cfg.features.indirectDesc = true := by
      rw [← hinv.cfg_eq]
      cases hf : s.world.drv.cfg.features.indirectDesc
      · exfalso; apply hg1; simp [hf]
      · rfl
    have hbid_u16 : bufferId < U16_MOD := by
      revert hg2
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      omega
    have hcnt_pos : readable.length + writable.length > 0 := by
      dsimp only [entryCount, indEntries] at hind_len
      rw [← hind_len]
      revert hg2
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    have hcnt_le : readable.length + writable.length ≤ s.world.dev.cfg.size := by
      dsimp only [entryCount, indEntries] at hind_len
      rw [← hind_len, ← hinv.cfg_eq]
      revert hg2
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      omega
    have hsp_ok : s.world.drv.usedSlotsInRing + 1 ≤ s.world.dev.cfg.size := by
      have hok : packedDrvSpaceBeforePublishOk s.world.drv.cfg.size s.world.drv.usedSlotsInRing 1 = true := by
        revert hg3
        cases packedDrvSpaceBeforePublishOk s.world.drv.cfg.size s.world.drv.usedSlotsInRing 1 <;> simp
      unfold packedDrvSpaceBeforePublishOk at hok
      rw [hinv.cfg_eq] at hok
      exact (Bool.and_eq_true_iff.mp hok |>.1 |> decide_eq_true_eq.mp)
    have hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true := by
      rw [← hind_len]
      cases hvr : ram.validRange indReg
      · exfalso; apply hg5; rw [Bool.or_eq_true]; left; rw [hvr]; rfl
      · rfl
    have hbuf : packedDrvBufferPolicyOk pol ram s.world.drv.cfg s.world.drv.activeReqs
        (readable.length + writable.length) readable writable
        (some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩) = true := by
      rw [← hind_len]
      cases hb : packedDrvBufferPolicyOk pol ram s.world.drv.cfg s.world.drv.activeReqs entryCount
          readable writable (some indReg)
      · exfalso; apply hg5; rw [Bool.or_eq_true]; right; rw [hb]; rfl
      · rfl
    obtain ⟨hram_r, hram_w, hbounds_r, hbounds_w, _, hlim, hring_pol, hself_pol⟩ :=
      Strong.packedDrvBufferPolicyOk_unpack hbuf
    have hind_addr : indTableAddr < U64_MOD := by
      have hwf_ind := Strong.covers_wf_of_pos ((RamLayout.validRange_iff _ _).mp hind_ram) (by dsimp; omega)
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hcnt_pos)) hwf_ind
    have hacc := Strong.packedDrvIndirectChain_accepted pol s.world.dev.cfg ram bufferId
      s.world.publishedSlots indTableAddr readable writable hfeat hsz hsz_le hbid_u16 hind_addr
      hcnt_pos hcnt_le hind_ram hbounds_r hbounds_w hram_r hram_w
    dsimp only at hacc
    let ptrDesc : PackedDesc := {
      addr := BitVec.ofNat 64 indTableAddr
      len := BitVec.ofNat 32 (16 * indEntries.length)
      id := BitVec.ofNat 16 bufferId
      flags := packedEncodeAvailFlags VIRTQ_DESC_F_INDIRECT
        (Strong.packedPos s.world.dev.cfg.size s.world.publishedSlots).wrapCounter
    }
    let vc : ValidatedPackedChain := {
      wireId := BitVec.ofNat 16 bufferId
      readable := readable.filter (fun r => r.len > 0)
      writable := writable.filter (fun w => w.len > 0)
      totalBytes := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
      nextAvail := Strong.packedPos s.world.dev.cfg.size (s.world.publishedSlots + 1)
      stepsVisited := readable.length + writable.length
      indirectTableRange := some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩
    }
    have hsc_req : 1 = req.slotCount := by rw [← hreq']
    have hring_eq : ring' = {
        s.world.ring with
        descRing := writeIndexedEntries s.world.ring.descRing
          [((Strong.packedPos s.world.dev.cfg.size s.world.publishedSlots).index, ptrDesc)]
        indTables := setIndTable s.world.ring.indTables
          (s.world.publishedSlots % s.world.dev.cfg.size) (indexedDescs indEntries) } := by
      rw [← hring']
      dsimp only [ptrDesc]
      rw [hinv.drv_avail_eq, Strong.packedPos_index hsz]
      rfl
    have hdrv_eq : drv' = {
        s.world.drv with
        availCursor := Strong.packedPos s.world.dev.cfg.size (s.world.publishedSlots + req.slotCount)
        publishedSlotsSinceNotify := s.world.drv.publishedSlotsSinceNotify + req.slotCount
        usedSlotsInRing := s.world.drv.usedSlotsInRing + req.slotCount
        activeReqs := s.world.drv.activeReqs ++ [req] } := by
      rw [← hdrv', ← hreq']
      dsimp only
      rw [hinv.cfg_eq, hinv.drv_avail_eq, Strong.packedPos_stepOne]
    have hptr_bits := Strong.packedEncodeAvailFlags_bits (BitVec.ofNat 64 indTableAddr)
      (BitVec.ofNat 32 (16 * indEntries.length)) (BitVec.ofNat 16 bufferId)
      VIRTQ_DESC_F_INDIRECT (Strong.packedPos s.world.dev.cfg.size s.world.publishedSlots).wrapCounter
    obtain ⟨t, hcommit, ht_coup, ht_world⟩ := publish_core_simulates h hring_eq hdrv_eq hinv'
      (pairs := [((Strong.packedPos s.world.dev.cfg.size s.world.publishedSlots).index, ptrDesc)])
      (indDescs := indexedDescs indEntries) (req := req) (vc := vc)
      (by rw [← hsc_req]; decide)
      (by rw [← hsc_req]; exact hsp_ok)
      (by
        rw [← hsc_req, Strong.packedPos_index hsz]
        unfold packedChainSlots
        have hne : (s.world.dev.cfg.size == 0) = false := by simp; omega
        simp [hne, List.range_succ])
      (by
        intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        rw [← hsc_req]
        refine ⟨0, by decide, ?_, hptr_bits.1, hptr_bits.2⟩
        simp [Strong.packedPos_index hsz])
      hacc
      (by
        rw [← hreq']
        dsimp only [vc, ValidatedPackedChain.bufferId]
        simp [BitVec.toNat_ofNat]
        unfold U16_MOD at hbid_u16
        omega)
      (by rw [← hsc_req])
      (by rw [← hreq'])
      (by rw [← hreq'])
      (by rw [← hreq'])
      (by
        rw [← hreq']
        dsimp only [vc, indReg]
        dsimp only [entryCount, indEntries] at hind_len
        rw [hind_len])
      hlim
      (fun hrb => by
        obtain ⟨hd1, hd2, hd3, hd4⟩ := hring_pol hrb
        rw [hinv.cfg_eq] at hd1 hd2 hd3 hd4
        refine ⟨?_, hd4⟩
        unfold packedChainRingDisjoint
        dsimp only [vc]
        simp [hd1, hd2, hd3])
      (fun hsb => hself_pol hsb)
    refine ⟨t, ?_, ht_coup, ?_⟩
    · simpa [step, stepPackedCoupled, hpub0] using hcommit
    · simpa [stepPackedCoupled, hpub0] using ht_world

end LeanVirtio.PackedOwnership
