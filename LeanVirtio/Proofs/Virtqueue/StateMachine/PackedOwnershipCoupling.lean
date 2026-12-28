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
Totality and simulation of `PackedOwnership.step` over `stepPackedCoupled` (§2.8.15–16).
Kept in a dedicated module so `PackedOwnership.lean` isolates the three normative
descriptor-ownership obligations cleanly.
-/

module

public import LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnership
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnership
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

/-! ## 1. Slot-Phase Invariant & Witness Uniqueness -/

/-- Exact ownership phase of every completed entry across `[cur .. U)`: the head slot is
    `.used` and its `slotCount - 1` skipped tail slots are `.skipped`. -/
def CompletedPhasesOk (size : Nat) (phases : List Phase) :
    Nat → List Strong.PackedCompletedEntry → Prop
  | _, [] => True
  | cur, c :: rest =>
    phases[cur % size]? = some .used ∧
    (∀ j, 1 ≤ j → j < c.req.slotCount → phases[(cur + j) % size]? = some .skipped) ∧
    CompletedPhasesOk size phases (cur + c.req.slotCount) rest

@[oasis_helper]
theorem completedPhasesOk_congr {size : Nat} {phases1 phases2 : List Phase}
    {cur : Nat} {cs : List Strong.PackedCompletedEntry}
    (hok : CompletedPhasesOk size phases1 cur cs)
    (hpos : ∀ c ∈ cs, 0 < c.req.slotCount)
    (heq : ∀ q, cur ≤ q → q < cur + Strong.packedCompletedSpan cs →
      phases2[q % size]? = phases1[q % size]?) :
    CompletedPhasesOk size phases2 cur cs := by
  induction cs generalizing cur with
  | nil => trivial
  | cons c rest ih =>
    rcases hok with ⟨hhead, hskip, hrest⟩
    have hcpos : 0 < c.req.slotCount := hpos c List.mem_cons_self
    have hspan : cur + Strong.packedCompletedSpan (c :: rest) =
        cur + c.req.slotCount + Strong.packedCompletedSpan rest := by
      unfold Strong.packedCompletedSpan; simp; omega
    refine ⟨?_, ?_, ih hrest (fun c' hc' => hpos c' (List.mem_cons_of_mem _ hc')) ?_⟩
    · rw [heq cur (Nat.le_refl cur) (by rw [hspan]; omega)]
      exact hhead
    · intro j hj1 hj2
      rw [heq (cur + j) (by omega) (by rw [hspan]; omega)]
      exact hskip j hj1 hj2
    · intro q hlo hhi
      exact heq q (by omega) (by rw [hspan]; omega)

@[oasis_helper]
theorem completedPhasesOk_snoc {size : Nat} {phases : List Phase}
    {cur : Nat} {cs : List Strong.PackedCompletedEntry} {cNew : Strong.PackedCompletedEntry}
    (hok : CompletedPhasesOk size phases cur cs)
    (hhead : phases[(cur + Strong.packedCompletedSpan cs) % size]? = some .used)
    (hskip : ∀ j, 1 ≤ j → j < cNew.req.slotCount →
      phases[(cur + Strong.packedCompletedSpan cs + j) % size]? = some .skipped) :
    CompletedPhasesOk size phases cur (cs ++ [cNew]) := by
  induction cs generalizing cur with
  | nil =>
    have h0 : cur + Strong.packedCompletedSpan [] = cur := by
      unfold Strong.packedCompletedSpan; simp
    rw [h0] at hhead hskip
    exact ⟨hhead, hskip, trivial⟩
  | cons c rest ih =>
    rcases hok with ⟨hh, hs, hr⟩
    have hspan : cur + Strong.packedCompletedSpan (c :: rest) =
        cur + c.req.slotCount + Strong.packedCompletedSpan rest := by
      unfold Strong.packedCompletedSpan; simp; omega
    rw [hspan] at hhead hskip
    exact ⟨hh, hs, ih hr hhead hskip⟩

/-- Every ring slot carries the ownership phase matching the coupled queue: completed heads are
    `.used`, skipped tails are `.skipped`, `[U .. P)` are `.available`, and free slots outside
    `[C .. P)` are `.driver`. -/
structure PhasesOk (size C U P : Nat)
    (cs : List Strong.PackedCompletedEntry) (phases : List Phase) : Prop where
  len : phases.length = size
  completed : CompletedPhasesOk size phases C cs
  available : ∀ q, U ≤ q → q < P → phases[q % size]? = some .available
  free : ∀ s, s < size → (∀ q, C ≤ q → q < P → s ≠ q % size) → phases[s]? = some .driver

private theorem completedEntries_unique {size cur : Nat} {ring : List PackedDesc}
    {active : List PackedDrvActiveReq} {cs1 cs2 : List Strong.PackedCompletedEntry}
    (hnd : (active.map (·.bufferId)).Nodup)
    (hval : ∀ r ∈ active, 0 < r.slotCount ∧ r.bufferId < U16_MOD ∧ r.writableCap < U32_MOD)
    (h1 : Strong.PackedCompletedListOk size ring cur cs1)
    (h2 : Strong.PackedCompletedListOk size ring cur cs2)
    (hmem1 : ∀ c ∈ cs1, c.req ∈ active)
    (hmem2 : ∀ c ∈ cs2, c.req ∈ active)
    (hspan : Strong.packedCompletedSpan cs1 = Strong.packedCompletedSpan cs2) :
    cs1 = cs2 := by
  induction cs1 generalizing cur cs2 with
  | nil =>
    cases cs2 with
    | nil => rfl
    | cons c2 r2 =>
      rcases h2 with ⟨hpos2, _, _, _⟩
      unfold Strong.packedCompletedSpan at hspan
      simp at hspan
      omega
  | cons c1 r1 ih =>
    cases cs2 with
    | nil =>
      rcases h1 with ⟨hpos1, _, _, _⟩
      unfold Strong.packedCompletedSpan at hspan
      simp at hspan
      omega
    | cons c2 r2 =>
      rcases h1 with ⟨_, _, hget1, hrest1⟩
      rcases h2 with ⟨_, _, hget2, hrest2⟩
      have hdesc : ({ addr := 0#64
                      len := BitVec.ofNat 32 c1.writtenBytes
                      id := BitVec.ofNat 16 c1.req.bufferId
                      flags := packedEncodeUsedFlags
                        (if c1.writtenBytes > 0 then VIRTQ_DESC_F_WRITE else 0#16)
                        (Strong.packedPos size cur).wrapCounter } : PackedDesc) =
                   { addr := 0#64
                     len := BitVec.ofNat 32 c2.writtenBytes
                     id := BitVec.ofNat 16 c2.req.bufferId
                     flags := packedEncodeUsedFlags
                       (if c2.writtenBytes > 0 then VIRTQ_DESC_F_WRITE else 0#16)
                       (Strong.packedPos size cur).wrapCounter } :=
        Option.some.inj (hget1.symm.trans hget2)
      have ha1 := hmem1 c1 List.mem_cons_self
      have ha2 := hmem2 c2 List.mem_cons_self
      have hid_eq : c1.req.bufferId = c2.req.bufferId := by
        have hv1 := (hval c1.req ha1).2.1
        have hv2 := (hval c2.req ha2).2.1
        have hbv : (BitVec.ofNat 16 c1.req.bufferId).toNat =
            (BitVec.ofNat 16 c2.req.bufferId).toNat :=
          congrArg (fun d => d.id.toNat) hdesc
        simp [BitVec.toNat_ofNat] at hbv
        unfold U16_MOD at hv1 hv2
        omega
      have hreq_eq : c1.req = c2.req :=
        Strong.eq_of_mem_nodup_key (·.bufferId) hnd ha1 ha2 hid_eq
      have hwr_eq : c1.writtenBytes = c2.writtenBytes := by
        have hv1 := (hval c1.req ha1).2.2
        have hv2 := (hval c2.req ha2).2.2
        have hbv : (BitVec.ofNat 32 c1.writtenBytes).toNat =
            (BitVec.ofNat 32 c2.writtenBytes).toNat :=
          congrArg (fun d => d.len.toNat) hdesc
        simp [BitVec.toNat_ofNat] at hbv
        unfold U32_MOD at hv1 hv2
        omega
      have hc_eq : c1 = c2 := by
        cases c1; cases c2; simp_all
      subst hc_eq
      have hspan_rest : Strong.packedCompletedSpan r1 = Strong.packedCompletedSpan r2 := by
        unfold Strong.packedCompletedSpan at hspan ⊢
        simp at hspan
        omega
      rw [ih hrest1 hrest2
        (fun c hc => hmem1 c (List.mem_cons_of_mem _ hc))
        (fun c hc => hmem2 c (List.mem_cons_of_mem _ hc))
        hspan_rest]

private theorem inFlightPairs_fst_unique {active : List PackedDrvActiveReq}
    {ps1 ps2 : List (PackedDrvActiveReq × PackedInFlightReq)}
    (hnd : (active.map (·.bufferId)).Nodup)
    (hmatch1 : ∀ p ∈ ps1, p.1.bufferId = p.2.bufferId)
    (hmatch2 : ∀ p ∈ ps2, p.1.bufferId = p.2.bufferId)
    (hmem1 : ∀ p ∈ ps1, p.1 ∈ active)
    (hmem2 : ∀ p ∈ ps2, p.1 ∈ active)
    (hsnd : ps1.map Prod.snd = ps2.map Prod.snd) :
    ps1.map Prod.fst = ps2.map Prod.fst := by
  induction ps1 generalizing ps2 with
  | nil =>
    cases ps2 with
    | nil => rfl
    | cons _ _ => simp at hsnd
  | cons p1 r1 ih =>
    cases ps2 with
    | nil => simp at hsnd
    | cons p2 r2 =>
      simp only [List.map_cons, List.cons.injEq] at hsnd ⊢
      have hid : p1.1.bufferId = p2.1.bufferId := by
        rw [hmatch1 p1 List.mem_cons_self, hsnd.1, ← hmatch2 p2 List.mem_cons_self]
      have hfst : p1.1 = p2.1 :=
        Strong.eq_of_mem_nodup_key (·.bufferId) hnd
          (hmem1 p1 List.mem_cons_self) (hmem2 p2 List.mem_cons_self) hid
      exact ⟨hfst, ih
        (fun p hp => hmatch1 p (List.mem_cons_of_mem _ hp))
        (fun p hp => hmatch2 p (List.mem_cons_of_mem _ hp))
        (fun p hp => hmem1 p (List.mem_cons_of_mem _ hp))
        (fun p hp => hmem2 p (List.mem_cons_of_mem _ hp))
        hsnd.2⟩

private theorem unpopped_reqs_unique {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    {inF1 inF2 : List (PackedDrvActiveReq × PackedInFlightReq)}
    {ring : PackedSharedRing} {active : List PackedDrvActiveReq}
    {cur : Nat} {us1 us2 : List Strong.PackedUnpoppedEntry}
    (hnd : (active.map (·.bufferId)).Nodup)
    (h1 : Strong.PackedUnpoppedListOk pol ram cfg inF1 ring cur us1)
    (h2 : Strong.PackedUnpoppedListOk pol ram cfg inF2 ring cur us2)
    (hmem1 : ∀ e ∈ us1, e.req ∈ active)
    (hmem2 : ∀ e ∈ us2, e.req ∈ active)
    (hspan : Strong.packedUnpoppedSpan us1 = Strong.packedUnpoppedSpan us2) :
    us1.map (·.req) = us2.map (·.req) := by
  induction us1 generalizing cur us2 with
  | nil =>
    cases us2 with
    | nil => rfl
    | cons e2 r2 =>
      rcases h2 with ⟨hpos2, _⟩
      unfold Strong.packedUnpoppedSpan at hspan
      simp at hspan
      omega
  | cons e1 r1 ih =>
    cases us2 with
    | nil =>
      rcases h1 with ⟨hpos1, _⟩
      unfold Strong.packedUnpoppedSpan at hspan
      simp at hspan
      omega
    | cons e2 r2 =>
      rcases h1 with ⟨_, _, htbl1, hind1, hspec1, hbid1, _, _, _, _, _, _, _, _, hrest1⟩
      rcases h2 with ⟨_, _, htbl2, hind2, hspec2, hbid2, _, _, _, _, _, _, _, _, hrest2⟩
      have hfull1 : packedChainSpecWithIndirect pol.chainPolicy cfg ram
          (oracleOfPackedList (indexedDescs ring.descRing))
          (oracleOfPackedList (lookupIndTable ring.indTables (cur % cfg.size)))
          (Strong.packedPos cfg.size cur) = .ok (some e1.vc) := by
        rw [hind1]
        apply Strong.packedChainSpecWithIndirect_mono_ok_some _ _ _ _ _ _ _ _ _ hspec1
        intro _ idx d hrd
        rw [Strong.oracleOfPackedList_indexedDescs]
        exact htbl1 (idx, d) (Strong.oracleOfPackedList_mem hrd)
      have hfull2 : packedChainSpecWithIndirect pol.chainPolicy cfg ram
          (oracleOfPackedList (indexedDescs ring.descRing))
          (oracleOfPackedList (lookupIndTable ring.indTables (cur % cfg.size)))
          (Strong.packedPos cfg.size cur) = .ok (some e2.vc) := by
        rw [hind2]
        apply Strong.packedChainSpecWithIndirect_mono_ok_some _ _ _ _ _ _ _ _ _ hspec2
        intro _ idx d hrd
        rw [Strong.oracleOfPackedList_indexedDescs]
        exact htbl2 (idx, d) (Strong.oracleOfPackedList_mem hrd)
      have hvc : e1.vc = e2.vc := Option.some.inj (Except.ok.inj (hfull1.symm.trans hfull2))
      have hid : e1.req.bufferId = e2.req.bufferId := by
        rw [← hbid1, hvc, hbid2]
      have hreq : e1.req = e2.req :=
        Strong.eq_of_mem_nodup_key (·.bufferId) hnd
          (hmem1 e1 List.mem_cons_self) (hmem2 e2 List.mem_cons_self) hid
      have hspan_rest : Strong.packedUnpoppedSpan r1 = Strong.packedUnpoppedSpan r2 := by
        unfold Strong.packedUnpoppedSpan at hspan ⊢
        simp [hreq] at hspan
        omega
      simp only [List.map_cons, List.cons.injEq]
      refine ⟨hreq, ?_⟩
      rw [hreq] at hrest1
      exact ih hrest1 hrest2
        (fun e he => hmem1 e (List.mem_cons_of_mem _ he))
        (fun e he => hmem2 e (List.mem_cons_of_mem _ he))
        hspan_rest

@[oasis_helper]
theorem witness_mem_completed {pol : QueuePolicy} {ram : RamLayout}
    {w : PackedCoupledWorld} (wit : Strong.PackedCoupledWitness pol ram w)
    {c : Strong.PackedCompletedEntry} (hc : c ∈ wit.completedEntries) :
    c.req ∈ w.drv.activeReqs :=
  (wit.active_mem c.req).mpr (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨c, hc, rfl⟩)))

@[oasis_helper]
theorem witness_mem_inFlight {pol : QueuePolicy} {ram : RamLayout}
    {w : PackedCoupledWorld} (wit : Strong.PackedCoupledWitness pol ram w)
    {p : PackedDrvActiveReq × PackedInFlightReq} (hp : p ∈ wit.inFlightPairs) :
    p.1 ∈ w.drv.activeReqs :=
  (wit.active_mem p.1).mpr (List.mem_append_left _ (List.mem_append_right _
    (List.mem_map.mpr ⟨p, hp, rfl⟩)))

@[oasis_helper]
theorem witness_mem_unpopped {pol : QueuePolicy} {ram : RamLayout}
    {w : PackedCoupledWorld} (wit : Strong.PackedCoupledWitness pol ram w)
    {e : Strong.PackedUnpoppedEntry} (he : e ∈ wit.unpopped) :
    e.req ∈ w.drv.activeReqs :=
  (wit.active_mem e.req).mpr (List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩))

/-! ## 2. Coupling Invariant & Initialization -/

/-- Coupled invariant relating `PackedOwnership.State` to `Strong.PackedCoupledInv`,
    per-slot ownership phases, and FIFO active request order under `VIRTIO_F_IN_ORDER`. -/
def Coupled (pol : QueuePolicy) (ram : RamLayout) (s : State) : Prop :=
  Strong.PackedCoupledInv pol ram s.world ∧
  ∃ wit : Strong.PackedCoupledWitness pol ram s.world,
    PhasesOk s.world.dev.cfg.size s.world.consumedSlots s.world.completedSlots
      s.world.publishedSlots wit.completedEntries s.phases ∧
    (s.world.dev.cfg.features.inOrder = true →
      s.world.drv.activeReqs =
        wit.completedEntries.map (·.req) ++
        wit.inFlightPairs.map Prod.fst ++
        wit.unpopped.map (·.req))

/-- Project the underlying `PackedCoupledInv` from a coupled ownership state. -/
@[oasis_helper]
theorem Coupled.world_inv {pol : QueuePolicy} {ram : RamLayout} {s : State}
    (h : Coupled pol ram s) : Strong.PackedCoupledInv pol ram s.world :=
  h.1

/-- Transfer `PhasesOk` and `inOrder` FIFO order from an expected pipeline decomposition
    onto any witness of `hinv`. -/
@[oasis_helper]
theorem coupled_of_expected {pol : QueuePolicy} {ram : RamLayout}
    {s : State} (hinv : Strong.PackedCoupledInv pol ram s.world)
    {cs : List Strong.PackedCompletedEntry}
    {inF : List (PackedDrvActiveReq × PackedInFlightReq)}
    {unp : List Strong.PackedUnpoppedEntry}
    (hcs_ok : Strong.PackedCompletedListOk s.world.dev.cfg.size s.world.ring.descRing
      s.world.consumedSlots cs)
    (hcs_span : Strong.packedCompletedSpan cs = s.world.completedSlots - s.world.consumedSlots)
    (hcs_mem : ∀ c ∈ cs, c.req ∈ s.world.drv.activeReqs)
    (hinF_eq : s.world.dev.inFlight = inF.map Prod.snd)
    (hinF_match : ∀ p ∈ inF, p.1.bufferId = p.2.bufferId)
    (hinF_mem : ∀ p ∈ inF, p.1 ∈ s.world.drv.activeReqs)
    (hunp_ok : Strong.PackedUnpoppedListOk pol ram s.world.dev.cfg inF
      s.world.ring s.world.poppedSlots unp)
    (hunp_span : Strong.packedUnpoppedSpan unp = s.world.publishedSlots - s.world.poppedSlots)
    (hunp_mem : ∀ e ∈ unp, e.req ∈ s.world.drv.activeReqs)
    (hph : PhasesOk s.world.dev.cfg.size s.world.consumedSlots s.world.completedSlots
      s.world.publishedSlots cs s.phases)
    (hfifo : s.world.dev.cfg.features.inOrder = true →
      s.world.drv.activeReqs =
        cs.map (·.req) ++ inF.map Prod.fst ++ unp.map (·.req)) :
    Coupled pol ram s := by
  refine ⟨hinv, ?_⟩
  rcases hinv.witness with ⟨wit⟩
  have hcs_eq : wit.completedEntries = cs :=
    completedEntries_unique wit.active_nodup wit.reqs_valid
      wit.completed_ok hcs_ok (fun _ hc => witness_mem_completed wit hc) hcs_mem
      (wit.comp_span.trans hcs_span.symm)
  have hinF_fst_eq : wit.inFlightPairs.map Prod.fst = inF.map Prod.fst :=
    inFlightPairs_fst_unique wit.active_nodup
      (fun p hp => (wit.inflight_match p hp).1) hinF_match
      (fun _ hp => witness_mem_inFlight wit hp) hinF_mem
      (wit.inflight_eq.symm.trans hinF_eq)
  have hunp_req_eq : wit.unpopped.map (·.req) = unp.map (·.req) :=
    unpopped_reqs_unique wit.active_nodup
      wit.unpopped_ok hunp_ok (fun _ he => witness_mem_unpopped wit he) hunp_mem
      (wit.unpopped_span.trans hunp_span.symm)
  refine ⟨wit, ?_, ?_⟩
  · rw [hcs_eq]; exact hph
  · rw [hcs_eq, hinF_fst_eq, hunp_req_eq]; exact hfifo

/-- Every well-formed initial Packed queue satisfies `Coupled`. -/
@[oasis_helper]
theorem init_coupled (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (hwf : cfg.packedWF ram = true) : Coupled pol ram (init cfg) := by
  have hinv := Strong.initPackedCoupledWorld_inv pol ram cfg hwf
  refine ⟨hinv, ?_⟩
  refine ⟨{
    completedEntries := []
    inFlightPairs := []
    unpopped := []
    comp_span := rfl
    inflight_eq := rfl
    inflight_span := rfl
    unpopped_span := rfl
    inflight_match := by intro _ hp; cases hp
    all_nodup := List.nodup_nil
    active_nodup := List.nodup_nil
    active_len := rfl
    active_mem := by intro _; simp [init, initPackedCoupledWorld, initPackedDriverState]
    reqs_valid := by intro _ hr; cases hr
    completed_ok := trivial
    unpopped_ok := trivial
  }, ?_, ?_⟩
  · refine {
      len := by simp [init, initPackedCoupledWorld, initPackedDevState]
      completed := trivial
      available := by intro q _ hq; cases hq
      free := by
        intro s hs _
        dsimp only [init, initPackedCoupledWorld, initPackedDevState] at hs ⊢
        rw [List.getElem?_replicate, ite_eq_left hs]
    }
  · intro _
    rfl

@[oasis_helper]
theorem step_resetAll_simulates {pol : QueuePolicy} {ram : RamLayout} {s : State}
    (h : Coupled pol ram s) :
    ∃ t, step pol ram s .resetAll = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world .resetAll).1 :=
  ⟨init s.world.dev.cfg, rfl, init_coupled pol ram s.world.dev.cfg h.1.wf, rfl⟩

end LeanVirtio.PackedOwnership
