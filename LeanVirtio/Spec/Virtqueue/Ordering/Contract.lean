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
# Generic Virtqueue Weak-Memory Ordering Contract (`LeanVirtio.Virtqueue.Ordering.Contract`)

Shared RC11 trace-level fence predicates, thread-to-graph program-order bridges,
and generic Message-Passing (`MP`) and Store-Buffering (`SB`) impossibility lemmas
over `LeanVirtio.Memory.RC11.ConsistentNoNTA` used by both Split (§2.7) and
Packed (§2.8) Virtqueue ordering contracts.
-/

module

public import LeanVirtio.Trace.Attr
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
public import LeanVirtio.RC11.Consistency
import all LeanVirtio.RC11.Consistency

public section

namespace LeanVirtio

open LeanVirtio.Memory.RC11

/-! ## Generic Trace Fence-Separation Predicates -/

/-- `PairsSeparatedByFence pA pB pFence tr` holds iff for every pair of trace indices `i < j`
    where `tr[i]` satisfies `pA` and `tr[j]` satisfies `pB`, there exists an intermediate
    index `k` (`i < k < j`) holding a `.fence m` satisfying `pFence m`. -/
@[expose,
  oasis "split.ordering.memory_barriers" definition,
  oasis "packed.ordering.memory_barriers" definition]
def PairsSeparatedByFence (pA pB : Label → Bool) (pFence : Mode → Bool)
    (tr : List Label) : Prop :=
  ∀ (i j : Nat) (hi : i < tr.length) (hj : j < tr.length),
    i < j → pA tr[i] = true → pB tr[j] = true →
    ∃ (k : Nat) (hk : k < tr.length),
      i < k ∧ k < j ∧ ∃ m, tr[k] = .fence m ∧ pFence m = true

private def isFencePred (pFence : Mode → Bool) : Label → Bool
  | .fence m => pFence m
  | _ => false

private theorem isFencePred_iff (pFence : Mode → Bool) (l : Label) :
    isFencePred pFence l = true ↔ ∃ m, l = .fence m ∧ pFence m = true := by
  cases l with
  | read _ _ _ => simp [isFencePred]
  | write _ _ _ => simp [isFencePred]
  | fence m =>
    simp [isFencePred]

/-- Executable Boolean decision procedure for `PairsSeparatedByFence`. -/
@[oasis "split.ordering.memory_barriers" decision,
  oasis "packed.ordering.memory_barriers" decision]
def pairsSeparatedByFenceBool (pA pB : Label → Bool) (pFence : Mode → Bool)
    (tr : List Label) : Bool :=
  (List.range tr.length).all fun i =>
    (List.range tr.length).all fun j =>
      match tr[i]?, tr[j]? with
      | some li, some lj =>
        !(decide (i < j) && pA li && pB lj) ||
          (List.range tr.length).any fun k =>
            match tr[k]? with
            | some lk => decide (i < k) && decide (k < j) && isFencePred pFence lk
            | none => false
      | _, _ => true

/-- Refinement bridge proving `pairsSeparatedByFenceBool` decides `PairsSeparatedByFence`. -/
@[oasis_helper] theorem pairsSeparatedByFenceBool_iff (pA pB : Label → Bool) (pFence : Mode → Bool)
    (tr : List Label) :
    pairsSeparatedByFenceBool pA pB pFence tr = true ↔ PairsSeparatedByFence pA pB pFence tr := by
  unfold pairsSeparatedByFenceBool PairsSeparatedByFence
  rw [List.all_eq_true]
  constructor
  · intro h i j hi hj hij hpA hpB
    have hi' := h i (List.mem_range.mpr hi)
    rw [List.all_eq_true] at hi'
    have hj' := hi' j (List.mem_range.mpr hj)
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range] at hj'
    rcases hj' with hnot | ⟨k, hk, hfound⟩
    · exact absurd ⟨⟨hij, hpA⟩, hpB⟩ hnot
    · simp only [List.getElem?_eq_getElem hk, Bool.and_eq_true, decide_eq_true_eq] at hfound
      exact ⟨k, hk, hfound.1.1, hfound.1.2, (isFencePred_iff pFence tr[k]).mp hfound.2⟩
  · intro h i hiRange
    have hi : i < tr.length := List.mem_range.mp hiRange
    rw [List.all_eq_true]
    intro j hjRange
    have hj : j < tr.length := List.mem_range.mp hjRange
    simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
    by_cases hcond : (i < j ∧ pA tr[i] = true) ∧ pB tr[j] = true
    · right
      rcases h i j hi hj hcond.1.1 hcond.1.2 hcond.2 with ⟨k, hk, hik, hkj, m, hfm, hpF⟩
      refine ⟨k, hk, ?_⟩
      simp only [List.getElem?_eq_getElem hk, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨hik, hkj⟩, (isFencePred_iff pFence tr[k]).mpr ⟨m, hfm, hpF⟩⟩
    · exact Or.inl hcond

instance (pA pB : Label → Bool) (pFence : Mode → Bool) (tr : List Label) :
    Decidable (PairsSeparatedByFence pA pB pFence tr) :=
  decidable_of_iff (pairsSeparatedByFenceBool pA pB pFence tr = true)
    (by exact pairsSeparatedByFenceBool_iff pA pB pFence tr)

/-! ## Label Matchers -/

/-- True iff `l` is a read at location `loc`. -/
@[expose] def isReadAt (loc : Nat) : Label → Bool
  | .read l _ _ => l == loc
  | _ => false

/-- True iff `l` is a write at location `loc`. -/
@[expose] def isWriteAt (loc : Nat) : Label → Bool
  | .write l _ _ => l == loc
  | _ => false

/-- True iff `l` is a read at a location satisfying `locPred`. -/
@[expose] def isReadIn (locPred : Nat → Bool) : Label → Bool
  | .read l _ _ => locPred l
  | _ => false

/-- True iff `l` is a write at a location satisfying `locPred`. -/
@[expose] def isWriteIn (locPred : Nat → Bool) : Label → Bool
  | .write l _ _ => locPred l
  | _ => false

@[oasis_helper] theorem isReadAt_fence_false (loc : Nat) (m : Mode) : isReadAt loc (.fence m) = false := rfl
@[oasis_helper] theorem isWriteAt_fence_false (loc : Nat) (m : Mode) : isWriteAt loc (.fence m) = false := rfl
@[oasis_helper] theorem isReadIn_fence_false (p : Nat → Bool) (m : Mode) : isReadIn p (.fence m) = false := rfl
@[oasis_helper] theorem isWriteIn_fence_false (p : Nat → Bool) (m : Mode) : isWriteIn p (.fence m) = false := rfl

/-! ## Atomic Access Discipline for Control & Suppression Locations -/

private def isControlAccessAtomic (locPred : Nat → Bool) : Label → Bool
  | .read loc _ m => !locPred loc || m.isAtomic
  | .write loc _ m => !locPred loc || m.isAtomic
  | .fence _ => true

/-- All reads/writes in `tr` targeting `locPred` use non-`na` atomic memory modes. -/
def ControlAccessesAtomic (locPred : Nat → Bool) (tr : List Label) : Prop :=
  ∀ l ∈ tr, isControlAccessAtomic locPred l = true

def controlAccessesAtomicBool (locPred : Nat → Bool) (tr : List Label) : Bool :=
  tr.all (isControlAccessAtomic locPred)

@[oasis_helper] theorem controlAccessesAtomicBool_iff (locPred : Nat → Bool) (tr : List Label) :
    controlAccessesAtomicBool locPred tr = true ↔ ControlAccessesAtomic locPred tr :=
  List.all_eq_true

instance (locPred : Nat → Bool) (tr : List Label) :
    Decidable (ControlAccessesAtomic locPred tr) :=
  decidable_of_iff (controlAccessesAtomicBool locPred tr = true)
    (by exact controlAccessesAtomicBool_iff locPred tr)

/-! ## Concrete-Graph Bounded `fr` Predicate (`ReadsBefore`) -/

/-- Bounded-support witness of `G.fr r w`: `r` reads from a write `w₀ ∈ G.events` that
    strictly precedes `w` in `mo`. Equivalent to `G.fr r w` under `G.WellFormed` while remaining
    directly `Decidable` on `Graph.ofLists`. -/
def ReadsBefore (G : Graph) (r w : Event) : Prop :=
  ∃ w₀ ∈ G.events, G.rf w₀ r ∧ G.mo w₀ w

@[oasis_helper] theorem ReadsBefore.toFr {G : Graph} {r w : Event} (h : ReadsBefore G r w) : G.fr r w :=
  let ⟨w₀, _, hrf, hmo⟩ := h
  ⟨w₀, hrf, hmo⟩

def readsBeforeBool (events : List Event) (rfB moB : Event → Event → Bool)
    (r w : Event) : Bool :=
  events.any fun w₀ => rfB w₀ r && moB w₀ w

@[oasis_helper] theorem readsBeforeBool_iff {G : Graph} {rfB moB : Event → Event → Bool}
    (hrf : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmo : ∀ x y, moB x y = true ↔ G.mo x y)
    (r w : Event) :
    readsBeforeBool G.events rfB moB r w = true ↔ ReadsBefore G r w := by
  unfold readsBeforeBool ReadsBefore
  simp only [List.any_eq_true, Bool.and_eq_true, hrf, hmo]

/-- Generic Store-Buffering (`SB`) stale-pair failure pattern across two threads `tidA` and `tidB`. -/
def StaleSBOutcome (G : Graph) (tidA tidB : Nat) (pWA pRA pWB pRB : Label → Bool) : Prop :=
  ∃ wA ∈ G.events, wA.tid = tidA ∧ pWA wA.lab = true ∧
  ∃ rB ∈ G.events, rB.tid = tidA ∧ pRB rB.lab = true ∧ G.po wA rB ∧
  ∃ wB ∈ G.events, wB.tid = tidB ∧ pWB wB.lab = true ∧
  ∃ rA ∈ G.events, rA.tid = tidB ∧ pRA rA.lab = true ∧ G.po wB rA ∧
  ReadsBefore G rA wA ∧ ReadsBefore G rB wB

def staleSBOutcomeBool (events : List Event) (rfB moB : Event → Event → Bool)
    (tidA tidB : Nat) (pWA pRA pWB pRB : Label → Bool) : Bool :=
  events.any fun wA =>
    wA.tid == tidA && pWA wA.lab &&
    events.any fun rB =>
      rB.tid == tidA && pRB rB.lab && decide (wA.idx < rB.idx) &&
      events.any fun wB =>
        wB.tid == tidB && pWB wB.lab &&
        events.any fun rA =>
          rA.tid == tidB && pRA rA.lab && decide (wB.idx < rA.idx) &&
          readsBeforeBool events rfB moB rA wA &&
          readsBeforeBool events rfB moB rB wB

@[oasis_helper] theorem staleSBOutcomeBool_iff {G : Graph} {rfB moB : Event → Event → Bool}
    (hrf : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmo : ∀ x y, moB x y = true ↔ G.mo x y)
    (tidA tidB : Nat) (pWA pRA pWB pRB : Label → Bool) :
    staleSBOutcomeBool G.events rfB moB tidA tidB pWA pRA pWB pRB = true ↔
      StaleSBOutcome G tidA tidB pWA pRA pWB pRB := by
  unfold staleSBOutcomeBool StaleSBOutcome
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    readsBeforeBool_iff hrf hmo]
  constructor
  · rintro ⟨wA, hwA, ⟨htWA, hpWA⟩, rB, hrB, ⟨⟨htRB, hpRB⟩, hltAB⟩,
      wB, hwB, ⟨htWB, hpWB⟩, rA, hrA, ⟨⟨⟨⟨htRA, hpRA⟩, hltBA⟩, hrbA⟩, hrbB⟩⟩
    exact ⟨wA, hwA, htWA, hpWA, rB, hrB, htRB, hpRB,
      ⟨hwA, hrB, htWA.trans htRB.symm, hltAB⟩,
      wB, hwB, htWB, hpWB, rA, hrA, htRA, hpRA,
      ⟨hwB, hrA, htWB.trans htRA.symm, hltBA⟩, hrbA, hrbB⟩
  · rintro ⟨wA, hwA, htWA, hpWA, rB, hrB, htRB, hpRB, hpoA,
      wB, hwB, htWB, hpWB, rA, hrA, htRA, hpRA, hpoB, hrbA, hrbB⟩
    exact ⟨wA, hwA, ⟨htWA, hpWA⟩, rB, hrB, ⟨⟨htRB, hpRB⟩, hpoA.2.2.2⟩,
      wB, hwB, ⟨htWB, hpWB⟩, rA, hrA, ⟨⟨⟨⟨htRA, hpRA⟩, hpoB.2.2.2⟩, hrbA⟩, hrbB⟩⟩

instance (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event))
    (tidA tidB : Nat) (pWA pRA pWB pRB : Label → Bool) :
    Decidable (StaleSBOutcome (Graph.ofLists events rfEdges moEdges rmwEdges)
      tidA tidB pWA pRA pWB pRB) :=
  decidable_of_iff (staleSBOutcomeBool events (fun a b => rfEdges.contains (a, b)) (fun a b => moEdges.contains (a, b)) tidA tidB pWA pRA pWB pRB = true) (by
    exact staleSBOutcomeBool_iff (G := Graph.ofLists events rfEdges moEdges rmwEdges) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) tidA tidB pWA pRA pWB pRB)

/-- Generic Message-Passing (`MP`) stale-read failure pattern from `tidProd` to `tidCons`. -/
def StaleMPOutcome (G : Graph) (tidProd tidCons : Nat) (pWD pWP pRP pRD : Label → Bool) : Prop :=
  ∃ wData ∈ G.events, wData.tid = tidProd ∧ pWD wData.lab = true ∧
  ∃ wPub ∈ G.events, wPub.tid = tidProd ∧ pWP wPub.lab = true ∧ G.po wData wPub ∧
  ∃ rPub ∈ G.events, rPub.tid = tidCons ∧ pRP rPub.lab = true ∧ G.rf wPub rPub ∧
  ∃ rData ∈ G.events, rData.tid = tidCons ∧ pRD rData.lab = true ∧ G.po rPub rData ∧
  ReadsBefore G rData wData

def staleMPOutcomeBool (events : List Event) (rfB moB : Event → Event → Bool)
    (tidProd tidCons : Nat) (pWD pWP pRP pRD : Label → Bool) : Bool :=
  events.any fun wData =>
    wData.tid == tidProd && pWD wData.lab &&
    events.any fun wPub =>
      wPub.tid == tidProd && pWP wPub.lab && decide (wData.idx < wPub.idx) &&
      events.any fun rPub =>
        rPub.tid == tidCons && pRP rPub.lab && rfB wPub rPub &&
        events.any fun rData =>
          rData.tid == tidCons && pRD rData.lab && decide (rPub.idx < rData.idx) &&
          readsBeforeBool events rfB moB rData wData

@[oasis_helper] theorem staleMPOutcomeBool_iff {G : Graph} {rfB moB : Event → Event → Bool}
    (hrf : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmo : ∀ x y, moB x y = true ↔ G.mo x y)
    (tidProd tidCons : Nat) (pWD pWP pRP pRD : Label → Bool) :
    staleMPOutcomeBool G.events rfB moB tidProd tidCons pWD pWP pRP pRD = true ↔
      StaleMPOutcome G tidProd tidCons pWD pWP pRP pRD := by
  unfold staleMPOutcomeBool StaleMPOutcome
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    hrf, readsBeforeBool_iff hrf hmo]
  constructor
  · rintro ⟨wD, hwD, ⟨htWD, hpWD⟩, wP, hwP, ⟨⟨htWP, hpWP⟩, hltProd⟩,
      rP, hrP, ⟨⟨htRP, hpRP⟩, hrfWP⟩, rD, hrD, ⟨⟨⟨htRD, hpRD⟩, hltCons⟩, hrb⟩⟩
    exact ⟨wD, hwD, htWD, hpWD, wP, hwP, htWP, hpWP,
      ⟨hwD, hwP, htWD.trans htWP.symm, hltProd⟩,
      rP, hrP, htRP, hpRP, hrfWP, rD, hrD, htRD, hpRD,
      ⟨hrP, hrD, htRP.trans htRD.symm, hltCons⟩, hrb⟩
  · rintro ⟨wD, hwD, htWD, hpWD, wP, hwP, htWP, hpWP, hpoProd,
      rP, hrP, htRP, hpRP, hrfWP, rD, hrD, htRD, hpRD, hpoCons, hrb⟩
    exact ⟨wD, hwD, ⟨htWD, hpWD⟩, wP, hwP, ⟨⟨htWP, hpWP⟩, hpoProd.2.2.2⟩,
      rP, hrP, ⟨⟨htRP, hpRP⟩, hrfWP⟩, rD, hrD, ⟨⟨⟨htRD, hpRD⟩, hpoCons.2.2.2⟩, hrb⟩⟩

instance (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event))
    (tidProd tidCons : Nat) (pWD pWP pRP pRD : Label → Bool) :
    Decidable (StaleMPOutcome (Graph.ofLists events rfEdges moEdges rmwEdges)
      tidProd tidCons pWD pWP pRP pRD) :=
  decidable_of_iff (staleMPOutcomeBool events (fun a b => rfEdges.contains (a, b)) (fun a b => moEdges.contains (a, b)) tidProd tidCons pWD pWP pRP pRD = true) (by
    exact staleMPOutcomeBool_iff (G := Graph.ofLists events rfEdges moEdges rmwEdges) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) tidProd tidCons pWD pWP pRP pRD)

/-! ## Bridge from `G.thread tid` Trace Ordering to `G.po` -/

section ThreadBridge

private theorem mem_insertEventByIdx (x e : Event) (es : List Event) :
    x ∈ insertEventByIdx e es ↔ x = e ∨ x ∈ es := by
  induction es with
  | nil => simp [insertEventByIdx]
  | cons y ys ih =>
    simp only [insertEventByIdx]
    split
    · simp
    · simp [ih, or_left_comm]

private theorem mem_sortEventsByIdx (x : Event) (es : List Event) :
    x ∈ sortEventsByIdx es ↔ x ∈ es := by
  induction es with
  | nil => simp [sortEventsByIdx]
  | cons e es ih =>
    simp [sortEventsByIdx, mem_insertEventByIdx, ih]

private theorem pairwise_insertEventByIdx {e : Event} {es : List Event}
    (hp : es.Pairwise (fun a b => a.idx ≤ b.idx)) :
    (insertEventByIdx e es).Pairwise (fun a b => a.idx ≤ b.idx) := by
  induction es with
  | nil => simp [insertEventByIdx]
  | cons y ys ih =>
    simp only [insertEventByIdx]
    split
    · rename_i hle
      refine List.Pairwise.cons ?_ hp
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hzs
      · exact hle
      · exact Nat.le_trans hle ((List.pairwise_cons.mp hp).1 z hzs)
    · rename_i hnot
      have hgt : y.idx ≤ e.idx := Nat.le_of_lt (Nat.lt_of_not_le hnot)
      have hcons := List.pairwise_cons.mp hp
      refine List.Pairwise.cons ?_ (ih hcons.2)
      intro z hz
      rw [mem_insertEventByIdx] at hz
      rcases hz with rfl | hzs
      · exact hgt
      · exact hcons.1 z hzs

private theorem pairwise_sortEventsByIdx (es : List Event) :
    (sortEventsByIdx es).Pairwise (fun a b => a.idx ≤ b.idx) := by
  induction es with
  | nil => simp [sortEventsByIdx]
  | cons e es ih => exact pairwise_insertEventByIdx ih

private theorem idx_le_of_pairwise_lt {es : List Event}
    (hp : es.Pairwise (fun a b => a.idx ≤ b.idx))
    {i j : Nat} (hi : i < es.length) (hj : j < es.length) (hij : i < j) :
    es[i].idx ≤ es[j].idx :=
  (List.pairwise_iff_getElem.mp hp) i j hi hj hij

/-- Extracts a graph-level fence event `f ∈ G.events` with `G.po a f` and `G.po f b` from
    `PairsSeparatedByFence pA pB pFence (G.thread tid)` whenever `G.po a b` on thread `tid`. -/
@[oasis_helper] theorem traceFenceBetween_of_po
    {G : Graph} (hwf : G.WellFormed) {tid : Nat}
    {pA pB : Label → Bool} {pFence : Mode → Bool}
    (hSep : PairsSeparatedByFence pA pB pFence (G.thread tid))
    {a b : Event} (haTid : a.tid = tid) (hbTid : b.tid = tid)
    (hpo : G.po a b) (hpA : pA a.lab = true) (hpB : pB b.lab = true)
    (hNoFenceA : ∀ m, pA (.fence m) = false)
    (hNoFenceB : ∀ m, pB (.fence m) = false) :
    ∃ f ∈ G.events, ∃ m, f.tid = tid ∧ f.lab = .fence m ∧ pFence m = true ∧
      G.po a f ∧ G.po f b := by
  have haMem : a ∈ G.threadEvents tid := by
    rw [Graph.threadEvents, mem_sortEventsByIdx, List.mem_filter]
    exact ⟨hpo.1, beq_iff_eq.mpr haTid⟩
  have hbMem : b ∈ G.threadEvents tid := by
    rw [Graph.threadEvents, mem_sortEventsByIdx, List.mem_filter]
    exact ⟨hpo.2.1, beq_iff_eq.mpr hbTid⟩
  rcases List.mem_iff_getElem.mp haMem with ⟨i, hi, hai⟩
  rcases List.mem_iff_getElem.mp hbMem with ⟨j, hj, hbj⟩
  have hPw : (G.threadEvents tid).Pairwise (fun x y => x.idx ≤ y.idx) :=
    pairwise_sortEventsByIdx _
  have hij : i < j := by
    rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
    · exact hlt
    · exfalso
      have heq : a = b := hai.symm.trans hbj
      rw [heq] at hpo
      exact Nat.lt_irrefl b.idx hpo.2.2.2
    · exfalso
      have hle := idx_le_of_pairwise_lt hPw hj hi hgt
      rw [hbj, hai] at hle
      exact Nat.not_lt_of_ge hle hpo.2.2.2
  have hiMap : i < (G.thread tid).length := by simpa [Graph.thread] using hi
  have hjMap : j < (G.thread tid).length := by simpa [Graph.thread] using hj
  have hpAi : pA (G.thread tid)[i] = true := by
    simpa [Graph.thread, hai] using hpA
  have hpBj : pB (G.thread tid)[j] = true := by
    simpa [Graph.thread, hbj] using hpB
  rcases hSep i j hiMap hjMap hij hpAi hpBj with ⟨k, hkMap, hik, hkj, m, hfk, hpF⟩
  have hk : k < (G.threadEvents tid).length := by simpa [Graph.thread] using hkMap
  let f := (G.threadEvents tid)[k]
  have hfListMem : f ∈ G.threadEvents tid := List.getElem_mem hk
  have hfFilter : f ∈ G.events.filter (fun e => e.tid == tid) :=
    (mem_sortEventsByIdx f _).mp hfListMem
  rcases List.mem_filter.mp hfFilter with ⟨hfEv, hfTidB⟩
  have hfTid : f.tid = tid := beq_iff_eq.mp hfTidB
  have hfLab : f.lab = .fence m := by
    simpa [Graph.thread, f] using hfk
  have hleAF : a.idx ≤ f.idx := by
    have := idx_le_of_pairwise_lt hPw hi hk hik
    simpa [hai, f] using this
  have hleFB : f.idx ≤ b.idx := by
    have := idx_le_of_pairwise_lt hPw hk hj hkj
    simpa [hbj, f] using this
  have hltAF : a.idx < f.idx := by
    rcases Nat.eq_or_lt_of_le hleAF with heq | hlt
    · exfalso
      have heqEv : a = f := hwf.tidIdxUnique a hpo.1 f hfEv (haTid.trans hfTid.symm) heq
      rw [heqEv, hfLab] at hpA
      rw [hNoFenceA m] at hpA
      cases hpA
    · exact hlt
  have hltFB : f.idx < b.idx := by
    rcases Nat.eq_or_lt_of_le hleFB with heq | hlt
    · exfalso
      have heqEv : f = b := hwf.tidIdxUnique f hfEv b hpo.2.1 (hfTid.trans hbTid.symm) heq
      rw [← heqEv, hfLab] at hpB
      rw [hNoFenceB m] at hpB
      cases hpB
    · exact hlt
  exact ⟨f, hfEv, m, hfTid, hfLab, hpF,
    ⟨hpo.1, hfEv, haTid.trans hfTid.symm, hltAF⟩,
    ⟨hfEv, hpo.2.1, hfTid.trans hbTid.symm, hltFB⟩⟩

private theorem controlAccess_of_mem {G : Graph} {tid : Nat} {locPred : Nat → Bool}
    (hAt : ControlAccessesAtomic locPred (G.thread tid))
    {e : Event} (he : e ∈ G.events) (hTid : e.tid = tid) :
    isControlAccessAtomic locPred e.lab = true := by
  have hEv : e ∈ G.threadEvents tid := by
    rw [Graph.threadEvents, mem_sortEventsByIdx, List.mem_filter]
    exact ⟨he, beq_iff_eq.mpr hTid⟩
  exact hAt e.lab (List.mem_map_of_mem hEv)

@[oasis_helper] theorem atomicWrite_of_controlAtomic {G : Graph} {tid loc : Nat} {locPred : Nat → Bool}
    (hAt : ControlAccessesAtomic locPred (G.thread tid)) (hLoc : locPred loc = true)
    {e : Event} (he : e ∈ G.events) (hTid : e.tid = tid) (hW : isWriteAt loc e.lab = true) :
    e.lab.isAtomicWrite = true := by
  have hCtrl := controlAccess_of_mem hAt he hTid
  cases h : e.lab with
  | read _ _ _ => simp [isWriteAt, h] at hW
  | fence _ => simp [isWriteAt, h] at hW
  | write l v m =>
    simp only [isWriteAt, beq_iff_eq, h] at hW
    subst hW
    simp only [isControlAccessAtomic, h, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, hLoc] at hCtrl
    have hm : m.isAtomic = true := hCtrl.resolve_left (fun hneq => hneq rfl)
    simp [Label.isAtomicWrite, Label.isWrite, Label.isAtomic, Label.mode, hm]

@[oasis_helper] theorem atomicRead_of_controlAtomic {G : Graph} {tid loc : Nat} {locPred : Nat → Bool}
    (hAt : ControlAccessesAtomic locPred (G.thread tid)) (hLoc : locPred loc = true)
    {e : Event} (he : e ∈ G.events) (hTid : e.tid = tid) (hR : isReadAt loc e.lab = true) :
    e.lab.isAtomicRead = true := by
  have hCtrl := controlAccess_of_mem hAt he hTid
  cases h : e.lab with
  | write _ _ _ => simp [isReadAt, h] at hR
  | fence _ => simp [isReadAt, h] at hR
  | read l v m =>
    simp only [isReadAt, beq_iff_eq, h] at hR
    subst hR
    simp only [isControlAccessAtomic, h, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, hLoc] at hCtrl
    have hm : m.isAtomic = true := hCtrl.resolve_left (fun hneq => hneq rfl)
    simp [Label.isAtomicRead, Label.isRead, Label.isAtomic, Label.mode, hm]

end ThreadBridge

/-! ## Generic RC11 Protocol Soundness Lemmas (MP and SB) -/

section GenericSoundness

private theorem hb_of_po' {G : Graph} {a b : Event} (h : G.po a b) : G.hb a b :=
  .single (Or.inl h)

private theorem eco_of_fr' {G : Graph} {a b : Event} (h : G.fr a b) : G.eco a b :=
  .single (Or.inr h)

/-- Generic RC11 Message-Passing (`MP`) soundness lemma:
    if producer orders write `wData` before atomic write `wPub` with a `.rel`-capable fence `fRel`,
    consumer reads `wPub` at atomic read `rPub` and orders `rPub` after `.acq`-capable fence `fAcq`
    before reading stale `rData` (`G.fr rData wData`), `ConsistentNoNTA G` is impossible. -/
@[oasis_helper] theorem generic_mp_no_stale {G : Graph} (hc : ConsistentNoNTA G)
    {wData fRel wPub rPub fAcq rData : Event}
    (hpoDF : G.po wData fRel) (hpoFW : G.po fRel wPub)
    (hmRel : ∃ m, fRel.lab = .fence m ∧ m.isRel = true)
    (hwPubAt : wPub.lab.isAtomicWrite = true)
    (hrf : G.rf wPub rPub) (hrPubAt : rPub.lab.isAtomicRead = true)
    (hpoRF : G.po rPub fAcq) (hpoFD : G.po fAcq rData)
    (hmAcq : ∃ m, fAcq.lab = .fence m ∧ m.isAcq = true)
    (hfr : G.fr rData wData) : False := by
  rcases hmRel with ⟨mRel, hlabRel, hisRel⟩
  rcases hmAcq with ⟨mAcq, hlabAcq, hisAcq⟩
  have hfRelMem : fRel ∈ G.events := hpoDF.2.1
  have hwPubMem : wPub ∈ G.events := hpoFW.2.1
  have hrPubMem : rPub ∈ G.events := hpoRF.1
  have hfAcqMem : fAcq ∈ G.events := hpoRF.2.1
  have hfRelIsRel : fRel.lab.isRel = true := by simp [Label.isRel, Label.mode, hlabRel, hisRel]
  have hfRelIsF : fRel.lab.isFence = true := by simp [Label.isFence, hlabRel]
  have hfAcqIsAcq : fAcq.lab.isAcq = true := by simp [Label.isAcq, Label.mode, hlabAcq, hisAcq]
  have hfAcqIsF : fAcq.lab.isFence = true := by simp [Label.isFence, hlabAcq]
  have hrs : G.rs wPub wPub :=
    ⟨hwPubMem, hwPubAt, wPub, hwPubMem, hwPubAt, Or.inl rfl, Or.inl rfl⟩
  have hsw : G.sw fRel fAcq :=
    ⟨hfRelMem, hfAcqMem, hfRelIsRel, hfAcqIsAcq,
      wPub, hwPubMem, Or.inr ⟨hfRelIsF, hpoFW⟩,
      wPub, hwPubMem, hrs,
      rPub, hrPubMem, hrPubAt, hrf,
      Or.inr ⟨hfAcqIsF, hpoRF⟩⟩
  have hhb : G.hb wData rData :=
    Rel.transGen_trans (hb_of_po' hpoDF)
      (Rel.transGen_trans (.single (Or.inr hsw)) (hb_of_po' hpoFD))
  exact hc.coherence wData ⟨rData, hhb, Or.inr (eco_of_fr' hfr)⟩

/-- Generic RC11 Store-Buffering (`SB`) soundness lemma:
    two threads each separating a store (`wA`, `wB`) from a subsequent load (`rB`, `rA`) with
    an `.sc` fence (`fA`, `fB`) cannot both miss the peer's write (`G.fr rB wB` and `G.fr rA wA`)
    under `ConsistentNoNTA G` (explicit `psc_F` 2-cycle `fA → fB → fA`). -/
@[oasis_helper] theorem generic_sb_no_lost_event {G : Graph} (hc : ConsistentNoNTA G)
    {wA fA rB wB fB rA : Event}
    (hpoWA : G.po wA fA) (hpoAR : G.po fA rB) (hfASc : fA.lab = .fence .sc)
    (hpoWB : G.po wB fB) (hpoBR : G.po fB rA) (hfBSc : fB.lab = .fence .sc)
    (hfrB : G.fr rB wB) (hfrA : G.fr rA wA) : False := by
  have hfAMem : fA ∈ G.events := hpoWA.2.1
  have hfBMem : fB ∈ G.events := hpoWB.2.1
  have hfAScF : fA.lab.isScFence = true := by
    simp [Label.isScFence, Label.isFence, Label.isSc, Label.mode, Mode.isSc, hfASc]
  have hfBScF : fB.lab.isScFence = true := by
    simp [Label.isScFence, Label.isFence, Label.isSc, Label.mode, Mode.isSc, hfBSc]
  have hpscAB : G.psc fA fB :=
    Or.inr ⟨hfAMem, hfAScF, hfBMem, hfBScF,
      Or.inr ⟨rB, hb_of_po' hpoAR, wB, eco_of_fr' hfrB, hb_of_po' hpoWB⟩⟩
  have hpscBA : G.psc fB fA :=
    Or.inr ⟨hfBMem, hfBScF, hfAMem, hfAScF,
      Or.inr ⟨rA, hb_of_po' hpoBR, wA, eco_of_fr' hfrA, hb_of_po' hpoWA⟩⟩
  exact hc.sc fA (.tail (.single hpscAB) hpscBA)

/-- Reusable Store-Buffering impossibility bridge directly from trace fence predicates. -/
@[oasis_helper] theorem staleSBOutcome_false_of_fences {G : Graph} (hc : ConsistentNoNTA G)
    {tidA tidB : Nat} {pWA pRA pWB pRB : Label → Bool}
    (hNoFWA : ∀ m, pWA (.fence m) = false) (hNoFRA : ∀ m, pRA (.fence m) = false)
    (hNoFWB : ∀ m, pWB (.fence m) = false) (hNoFRB : ∀ m, pRB (.fence m) = false)
    (hSepA : PairsSeparatedByFence pWA pRB Mode.isSc (G.thread tidA))
    (hSepB : PairsSeparatedByFence pWB pRA Mode.isSc (G.thread tidB)) :
    ¬ StaleSBOutcome G tidA tidB pWA pRA pWB pRB := by
  rintro ⟨wA, _, htWA, hpWA, rB, _, htRB, hpRB, hpoA,
          wB, _, htWB, hpWB, rA, _, htRA, hpRA, hpoB, hrbA, hrbB⟩
  rcases traceFenceBetween_of_po hc.wf hSepA htWA htRB hpoA hpWA hpRB hNoFWA hNoFRB with
    ⟨fA, _, mA, _, hfALab, hmASc, hpoA1, hpoA2⟩
  rcases traceFenceBetween_of_po hc.wf hSepB htWB htRA hpoB hpWB hpRA hNoFWB hNoFRA with
    ⟨fB, _, mB, _, hfBLab, hmBSc, hpoB1, hpoB2⟩
  have hScA : mA = .sc := by simpa [Mode.isSc] using hmASc
  have hScB : mB = .sc := by simpa [Mode.isSc] using hmBSc
  subst hScA hScB
  exact generic_sb_no_lost_event hc hpoA1 hpoA2 hfALab hpoB1 hpoB2 hfBLab hrbB.toFr hrbA.toFr

/-- Reusable Message-Passing impossibility bridge directly from trace fence & atomic predicates. -/
@[oasis_helper] theorem staleMPOutcome_false_of_fences {G : Graph} (hc : ConsistentNoNTA G)
    {tidProd tidCons : Nat} {pWD pWP pRP pRD : Label → Bool}
    {ctrlProd ctrlCons : Nat → Bool}
    (hNoFWD : ∀ m, pWD (.fence m) = false) (hNoFWP : ∀ m, pWP (.fence m) = false)
    (hNoFRP : ∀ m, pRP (.fence m) = false) (hNoFRD : ∀ m, pRD (.fence m) = false)
    (hAtProd : ControlAccessesAtomic ctrlProd (G.thread tidProd))
    (hAtCons : ControlAccessesAtomic ctrlCons (G.thread tidCons))
    (hWPCtrl : ∀ l, pWP l = true → ∃ loc, ctrlProd loc = true ∧ isWriteAt loc l = true)
    (hRPCtrl : ∀ l, pRP l = true → ∃ loc, ctrlCons loc = true ∧ isReadAt loc l = true)
    (hSepProd : PairsSeparatedByFence pWD pWP Mode.isRel (G.thread tidProd))
    (hSepCons : PairsSeparatedByFence pRP pRD Mode.isAcq (G.thread tidCons)) :
    ¬ StaleMPOutcome G tidProd tidCons pWD pWP pRP pRD := by
  rintro ⟨wD, _, htWD, hpWD, wP, hwPMem, htWP, hpWP, hpoProd,
          rP, hrPMem, htRP, hpRP, hrf, rD, _, htRD, hpRD, hpoCons, hrb⟩
  rcases traceFenceBetween_of_po hc.wf hSepProd htWD htWP hpoProd hpWD hpWP hNoFWD hNoFWP with
    ⟨fRel, _, mRel, _, hfRelLab, hmRel, hpoDF, hpoFW⟩
  rcases traceFenceBetween_of_po hc.wf hSepCons htRP htRD hpoCons hpRP hpRD hNoFRP hNoFRD with
    ⟨fAcq, _, mAcq, _, hfAcqLab, hmAcq, hpoRF, hpoFD⟩
  rcases hWPCtrl wP.lab hpWP with ⟨locW, hlocW, hwAtLoc⟩
  rcases hRPCtrl rP.lab hpRP with ⟨locR, hlocR, hrAtLoc⟩
  have hwAt := atomicWrite_of_controlAtomic hAtProd hlocW hwPMem htWP hwAtLoc
  have hrAt := atomicRead_of_controlAtomic hAtCons hlocR hrPMem htRP hrAtLoc
  exact generic_mp_no_stale hc hpoDF hpoFW ⟨mRel, hfRelLab, hmRel⟩ hwAt hrf hrAt
    hpoRF hpoFD ⟨mAcq, hfAcqLab, hmAcq⟩ hrb.toFr

end GenericSoundness

end LeanVirtio
