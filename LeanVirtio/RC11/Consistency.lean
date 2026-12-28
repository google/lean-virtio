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
# RC11 Well-Formedness and Consistency Predicates

Formalizes candidate execution well-formedness (`WellFormed`), RC11 consistency without
no-thin-air (`ConsistentNoNTA`), full RC11 consistency (`Consistent`), and sequential
consistency (`SCConsistent`) from Lahav et al.,
"Repairing Sequential Consistency in C/C++11" (PLDI 2017, Section 3),
alongside executable Boolean decision procedures proved equivalent to the `Prop` predicates
and the soundness theorem `SCConsistent.toConsistent`.
-/

module

public import LeanVirtio.RC11.Relations
import all LeanVirtio.RC11.Relations

@[expose] public section

namespace LeanVirtio.Memory.RC11

namespace Graph

/-- Execution graph well-formedness (Lahav et al., PLDI 2017, Section 3):
    unique `(tid, idx)` coordinates, valid access modes, `initTid = 0` holds at most one
    `.na` initialization write per location preceding all non-init writes in `mo`,
    `rf` is total and functional from matching-location/value writes to reads,
    `mo` is a strict total order on writes per location, and `rmw` connects `po_imm`-adjacent
    atomic read/write pairs at the same location. -/
structure WellFormed (G : Graph) : Prop where
  eventsNodup : G.events.Nodup
  tidIdxUnique : ∀ a ∈ G.events, ∀ b ∈ G.events, a.tid = b.tid → a.idx = b.idx → a = b
  modesWf : ∀ e ∈ G.events, e.lab.wfMode = true
  initOnlyNaWrites : ∀ e ∈ G.events, e.tid = initTid → ∃ l v, e.lab = .write l v .na
  initUniqueLoc : ∀ a ∈ G.events, ∀ b ∈ G.events,
    a.tid = initTid → b.tid = initTid → a.sameLoc b = true → a = b
  moInitFirst : ∀ a ∈ G.events, ∀ b ∈ G.events,
    a.tid = initTid → b.tid ≠ initTid → b.lab.isWrite = true → a.sameLoc b = true → G.mo a b
  rfEvents : ∀ w r, G.rf w r → w ∈ G.events ∧ r ∈ G.events
  rfTypes : ∀ w r, G.rf w r →
    w.lab.isWrite = true ∧ r.lab.isRead = true ∧ w.sameLoc r = true ∧ w.lab.val? = r.lab.val?
  rfFunc : ∀ w₁ w₂ r, G.rf w₁ r → G.rf w₂ r → w₁ = w₂
  rfTotal : ∀ r ∈ G.events, r.lab.isRead = true → ∃ w ∈ G.events, G.rf w r
  moEvents : ∀ w₁ w₂, G.mo w₁ w₂ → w₁ ∈ G.events ∧ w₂ ∈ G.events
  moTypes : ∀ w₁ w₂, G.mo w₁ w₂ →
    w₁.lab.isWrite = true ∧ w₂.lab.isWrite = true ∧ w₁.sameLoc w₂ = true
  moIrrefl : ∀ w, ¬ G.mo w w
  moTrans : ∀ w₁ w₂ w₃, G.mo w₁ w₂ → G.mo w₂ w₃ → G.mo w₁ w₃
  moTotal : ∀ w₁ ∈ G.events, ∀ w₂ ∈ G.events, w₁ ≠ w₂ →
    w₁.lab.isWrite = true → w₂.lab.isWrite = true → w₁.sameLoc w₂ = true →
    G.mo w₁ w₂ ∨ G.mo w₂ w₁
  rmwEvents : ∀ r w, G.rmw r w → r ∈ G.events ∧ w ∈ G.events
  rmwTypes : ∀ r w, G.rmw r w →
    r.lab.isAtomicRead = true ∧ w.lab.isAtomicWrite = true ∧ r.sameLoc w = true
  rmwPoImm : ∀ r w, G.rmw r w → G.poImm r w

/-- RMW atomicity condition `rmw ∩ (fr ⨾ mo) = ∅` (Lahav et al., PLDI 2017, Section 3). -/
def Atomicity (G : Graph) : Prop :=
  ∀ a b, G.rmw a b → ¬ ∃ c, G.fr a c ∧ G.mo c b

end Graph

/-- RC11 consistency without the no-thin-air (`acyclic(po ∪ rf)`) axiom
    (Lahav et al., PLDI 2017, Section 3). Weak-memory protocol theorems use this weaker
    predicate so relaxed reads/writes are not over-constrained beyond hardware guarantees. -/
structure ConsistentNoNTA (G : Graph) : Prop where
  wf        : G.WellFormed
  coherence : Rel.Irreflexive (G.hb ⨾ G.eco^?)
  atomicity : G.Atomicity
  sc        : Rel.Acyclic G.psc

/-- Full RC11 consistency (Lahav et al., PLDI 2017, Section 3): `ConsistentNoNTA` plus
    the `noThinAir` axiom `Acyclic (po ∪ rf)`. -/
structure Consistent (G : Graph) : Prop extends ConsistentNoNTA G where
  noThinAir : Rel.Acyclic (G.po ∪ᵣ G.rf)

/-- Sequential consistency (Lahav et al., PLDI 2017, Section 3).
    Includes `Atomicity` explicitly because RMW operations are represented as split
    `(read, write)` event pairs connected by `rmw` rather than single merged events. -/
def SCConsistent (G : Graph) : Prop :=
  G.WellFormed ∧ G.Atomicity ∧ Rel.Acyclic (G.po ∪ᵣ G.rf ∪ᵣ G.mo ∪ᵣ G.fr)

/-! ## Relationship Between `SCConsistent`, `Consistent`, and `ConsistentNoNTA` -/

section Soundness

private theorem transGen_of_reflClosure_trans {α : Type} {r : Rel α} {a b : α}
    (h : (Relation.TransGen r)^? a b) {c : α} (hbc : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  rcases h with rfl | hab
  · exact hbc
  · exact Rel.transGen_trans hab hbc

private theorem trans_of_transGen_reflClosure {α : Type} {r : Rel α} {a b : α}
    (hab : Relation.TransGen r a b) {c : α} (hbc : (Relation.TransGen r)^? b c) :
    Relation.TransGen r a c := by
  rcases hbc with rfl | hbc'
  · exact hab
  · exact Rel.transGen_trans hab hbc'

private def scStep (G : Graph) : Rel Event :=
  G.po ∪ᵣ G.rf ∪ᵣ G.mo ∪ᵣ G.fr

private theorem po_sub_scStep {G : Graph} {a b : Event} (h : G.po a b) :
    Relation.TransGen (scStep G) a b :=
  .single (Or.inl (Or.inl (Or.inl h)))

private theorem rf_sub_scStep {G : Graph} {a b : Event} (h : G.rf a b) :
    Relation.TransGen (scStep G) a b :=
  .single (Or.inl (Or.inl (Or.inr h)))

private theorem mo_sub_scStep {G : Graph} {a b : Event} (h : G.mo a b) :
    Relation.TransGen (scStep G) a b :=
  .single (Or.inl (Or.inr h))

private theorem fr_sub_scStep {G : Graph} {a b : Event} (h : G.fr a b) :
    Relation.TransGen (scStep G) a b :=
  .single (Or.inr h)

private theorem rsStep_sub_scStep {G : Graph} (hwf : G.WellFormed) {a b : Event}
    (h : G.rsStep a b) : Relation.TransGen (scStep G) a b := by
  rcases h with ⟨r, har, hrb⟩
  exact Rel.transGen_trans (rf_sub_scStep har) (po_sub_scStep (hwf.rmwPoImm r b hrb).1)

private theorem rs_sub_scStep_refl {G : Graph} (hwf : G.WellFormed) {a b : Event}
    (h : G.rs a b) : (Relation.TransGen (scStep G))^? a b := by
  rcases h with ⟨_, _, w0, _, _, hpref, hrs⟩
  have haw0 : (Relation.TransGen (scStep G))^? a w0 := by
    rcases hpref with rfl | hpo
    · exact Or.inl rfl
    · exact Or.inr (po_sub_scStep hpo.1)
  have hw0b : (Relation.TransGen (scStep G))^? w0 b := by
    rcases hrs with rfl | ht
    · exact Or.inl rfl
    · exact Or.inr (Rel.transGen_idem (Rel.transGen_mono (fun _ _ h0 => rsStep_sub_scStep hwf h0) ht))
  rcases haw0 with rfl | ht1
  · exact hw0b
  · exact Or.inr (trans_of_transGen_reflClosure ht1 hw0b)

private theorem sw_sub_scStep {G : Graph} (hwf : G.WellFormed) {a b : Event}
    (h : G.sw a b) : Relation.TransGen (scStep G) a b := by
  rcases h with ⟨_, _, _, _, w, _, hpre, w', _, hrs, r, _, _, hrf, hsuf⟩
  have haw : (Relation.TransGen (scStep G))^? a w := by
    rcases hpre with ⟨_, rfl⟩ | ⟨_, hpo⟩
    · exact Or.inl rfl
    · exact Or.inr (po_sub_scStep hpo)
  have hww' : (Relation.TransGen (scStep G))^? w w' := rs_sub_scStep_refl hwf hrs
  have hw'r : Relation.TransGen (scStep G) w' r := rf_sub_scStep hrf
  have hrb : (Relation.TransGen (scStep G))^? r b := by
    rcases hsuf with rfl | ⟨_, hpo⟩
    · exact Or.inl rfl
    · exact Or.inr (po_sub_scStep hpo)
  have hwr : Relation.TransGen (scStep G) w r := transGen_of_reflClosure_trans hww' hw'r
  have har : Relation.TransGen (scStep G) a r := transGen_of_reflClosure_trans haw hwr
  exact trans_of_transGen_reflClosure har hrb

private theorem hb_sub_scStep {G : Graph} (hwf : G.WellFormed) {a b : Event}
    (h : G.hb a b) : Relation.TransGen (scStep G) a b :=
  Rel.transGen_idem (Rel.transGen_mono (fun _ _ h0 => h0.elim po_sub_scStep (sw_sub_scStep hwf)) h)

private theorem eco_sub_scStep {G : Graph} {a b : Event}
    (h : G.eco a b) : Relation.TransGen (scStep G) a b :=
  Rel.transGen_idem (Rel.transGen_mono (fun _ _ h0 =>
    h0.elim (fun h1 => h1.elim rf_sub_scStep mo_sub_scStep) fr_sub_scStep) h)

private theorem scb_sub_scStep {G : Graph} (hwf : G.WellFormed) {a b : Event}
    (h : G.scb a b) : Relation.TransGen (scStep G) a b := by
  rcases h with hpo | ⟨x, hax, y, hxy, hyb⟩ | hloc | hmo | hfr
  · exact po_sub_scStep hpo
  · exact Rel.transGen_trans (po_sub_scStep hax.1)
      (Rel.transGen_trans (hb_sub_scStep hwf hxy) (po_sub_scStep hyb.1))
  · exact hb_sub_scStep hwf hloc.1
  · exact mo_sub_scStep hmo
  · exact fr_sub_scStep hfr

private theorem psc_sub_scStep {G : Graph} (hwf : G.WellFormed) {a b : Event}
    (h : G.psc a b) : Relation.TransGen (scStep G) a b := by
  rcases h with ⟨c, d, hpre, hcd, hsuf⟩ | ⟨_, _, _, _, hmid⟩
  · have hac : (Relation.TransGen (scStep G))^? a c := by
      rcases hpre with ⟨_, _, rfl⟩ | ⟨_, _, hhb⟩
      · exact Or.inl rfl
      · exact Or.inr (hb_sub_scStep hwf hhb)
    have hdb : (Relation.TransGen (scStep G))^? d b := by
      rcases hsuf with ⟨_, _, rfl⟩ | ⟨_, _, hhb⟩
      · exact Or.inl rfl
      · exact Or.inr (hb_sub_scStep hwf hhb)
    have had : Relation.TransGen (scStep G) a d :=
      transGen_of_reflClosure_trans hac (scb_sub_scStep hwf hcd)
    exact trans_of_transGen_reflClosure had hdb
  · rcases hmid with hhb | ⟨c, hac, d, hcd, hdb⟩
    · exact hb_sub_scStep hwf hhb
    · exact Rel.transGen_trans (hb_sub_scStep hwf hac)
        (Rel.transGen_trans (eco_sub_scStep hcd) (hb_sub_scStep hwf hdb))

/-- Every sequentially consistent execution is RC11-consistent
    (Lahav et al., PLDI 2017, Section 3). -/
@[oasis_helper] theorem SCConsistent.toConsistent {G : Graph} (h : SCConsistent G) : Consistent G := by
  rcases h with ⟨hwf, hatom, hacyc⟩
  refine
    { wf := hwf
      coherence := fun a ⟨b, hab, hba⟩ => by
        have h1 := hb_sub_scStep hwf hab
        have h2 : (Relation.TransGen (scStep G))^? b a := by
          rcases hba with rfl | heco
          · exact Or.inl rfl
          · exact Or.inr (eco_sub_scStep heco)
        exact hacyc a (trans_of_transGen_reflClosure h1 h2)
      atomicity := hatom
      sc := fun a hcycle =>
        hacyc a (Rel.transGen_idem (Rel.transGen_mono (fun _ _ hp => psc_sub_scStep hwf hp) hcycle))
      noThinAir := Rel.acyclic_mono (fun _ _ h0 => Or.inl (Or.inl h0)) hacyc }

end Soundness

/-! ## Executable Consistency Decision Procedures -/

section Checkers

/-- Executable check for `List.Nodup` on `List Event`. -/
def nodupEventsBool : List Event → Bool
  | [] => true
  | e :: es => !es.contains e && nodupEventsBool es

@[oasis_helper] theorem nodupEventsBool_iff (es : List Event) :
    nodupEventsBool es = true ↔ es.Nodup := by
  induction es with
  | nil => simp [nodupEventsBool]
  | cons e es ih =>
    simp only [nodupEventsBool, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      ne_eq, List.contains_eq_mem, decide_eq_true_eq, List.nodup_cons, ih]

/-- Check that every edge pair `(a, b)` in `edges` has both endpoints in `V`. -/
def edgesInEvents (V : List Event) (edges : List (Event × Event)) : Bool :=
  edges.all fun p => V.contains p.1 && V.contains p.2

@[oasis_helper] theorem edgesInEvents_iff (V : List Event) (edges : List (Event × Event)) :
    edgesInEvents V edges = true ↔ ∀ x y, relOfPairs edges x y → x ∈ V ∧ y ∈ V := by
  simp only [edgesInEvents, relOfPairs, List.all_eq_true, List.contains_eq_mem,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · intro h x y hmem
    exact h (x, y) hmem
  · intro h p hp
    exact h p.1 p.2 hp

/-- Executable check for `Graph.WellFormed` assuming `rfB`, `moB`, `rmwB` reflect supported
    relations over `G.events`. -/
def checkWellFormed (G : Graph) (rfB moB rmwB : Event → Event → Bool) : Bool :=
  let V := G.events
  nodupEventsBool V &&
  (V.all fun a => V.all fun b => !(a.tid == b.tid && a.idx == b.idx) || a == b) &&
  (V.all fun e => e.lab.wfMode) &&
  (V.all fun e => !(e.tid == initTid) || (e.lab.isWrite && e.lab.mode == .na)) &&
  (V.all fun a => V.all fun b =>
    !(a.tid == initTid && b.tid == initTid && a.sameLoc b) || a == b) &&
  (V.all fun a => V.all fun b =>
    !(a.tid == initTid && b.tid != initTid && b.lab.isWrite && a.sameLoc b) || moB a b) &&
  (V.all fun w => V.all fun r => !rfB w r ||
    (w.lab.isWrite && r.lab.isRead && w.sameLoc r && w.lab.val? == r.lab.val?)) &&
  (V.all fun w1 => V.all fun w2 => V.all fun r =>
    !(rfB w1 r && rfB w2 r) || w1 == w2) &&
  (V.all fun r => !r.lab.isRead || V.any fun w => rfB w r) &&
  (V.all fun w1 => V.all fun w2 => !moB w1 w2 ||
    (w1.lab.isWrite && w2.lab.isWrite && w1.sameLoc w2)) &&
  (V.all fun w => !moB w w) &&
  (V.all fun w1 => V.all fun w2 => V.all fun w3 =>
    !(moB w1 w2 && moB w2 w3) || moB w1 w3) &&
  (V.all fun w1 => V.all fun w2 =>
    !(w1 != w2 && w1.lab.isWrite && w2.lab.isWrite && w1.sameLoc w2) ||
      (moB w1 w2 || moB w2 w1)) &&
  (V.all fun r => V.all fun w => !rmwB r w ||
    (r.lab.isAtomicRead && w.lab.isAtomicWrite && r.sameLoc w)) &&
  (V.all fun r => V.all fun w => !rmwB r w || Graph.poImmBool G r w)

/-- Executable check for `Graph.Atomicity`. -/
def checkAtomicity (G : Graph) (rfB moB rmwB : Event → Event → Bool) : Bool :=
  let V := G.events
  let frTbl := relTable V (Graph.frBool G rfB moB)
  V.all fun a => V.all fun b =>
    !rmwB a b || !(V.any fun c => tableLookup frTbl a c && moB c b)

/-- Executable check for `ConsistentNoNTA` over supported `rfB`, `moB`, `rmwB`. -/
def checkConsistentNoNTA (G : Graph) (rfB moB rmwB : Event → Event → Bool) : Bool :=
  let V := G.events
  if !checkWellFormed G rfB moB rmwB then false
  else
    let hbTbl := Graph.mkHbTable G rfB rmwB
    let frTbl := relTable V (Graph.frBool G rfB moB)
    let ecoTbl := reachTable V fun x y => rfB x y || moB x y || tableLookup frTbl x y
    let scbTbl := relTable V (Graph.scbBoolWith G moB frTbl hbTbl)
    let pscTbl := relTable V (Graph.pscBoolWith G hbTbl ecoTbl scbTbl)
    let coherenceOk := V.all fun a =>
      !(V.any fun b => tableLookup hbTbl a b && (a == b || tableLookup ecoTbl b a))
    let atomicityOk := V.all fun a => V.all fun b =>
      !rmwB a b || !(V.any fun c => tableLookup frTbl a c && moB c b)
    let scOk := acyclicBool V (tableLookup pscTbl)
    coherenceOk && atomicityOk && scOk

/-- Executable check for full `Consistent` over supported `rfB`, `moB`, `rmwB`. -/
def checkConsistent (G : Graph) (rfB moB rmwB : Event → Event → Bool) : Bool :=
  checkConsistentNoNTA G rfB moB rmwB &&
  acyclicBool G.events (fun a b => Graph.poBool G a b || rfB a b)

/-- Executable check for `SCConsistent` over supported `rfB`, `moB`, `rmwB`. -/
def checkSCConsistent (G : Graph) (rfB moB rmwB : Event → Event → Bool) : Bool :=
  checkWellFormed G rfB moB rmwB &&
  checkAtomicity G rfB moB rmwB &&
  acyclicBool G.events (fun a b =>
    Graph.poBool G a b || rfB a b || moB a b || Graph.frBool G rfB moB a b)

private theorem isWrite_and_mode_na_iff (l : Label) :
    (l.isWrite = true ∧ l.mode = .na) ↔ ∃ loc val, l = .write loc val .na := by
  cases l with
  | read _ _ _ => simp [Label.isWrite]
  | write loc val m =>
    cases m <;> simp [Label.isWrite, Label.mode]
  | fence _ => simp [Label.isWrite]

@[oasis_helper] theorem checkWellFormed_iff (G : Graph) (rfB moB rmwB : Event → Event → Bool)
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y) :
    checkWellFormed G rfB moB rmwB = true ↔ G.WellFormed := by
  unfold checkWellFormed
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    List.all_eq_true, List.any_eq_true, beq_iff_eq, bne_iff_ne, ne_eq,
    nodupEventsBool_iff, hrfIff, hmoIff, hrmwIff, Graph.poImmBool_iff]
  constructor
  · intro h
    rcases h with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
    refine
      { eventsNodup := h1
        tidIdxUnique := fun a ha b hb ht hi => by
          have := h2 a ha b hb
          rcases this with hne | heq
          · exact absurd ⟨ht, hi⟩ hne
          · exact heq
        modesWf := h3
        initOnlyNaWrites := fun e he htid => by
          rcases h4 e he with hne | hna
          · exact absurd htid hne
          · exact (isWrite_and_mode_na_iff e.lab).mp hna
        initUniqueLoc := fun a ha b hb ha0 hb0 hsl => by
          rcases h5 a ha b hb with hne | heq
          · exact absurd ⟨⟨ha0, hb0⟩, hsl⟩ hne
          · exact heq
        moInitFirst := fun a ha b hb ha0 hb0 hbW hsl => by
          rcases h6 a ha b hb with hne | hmo
          · exact absurd ⟨⟨⟨ha0, hb0⟩, hbW⟩, hsl⟩ hne
          · exact hmo
        rfEvents := hrfSupp
        rfTypes := fun w r hrf => by
          have hs := hrfSupp w r hrf
          rcases h7 w hs.1 r hs.2 with hnot | hty
          · exact absurd hrf hnot
          · exact ⟨hty.1.1.1, hty.1.1.2, hty.1.2, hty.2⟩
        rfFunc := fun w1 w2 r h1' h2' => by
          have hs1 := hrfSupp w1 r h1'
          have hs2 := hrfSupp w2 r h2'
          rcases h8 w1 hs1.1 w2 hs2.1 r hs1.2 with hnot | heq
          · exact absurd ⟨h1', h2'⟩ hnot
          · exact heq
        rfTotal := fun r hr hread =>
          (h9 r hr).elim (fun hnot => absurd hread hnot) id
        moEvents := hmoSupp
        moTypes := fun w1 w2 hmo => by
          have hs := hmoSupp w1 w2 hmo
          rcases h10 w1 hs.1 w2 hs.2 with hnot | hty
          · exact absurd hmo hnot
          · exact ⟨hty.1.1, hty.1.2, hty.2⟩
        moIrrefl := fun w hmo =>
          h11 w (hmoSupp w w hmo).1 hmo
        moTrans := fun w1 w2 w3 h12' h23' => by
          have hs12 := hmoSupp w1 w2 h12'
          have hs23 := hmoSupp w2 w3 h23'
          rcases h12 w1 hs12.1 w2 hs12.2 w3 hs23.2 with hnot | h13'
          · exact absurd ⟨h12', h23'⟩ hnot
          · exact h13'
        moTotal := fun w1 hw1 w2 hw2 hne hw1W hw2W hsl => by
          rcases h13 w1 hw1 w2 hw2 with hnot | htot
          · exact absurd ⟨⟨⟨hne, hw1W⟩, hw2W⟩, hsl⟩ hnot
          · exact htot
        rmwEvents := hrmwSupp
        rmwTypes := fun r w hrmw => by
          have hs := hrmwSupp r w hrmw
          rcases h14 r hs.1 w hs.2 with hnot | hty
          · exact absurd hrmw hnot
          · exact ⟨hty.1.1, hty.1.2, hty.2⟩
        rmwPoImm := fun r w hrmw => by
          have hs := hrmwSupp r w hrmw
          rcases h15 r hs.1 w hs.2 with hnot | himm
          · exact absurd hrmw hnot
          · exact himm }
  · intro wf
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨wf.eventsNodup, ?_⟩, wf.modesWf⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb
      by_cases h : a.tid = b.tid ∧ a.idx = b.idx
      · exact Or.inr (wf.tidIdxUnique a ha b hb h.1 h.2)
      · exact Or.inl h
    · intro e he
      by_cases h : e.tid = initTid
      · exact Or.inr ((isWrite_and_mode_na_iff e.lab).mpr (wf.initOnlyNaWrites e he h))
      · exact Or.inl h
    · intro a ha b hb
      by_cases h : (a.tid = initTid ∧ b.tid = initTid) ∧ a.sameLoc b = true
      · exact Or.inr (wf.initUniqueLoc a ha b hb h.1.1 h.1.2 h.2)
      · exact Or.inl h
    · intro a ha b hb
      by_cases h : ((a.tid = initTid ∧ b.tid ≠ initTid) ∧ b.lab.isWrite = true) ∧
          a.sameLoc b = true
      · exact Or.inr (wf.moInitFirst a ha b hb h.1.1.1 h.1.1.2 h.1.2 h.2)
      · exact Or.inl h
    · intro w _ r _
      by_cases h : G.rf w r
      · have hw := wf.rfTypes w r h
        exact Or.inr ⟨⟨⟨hw.1, hw.2.1⟩, hw.2.2.1⟩, hw.2.2.2⟩
      · exact Or.inl h
    · intro w1 _ w2 _ r _
      by_cases h : G.rf w1 r ∧ G.rf w2 r
      · exact Or.inr (wf.rfFunc w1 w2 r h.1 h.2)
      · exact Or.inl h
    · intro r hr
      by_cases h : r.lab.isRead = true
      · exact Or.inr (wf.rfTotal r hr h)
      · exact Or.inl h
    · intro w1 _ w2 _
      by_cases h : G.mo w1 w2
      · have hm := wf.moTypes w1 w2 h
        exact Or.inr ⟨⟨hm.1, hm.2.1⟩, hm.2.2⟩
      · exact Or.inl h
    · intro w _
      exact wf.moIrrefl w
    · intro w1 _ w2 _ w3 _
      by_cases h : G.mo w1 w2 ∧ G.mo w2 w3
      · exact Or.inr (wf.moTrans w1 w2 w3 h.1 h.2)
      · exact Or.inl h
    · intro w1 hw1 w2 hw2
      by_cases h : ((w1 ≠ w2 ∧ w1.lab.isWrite = true) ∧ w2.lab.isWrite = true) ∧
          w1.sameLoc w2 = true
      · exact Or.inr (wf.moTotal w1 hw1 w2 hw2 h.1.1.1 h.1.1.2 h.1.2 h.2)
      · exact Or.inl h
    · intro r _ w _
      by_cases h : G.rmw r w
      · have hrm := wf.rmwTypes r w h
        exact Or.inr ⟨⟨hrm.1, hrm.2.1⟩, hrm.2.2⟩
      · exact Or.inl h
    · intro r _ w _
      by_cases h : G.rmw r w
      · exact Or.inr (wf.rmwPoImm r w h)
      · exact Or.inl h

@[oasis_helper] theorem checkAtomicity_iff {G : Graph} {rfB moB rmwB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y) :
    checkAtomicity G rfB moB rmwB = true ↔ G.Atomicity := by
  have hfr : ∀ x y,
      tableLookup (relTable G.events (Graph.frBool G rfB moB)) x y = true ↔ G.fr x y :=
    tableLookup_relTable_iff (fun _ _ => Graph.fr_supp hrfSupp hmoSupp)
      (Graph.frBool_iff hrfSupp hrfIff hmoIff)
  unfold checkAtomicity Graph.Atomicity
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, Bool.and_eq_true, not_exists, not_and, hrmwIff, hfr, hmoIff]
  constructor
  · intro h a b hrmw c hac hcb
    have hs := hrmwSupp a b hrmw
    rcases h a hs.1 b hs.2 with hnot | hno
    · exact hnot hrmw
    · exact hno c (hmoSupp c b hcb).1 hac hcb
  · intro h a _ b _
    by_cases hrmw : G.rmw a b
    · right
      intro c _ hac hcb
      exact h a b hrmw c hac hcb
    · exact Or.inl hrmw

@[oasis_helper] theorem checkConsistentNoNTA_iff (G : Graph) (rfB moB rmwB : Event → Event → Bool)
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y) :
    checkConsistentNoNTA G rfB moB rmwB = true ↔ ConsistentNoNTA G := by
  have hwfIff := checkWellFormed_iff G rfB moB rmwB hrfSupp hmoSupp hrmwSupp hrfIff hmoIff hrmwIff
  have hhb : ∀ x y, tableLookup (Graph.mkHbTable G rfB rmwB) x y = true ↔ G.hb x y :=
    Graph.tableLookup_mkHbTable_iff hrfSupp hrmwSupp hrfIff hrmwIff
  have heco : ∀ x y,
      tableLookup (reachTable G.events fun x y => rfB x y || moB x y ||
        tableLookup (relTable G.events (Graph.frBool G rfB moB)) x y) x y = true ↔ G.eco x y :=
    Graph.tableLookup_mkEcoTable_iff hrfSupp hmoSupp hrfIff hmoIff
  have hpsc : ∀ x y,
      tableLookup (Graph.mkPscTable G rfB moB rmwB) x y = true ↔ G.psc x y :=
    Graph.tableLookup_mkPscTable_iff hrfSupp hmoSupp hrmwSupp hrfIff hmoIff hrmwIff
  have hscIff :
      acyclicBool G.events (tableLookup (Graph.mkPscTable G rfB moB rmwB)) = true ↔
      Rel.Acyclic G.psc :=
    acyclicBool_iff (fun _ _ => Graph.psc_supp) hpsc
  unfold checkConsistentNoNTA
  dsimp only
  cases hwfB : checkWellFormed G rfB moB rmwB
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff]
    intro hc
    have := hwfIff.mpr hc.wf
    rw [hwfB] at this
    cases this
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hwf : G.WellFormed := hwfIff.mp hwfB
    simp only [Bool.and_eq_true]
    have hcohIff :
        (G.events.all fun a => !(G.events.any fun b =>
          tableLookup (Graph.mkHbTable G rfB rmwB) a b &&
          (a == b || tableLookup (reachTable G.events fun x y => rfB x y || moB x y ||
            tableLookup (relTable G.events (Graph.frBool G rfB moB)) x y) b a))) = true ↔
        Rel.Irreflexive (G.hb ⨾ G.eco^?) := by
      simp only [List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, not_exists, not_and, hhb, heco,
        Rel.Irreflexive, Rel.seq, Rel.reflClosure]
      constructor
      · intro h a b hab hba
        exact h a (Graph.hb_supp hab).1 b (Graph.hb_supp hab).2 hab (hba.elim (Or.inl ∘ Eq.symm) Or.inr)
      · intro h a _ b _ hab hba
        exact h a b hab (hba.elim (Or.inl ∘ Eq.symm) Or.inr)
    have hatomIff :
        (G.events.all fun a => G.events.all fun b => !rmwB a b ||
          !(G.events.any fun c => tableLookup (relTable G.events (Graph.frBool G rfB moB)) a c &&
            moB c b)) = true ↔
        G.Atomicity := by
      simpa [checkAtomicity] using checkAtomicity_iff hrfSupp hmoSupp hrmwSupp hrfIff hmoIff hrmwIff
    have hpscEq :
        relTable G.events (Graph.pscBoolWith G (Graph.mkHbTable G rfB rmwB)
          (reachTable G.events fun x y => rfB x y || moB x y ||
            tableLookup (relTable G.events (Graph.frBool G rfB moB)) x y)
          (relTable G.events (Graph.scbBoolWith G moB
            (relTable G.events (Graph.frBool G rfB moB)) (Graph.mkHbTable G rfB rmwB)))) =
        Graph.mkPscTable G rfB moB rmwB := rfl
    rw [hpscEq, hcohIff, hatomIff, hscIff]
    constructor
    · rintro ⟨⟨hcoh, hatom⟩, hsc⟩
      exact ⟨hwf, hcoh, hatom, hsc⟩
    · intro hc
      exact ⟨⟨hc.coherence, hc.atomicity⟩, hc.sc⟩

@[oasis_helper] theorem checkConsistent_iff (G : Graph) (rfB moB rmwB : Event → Event → Bool)
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y) :
    checkConsistent G rfB moB rmwB = true ↔ Consistent G := by
  have hnta := checkConsistentNoNTA_iff G rfB moB rmwB hrfSupp hmoSupp hrmwSupp hrfIff hmoIff hrmwIff
  have hstepSupp : ∀ x y, (G.po ∪ᵣ G.rf) x y → x ∈ G.events ∧ y ∈ G.events :=
    fun _ _ h => h.elim Graph.po_supp (hrfSupp _ _)
  have hstepIff : ∀ x y, (Graph.poBool G x y || rfB x y) = true ↔ (G.po ∪ᵣ G.rf) x y := by
    intro x y
    simp only [Bool.or_eq_true, Rel.union, Graph.poBool_iff, hrfIff]
  have hpoRf := acyclicBool_iff hstepSupp hstepIff
  unfold checkConsistent
  rw [Bool.and_eq_true, hnta, hpoRf]
  constructor
  · rintro ⟨hc, hpo⟩
    exact { toConsistentNoNTA := hc, noThinAir := hpo }
  · intro hc
    exact ⟨hc.toConsistentNoNTA, hc.noThinAir⟩

@[oasis_helper] theorem checkSCConsistent_iff (G : Graph) (rfB moB rmwB : Event → Event → Bool)
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y) :
    checkSCConsistent G rfB moB rmwB = true ↔ SCConsistent G := by
  have hwf := checkWellFormed_iff G rfB moB rmwB hrfSupp hmoSupp hrmwSupp hrfIff hmoIff hrmwIff
  have hat := checkAtomicity_iff hrfSupp hmoSupp hrmwSupp hrfIff hmoIff hrmwIff
  have hfrIff := Graph.frBool_iff hrfSupp hrfIff hmoIff
  have hstepSupp : ∀ x y, (G.po ∪ᵣ G.rf ∪ᵣ G.mo ∪ᵣ G.fr) x y → x ∈ G.events ∧ y ∈ G.events :=
    fun _ _ h =>
      h.elim (fun h1 => h1.elim (fun h2 => h2.elim Graph.po_supp (hrfSupp _ _)) (hmoSupp _ _))
        (Graph.fr_supp hrfSupp hmoSupp)
  have hstepIff : ∀ x y,
      (Graph.poBool G x y || rfB x y || moB x y || Graph.frBool G rfB moB x y) = true ↔
      (G.po ∪ᵣ G.rf ∪ᵣ G.mo ∪ᵣ G.fr) x y := by
    intro x y
    simp only [Bool.or_eq_true, Rel.union, Graph.poBool_iff, hrfIff, hmoIff, hfrIff]
  have hacyc := acyclicBool_iff hstepSupp hstepIff
  unfold checkSCConsistent SCConsistent
  rw [Bool.and_eq_true, Bool.and_eq_true, hwf, hat, hacyc, and_assoc]

/-- Executable `ConsistentNoNTA` checker for `Graph.ofLists` with built-in edge-support check. -/
def checkListsConsistentNoNTA (events : List Event)
    (rfEdges moEdges rmwEdges : List (Event × Event)) : Bool :=
  edgesInEvents events rfEdges &&
  edgesInEvents events moEdges &&
  edgesInEvents events rmwEdges &&
  checkConsistentNoNTA (Graph.ofLists events rfEdges moEdges rmwEdges)
    (fun a b => rfEdges.contains (a, b))
    (fun a b => moEdges.contains (a, b))
    (fun a b => rmwEdges.contains (a, b))

/-- Executable `Consistent` checker for `Graph.ofLists` with built-in edge-support check. -/
def checkListsConsistent (events : List Event)
    (rfEdges moEdges rmwEdges : List (Event × Event)) : Bool :=
  edgesInEvents events rfEdges &&
  edgesInEvents events moEdges &&
  edgesInEvents events rmwEdges &&
  checkConsistent (Graph.ofLists events rfEdges moEdges rmwEdges)
    (fun a b => rfEdges.contains (a, b))
    (fun a b => moEdges.contains (a, b))
    (fun a b => rmwEdges.contains (a, b))

/-- Executable `SCConsistent` checker for `Graph.ofLists` with built-in edge-support check. -/
def checkListsSCConsistent (events : List Event)
    (rfEdges moEdges rmwEdges : List (Event × Event)) : Bool :=
  edgesInEvents events rfEdges &&
  edgesInEvents events moEdges &&
  edgesInEvents events rmwEdges &&
  checkSCConsistent (Graph.ofLists events rfEdges moEdges rmwEdges)
    (fun a b => rfEdges.contains (a, b))
    (fun a b => moEdges.contains (a, b))
    (fun a b => rmwEdges.contains (a, b))

@[oasis_helper] theorem checkListsConsistentNoNTA_iff (events : List Event)
    (rfEdges moEdges rmwEdges : List (Event × Event)) :
    checkListsConsistentNoNTA events rfEdges moEdges rmwEdges = true ↔
    ConsistentNoNTA (Graph.ofLists events rfEdges moEdges rmwEdges) := by
  unfold checkListsConsistentNoNTA
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hrfE, hmoE⟩, hrmwE⟩, hc⟩
    exact (checkConsistentNoNTA_iff (Graph.ofLists events rfEdges moEdges rmwEdges)
      (fun a b => rfEdges.contains (a, b))
      (fun a b => moEdges.contains (a, b))
      (fun a b => rmwEdges.contains (a, b))
      ((edgesInEvents_iff events rfEdges).mp hrfE)
      ((edgesInEvents_iff events moEdges).mp hmoE)
      ((edgesInEvents_iff events rmwEdges).mp hrmwE)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mp hc
  · intro hc
    have hrfS := hc.wf.rfEvents
    have hmoS := hc.wf.moEvents
    have hrmwS := hc.wf.rmwEvents
    refine ⟨⟨⟨(edgesInEvents_iff events rfEdges).mpr hrfS,
              (edgesInEvents_iff events moEdges).mpr hmoS⟩,
              (edgesInEvents_iff events rmwEdges).mpr hrmwS⟩, ?_⟩
    exact (checkConsistentNoNTA_iff (Graph.ofLists events rfEdges moEdges rmwEdges)
      (fun a b => rfEdges.contains (a, b))
      (fun a b => moEdges.contains (a, b))
      (fun a b => rmwEdges.contains (a, b))
      hrfS hmoS hrmwS
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mpr hc

@[oasis_helper] theorem checkListsConsistent_iff (events : List Event)
    (rfEdges moEdges rmwEdges : List (Event × Event)) :
    checkListsConsistent events rfEdges moEdges rmwEdges = true ↔
    Consistent (Graph.ofLists events rfEdges moEdges rmwEdges) := by
  unfold checkListsConsistent
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hrfE, hmoE⟩, hrmwE⟩, hc⟩
    exact (checkConsistent_iff (Graph.ofLists events rfEdges moEdges rmwEdges)
      (fun a b => rfEdges.contains (a, b))
      (fun a b => moEdges.contains (a, b))
      (fun a b => rmwEdges.contains (a, b))
      ((edgesInEvents_iff events rfEdges).mp hrfE)
      ((edgesInEvents_iff events moEdges).mp hmoE)
      ((edgesInEvents_iff events rmwEdges).mp hrmwE)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mp hc
  · intro hc
    have hrfS := hc.wf.rfEvents
    have hmoS := hc.wf.moEvents
    have hrmwS := hc.wf.rmwEvents
    refine ⟨⟨⟨(edgesInEvents_iff events rfEdges).mpr hrfS,
              (edgesInEvents_iff events moEdges).mpr hmoS⟩,
              (edgesInEvents_iff events rmwEdges).mpr hrmwS⟩, ?_⟩
    exact (checkConsistent_iff (Graph.ofLists events rfEdges moEdges rmwEdges)
      (fun a b => rfEdges.contains (a, b))
      (fun a b => moEdges.contains (a, b))
      (fun a b => rmwEdges.contains (a, b))
      hrfS hmoS hrmwS
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mpr hc

@[oasis_helper] theorem checkListsSCConsistent_iff (events : List Event)
    (rfEdges moEdges rmwEdges : List (Event × Event)) :
    checkListsSCConsistent events rfEdges moEdges rmwEdges = true ↔
    SCConsistent (Graph.ofLists events rfEdges moEdges rmwEdges) := by
  unfold checkListsSCConsistent
  simp only [Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨hrfE, hmoE⟩, hrmwE⟩, hc⟩
    exact (checkSCConsistent_iff (Graph.ofLists events rfEdges moEdges rmwEdges)
      (fun a b => rfEdges.contains (a, b))
      (fun a b => moEdges.contains (a, b))
      (fun a b => rmwEdges.contains (a, b))
      ((edgesInEvents_iff events rfEdges).mp hrfE)
      ((edgesInEvents_iff events moEdges).mp hmoE)
      ((edgesInEvents_iff events rmwEdges).mp hrmwE)
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mp hc
  · intro hc
    have hrfS := hc.1.rfEvents
    have hmoS := hc.1.moEvents
    have hrmwS := hc.1.rmwEvents
    refine ⟨⟨⟨(edgesInEvents_iff events rfEdges).mpr hrfS,
              (edgesInEvents_iff events moEdges).mpr hmoS⟩,
              (edgesInEvents_iff events rmwEdges).mpr hrmwS⟩, ?_⟩
    exact (checkSCConsistent_iff (Graph.ofLists events rfEdges moEdges rmwEdges)
      (fun a b => rfEdges.contains (a, b))
      (fun a b => moEdges.contains (a, b))
      (fun a b => rmwEdges.contains (a, b))
      hrfS hmoS hrmwS
      (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl) (fun _ _ => Iff.rfl)).mpr hc

instance (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (ConsistentNoNTA (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  decidable_of_iff (checkListsConsistentNoNTA events rfEdges moEdges rmwEdges = true)
    (by exact checkListsConsistentNoNTA_iff events rfEdges moEdges rmwEdges)

instance (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (Consistent (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  decidable_of_iff (checkListsConsistent events rfEdges moEdges rmwEdges = true)
    (by exact checkListsConsistent_iff events rfEdges moEdges rmwEdges)

instance (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (SCConsistent (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  decidable_of_iff (checkListsSCConsistent events rfEdges moEdges rmwEdges = true)
    (by exact checkListsSCConsistent_iff events rfEdges moEdges rmwEdges)

end Checkers

end LeanVirtio.Memory.RC11
