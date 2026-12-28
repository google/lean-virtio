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
# RC11 Derived Execution Relations

Formalizes the derived relations of the Repaired C/C++11 (RC11) memory model
from Lahav et al., "Repairing Sequential Consistency in C/C++11" (PLDI 2017, Section 3):
`po` (`sb`), `fr`, `rs`, `sw`, `hb`, `eco`, `scb`, `psc_base`, `psc_F`, and `psc`,
together with support lemmas and decidable Boolean evaluators for finite graphs.
-/

module

public import LeanVirtio.RC11.Basic
import all LeanVirtio.RC11.Basic

@[expose] public section

namespace LeanVirtio.Memory.RC11

namespace Graph

/-! ## Declarative RC11 Relations (Lahav et al., PLDI 2017, Section 3) -/

/-- Program order `po` (`sb` in Lahav et al., PLDI 2017, Section 3):
    same-thread events ordered by ascending `idx`. -/
def po (G : Graph) (a b : Event) : Prop :=
  a ∈ G.events ∧ b ∈ G.events ∧ a.tid = b.tid ∧ a.idx < b.idx

/-- Same-location program order `po|_loc` (Lahav et al., PLDI 2017, Section 3). -/
def poLoc (G : Graph) (a b : Event) : Prop :=
  G.po a b ∧ a.sameLoc b = true

/-- Different-location (or fence-involving) program order `po_{\neq loc} := po \ po|_loc`
    (Lahav et al., PLDI 2017, Section 3). -/
def poNeLoc (G : Graph) (a b : Event) : Prop :=
  G.po a b ∧ a.sameLoc b = false

/-- Immediate program order `po_imm` (adjacent same-thread events with no intermediate event). -/
def poImm (G : Graph) (a b : Event) : Prop :=
  G.po a b ∧ ¬ ∃ c ∈ G.events, G.po a c ∧ G.po c b

/-- From-read relation `fr := rf⁻¹ ⨾ mo` (Lahav et al., PLDI 2017, Section 3).
    Because `rf` maps writes to reads and `mo` relates writes, `fr` relates reads to writes
    and is automatically irreflexive. -/
def fr (G : Graph) (a b : Event) : Prop :=
  ∃ w, G.rf w a ∧ G.mo w b

/-- Single RMW-chain step `rf ⨾ rmw` inside a release sequence. -/
def rsStep (G : Graph) : Rel Event :=
  G.rf ⨾ G.rmw

/-- Release sequence `rs := [W_{⊒ rlx}] ⨾ po|_loc^? ⨾ [W_{⊒ rlx}] ⨾ (rf ⨾ rmw)^*`
    (Lahav et al., PLDI 2017, Section 3). -/
def rs (G : Graph) (a b : Event) : Prop :=
  a ∈ G.events ∧ a.lab.isAtomicWrite = true ∧
  ∃ w0 ∈ G.events, w0.lab.isAtomicWrite = true ∧
    (a = w0 ∨ G.poLoc a w0) ∧
    (Relation.TransGen G.rsStep)^? w0 b

/-- Synchronizes-with relation
    `sw := [E_{⊒ rel}] ⨾ ([F] ⨾ po)^? ⨾ rs ⨾ rf ⨾ [R_{⊒ rlx}] ⨾ (po ⨾ [F])^? ⨾ [E_{⊒ acq}]`
    (Lahav et al., PLDI 2017, Section 3). -/
def sw (G : Graph) (a b : Event) : Prop :=
  a ∈ G.events ∧ b ∈ G.events ∧
  a.lab.isRel = true ∧ b.lab.isAcq = true ∧
  ∃ w ∈ G.events,
    ((a.lab.isWrite = true ∧ w = a) ∨ (a.lab.isFence = true ∧ G.po a w)) ∧
  ∃ w' ∈ G.events, G.rs w w' ∧
  ∃ r ∈ G.events, r.lab.isAtomicRead = true ∧ G.rf w' r ∧
    (r = b ∨ (b.lab.isFence = true ∧ G.po r b))

/-- Happens-before relation `hb := (po ∪ sw)^+` (Lahav et al., PLDI 2017, Section 3). -/
def hb (G : Graph) : Rel Event :=
  Relation.TransGen (G.po ∪ᵣ G.sw)

/-- Same-location happens-before `hb|_loc` (Lahav et al., PLDI 2017, Section 3). -/
def hbLoc (G : Graph) (a b : Event) : Prop :=
  G.hb a b ∧ a.sameLoc b = true

/-- Extended coherence order `eco := (rf ∪ mo ∪ fr)^+` (Lahav et al., PLDI 2017, Section 3). -/
def eco (G : Graph) : Rel Event :=
  Relation.TransGen (G.rf ∪ᵣ G.mo ∪ᵣ G.fr)

/-- SC-before relation `scb := po ∪ (po_{\neq loc} ⨾ hb ⨾ po_{\neq loc}) ∪ hb|_loc ∪ mo ∪ fr`
    (Lahav et al., PLDI 2017, Section 3). -/
def scb (G : Graph) (a b : Event) : Prop :=
  G.po a b ∨
  (G.poNeLoc ⨾ G.hb ⨾ G.poNeLoc) a b ∨
  G.hbLoc a b ∨
  G.mo a b ∨
  G.fr a b

/-- Base partial SC order
    `psc_base := ([E_{sc}] ∪ ([F_{sc}] ⨾ hb^?)) ⨾ scb ⨾ ([E_{sc}] ∪ (hb^? ⨾ [F_{sc}]))`
    (Lahav et al., PLDI 2017, Section 3). -/
def psc_base (G : Graph) (a b : Event) : Prop :=
  ∃ c d,
    ((a ∈ G.events ∧ a.lab.isSc = true ∧ a = c) ∨
      (a ∈ G.events ∧ a.lab.isScFence = true ∧ G.hb a c)) ∧
    G.scb c d ∧
    ((b ∈ G.events ∧ b.lab.isSc = true ∧ d = b) ∨
      (b ∈ G.events ∧ b.lab.isScFence = true ∧ G.hb d b))

/-- SC-fence ordering
    `psc_F := [F_{sc}] ⨾ (hb ∪ (hb ⨾ eco ⨾ hb)) ⨾ [F_{sc}]`
    (Lahav et al., PLDI 2017, Section 3). -/
def psc_F (G : Graph) (a b : Event) : Prop :=
  a ∈ G.events ∧ a.lab.isScFence = true ∧
  b ∈ G.events ∧ b.lab.isScFence = true ∧
  (G.hb a b ∨ (G.hb ⨾ G.eco ⨾ G.hb) a b)

/-- Partial SC order `psc := psc_base ∪ psc_F` (Lahav et al., PLDI 2017, Section 3). -/
def psc (G : Graph) : Rel Event :=
  G.psc_base ∪ᵣ G.psc_F

/-! ## Support Lemmas (Endpoints Lie in `G.events`) -/

@[oasis_helper] theorem po_supp {G : Graph} {a b : Event} (h : G.po a b) : a ∈ G.events ∧ b ∈ G.events :=
  ⟨h.1, h.2.1⟩

@[oasis_helper] theorem poLoc_supp {G : Graph} {a b : Event} (h : G.poLoc a b) : a ∈ G.events ∧ b ∈ G.events :=
  po_supp h.1

@[oasis_helper] theorem poNeLoc_supp {G : Graph} {a b : Event} (h : G.poNeLoc a b) : a ∈ G.events ∧ b ∈ G.events :=
  po_supp h.1

@[oasis_helper] theorem fr_supp {G : Graph}
    (hrf : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmo : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    {a b : Event} (h : G.fr a b) : a ∈ G.events ∧ b ∈ G.events := by
  rcases h with ⟨w, hwa, hwb⟩
  exact ⟨(hrf w a hwa).2, (hmo w b hwb).2⟩

@[oasis_helper] theorem rsStep_supp {G : Graph}
    (hrf : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmw : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    {a b : Event} (h : G.rsStep a b) : a ∈ G.events ∧ b ∈ G.events := by
  rcases h with ⟨r, har, hrb⟩
  exact ⟨(hrf a r har).1, (hrmw r b hrb).2⟩

private theorem transGen_supp {α : Type} {V : List α} {R : Rel α}
    (hsupp : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    {a b : α} (ht : Relation.TransGen R a b) : a ∈ V ∧ b ∈ V := by
  induction ht with
  | single h => exact hsupp _ _ h
  | tail _ hbc ih => exact ⟨ih.1, (hsupp _ _ hbc).2⟩

@[oasis_helper] theorem rs_supp {G : Graph}
    (hrf : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmw : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    {a b : Event} (h : G.rs a b) : a ∈ G.events ∧ b ∈ G.events := by
  rcases h with ⟨ha, _, w0, hw0, _, _, hrt⟩
  refine ⟨ha, ?_⟩
  rcases hrt with rfl | ht
  · exact hw0
  · exact (transGen_supp (fun _ _ h0 => rsStep_supp hrf hrmw h0) ht).2

@[oasis_helper] theorem sw_supp {G : Graph} {a b : Event} (h : G.sw a b) : a ∈ G.events ∧ b ∈ G.events :=
  ⟨h.1, h.2.1⟩

@[oasis_helper] theorem hb_supp {G : Graph} {a b : Event} (h : G.hb a b) : a ∈ G.events ∧ b ∈ G.events :=
  transGen_supp (fun _ _ hp => hp.elim po_supp sw_supp) h

@[oasis_helper] theorem eco_supp {G : Graph}
    (hrf : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmo : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    {a b : Event} (h : G.eco a b) : a ∈ G.events ∧ b ∈ G.events :=
  transGen_supp (fun _ _ he =>
    he.elim (fun h1 => h1.elim (hrf _ _) (hmo _ _)) (fr_supp hrf hmo)) h

@[oasis_helper] theorem scb_supp {G : Graph}
    (hrf : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmo : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    {a b : Event} (h : G.scb a b) : a ∈ G.events ∧ b ∈ G.events := by
  rcases h with hpo | ⟨x, hax, _, _, hxb⟩ | hloc | hm | hfr
  · exact po_supp hpo
  · exact ⟨(poNeLoc_supp hax).1, (poNeLoc_supp hxb).2⟩
  · exact hb_supp hloc.1
  · exact hmo _ _ hm
  · exact fr_supp hrf hmo hfr

@[oasis_helper] theorem psc_base_supp {G : Graph} {a b : Event} (h : G.psc_base a b) :
    a ∈ G.events ∧ b ∈ G.events := by
  rcases h with ⟨_, _, ha, _, hb⟩
  refine ⟨?_, ?_⟩
  · rcases ha with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
  · rcases hb with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1

@[oasis_helper] theorem psc_F_supp {G : Graph} {a b : Event} (h : G.psc_F a b) :
    a ∈ G.events ∧ b ∈ G.events :=
  ⟨h.1, h.2.2.1⟩

@[oasis_helper] theorem psc_supp {G : Graph} {a b : Event} (h : G.psc a b) :
    a ∈ G.events ∧ b ∈ G.events :=
  h.elim psc_base_supp psc_F_supp

/-! ## Executable Boolean Evaluators & Reflection Equivalences -/

/-- Executable `po` check on `G.events`. -/
def poBool (G : Graph) (a b : Event) : Bool :=
  G.events.contains a && G.events.contains b && a.tid == b.tid && decide (a.idx < b.idx)

/-- Executable `po|_loc` check. -/
def poLocBool (G : Graph) (a b : Event) : Bool :=
  poBool G a b && a.sameLoc b

/-- Executable `po_{\neq loc}` check. -/
def poNeLocBool (G : Graph) (a b : Event) : Bool :=
  poBool G a b && !(a.sameLoc b)

/-- Executable `po_imm` check. -/
def poImmBool (G : Graph) (a b : Event) : Bool :=
  poBool G a b && !(G.events.any fun c => poBool G a c && poBool G c b)

/-- Executable `fr` check parameterized by Boolean `rf` and `mo`. -/
def frBool (G : Graph) (rfB moB : Event → Event → Bool) (a b : Event) : Bool :=
  G.events.any fun w => rfB w a && moB w b

/-- Executable `rsStep` check. -/
def rsStepBool (G : Graph) (rfB rmwB : Event → Event → Bool) (a b : Event) : Bool :=
  G.events.any fun r => rfB a r && rmwB r b

/-- Executable `rs` check using a precomputed `rsStep` reachability table `rsTbl`. -/
def rsBoolWith (G : Graph) (rsTbl : List (Event × List Event)) (a b : Event) : Bool :=
  G.events.contains a && a.lab.isAtomicWrite &&
  G.events.any fun w0 =>
    w0.lab.isAtomicWrite &&
    (a == w0 || poLocBool G a w0) &&
    (w0 == b || tableLookup rsTbl w0 b)

/-- Executable `sw` check using a precomputed `rsStep` reachability table `rsTbl`. -/
def swBoolWith (G : Graph) (rfB : Event → Event → Bool)
    (rsTbl : List (Event × List Event)) (a b : Event) : Bool :=
  G.events.contains a && G.events.contains b &&
  a.lab.isRel && b.lab.isAcq &&
  G.events.any fun w =>
    ((a.lab.isWrite && a == w) || (a.lab.isFence && poBool G a w)) &&
    G.events.any fun w' =>
      rsBoolWith G rsTbl w w' &&
      G.events.any fun r =>
        r.lab.isAtomicRead && rfB w' r &&
        (r == b || (b.lab.isFence && poBool G r b))

/-- Executable `scb` check using a precomputed `hb` reachability table `hbTbl`. -/
def scbBoolWith (G : Graph) (moB : Event → Event → Bool) (frTbl hbTbl : List (Event × List Event))
    (a b : Event) : Bool :=
  poBool G a b ||
  (G.events.any fun x => poNeLocBool G a x &&
    G.events.any fun y => tableLookup hbTbl x y && poNeLocBool G y b) ||
  (tableLookup hbTbl a b && a.sameLoc b) ||
  moB a b ||
  tableLookup frTbl a b

/-- Executable `psc_base` check using precomputed `hb` and `scb` tables. -/
def pscBaseBoolWith (G : Graph) (hbTbl scbTbl : List (Event × List Event))
    (a b : Event) : Bool :=
  G.events.contains a && G.events.contains b &&
  G.events.any fun c =>
    ((a.lab.isSc && a == c) || (a.lab.isScFence && tableLookup hbTbl a c)) &&
    G.events.any fun d =>
      tableLookup scbTbl c d &&
      ((b.lab.isSc && d == b) || (b.lab.isScFence && tableLookup hbTbl d b))

/-- Executable `psc_F` check using precomputed `hb` and `eco` tables. -/
def pscFBoolWith (G : Graph) (hbTbl ecoTbl : List (Event × List Event))
    (a b : Event) : Bool :=
  G.events.contains a && a.lab.isScFence &&
  G.events.contains b && b.lab.isScFence &&
  (tableLookup hbTbl a b ||
    G.events.any fun c => tableLookup hbTbl a c &&
      G.events.any fun d => tableLookup ecoTbl c d && tableLookup hbTbl d b)

/-- Executable `psc` check using precomputed `hb`, `eco`, and `scb` tables. -/
def pscBoolWith (G : Graph) (hbTbl ecoTbl scbTbl : List (Event × List Event))
    (a b : Event) : Bool :=
  pscBaseBoolWith G hbTbl scbTbl a b || pscFBoolWith G hbTbl ecoTbl a b

/-- Self-contained executable `hb` table over `G.events`. -/
def mkHbTable (G : Graph) (rfB rmwB : Event → Event → Bool) : List (Event × List Event) :=
  let rsTbl := reachTable G.events (rsStepBool G rfB rmwB)
  let swTbl := relTable G.events (swBoolWith G rfB rsTbl)
  reachTable G.events fun a b => poBool G a b || tableLookup swTbl a b

/-- Self-contained executable `eco` table over `G.events`. -/
def mkEcoTable (G : Graph) (rfB moB : Event → Event → Bool) : List (Event × List Event) :=
  let frTbl := relTable G.events (frBool G rfB moB)
  reachTable G.events fun a b => rfB a b || moB a b || tableLookup frTbl a b

/-- Self-contained executable `psc` table over `G.events`. -/
def mkPscTable (G : Graph) (rfB moB rmwB : Event → Event → Bool) : List (Event × List Event) :=
  let hbTbl := mkHbTable G rfB rmwB
  let frTbl := relTable G.events (frBool G rfB moB)
  let ecoTbl := reachTable G.events fun a b => rfB a b || moB a b || tableLookup frTbl a b
  let scbTbl := relTable G.events (scbBoolWith G moB frTbl hbTbl)
  relTable G.events (pscBoolWith G hbTbl ecoTbl scbTbl)

@[oasis_helper] theorem poBool_iff (G : Graph) (a b : Event) :
    poBool G a b = true ↔ G.po a b := by
  simp [poBool, po, List.contains_eq_mem, and_assoc]

@[oasis_helper] theorem poLocBool_iff (G : Graph) (a b : Event) :
    poLocBool G a b = true ↔ G.poLoc a b := by
  simp [poLocBool, poLoc, poBool_iff]

@[oasis_helper] theorem poNeLocBool_iff (G : Graph) (a b : Event) :
    poNeLocBool G a b = true ↔ G.poNeLoc a b := by
  simp [poNeLocBool, poNeLoc, poBool_iff]

@[oasis_helper] theorem poImmBool_iff (G : Graph) (a b : Event) :
    poImmBool G a b = true ↔ G.poImm a b := by
  simp only [poImmBool, poImm, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    ne_eq, List.any_eq_true, not_exists, not_and, poBool_iff]

@[oasis_helper] theorem frBool_iff {G : Graph} {rfB moB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (a b : Event) :
    frBool G rfB moB a b = true ↔ G.fr a b := by
  simp only [frBool, fr, List.any_eq_true, Bool.and_eq_true, hrfIff, hmoIff]
  constructor
  · rintro ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  · rintro ⟨w, hwa, hwb⟩
    exact ⟨w, (hrfSupp w a hwa).1, hwa, hwb⟩

@[oasis_helper] theorem rsStepBool_iff {G : Graph} {rfB rmwB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y)
    (a b : Event) :
    rsStepBool G rfB rmwB a b = true ↔ G.rsStep a b := by
  simp only [rsStepBool, rsStep, Rel.seq, List.any_eq_true, Bool.and_eq_true, hrfIff, hrmwIff]
  constructor
  · rintro ⟨r, _, hr⟩
    exact ⟨r, hr⟩
  · rintro ⟨r, har, hrb⟩
    exact ⟨r, (hrfSupp a r har).2, har, hrb⟩

@[oasis_helper] theorem rsBoolWith_iff {G : Graph} {rfB rmwB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y)
    (a b : Event) :
    rsBoolWith G (reachTable G.events (rsStepBool G rfB rmwB)) a b = true ↔ G.rs a b := by
  have hrsReach := tableLookup_reachTable_iff
    (fun _ _ h => rsStep_supp hrfSupp hrmwSupp h) (rsStepBool_iff hrfSupp hrfIff hrmwIff)
  simp only [rsBoolWith, rs, Rel.reflClosure, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true,
    poLocBool_iff, hrsReach]
  constructor
  · rintro ⟨⟨ha, haW⟩, ⟨w0, hw0, ⟨⟨hw0W, haw0⟩, hw0b⟩⟩⟩
    exact ⟨ha, haW, w0, hw0, hw0W, haw0, hw0b⟩
  · rintro ⟨ha, haW, w0, hw0, hw0W, haw0, hw0b⟩
    exact ⟨⟨ha, haW⟩, ⟨w0, hw0, ⟨⟨hw0W, haw0⟩, hw0b⟩⟩⟩

@[oasis_helper] theorem swBoolWith_iff {G : Graph} {rfB rmwB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y)
    (a b : Event) :
    swBoolWith G rfB (reachTable G.events (rsStepBool G rfB rmwB)) a b = true ↔ G.sw a b := by
  have hrs := rsBoolWith_iff hrfSupp hrmwSupp hrfIff hrmwIff
  simp only [swBoolWith, sw, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
    List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, poBool_iff, hrs, hrfIff]
  constructor
  · rintro ⟨⟨⟨⟨ha, hb⟩, hrel⟩, hacq⟩, ⟨w, hw, hwPre, ⟨w', hw', hrsW, ⟨r, hr, ⟨hrat, hrfW⟩, hrb⟩⟩⟩⟩
    refine ⟨ha, hb, hrel, hacq, w, hw, ?_, w', hw', hrsW, r, hr, hrat, hrfW, ?_⟩
    · rcases hwPre with h | h
      · exact Or.inl ⟨h.1, h.2.symm⟩
      · exact Or.inr h
    · exact hrb
  · rintro ⟨ha, hb, hrel, hacq, w, hw, hwPre, w', hw', hrsW, r, hr, hrat, hrfW, hrb⟩
    refine ⟨⟨⟨⟨ha, hb⟩, hrel⟩, hacq⟩, ⟨w, hw, ?_, ⟨w', hw', hrsW, ⟨r, hr, ⟨hrat, hrfW⟩, hrb⟩⟩⟩⟩
    rcases hwPre with ⟨h1, h2⟩ | h
    · exact Or.inl ⟨h1, h2.symm⟩
    · exact Or.inr h

@[oasis_helper] theorem tableLookup_mkHbTable_iff {G : Graph} {rfB rmwB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y)
    (a b : Event) :
    tableLookup (mkHbTable G rfB rmwB) a b = true ↔ G.hb a b := by
  have hswLookup : ∀ x y,
      tableLookup (relTable G.events (swBoolWith G rfB (reachTable G.events (rsStepBool G rfB rmwB)))) x y = true ↔
      G.sw x y :=
    tableLookup_relTable_iff (fun _ _ h => sw_supp h) (swBoolWith_iff hrfSupp hrmwSupp hrfIff hrmwIff)
  have hstepSupp : ∀ x y, (G.po ∪ᵣ G.sw) x y → x ∈ G.events ∧ y ∈ G.events :=
    fun _ _ h => h.elim po_supp sw_supp
  have hstepIff : ∀ x y,
      (poBool G x y || tableLookup (relTable G.events (swBoolWith G rfB (reachTable G.events (rsStepBool G rfB rmwB)))) x y) = true ↔
      (G.po ∪ᵣ G.sw) x y := by
    intro x y
    simp only [Bool.or_eq_true, Rel.union, poBool_iff, hswLookup]
  exact tableLookup_reachTable_iff hstepSupp hstepIff a b

@[oasis_helper] theorem tableLookup_mkEcoTable_iff {G : Graph} {rfB moB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (a b : Event) :
    tableLookup (mkEcoTable G rfB moB) a b = true ↔ G.eco a b := by
  have hfrLookup : ∀ x y, tableLookup (relTable G.events (frBool G rfB moB)) x y = true ↔ G.fr x y :=
    tableLookup_relTable_iff (fun _ _ h => fr_supp hrfSupp hmoSupp h)
      (frBool_iff hrfSupp hrfIff hmoIff)
  have hstepSupp : ∀ x y, (G.rf ∪ᵣ G.mo ∪ᵣ G.fr) x y → x ∈ G.events ∧ y ∈ G.events :=
    fun _ _ h => h.elim (fun h1 => h1.elim (hrfSupp _ _) (hmoSupp _ _)) (fr_supp hrfSupp hmoSupp)
  have hstepIff : ∀ x y,
      (rfB x y || moB x y || tableLookup (relTable G.events (frBool G rfB moB)) x y) = true ↔
      (G.rf ∪ᵣ G.mo ∪ᵣ G.fr) x y := by
    intro x y
    simp only [Bool.or_eq_true, Rel.union, hrfIff, hmoIff, hfrLookup]
  exact tableLookup_reachTable_iff hstepSupp hstepIff a b

@[oasis_helper] theorem scbBoolWith_iff {G : Graph} {rfB moB rmwB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y)
    (a b : Event) :
    scbBoolWith G moB (relTable G.events (frBool G rfB moB)) (mkHbTable G rfB rmwB) a b = true ↔
    G.scb a b := by
  have hfr := tableLookup_relTable_iff (fun _ _ h => fr_supp hrfSupp hmoSupp h)
    (frBool_iff hrfSupp hrfIff hmoIff)
  have hhb := tableLookup_mkHbTable_iff hrfSupp hrmwSupp hrfIff hrmwIff
  simp only [scbBoolWith, scb, hbLoc, Rel.seq, Bool.or_eq_true, Bool.and_eq_true,
    List.any_eq_true, poBool_iff, poNeLocBool_iff, hhb, hmoIff, hfr]
  constructor
  · rintro ((((h | ⟨x, _, hax, y, _, hxy, hyb⟩) | h) | h) | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨x, hax, y, hxy, hyb⟩)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  · rintro (h | ⟨x, hax, y, hxy, hyb⟩ | h | h | h)
    · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, (poNeLoc_supp hax).2, hax, y, (hb_supp hxy).2, hxy, hyb⟩)))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

@[oasis_helper] theorem pscBoolWith_iff {G : Graph} {rfB moB rmwB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y)
    (a b : Event) :
    let hbTbl := mkHbTable G rfB rmwB
    let frTbl := relTable G.events (frBool G rfB moB)
    let ecoTbl := reachTable G.events fun x y => rfB x y || moB x y || tableLookup frTbl x y
    let scbTbl := relTable G.events (scbBoolWith G moB frTbl hbTbl)
    pscBoolWith G hbTbl ecoTbl scbTbl a b = true ↔ G.psc a b := by
  intro hbTbl frTbl ecoTbl scbTbl
  have hhb : ∀ x y, tableLookup hbTbl x y = true ↔ G.hb x y :=
    tableLookup_mkHbTable_iff hrfSupp hrmwSupp hrfIff hrmwIff
  have heco : ∀ x y, tableLookup ecoTbl x y = true ↔ G.eco x y :=
    tableLookup_mkEcoTable_iff hrfSupp hmoSupp hrfIff hmoIff
  have hscb : ∀ x y, tableLookup scbTbl x y = true ↔ G.scb x y :=
    tableLookup_relTable_iff (fun _ _ h => scb_supp hrfSupp hmoSupp h)
      (scbBoolWith_iff hrfSupp hmoSupp hrmwSupp hrfIff hmoIff hrmwIff)
  simp only [pscBoolWith, psc, Rel.union, Bool.or_eq_true]
  constructor
  · rintro (h | h)
    · left
      simp only [pscBaseBoolWith, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_true_eq, List.any_eq_true, beq_iff_eq, hhb, hscb] at h
      rcases h with ⟨⟨ha, hb⟩, ⟨c, _, haPrefix, d, _, hcd, hbSuffix⟩⟩
      refine ⟨c, d, ?_, hcd, ?_⟩
      · rcases haPrefix with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨ha, h1, h2⟩
        · exact Or.inr ⟨ha, h1, h2⟩
      · rcases hbSuffix with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨hb, h1, h2⟩
        · exact Or.inr ⟨hb, h1, h2⟩
    · right
      simp only [pscFBoolWith, Bool.and_eq_true, Bool.or_eq_true,
        List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, hhb, heco] at h
      rcases h with ⟨⟨⟨⟨ha, haF⟩, hb⟩, hbF⟩, hmid⟩
      refine ⟨ha, haF, hb, hbF, ?_⟩
      rcases hmid with h1 | ⟨c, _, hac, d, _, hcd, hdb⟩
      · exact Or.inl h1
      · exact Or.inr ⟨c, hac, d, hcd, hdb⟩
  · rintro (h | h)
    · left
      rcases h with ⟨c, d, haPrefix, hcd, hbSuffix⟩
      have hsupp_cd := scb_supp hrfSupp hmoSupp hcd
      have haMem : a ∈ G.events := by
        rcases haPrefix with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
      have hbMem : b ∈ G.events := by
        rcases hbSuffix with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h1
      simp only [pscBaseBoolWith, Bool.and_eq_true, Bool.or_eq_true, List.contains_eq_mem,
        decide_eq_true_eq, List.any_eq_true, beq_iff_eq, hhb, hscb]
      refine ⟨⟨haMem, hbMem⟩, ⟨c, hsupp_cd.1, ?_, d, hsupp_cd.2, hcd, ?_⟩⟩
      · rcases haPrefix with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
      · rcases hbSuffix with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
    · right
      rcases h with ⟨ha, haF, hb, hbF, hmid⟩
      simp only [pscFBoolWith, Bool.and_eq_true, Bool.or_eq_true,
        List.contains_eq_mem, decide_eq_true_eq, List.any_eq_true, hhb, heco]
      refine ⟨⟨⟨⟨ha, haF⟩, hb⟩, hbF⟩, ?_⟩
      rcases hmid with h1 | ⟨c, hac, d, hcd, hdb⟩
      · exact Or.inl h1
      · exact Or.inr ⟨c, (hb_supp hac).2, hac, d, (hb_supp hdb).1, hcd, hdb⟩

@[oasis_helper] theorem tableLookup_mkPscTable_iff {G : Graph} {rfB moB rmwB : Event → Event → Bool}
    (hrfSupp : ∀ x y, G.rf x y → x ∈ G.events ∧ y ∈ G.events)
    (hmoSupp : ∀ x y, G.mo x y → x ∈ G.events ∧ y ∈ G.events)
    (hrmwSupp : ∀ x y, G.rmw x y → x ∈ G.events ∧ y ∈ G.events)
    (hrfIff : ∀ x y, rfB x y = true ↔ G.rf x y)
    (hmoIff : ∀ x y, moB x y = true ↔ G.mo x y)
    (hrmwIff : ∀ x y, rmwB x y = true ↔ G.rmw x y)
    (a b : Event) :
    tableLookup (mkPscTable G rfB moB rmwB) a b = true ↔ G.psc a b :=
  tableLookup_relTable_iff (fun _ _ h => psc_supp h)
    (pscBoolWith_iff hrfSupp hmoSupp hrmwSupp hrfIff hmoIff hrmwIff) a b

end Graph

end LeanVirtio.Memory.RC11
