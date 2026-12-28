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
# RC11 Litmus Validation Suite

Validates `LeanVirtio.Memory.RC11` against the canonical weak-memory litmus tests
from Lahav et al., "Repairing Sequential Consistency in C/C++11" (PLDI 2017, Section 3):
- `SB`, `SB+sc-fences`, `SB+sc-accesses`
- `MP`, `MP+rel/acq`, `MP+rel/acq-fences`
- `LB` (allowed by `ConsistentNoNTA`, forbidden by `Consistent`)
- Coherence: `CoRR`, `CoWR`, `CoRW1`, `CoRW2` (allowed and forbidden outcomes)
- `2+2W`, `2+2W+sc-fences`
- `R`, `R+sc-fences`
- `S`, `S+rel/acq`
- `IRIW`, `IRIW+rel/acq`, `IRIW+sc-fences`, `IRIW+sc-accesses`

Allowed outcomes are certified by concrete `Graph.ofLists` witnesses proved via `decide`.
Forbidden outcomes are proved universally across all candidate `(rf, mo, rmw)` assignments
by constructing explicit consistency-violating cycles.

At the end of this module, `evaluateCase` exhaustively enumerates all valid same-location
`rf` assignments and per-location strict total `mo` linearizations for all 22 cases, and
build-time `#guard` checks verify every `(NoNTA, Consistent, SC)` verdict against the
reference RC11 table cross-checked with `herd7` 7.58 (`rc11.cat`) and `GenMC` v0.20.0.
-/

module

public import LeanVirtio.RC11.Consistency
import all LeanVirtio.RC11.Consistency

@[expose] public section

namespace LeanVirtio.Memory.RC11.Litmus

open LeanVirtio.Memory.RC11

/-! ## Generic Cycle & Synchronizes-With Helpers -/

section Helpers

@[oasis_helper] theorem po_of_lt {G : Graph} {a b : Event}
    (ha : a ∈ G.events) (hb : b ∈ G.events)
    (htid : a.tid = b.tid) (_hne : a.tid ≠ initTid) (hidx : a.idx < b.idx) :
    G.po a b :=
  ⟨ha, hb, htid, hidx⟩

@[oasis_helper] theorem poNeLoc_of_po {G : Graph} {a b : Event}
    (hpo : G.po a b) (hne : a.sameLoc b = false) : G.poNeLoc a b :=
  ⟨hpo, hne⟩

@[oasis_helper] theorem hb_of_po {G : Graph} {a b : Event} (h : G.po a b) : G.hb a b :=
  .single (Or.inl h)

@[oasis_helper] theorem hb_of_sw {G : Graph} {a b : Event} (h : G.sw a b) : G.hb a b :=
  .single (Or.inr h)

@[oasis_helper] theorem hb_trans {G : Graph} {a b c : Event}
    (hab : G.hb a b) (hbc : G.hb b c) : G.hb a c :=
  Rel.transGen_trans hab hbc

@[oasis_helper] theorem eco_of_rf {G : Graph} {a b : Event} (h : G.rf a b) : G.eco a b :=
  .single (Or.inl (Or.inl h))

@[oasis_helper] theorem eco_of_mo {G : Graph} {a b : Event} (h : G.mo a b) : G.eco a b :=
  .single (Or.inl (Or.inr h))

@[oasis_helper] theorem eco_of_fr {G : Graph} {a b : Event} (h : G.fr a b) : G.eco a b :=
  .single (Or.inr h)

@[oasis_helper] theorem eco_trans {G : Graph} {a b c : Event}
    (hab : G.eco a b) (hbc : G.eco b c) : G.eco a c :=
  Rel.transGen_trans hab hbc

@[oasis_helper] theorem fr_of_rf_mo {G : Graph} {w r w' : Event}
    (hrf : G.rf w r) (hmo : G.mo w w') : G.fr r w' :=
  ⟨w, hrf, hmo⟩

@[oasis_helper] theorem sw_intro {G : Graph} {a w r b : Event}
    (ha : a ∈ G.events) (hb : b ∈ G.events)
    (hrel : a.lab.isRel = true) (hacq : b.lab.isAcq = true)
    (hw : w ∈ G.events) (hwAt : w.lab.isAtomicWrite = true)
    (haPre : (a.lab.isWrite = true ∧ w = a) ∨ (a.lab.isFence = true ∧ G.po a w))
    (hr : r ∈ G.events) (hrAt : r.lab.isAtomicRead = true) (hrf : G.rf w r)
    (hbPost : r = b ∨ (b.lab.isFence = true ∧ G.po r b)) :
    G.sw a b := by
  refine ⟨ha, hb, hrel, hacq, w, hw, haPre, w, hw, ?_, r, hr, hrAt, hrf, hbPost⟩
  exact ⟨hw, hwAt, w, hw, hwAt, Or.inl rfl, Or.inl rfl⟩

@[oasis_helper] theorem sw_write_read {G : Graph} {w r : Event}
    (hw : w ∈ G.events) (hr : r ∈ G.events)
    (hwW : w.lab.isWrite = true) (hwAt : w.lab.isAtomicWrite = true)
    (hwRel : w.lab.isRel = true)
    (hrAt : r.lab.isAtomicRead = true) (hrAcq : r.lab.isAcq = true)
    (hrf : G.rf w r) :
    G.sw w r :=
  sw_intro hw hr hwRel hrAcq hw hwAt (Or.inl ⟨hwW, rfl⟩) hr hrAt hrf (Or.inl rfl)

@[oasis_helper] theorem sw_fence_fence {G : Graph} {fRel w r fAcq : Event}
    (hfRel : fRel ∈ G.events) (hfAcq : fAcq ∈ G.events)
    (hrel : fRel.lab.isRel = true) (hrelF : fRel.lab.isFence = true)
    (hacq : fAcq.lab.isAcq = true) (hacqF : fAcq.lab.isFence = true)
    (hw : w ∈ G.events) (hwAt : w.lab.isAtomicWrite = true) (hpoW : G.po fRel w)
    (hr : r ∈ G.events) (hrAt : r.lab.isAtomicRead = true) (hpoR : G.po r fAcq)
    (hrf : G.rf w r) :
    G.sw fRel fAcq :=
  sw_intro hfRel hfAcq hrel hacq hw hwAt (Or.inr ⟨hrelF, hpoW⟩) hr hrAt hrf
    (Or.inr ⟨hacqF, hpoR⟩)

@[oasis_helper] theorem psc_of_pscF_eco {G : Graph} {f1 a b f2 : Event}
    (hf1 : f1 ∈ G.events) (hf1Sc : f1.lab.isScFence = true)
    (hf2 : f2 ∈ G.events) (hf2Sc : f2.lab.isScFence = true)
    (h1 : G.hb f1 a) (heco : G.eco a b) (h2 : G.hb b f2) :
    G.psc f1 f2 :=
  Or.inr ⟨hf1, hf1Sc, hf2, hf2Sc, Or.inr ⟨a, h1, b, heco, h2⟩⟩

@[oasis_helper] theorem psc_of_pscBase_sc {G : Graph} {a b : Event}
    (ha : a ∈ G.events) (haSc : a.lab.isSc = true)
    (hb : b ∈ G.events) (hbSc : b.lab.isSc = true)
    (hscb : G.scb a b) :
    G.psc a b :=
  Or.inl ⟨a, b, Or.inl ⟨ha, haSc, rfl⟩, hscb, Or.inl ⟨hb, hbSc, rfl⟩⟩

@[oasis_helper] theorem transGen_cycle2 {α : Type} {r : Rel α} {a b : α}
    (h1 : r a b) (h2 : r b a) : Relation.TransGen r a a :=
  .tail (.single h1) h2

@[oasis_helper] theorem transGen_cycle4 {α : Type} {r : Rel α} {a b c d : α}
    (h1 : r a b) (h2 : r b c) (h3 : r c d) (h4 : r d a) :
    Relation.TransGen r a a :=
  .tail (.tail (.tail (.single h1) h2) h3) h4

@[oasis_helper] theorem transGen_cycle6 {α : Type} {r : Rel α} {a b c d e f : α}
    (h1 : r a b) (h2 : r b c) (h3 : r c d) (h4 : r d e) (h5 : r e f) (h6 : r f a) :
    Relation.TransGen r a a :=
  .tail (.tail (.tail (.tail (.tail (.single h1) h2) h3) h4) h5) h6

@[oasis_helper] theorem no_hb_eco_cycle {G : Graph} (hc : ConsistentNoNTA G) {a b : Event}
    (hhb : G.hb a b) (heco : G.eco b a) : False :=
  hc.coherence a ⟨b, hhb, Or.inr heco⟩

@[oasis_helper] theorem po_writes_mo {G : Graph} (hc : ConsistentNoNTA G) {w1 w2 : Event}
    (hw1 : w1 ∈ G.events) (hw2 : w2 ∈ G.events) (hne : w1 ≠ w2)
    (hw1W : w1.lab.isWrite = true) (hw2W : w2.lab.isWrite = true)
    (hsl : w1.sameLoc w2 = true) (hpo : G.po w1 w2) :
    G.mo w1 w2 := by
  rcases hc.wf.moTotal w1 hw1 w2 hw2 hne hw1W hw2W hsl with h12 | h21
  · exact h12
  · exact absurd ⟨w2, hb_of_po hpo, Or.inr (eco_of_mo h21)⟩ (hc.coherence w1)

@[oasis_helper] theorem rf_unique_of {G : Graph} (hwf : G.WellFormed) {r w0 : Event}
    (hr : r ∈ G.events) (hread : r.lab.isRead = true)
    (huniq : ∀ w ∈ G.events, w.lab.isWrite = true → w.sameLoc r = true →
      w.lab.val? = r.lab.val? → w = w0) :
    G.rf w0 r := by
  rcases hwf.rfTotal r hr hread with ⟨w, hwMem, hrf⟩
  rcases hwf.rfTypes w r hrf with ⟨hwW, _, hsl, hval⟩
  rw [huniq w hwMem hwW hsl hval] at hrf
  exact hrf

@[oasis_helper] theorem fr_of_init_rf {G : Graph} (hwf : G.WellFormed) {initW r w : Event}
    (hinitMem : initW ∈ G.events) (hinitTid : initW.tid = initTid)
    (hwMem : w ∈ G.events) (hwTid : w.tid ≠ initTid)
    (hsl : initW.sameLoc w = true) (hrf : G.rf initW r)
    (hwW : w.lab.isWrite = true := by decide) :
    G.fr r w :=
  fr_of_rf_mo hrf (hwf.moInitFirst initW hinitMem w hwMem hinitTid hwTid hwW hsl)

/-- Predicate stating that `w` is the unique `mo`-maximal write to `loc` in `G`. -/
def IsMoMax (G : Graph) (loc : Nat) (w : Event) : Prop :=
  w ∈ G.events ∧ w.lab.isWrite = true ∧ w.lab.loc? = some loc ∧
  ∀ w' ∈ G.events, w'.lab.isWrite = true → w'.lab.loc? = some loc → w' ≠ w → G.mo w' w

end Helpers

/-! ## Litmus Case Specification & Common Events -/

/-- Specification of an executable litmus test case for exhaustive `(rf, mo)` enumeration. -/
structure LitmusCase where
  name : String
  events : List Event
  rmwEdges : List (Event × Event) := []
  moMaxReq : List (Nat × Event) := []
  expectNoNTA : Bool
  expectConsistent : Bool
  expectSC : Bool
  deriving DecidableEq, Repr

def locX : Nat := 0
def locY : Nat := 1

def initX : Event := ⟨initTid, 0, .write locX 0 .na⟩
def initY : Event := ⟨initTid, 1, .write locY 0 .na⟩

/-! ## 1. SB & SB+sc-fences & SB+sc-accesses -/

section SB

def sbW1 : Event := ⟨1, 0, .write locX 1 .rlx⟩
def sbR1 : Event := ⟨1, 1, .read locY 0 .rlx⟩
def sbW2 : Event := ⟨2, 0, .write locY 1 .rlx⟩
def sbR2 : Event := ⟨2, 1, .read locX 0 .rlx⟩
def sbEvents : List Event := [initX, initY, sbW1, sbR1, sbW2, sbR2]

abbrev sbWitness : Graph :=
  Graph.ofLists sbEvents
    [(initY, sbR1), (initX, sbR2)]
    [(initX, sbW1), (initY, sbW2)]
    []

private example : Consistent sbWitness := by
  decide

private example : ¬ SCConsistent sbWitness := by
  decide

def sbCase : LitmusCase :=
  { name := "SB"
    events := sbEvents
    expectNoNTA := true
    expectConsistent := true
    expectSC := false }

def sbScFencesW1 : Event := ⟨1, 0, .write locX 1 .rlx⟩
def sbScFencesF1 : Event := ⟨1, 1, .fence .sc⟩
def sbScFencesR1 : Event := ⟨1, 2, .read locY 0 .rlx⟩
def sbScFencesW2 : Event := ⟨2, 0, .write locY 1 .rlx⟩
def sbScFencesF2 : Event := ⟨2, 1, .fence .sc⟩
def sbScFencesR2 : Event := ⟨2, 2, .read locX 0 .rlx⟩
def sbScFencesEvents : List Event :=
  [initX, initY, sbScFencesW1, sbScFencesF1, sbScFencesR1,
    sbScFencesW2, sbScFencesF2, sbScFencesR2]

@[oasis_helper] theorem sbScFences_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = sbScFencesEvents) : False := by
  have hwf := hc.wf
  have hInitX : initX ∈ G.events := by simp [hEv, sbScFencesEvents]
  have hInitY : initY ∈ G.events := by simp [hEv, sbScFencesEvents]
  have hW1 : sbScFencesW1 ∈ G.events := by simp [hEv, sbScFencesEvents]
  have hF1 : sbScFencesF1 ∈ G.events := by simp [hEv, sbScFencesEvents]
  have hR1 : sbScFencesR1 ∈ G.events := by simp [hEv, sbScFencesEvents]
  have hW2 : sbScFencesW2 ∈ G.events := by simp [hEv, sbScFencesEvents]
  have hF2 : sbScFencesF2 ∈ G.events := by simp [hEv, sbScFencesEvents]
  have hR2 : sbScFencesR2 ∈ G.events := by simp [hEv, sbScFencesEvents]
  have hrfR1 : G.rf initY sbScFencesR1 := by
    refine rf_unique_of hwf hR1 rfl ?_
    intro w hw; simp only [hEv, sbScFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrfR2 : G.rf initX sbScFencesR2 := by
    refine rf_unique_of hwf hR2 rfl ?_
    intro w hw; simp only [hEv, sbScFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfr1 : G.fr sbScFencesR1 sbScFencesW2 :=
    fr_of_init_rf hwf hInitY rfl hW2 (by decide) rfl hrfR1
  have hfr2 : G.fr sbScFencesR2 sbScFencesW1 :=
    fr_of_init_rf hwf hInitX rfl hW1 (by decide) rfl hrfR2
  have hpoF1R1 : G.po sbScFencesF1 sbScFencesR1 := po_of_lt hF1 hR1 rfl (by decide) (by decide)
  have hpoW2F2 : G.po sbScFencesW2 sbScFencesF2 := po_of_lt hW2 hF2 rfl (by decide) (by decide)
  have hpoF2R2 : G.po sbScFencesF2 sbScFencesR2 := po_of_lt hF2 hR2 rfl (by decide) (by decide)
  have hpoW1F1 : G.po sbScFencesW1 sbScFencesF1 := po_of_lt hW1 hF1 rfl (by decide) (by decide)
  have hpsc12 : G.psc sbScFencesF1 sbScFencesF2 :=
    psc_of_pscF_eco hF1 rfl hF2 rfl (hb_of_po hpoF1R1) (eco_of_fr hfr1) (hb_of_po hpoW2F2)
  have hpsc21 : G.psc sbScFencesF2 sbScFencesF1 :=
    psc_of_pscF_eco hF2 rfl hF1 rfl (hb_of_po hpoF2R2) (eco_of_fr hfr2) (hb_of_po hpoW1F1)
  exact hc.sc sbScFencesF1 (transGen_cycle2 hpsc12 hpsc21)

def sbScFencesCase : LitmusCase :=
  { name := "SB+sc-fences"
    events := sbScFencesEvents
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

def sbScAccW1 : Event := ⟨1, 0, .write locX 1 .sc⟩
def sbScAccR1 : Event := ⟨1, 1, .read locY 0 .sc⟩
def sbScAccW2 : Event := ⟨2, 0, .write locY 1 .sc⟩
def sbScAccR2 : Event := ⟨2, 1, .read locX 0 .sc⟩
def sbScAccEvents : List Event := [initX, initY, sbScAccW1, sbScAccR1, sbScAccW2, sbScAccR2]

@[oasis_helper] theorem sbScAccesses_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = sbScAccEvents) : False := by
  have hwf := hc.wf
  have hInitX : initX ∈ G.events := by simp [hEv, sbScAccEvents]
  have hInitY : initY ∈ G.events := by simp [hEv, sbScAccEvents]
  have hW1 : sbScAccW1 ∈ G.events := by simp [hEv, sbScAccEvents]
  have hR1 : sbScAccR1 ∈ G.events := by simp [hEv, sbScAccEvents]
  have hW2 : sbScAccW2 ∈ G.events := by simp [hEv, sbScAccEvents]
  have hR2 : sbScAccR2 ∈ G.events := by simp [hEv, sbScAccEvents]
  have hrfR1 : G.rf initY sbScAccR1 := by
    refine rf_unique_of hwf hR1 rfl ?_
    intro w hw; simp only [hEv, sbScAccEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrfR2 : G.rf initX sbScAccR2 := by
    refine rf_unique_of hwf hR2 rfl ?_
    intro w hw; simp only [hEv, sbScAccEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hfr1 : G.fr sbScAccR1 sbScAccW2 :=
    fr_of_init_rf hwf hInitY rfl hW2 (by decide) rfl hrfR1
  have hfr2 : G.fr sbScAccR2 sbScAccW1 :=
    fr_of_init_rf hwf hInitX rfl hW1 (by decide) rfl hrfR2
  have hpsc1 : G.psc sbScAccW1 sbScAccR1 :=
    psc_of_pscBase_sc hW1 rfl hR1 rfl (Or.inl (po_of_lt hW1 hR1 rfl (by decide) (by decide)))
  have hpsc2 : G.psc sbScAccR1 sbScAccW2 :=
    psc_of_pscBase_sc hR1 rfl hW2 rfl (Or.inr (Or.inr (Or.inr (Or.inr hfr1))))
  have hpsc3 : G.psc sbScAccW2 sbScAccR2 :=
    psc_of_pscBase_sc hW2 rfl hR2 rfl (Or.inl (po_of_lt hW2 hR2 rfl (by decide) (by decide)))
  have hpsc4 : G.psc sbScAccR2 sbScAccW1 :=
    psc_of_pscBase_sc hR2 rfl hW1 rfl (Or.inr (Or.inr (Or.inr (Or.inr hfr2))))
  exact hc.sc sbScAccW1 (transGen_cycle4 hpsc1 hpsc2 hpsc3 hpsc4)

def sbScAccessesCase : LitmusCase :=
  { name := "SB+sc-accesses"
    events := sbScAccEvents
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

end SB

/-! ## 2. MP, MP+rel/acq, and MP+rel/acq-fences -/

section MP

def mpWx : Event := ⟨1, 0, .write locX 1 .rlx⟩
def mpWy : Event := ⟨1, 1, .write locY 1 .rlx⟩
def mpRy : Event := ⟨2, 0, .read locY 1 .rlx⟩
def mpRx : Event := ⟨2, 1, .read locX 0 .rlx⟩
def mpEvents : List Event := [initX, initY, mpWx, mpWy, mpRy, mpRx]

abbrev mpWitness : Graph :=
  Graph.ofLists mpEvents
    [(mpWy, mpRy), (initX, mpRx)]
    [(initX, mpWx), (initY, mpWy)]
    []

private example : Consistent mpWitness := by
  decide

private example : ¬ SCConsistent mpWitness := by
  decide

def mpCase : LitmusCase :=
  { name := "MP"
    events := mpEvents
    expectNoNTA := true
    expectConsistent := true
    expectSC := false }

def mpRelWx : Event := ⟨1, 0, .write locX 1 .rlx⟩
def mpRelWy : Event := ⟨1, 1, .write locY 1 .rel⟩
def mpAcqRy : Event := ⟨2, 0, .read locY 1 .acq⟩
def mpAcqRx : Event := ⟨2, 1, .read locX 0 .rlx⟩
def mpRelAcqEvents : List Event := [initX, initY, mpRelWx, mpRelWy, mpAcqRy, mpAcqRx]

@[oasis_helper] theorem mpRelAcq_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = mpRelAcqEvents) : False := by
  have hwf := hc.wf
  have hInitX : initX ∈ G.events := by simp [hEv, mpRelAcqEvents]
  have hWx : mpRelWx ∈ G.events := by simp [hEv, mpRelAcqEvents]
  have hWy : mpRelWy ∈ G.events := by simp [hEv, mpRelAcqEvents]
  have hRy : mpAcqRy ∈ G.events := by simp [hEv, mpRelAcqEvents]
  have hRx : mpAcqRx ∈ G.events := by simp [hEv, mpRelAcqEvents]
  have hrfRy : G.rf mpRelWy mpAcqRy := by
    refine rf_unique_of hwf hRy rfl ?_
    intro w hw; simp only [hEv, mpRelAcqEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrfRx : G.rf initX mpAcqRx := by
    refine rf_unique_of hwf hRx rfl ?_
    intro w hw; simp only [hEv, mpRelAcqEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsw : G.sw mpRelWy mpAcqRy :=
    sw_write_read hWy hRy rfl rfl rfl rfl rfl hrfRy
  have hhb : G.hb mpRelWx mpAcqRx :=
    hb_trans (hb_of_po (po_of_lt hWx hWy rfl (by decide) (by decide)))
      (hb_trans (hb_of_sw hsw) (hb_of_po (po_of_lt hRy hRx rfl (by decide) (by decide))))
  have heco : G.eco mpAcqRx mpRelWx :=
    eco_of_fr (fr_of_init_rf hwf hInitX rfl hWx (by decide) rfl hrfRx)
  exact no_hb_eco_cycle hc hhb heco

def mpRelAcqCase : LitmusCase :=
  { name := "MP+rel/acq"
    events := mpRelAcqEvents
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

def mpFWx : Event := ⟨1, 0, .write locX 1 .rlx⟩
def mpFRel : Event := ⟨1, 1, .fence .rel⟩
def mpFWy : Event := ⟨1, 2, .write locY 1 .rlx⟩
def mpFRy : Event := ⟨2, 0, .read locY 1 .rlx⟩
def mpFAcq : Event := ⟨2, 1, .fence .acq⟩
def mpFRx : Event := ⟨2, 2, .read locX 0 .rlx⟩
def mpFencesEvents : List Event :=
  [initX, initY, mpFWx, mpFRel, mpFWy, mpFRy, mpFAcq, mpFRx]

@[oasis_helper] theorem mpRelAcqFences_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = mpFencesEvents) : False := by
  have hwf := hc.wf
  have hInitX : initX ∈ G.events := by simp [hEv, mpFencesEvents]
  have hWx : mpFWx ∈ G.events := by simp [hEv, mpFencesEvents]
  have hFRel : mpFRel ∈ G.events := by simp [hEv, mpFencesEvents]
  have hWy : mpFWy ∈ G.events := by simp [hEv, mpFencesEvents]
  have hRy : mpFRy ∈ G.events := by simp [hEv, mpFencesEvents]
  have hFAcq : mpFAcq ∈ G.events := by simp [hEv, mpFencesEvents]
  have hRx : mpFRx ∈ G.events := by simp [hEv, mpFencesEvents]
  have hrfRy : G.rf mpFWy mpFRy := by
    refine rf_unique_of hwf hRy rfl ?_
    intro w hw; simp only [hEv, mpFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrfRx : G.rf initX mpFRx := by
    refine rf_unique_of hwf hRx rfl ?_
    intro w hw; simp only [hEv, mpFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsw : G.sw mpFRel mpFAcq :=
    sw_fence_fence hFRel hFAcq rfl rfl rfl rfl hWy rfl
      (po_of_lt hFRel hWy rfl (by decide) (by decide))
      hRy rfl (po_of_lt hRy hFAcq rfl (by decide) (by decide)) hrfRy
  have hhb : G.hb mpFWx mpFRx :=
    hb_trans (hb_of_po (po_of_lt hWx hFRel rfl (by decide) (by decide)))
      (hb_trans (hb_of_sw hsw) (hb_of_po (po_of_lt hFAcq hRx rfl (by decide) (by decide))))
  have heco : G.eco mpFRx mpFWx :=
    eco_of_fr (fr_of_init_rf hwf hInitX rfl hWx (by decide) rfl hrfRx)
  exact no_hb_eco_cycle hc hhb heco

def mpRelAcqFencesCase : LitmusCase :=
  { name := "MP+rel/acq-fences"
    events := mpFencesEvents
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

end MP

/-! ## 3. LB (Allowed by `ConsistentNoNTA`, Forbidden by `Consistent`) -/

section LB

def lbR1 : Event := ⟨1, 0, .read locX 1 .rlx⟩
def lbW1 : Event := ⟨1, 1, .write locY 1 .rlx⟩
def lbR2 : Event := ⟨2, 0, .read locY 1 .rlx⟩
def lbW2 : Event := ⟨2, 1, .write locX 1 .rlx⟩
def lbEvents : List Event := [initX, initY, lbR1, lbW1, lbR2, lbW2]

abbrev lbWitness : Graph :=
  Graph.ofLists lbEvents
    [(lbW2, lbR1), (lbW1, lbR2)]
    [(initX, lbW2), (initY, lbW1)]
    []

private example : ConsistentNoNTA lbWitness := by
  decide

private example : ¬ Consistent lbWitness := by
  decide

@[oasis_helper] theorem lb_forbidden_consistent {G : Graph} (hc : Consistent G)
    (hEv : G.events = lbEvents) : False := by
  have hwf := hc.wf
  have hR1 : lbR1 ∈ G.events := by simp [hEv, lbEvents]
  have hW1 : lbW1 ∈ G.events := by simp [hEv, lbEvents]
  have hR2 : lbR2 ∈ G.events := by simp [hEv, lbEvents]
  have hW2 : lbW2 ∈ G.events := by simp [hEv, lbEvents]
  have hrfR1 : G.rf lbW2 lbR1 := by
    refine rf_unique_of hwf hR1 rfl ?_
    intro w hw; simp only [hEv, lbEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrfR2 : G.rf lbW1 lbR2 := by
    refine rf_unique_of hwf hR2 rfl ?_
    intro w hw; simp only [hEv, lbEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h1 : (G.po ∪ᵣ G.rf) lbR1 lbW1 := Or.inl (po_of_lt hR1 hW1 rfl (by decide) (by decide))
  have h2 : (G.po ∪ᵣ G.rf) lbW1 lbR2 := Or.inr hrfR2
  have h3 : (G.po ∪ᵣ G.rf) lbR2 lbW2 := Or.inl (po_of_lt hR2 hW2 rfl (by decide) (by decide))
  have h4 : (G.po ∪ᵣ G.rf) lbW2 lbR1 := Or.inr hrfR1
  exact hc.noThinAir lbR1 (transGen_cycle4 h1 h2 h3 h4)

def lbCase : LitmusCase :=
  { name := "LB"
    events := lbEvents
    expectNoNTA := true
    expectConsistent := false
    expectSC := false }

end LB

/-! ## 4. Single-Location Coherence Tests (CoRR, CoWR, CoRW) -/

section Coherence

def coRRW1 : Event := ⟨1, 0, .write locX 1 .rlx⟩
def coRRW2 : Event := ⟨1, 1, .write locX 2 .rlx⟩
def coRRR1 : Event := ⟨2, 0, .read locX 2 .rlx⟩
def coRRR2 : Event := ⟨2, 1, .read locX 1 .rlx⟩
def coRREvents : List Event := [initX, coRRW1, coRRW2, coRRR1, coRRR2]

@[oasis_helper] theorem coRR_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = coRREvents) : False := by
  have hwf := hc.wf
  have hW1 : coRRW1 ∈ G.events := by simp [hEv, coRREvents]
  have hW2 : coRRW2 ∈ G.events := by simp [hEv, coRREvents]
  have hR1 : coRRR1 ∈ G.events := by simp [hEv, coRREvents]
  have hR2 : coRRR2 ∈ G.events := by simp [hEv, coRREvents]
  have hmo12 : G.mo coRRW1 coRRW2 :=
    po_writes_mo hc hW1 hW2 (by decide) rfl rfl rfl
      (po_of_lt hW1 hW2 rfl (by decide) (by decide))
  have hrfR1 : G.rf coRRW2 coRRR1 := by
    refine rf_unique_of hwf hR1 rfl ?_
    intro w hw; simp only [hEv, coRREvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
  have hrfR2 : G.rf coRRW1 coRRR2 := by
    refine rf_unique_of hwf hR2 rfl ?_
    intro w hw; simp only [hEv, coRREvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> decide
  have hfr : G.fr coRRR2 coRRW2 := fr_of_rf_mo hrfR2 hmo12
  have heco : G.eco coRRR2 coRRR1 := eco_trans (eco_of_fr hfr) (eco_of_rf hrfR1)
  have hhb : G.hb coRRR1 coRRR2 := hb_of_po (po_of_lt hR1 hR2 rfl (by decide) (by decide))
  exact no_hb_eco_cycle hc hhb heco

def coRRCase : LitmusCase :=
  { name := "CoRR"
    events := coRREvents
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

def coWRW1 : Event := ⟨1, 0, .write locX 1 .rlx⟩
def coWRR1 : Event := ⟨1, 1, .read locX 0 .rlx⟩
def coWREvents : List Event := [initX, coWRW1, coWRR1]

@[oasis_helper] theorem coWR_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = coWREvents) : False := by
  have hwf := hc.wf
  have hInit : initX ∈ G.events := by simp [hEv, coWREvents]
  have hW1 : coWRW1 ∈ G.events := by simp [hEv, coWREvents]
  have hR1 : coWRR1 ∈ G.events := by simp [hEv, coWREvents]
  have hrfR1 : G.rf initX coWRR1 := by
    refine rf_unique_of hwf hR1 rfl ?_
    intro w hw; simp only [hEv, coWREvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> decide
  have hhb : G.hb coWRW1 coWRR1 := hb_of_po (po_of_lt hW1 hR1 rfl (by decide) (by decide))
  have heco : G.eco coWRR1 coWRW1 :=
    eco_of_fr (fr_of_init_rf hwf hInit rfl hW1 (by decide) rfl hrfR1)
  exact no_hb_eco_cycle hc hhb heco

def coWRCase : LitmusCase :=
  { name := "CoWR"
    events := coWREvents
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

def coRW1R1 : Event := ⟨1, 0, .read locX 1 .rlx⟩
def coRW1W1 : Event := ⟨1, 1, .write locX 1 .rlx⟩
def coRW1Events : List Event := [initX, coRW1R1, coRW1W1]

@[oasis_helper] theorem coRW1_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = coRW1Events) : False := by
  have hwf := hc.wf
  have hR1 : coRW1R1 ∈ G.events := by simp [hEv, coRW1Events]
  have hW1 : coRW1W1 ∈ G.events := by simp [hEv, coRW1Events]
  have hrfR1 : G.rf coRW1W1 coRW1R1 := by
    refine rf_unique_of hwf hR1 rfl ?_
    intro w hw; simp only [hEv, coRW1Events, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl <;> decide
  have hhb : G.hb coRW1R1 coRW1W1 := hb_of_po (po_of_lt hR1 hW1 rfl (by decide) (by decide))
  exact no_hb_eco_cycle hc hhb (eco_of_rf hrfR1)

def coRW1Case : LitmusCase :=
  { name := "CoRW1"
    events := coRW1Events
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

def coRW2R1 : Event := ⟨1, 0, .read locX 2 .rlx⟩
def coRW2W1 : Event := ⟨1, 1, .write locX 1 .rlx⟩
def coRW2W2 : Event := ⟨2, 0, .write locX 2 .rlx⟩
def coRW2Events : List Event := [initX, coRW2R1, coRW2W1, coRW2W2]

abbrev coRW2AllowedWitness : Graph :=
  Graph.ofLists coRW2Events
    [(coRW2W2, coRW2R1)]
    [(initX, coRW2W2), (initX, coRW2W1), (coRW2W2, coRW2W1)]
    []

private example : Consistent coRW2AllowedWitness := by
  decide

private example : SCConsistent coRW2AllowedWitness := by
  decide

@[oasis_helper] theorem coRW2_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = coRW2Events) (hFinalX : IsMoMax G locX coRW2W2) : False := by
  have hwf := hc.wf
  have hR1 : coRW2R1 ∈ G.events := by simp [hEv, coRW2Events]
  have hW1 : coRW2W1 ∈ G.events := by simp [hEv, coRW2Events]
  have hrfR1 : G.rf coRW2W2 coRW2R1 := by
    refine rf_unique_of hwf hR1 rfl ?_
    intro w hw; simp only [hEv, coRW2Events, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> decide
  have hmo12 : G.mo coRW2W1 coRW2W2 :=
    hFinalX.2.2.2 coRW2W1 hW1 rfl rfl (by decide)
  have hhb : G.hb coRW2R1 coRW2W1 := hb_of_po (po_of_lt hR1 hW1 rfl (by decide) (by decide))
  have heco : G.eco coRW2W1 coRW2R1 := eco_trans (eco_of_mo hmo12) (eco_of_rf hrfR1)
  exact no_hb_eco_cycle hc hhb heco

def coRW2AllowedCase : LitmusCase :=
  { name := "CoRW2_allowed"
    events := coRW2Events
    moMaxReq := [(locX, coRW2W1)]
    expectNoNTA := true
    expectConsistent := true
    expectSC := true }

def coRW2ForbiddenCase : LitmusCase :=
  { name := "CoRW2_forbidden"
    events := coRW2Events
    moMaxReq := [(locX, coRW2W2)]
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

end Coherence

/-! ## 5. 2+2W & 2+2W+sc-fences -/

section TwoPlusTwoW

def t2W1x : Event := ⟨1, 0, .write locX 1 .rlx⟩
def t2W1y : Event := ⟨1, 1, .write locY 2 .rlx⟩
def t2W2y : Event := ⟨2, 0, .write locY 1 .rlx⟩
def t2W2x : Event := ⟨2, 1, .write locX 2 .rlx⟩
def twoPlusTwoWEvents : List Event := [initX, initY, t2W1x, t2W1y, t2W2y, t2W2x]

abbrev twoPlusTwoWWitness : Graph :=
  Graph.ofLists twoPlusTwoWEvents
    []
    [(initX, t2W2x), (initX, t2W1x), (t2W2x, t2W1x),
     (initY, t2W1y), (initY, t2W2y), (t2W1y, t2W2y)]
    []

private example : Consistent twoPlusTwoWWitness := by
  decide

private example : ¬ SCConsistent twoPlusTwoWWitness := by
  decide

def twoPlusTwoWCase : LitmusCase :=
  { name := "2+2W"
    events := twoPlusTwoWEvents
    moMaxReq := [(locX, t2W1x), (locY, t2W2y)]
    expectNoNTA := true
    expectConsistent := true
    expectSC := false }

def t2ScW1x : Event := ⟨1, 0, .write locX 1 .rlx⟩
def t2ScF1  : Event := ⟨1, 1, .fence .sc⟩
def t2ScW1y : Event := ⟨1, 2, .write locY 2 .rlx⟩
def t2ScW2y : Event := ⟨2, 0, .write locY 1 .rlx⟩
def t2ScF2  : Event := ⟨2, 1, .fence .sc⟩
def t2ScW2x : Event := ⟨2, 2, .write locX 2 .rlx⟩
def twoPlusTwoWScFencesEvents : List Event :=
  [initX, initY, t2ScW1x, t2ScF1, t2ScW1y, t2ScW2y, t2ScF2, t2ScW2x]

@[oasis_helper] theorem twoPlusTwoWScFences_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = twoPlusTwoWScFencesEvents)
    (hFinalX : IsMoMax G locX t2ScW1x) (hFinalY : IsMoMax G locY t2ScW2y) : False := by
  have hW1x : t2ScW1x ∈ G.events := by simp [hEv, twoPlusTwoWScFencesEvents]
  have hF1 : t2ScF1 ∈ G.events := by simp [hEv, twoPlusTwoWScFencesEvents]
  have hW1y : t2ScW1y ∈ G.events := by simp [hEv, twoPlusTwoWScFencesEvents]
  have hW2y : t2ScW2y ∈ G.events := by simp [hEv, twoPlusTwoWScFencesEvents]
  have hF2 : t2ScF2 ∈ G.events := by simp [hEv, twoPlusTwoWScFencesEvents]
  have hW2x : t2ScW2x ∈ G.events := by simp [hEv, twoPlusTwoWScFencesEvents]
  have hmoY : G.mo t2ScW1y t2ScW2y := hFinalY.2.2.2 t2ScW1y hW1y rfl rfl (by decide)
  have hmoX : G.mo t2ScW2x t2ScW1x := hFinalX.2.2.2 t2ScW2x hW2x rfl rfl (by decide)
  have hpsc12 : G.psc t2ScF1 t2ScF2 :=
    psc_of_pscF_eco hF1 rfl hF2 rfl
      (hb_of_po (po_of_lt hF1 hW1y rfl (by decide) (by decide)))
      (eco_of_mo hmoY)
      (hb_of_po (po_of_lt hW2y hF2 rfl (by decide) (by decide)))
  have hpsc21 : G.psc t2ScF2 t2ScF1 :=
    psc_of_pscF_eco hF2 rfl hF1 rfl
      (hb_of_po (po_of_lt hF2 hW2x rfl (by decide) (by decide)))
      (eco_of_mo hmoX)
      (hb_of_po (po_of_lt hW1x hF1 rfl (by decide) (by decide)))
  exact hc.sc t2ScF1 (transGen_cycle2 hpsc12 hpsc21)

def twoPlusTwoWScFencesCase : LitmusCase :=
  { name := "2+2W+sc-fences"
    events := twoPlusTwoWScFencesEvents
    moMaxReq := [(locX, t2ScW1x), (locY, t2ScW2y)]
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

end TwoPlusTwoW

/-! ## 6. R & R+sc-fences -/

section LitmusR

def rW1x : Event := ⟨1, 0, .write locX 1 .rlx⟩
def rW1y : Event := ⟨1, 1, .write locY 1 .rlx⟩
def rW2y : Event := ⟨2, 0, .write locY 2 .rlx⟩
def rRx  : Event := ⟨2, 1, .read locX 0 .rlx⟩
def rEvents : List Event := [initX, initY, rW1x, rW1y, rW2y, rRx]

abbrev rWitness : Graph :=
  Graph.ofLists rEvents
    [(initX, rRx)]
    [(initX, rW1x), (initY, rW1y), (initY, rW2y), (rW1y, rW2y)]
    []

private example : Consistent rWitness := by
  decide

private example : ¬ SCConsistent rWitness := by
  decide

def rCase : LitmusCase :=
  { name := "R"
    events := rEvents
    moMaxReq := [(locY, rW2y)]
    expectNoNTA := true
    expectConsistent := true
    expectSC := false }

def rScW1x : Event := ⟨1, 0, .write locX 1 .rlx⟩
def rScF1  : Event := ⟨1, 1, .fence .sc⟩
def rScW1y : Event := ⟨1, 2, .write locY 1 .rlx⟩
def rScW2y : Event := ⟨2, 0, .write locY 2 .rlx⟩
def rScF2  : Event := ⟨2, 1, .fence .sc⟩
def rScRx  : Event := ⟨2, 2, .read locX 0 .rlx⟩
def rScFencesEvents : List Event := [initX, initY, rScW1x, rScF1, rScW1y, rScW2y, rScF2, rScRx]

@[oasis_helper] theorem rScFences_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = rScFencesEvents) (hFinalY : IsMoMax G locY rScW2y) : False := by
  have hwf := hc.wf
  have hInitX : initX ∈ G.events := by simp [hEv, rScFencesEvents]
  have hW1x : rScW1x ∈ G.events := by simp [hEv, rScFencesEvents]
  have hF1 : rScF1 ∈ G.events := by simp [hEv, rScFencesEvents]
  have hW1y : rScW1y ∈ G.events := by simp [hEv, rScFencesEvents]
  have hW2y : rScW2y ∈ G.events := by simp [hEv, rScFencesEvents]
  have hF2 : rScF2 ∈ G.events := by simp [hEv, rScFencesEvents]
  have hRx : rScRx ∈ G.events := by simp [hEv, rScFencesEvents]
  have hrfRx : G.rf initX rScRx := by
    refine rf_unique_of hwf hRx rfl ?_
    intro w hw; simp only [hEv, rScFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmoY : G.mo rScW1y rScW2y := hFinalY.2.2.2 rScW1y hW1y rfl rfl (by decide)
  have hfrX : G.fr rScRx rScW1x := fr_of_init_rf hwf hInitX rfl hW1x (by decide) rfl hrfRx
  have hpsc12 : G.psc rScF1 rScF2 :=
    psc_of_pscF_eco hF1 rfl hF2 rfl
      (hb_of_po (po_of_lt hF1 hW1y rfl (by decide) (by decide)))
      (eco_of_mo hmoY)
      (hb_of_po (po_of_lt hW2y hF2 rfl (by decide) (by decide)))
  have hpsc21 : G.psc rScF2 rScF1 :=
    psc_of_pscF_eco hF2 rfl hF1 rfl
      (hb_of_po (po_of_lt hF2 hRx rfl (by decide) (by decide)))
      (eco_of_fr hfrX)
      (hb_of_po (po_of_lt hW1x hF1 rfl (by decide) (by decide)))
  exact hc.sc rScF1 (transGen_cycle2 hpsc12 hpsc21)

def rScFencesCase : LitmusCase :=
  { name := "R+sc-fences"
    events := rScFencesEvents
    moMaxReq := [(locY, rScW2y)]
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

end LitmusR

/-! ## 7. S & S+rel/acq -/

section LitmusS

def sW1x : Event := ⟨1, 0, .write locX 1 .rlx⟩
def sW1y : Event := ⟨1, 1, .write locY 1 .rlx⟩
def sRy  : Event := ⟨2, 0, .read locY 1 .rlx⟩
def sW2x : Event := ⟨2, 1, .write locX 2 .rlx⟩
def sEvents : List Event := [initX, initY, sW1x, sW1y, sRy, sW2x]

abbrev sWitness : Graph :=
  Graph.ofLists sEvents
    [(sW1y, sRy)]
    [(initX, sW2x), (initX, sW1x), (sW2x, sW1x), (initY, sW1y)]
    []

private example : Consistent sWitness := by
  decide

private example : ¬ SCConsistent sWitness := by
  decide

def sCase : LitmusCase :=
  { name := "S"
    events := sEvents
    moMaxReq := [(locX, sW1x)]
    expectNoNTA := true
    expectConsistent := true
    expectSC := false }

def sRelW1x : Event := ⟨1, 0, .write locX 1 .rlx⟩
def sRelW1y : Event := ⟨1, 1, .write locY 1 .rel⟩
def sAcqRy  : Event := ⟨2, 0, .read locY 1 .acq⟩
def sAcqW2x : Event := ⟨2, 1, .write locX 2 .rlx⟩
def sRelAcqEvents : List Event := [initX, initY, sRelW1x, sRelW1y, sAcqRy, sAcqW2x]

@[oasis_helper] theorem sRelAcq_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = sRelAcqEvents) (hFinalX : IsMoMax G locX sRelW1x) : False := by
  have hwf := hc.wf
  have hW1x : sRelW1x ∈ G.events := by simp [hEv, sRelAcqEvents]
  have hW1y : sRelW1y ∈ G.events := by simp [hEv, sRelAcqEvents]
  have hRy  : sAcqRy ∈ G.events := by simp [hEv, sRelAcqEvents]
  have hW2x : sAcqW2x ∈ G.events := by simp [hEv, sRelAcqEvents]
  have hrfRy : G.rf sRelW1y sAcqRy := by
    refine rf_unique_of hwf hRy rfl ?_
    intro w hw; simp only [hEv, sRelAcqEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hmoX : G.mo sAcqW2x sRelW1x := hFinalX.2.2.2 sAcqW2x hW2x rfl rfl (by decide)
  have hsw : G.sw sRelW1y sAcqRy := sw_write_read hW1y hRy rfl rfl rfl rfl rfl hrfRy
  have hhb : G.hb sRelW1x sAcqW2x :=
    hb_trans (hb_of_po (po_of_lt hW1x hW1y rfl (by decide) (by decide)))
      (hb_trans (hb_of_sw hsw) (hb_of_po (po_of_lt hRy hW2x rfl (by decide) (by decide))))
  exact no_hb_eco_cycle hc hhb (eco_of_mo hmoX)

def sRelAcqCase : LitmusCase :=
  { name := "S+rel/acq"
    events := sRelAcqEvents
    moMaxReq := [(locX, sRelW1x)]
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

end LitmusS

/-! ## 8. IRIW, IRIW+rel/acq, IRIW+sc-fences, and IRIW+sc-accesses -/

section IRIW

def iriwWx  : Event := ⟨1, 0, .write locX 1 .rlx⟩
def iriwWy  : Event := ⟨2, 0, .write locY 1 .rlx⟩
def iriwR3x : Event := ⟨3, 0, .read locX 1 .rlx⟩
def iriwR3y : Event := ⟨3, 1, .read locY 0 .rlx⟩
def iriwR4y : Event := ⟨4, 0, .read locY 1 .rlx⟩
def iriwR4x : Event := ⟨4, 1, .read locX 0 .rlx⟩
def iriwEvents : List Event :=
  [initX, initY, iriwWx, iriwWy, iriwR3x, iriwR3y, iriwR4y, iriwR4x]

abbrev iriwWitness : Graph :=
  Graph.ofLists iriwEvents
    [(iriwWx, iriwR3x), (initY, iriwR3y), (iriwWy, iriwR4y), (initX, iriwR4x)]
    [(initX, iriwWx), (initY, iriwWy)]
    []

private example : Consistent iriwWitness := by
  decide

private example : ¬ SCConsistent iriwWitness := by
  decide

def iriwCase : LitmusCase :=
  { name := "IRIW"
    events := iriwEvents
    expectNoNTA := true
    expectConsistent := true
    expectSC := false }

def iriwRelWx  : Event := ⟨1, 0, .write locX 1 .rel⟩
def iriwRelWy  : Event := ⟨2, 0, .write locY 1 .rel⟩
def iriwAcqR3x : Event := ⟨3, 0, .read locX 1 .acq⟩
def iriwAcqR3y : Event := ⟨3, 1, .read locY 0 .acq⟩
def iriwAcqR4y : Event := ⟨4, 0, .read locY 1 .acq⟩
def iriwAcqR4x : Event := ⟨4, 1, .read locX 0 .acq⟩
def iriwRelAcqEvents : List Event :=
  [initX, initY, iriwRelWx, iriwRelWy, iriwAcqR3x, iriwAcqR3y, iriwAcqR4y, iriwAcqR4x]

abbrev iriwRelAcqWitness : Graph :=
  Graph.ofLists iriwRelAcqEvents
    [(iriwRelWx, iriwAcqR3x), (initY, iriwAcqR3y), (iriwRelWy, iriwAcqR4y), (initX, iriwAcqR4x)]
    [(initX, iriwRelWx), (initY, iriwRelWy)]
    []

private example : Consistent iriwRelAcqWitness := by
  decide

private example : ¬ SCConsistent iriwRelAcqWitness := by
  decide

def iriwRelAcqCase : LitmusCase :=
  { name := "IRIW+rel/acq"
    events := iriwRelAcqEvents
    expectNoNTA := true
    expectConsistent := true
    expectSC := false }

def iriwFWx  : Event := ⟨1, 0, .write locX 1 .rlx⟩
def iriwFWy  : Event := ⟨2, 0, .write locY 1 .rlx⟩
def iriwFR3x : Event := ⟨3, 0, .read locX 1 .rlx⟩
def iriwF3   : Event := ⟨3, 1, .fence .sc⟩
def iriwFR3y : Event := ⟨3, 2, .read locY 0 .rlx⟩
def iriwFR4y : Event := ⟨4, 0, .read locY 1 .rlx⟩
def iriwF4   : Event := ⟨4, 1, .fence .sc⟩
def iriwFR4x : Event := ⟨4, 2, .read locX 0 .rlx⟩
def iriwScFencesEvents : List Event :=
  [initX, initY, iriwFWx, iriwFWy, iriwFR3x, iriwF3, iriwFR3y, iriwFR4y, iriwF4, iriwFR4x]

@[oasis_helper] theorem iriwScFences_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = iriwScFencesEvents) : False := by
  have hwf := hc.wf
  have hInitX : initX ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hInitY : initY ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hWx : iriwFWx ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hWy : iriwFWy ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hR3x : iriwFR3x ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hF3  : iriwF3 ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hR3y : iriwFR3y ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hR4y : iriwFR4y ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hF4  : iriwF4 ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hR4x : iriwFR4x ∈ G.events := by simp [hEv, iriwScFencesEvents]
  have hrf3x : G.rf iriwFWx iriwFR3x := by
    refine rf_unique_of hwf hR3x rfl ?_
    intro w hw; simp only [hEv, iriwScFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrf3y : G.rf initY iriwFR3y := by
    refine rf_unique_of hwf hR3y rfl ?_
    intro w hw; simp only [hEv, iriwScFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrf4y : G.rf iriwFWy iriwFR4y := by
    refine rf_unique_of hwf hR4y rfl ?_
    intro w hw; simp only [hEv, iriwScFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrf4x : G.rf initX iriwFR4x := by
    refine rf_unique_of hwf hR4x rfl ?_
    intro w hw; simp only [hEv, iriwScFencesEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have heco3y4y : G.eco iriwFR3y iriwFR4y :=
    eco_trans (eco_of_fr (fr_of_init_rf hwf hInitY rfl hWy (by decide) rfl hrf3y)) (eco_of_rf hrf4y)
  have heco4x3x : G.eco iriwFR4x iriwFR3x :=
    eco_trans (eco_of_fr (fr_of_init_rf hwf hInitX rfl hWx (by decide) rfl hrf4x)) (eco_of_rf hrf3x)
  have hpsc34 : G.psc iriwF3 iriwF4 :=
    psc_of_pscF_eco hF3 rfl hF4 rfl
      (hb_of_po (po_of_lt hF3 hR3y rfl (by decide) (by decide)))
      heco3y4y
      (hb_of_po (po_of_lt hR4y hF4 rfl (by decide) (by decide)))
  have hpsc43 : G.psc iriwF4 iriwF3 :=
    psc_of_pscF_eco hF4 rfl hF3 rfl
      (hb_of_po (po_of_lt hF4 hR4x rfl (by decide) (by decide)))
      heco4x3x
      (hb_of_po (po_of_lt hR3x hF3 rfl (by decide) (by decide)))
  exact hc.sc iriwF3 (transGen_cycle2 hpsc34 hpsc43)

def iriwScFencesCase : LitmusCase :=
  { name := "IRIW+sc-fences"
    events := iriwScFencesEvents
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

def iriwScWx  : Event := ⟨1, 0, .write locX 1 .sc⟩
def iriwScWy  : Event := ⟨2, 0, .write locY 1 .sc⟩
def iriwScR3x : Event := ⟨3, 0, .read locX 1 .sc⟩
def iriwScR3y : Event := ⟨3, 1, .read locY 0 .sc⟩
def iriwScR4y : Event := ⟨4, 0, .read locY 1 .sc⟩
def iriwScR4x : Event := ⟨4, 1, .read locX 0 .sc⟩
def iriwScAccEvents : List Event :=
  [initX, initY, iriwScWx, iriwScWy, iriwScR3x, iriwScR3y, iriwScR4y, iriwScR4x]

@[oasis_helper] theorem iriwScAccesses_forbidden {G : Graph} (hc : ConsistentNoNTA G)
    (hEv : G.events = iriwScAccEvents) : False := by
  have hwf := hc.wf
  have hInitX : initX ∈ G.events := by simp [hEv, iriwScAccEvents]
  have hInitY : initY ∈ G.events := by simp [hEv, iriwScAccEvents]
  have hWx  : iriwScWx ∈ G.events := by simp [hEv, iriwScAccEvents]
  have hWy  : iriwScWy ∈ G.events := by simp [hEv, iriwScAccEvents]
  have hR3x : iriwScR3x ∈ G.events := by simp [hEv, iriwScAccEvents]
  have hR3y : iriwScR3y ∈ G.events := by simp [hEv, iriwScAccEvents]
  have hR4y : iriwScR4y ∈ G.events := by simp [hEv, iriwScAccEvents]
  have hR4x : iriwScR4x ∈ G.events := by simp [hEv, iriwScAccEvents]
  have hrf3x : G.rf iriwScWx iriwScR3x := by
    refine rf_unique_of hwf hR3x rfl ?_
    intro w hw; simp only [hEv, iriwScAccEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrf3y : G.rf initY iriwScR3y := by
    refine rf_unique_of hwf hR3y rfl ?_
    intro w hw; simp only [hEv, iriwScAccEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrf4y : G.rf iriwScWy iriwScR4y := by
    refine rf_unique_of hwf hR4y rfl ?_
    intro w hw; simp only [hEv, iriwScAccEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hrf4x : G.rf initX iriwScR4x := by
    refine rf_unique_of hwf hR4x rfl ?_
    intro w hw; simp only [hEv, iriwScAccEvents, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hsw1 : G.sw iriwScWx iriwScR3x := sw_write_read hWx hR3x rfl rfl rfl rfl rfl hrf3x
  have hsw2 : G.sw iriwScWy iriwScR4y := sw_write_read hWy hR4y rfl rfl rfl rfl rfl hrf4y
  have hp1 : G.psc iriwScWx iriwScR3x :=
    psc_of_pscBase_sc hWx rfl hR3x rfl (Or.inr (Or.inr (Or.inl ⟨hb_of_sw hsw1, rfl⟩)))
  have hp2 : G.psc iriwScR3x iriwScR3y :=
    psc_of_pscBase_sc hR3x rfl hR3y rfl (Or.inl (po_of_lt hR3x hR3y rfl (by decide) (by decide)))
  have hp3 : G.psc iriwScR3y iriwScWy :=
    psc_of_pscBase_sc hR3y rfl hWy rfl
      (Or.inr (Or.inr (Or.inr (Or.inr (fr_of_init_rf hwf hInitY rfl hWy (by decide) rfl hrf3y)))))
  have hp4 : G.psc iriwScWy iriwScR4y :=
    psc_of_pscBase_sc hWy rfl hR4y rfl (Or.inr (Or.inr (Or.inl ⟨hb_of_sw hsw2, rfl⟩)))
  have hp5 : G.psc iriwScR4y iriwScR4x :=
    psc_of_pscBase_sc hR4y rfl hR4x rfl (Or.inl (po_of_lt hR4y hR4x rfl (by decide) (by decide)))
  have hp6 : G.psc iriwScR4x iriwScWx :=
    psc_of_pscBase_sc hR4x rfl hWx rfl
      (Or.inr (Or.inr (Or.inr (Or.inr (fr_of_init_rf hwf hInitX rfl hWx (by decide) rfl hrf4x)))))
  exact hc.sc iriwScWx (transGen_cycle6 hp1 hp2 hp3 hp4 hp5 hp6)

def iriwScAccessesCase : LitmusCase :=
  { name := "IRIW+sc-accesses"
    events := iriwScAccEvents
    expectNoNTA := false
    expectConsistent := false
    expectSC := false }

end IRIW

/-! ## Complete Litmus Suite Manifest & Exhaustive `(rf, mo)` Enumerator -/

/-- Canonical list of all 22 RC11 litmus test cases checked at build time. -/
def allLitmusCases : List LitmusCase :=
  [ sbCase
  , sbScFencesCase
  , sbScAccessesCase
  , mpCase
  , mpRelAcqCase
  , mpRelAcqFencesCase
  , lbCase
  , coRRCase
  , coWRCase
  , coRW1Case
  , coRW2AllowedCase
  , coRW2ForbiddenCase
  , twoPlusTwoWCase
  , twoPlusTwoWScFencesCase
  , rCase
  , rScFencesCase
  , sCase
  , sRelAcqCase
  , iriwCase
  , iriwRelAcqCase
  , iriwScFencesCase
  , iriwScAccessesCase ]

end LeanVirtio.Memory.RC11.Litmus

end

public section

namespace LeanVirtio.Memory.RC11.Litmus

open LeanVirtio.Memory.RC11

private def insertEverywhere {α : Type} (x : α) (xs : List α) : List (List α) :=
  match xs with
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

private def permutations {α : Type} (xs : List α) : List (List α) :=
  match xs with
  | [] => [[]]
  | x :: rest => (permutations rest).flatMap (insertEverywhere x)

private def listProduct {α : Type} (xss : List (List α)) : List (List α) :=
  match xss with
  | [] => [[]]
  | xs :: rest => xs.flatMap fun x => (listProduct rest).map (x :: ·)

private def strictOrderEdges (es : List Event) : List (Event × Event) :=
  match es with
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ strictOrderEdges xs

private def dedupNats (ns : List Nat) : List Nat :=
  match ns with
  | [] => []
  | x :: xs =>
    let rest := dedupNats xs
    if rest.contains x then rest else x :: rest

/-- Distinct write locations occurring in `events`. -/
def writeLocs (events : List Event) : List Nat :=
  dedupNats <| events.filterMap fun e =>
    if e.lab.isWrite then e.lab.loc? else none

/-- Enumerates all same-location `rf` edge lists assigning one write to each read. -/
def enumerateRf (events : List Event) : List (List (Event × Event)) :=
  let writes := events.filter fun e => e.lab.isWrite
  let reads := events.filter fun e => e.lab.isRead
  let choices := reads.map fun r =>
    (writes.filter fun w => w.sameLoc r).map fun w => (w, r)
  listProduct choices

/-- Enumerates all per-location strict total modification orders on `events`. -/
def enumerateMo (events : List Event) : List (List (Event × Event)) :=
  let writes := events.filter fun e => e.lab.isWrite
  let locs := writeLocs events
  let perLoc := locs.map fun loc =>
    let ws := writes.filter fun w => w.lab.loc? == some loc
    (permutations ws).map strictOrderEdges
  (listProduct perLoc).map List.flatten

/-- Checks whether every `(loc, reqW)` in `moMaxReq` is maximal in `moEdges`. -/
def satisfiesMoMax (events : List Event) (moMaxReq : List (Nat × Event))
    (moEdges : List (Event × Event)) : Bool :=
  moMaxReq.all fun (loc, reqW) =>
    events.all fun w' =>
      !(w'.lab.isWrite && w'.lab.loc? == some loc && w' != reqW) ||
      moEdges.contains (w', reqW)

/-- Observed allowability verdicts for a litmus test across all valid `(rf, mo)` pairs. -/
structure LitmusVerdict where
  allowNoNTA : Bool
  allowConsistent : Bool
  allowSC : Bool
  deriving DecidableEq, Repr

/-- Exhaustively evaluates a `LitmusCase` across all valid `(rf, mo)` pairs matching `moMaxReq`. -/
def evaluateCase (c : LitmusCase) : LitmusVerdict :=
  let rfs := enumerateRf c.events
  let mos := (enumerateMo c.events).filter (satisfiesMoMax c.events c.moMaxReq)
  let anyMatches (pred : (rfEdges : List (Event × Event)) → (moEdges : List (Event × Event)) → Bool) : Bool :=
    rfs.any fun rfEdges => mos.any fun moEdges => pred rfEdges moEdges
  { allowNoNTA := anyMatches fun rf mo => checkListsConsistentNoNTA c.events rf mo c.rmwEdges
    allowConsistent := anyMatches fun rf mo => checkListsConsistent c.events rf mo c.rmwEdges
    allowSC := anyMatches fun rf mo => checkListsSCConsistent c.events rf mo c.rmwEdges }

/-- Checks whether `evaluateCase c` matches the expected verdicts recorded on `c`. -/
def checkLitmusCase (c : LitmusCase) : Bool :=
  evaluateCase c ==
    { allowNoNTA := c.expectNoNTA
      allowConsistent := c.expectConsistent
      allowSC := c.expectSC }

/-! ## Build-Time Verdict Table (Reference: `herd7` 7.58 `rc11.cat` and `GenMC` v0.20.0) -/

#guard evaluateCase sbCase == { allowNoNTA := true, allowConsistent := true, allowSC := false }
#guard evaluateCase sbScFencesCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase sbScAccessesCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase mpCase == { allowNoNTA := true, allowConsistent := true, allowSC := false }
#guard evaluateCase mpRelAcqCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase mpRelAcqFencesCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase lbCase == { allowNoNTA := true, allowConsistent := false, allowSC := false }
#guard evaluateCase coRRCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase coWRCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase coRW1Case == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase coRW2AllowedCase == { allowNoNTA := true, allowConsistent := true, allowSC := true }
#guard evaluateCase coRW2ForbiddenCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase twoPlusTwoWCase == { allowNoNTA := true, allowConsistent := true, allowSC := false }
#guard evaluateCase twoPlusTwoWScFencesCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase rCase == { allowNoNTA := true, allowConsistent := true, allowSC := false }
#guard evaluateCase rScFencesCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase sCase == { allowNoNTA := true, allowConsistent := true, allowSC := false }
#guard evaluateCase sRelAcqCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase iriwCase == { allowNoNTA := true, allowConsistent := true, allowSC := false }
#guard evaluateCase iriwRelAcqCase == { allowNoNTA := true, allowConsistent := true, allowSC := false }
#guard evaluateCase iriwScFencesCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard evaluateCase iriwScAccessesCase == { allowNoNTA := false, allowConsistent := false, allowSC := false }
#guard allLitmusCases.length == 22 && allLitmusCases.all checkLitmusCase

end LeanVirtio.Memory.RC11.Litmus
