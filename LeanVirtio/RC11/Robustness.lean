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
# RC11 Two-Thread Robustness Against Sequential Consistency

Proves that any two-thread `LeanVirtio.Memory.RC11.Graph` satisfying `ConsistentNoNTA`
is `SCConsistent` whenever every `SB`, `MP`, `LB`, `R`, `S`, and `2+2W` critical pair
across the two execution threads is separated by its matching RC11 fence pattern
(Lahav et al., PLDI 2017, Section 3; Shasha & Snir, TOPLAS 1988 critical-cycle
reduction):

1. `coherence_acyclic_poLoc_union_eco`: `ConsistentNoNTA G → Rel.Acyclic (G.poLoc ∪ᵣ G.eco)`.
2. `one_thread_robust`: single-thread graphs satisfy `ConsistentNoNTA G → SCConsistent G`.
3. `two_thread_critical_cycle`: if `G` uses at most two non-init threads `t1, t2` and
   `ConsistentNoNTA G` holds while `Rel.Acyclic (G.po ∪ᵣ G.eco)` fails, there exists a
   4-step alternating cross-location cycle `u₁ —poNeLoc—> v₁ —eco—> u₂ —poNeLoc—> v₂ —eco—> u₁`
   with `u₁.tid = t1` and `u₂.tid = t2`.
4. `two_thread_robust_of_critical_pairs`:
   `TwoThreadGraph G t1 t2 → CriticalPairsFenced G t1 t2 → ConsistentNoNTA G → SCConsistent G`.
5. `two_thread_robust_of_atomic_trace_fences` and
   `two_thread_robust_of_single_writer_trace_fences`: trace-level corollaries phrased over
   `G.thread tid`.
-/

module

public import LeanVirtio.RC11.Consistency
import all LeanVirtio.RC11.Consistency

@[expose] public section

namespace LeanVirtio.Memory.RC11

/-! ## 1. Basic Well-Formedness, `po`, and `eco` Normal Form -/

section WellFormedProps

@[oasis_helper] theorem sameLoc_iff_loc {a b : Event} :
    a.sameLoc b = true ↔ ∃ l, a.lab.loc? = some l ∧ b.lab.loc? = some l := by
  simp only [Event.sameLoc, Label.sameLoc]
  cases ha : a.lab.loc? <;> cases hb : b.lab.loc?
  · simp
  · simp
  · simp
  · rename_i la lb
    simp only [beq_iff_eq, Option.some.injEq]
    exact ⟨fun h => ⟨la, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩

@[oasis_helper] theorem sameLoc_symm {a b : Event} (h : a.sameLoc b = true) : b.sameLoc a = true := by
  rcases sameLoc_iff_loc.mp h with ⟨l, ha, hb⟩
  exact sameLoc_iff_loc.mpr ⟨l, hb, ha⟩

@[oasis_helper] theorem sameLoc_trans {a b c : Event}
    (hab : a.sameLoc b = true) (hbc : b.sameLoc c = true) : a.sameLoc c = true := by
  rcases sameLoc_iff_loc.mp hab with ⟨l1, ha, hb1⟩
  rcases sameLoc_iff_loc.mp hbc with ⟨l2, hb2, hc⟩
  have heq : l1 = l2 := Option.some.inj (hb1.symm.trans hb2)
  exact sameLoc_iff_loc.mpr ⟨l1, ha, heq ▸ hc⟩

@[oasis_helper] theorem po_irrefl {G : Graph} (a : Event) : ¬ G.po a a :=
  fun h => Nat.lt_irrefl a.idx h.2.2.2

@[oasis_helper] theorem po_trans {G : Graph} {a b c : Event} (hab : G.po a b) (hbc : G.po b c) : G.po a c :=
  ⟨hab.1, hbc.2.1, hab.2.2.1.trans hbc.2.2.1, Nat.lt_trans hab.2.2.2 hbc.2.2.2⟩

@[oasis_helper] theorem poLoc_trans {G : Graph} {a b c : Event}
    (hab : G.poLoc a b) (hbc : G.poLoc b c) : G.poLoc a c :=
  ⟨po_trans hab.1 hbc.1, sameLoc_trans hab.2 hbc.2⟩

@[oasis_helper] theorem poNeLoc_of_poNeLoc_poLoc {G : Graph} {a b c : Event}
    (hab : G.poNeLoc a b) (hbc : G.poLoc b c) : G.poNeLoc a c := by
  refine ⟨po_trans hab.1 hbc.1, Bool.eq_false_iff.mpr fun hSame => ?_⟩
  exact Bool.false_ne_true (hab.2.symm.trans (sameLoc_trans hSame (sameLoc_symm hbc.2)))

@[oasis_helper] theorem poNeLoc_of_poLoc_poNeLoc {G : Graph} {a b c : Event}
    (hab : G.poLoc a b) (hbc : G.poNeLoc b c) : G.poNeLoc a c := by
  refine ⟨po_trans hab.1 hbc.1, Bool.eq_false_iff.mpr fun hSame => ?_⟩
  exact Bool.false_ne_true (hbc.2.symm.trans (sameLoc_trans (sameLoc_symm hab.2) hSame))

@[oasis_helper] theorem po_or_po_of_sameTid_ne {G : Graph} (hwf : G.WellFormed)
    {a b : Event} (ha : a ∈ G.events) (hb : b ∈ G.events)
    (htid : a.tid = b.tid) (hne : a ≠ b) : G.po a b ∨ G.po b a := by
  rcases Nat.lt_trichotomy a.idx b.idx with hlt | heq | hgt
  · exact Or.inl ⟨ha, hb, htid, hlt⟩
  · exact absurd (hwf.tidIdxUnique a ha b hb htid heq) hne
  · exact Or.inr ⟨hb, ha, htid.symm, hgt⟩

@[oasis_helper] theorem Label.not_isRead_and_isWrite (l : Label) :
    ¬ (l.isRead = true ∧ l.isWrite = true) := by
  cases l <;> simp [Label.isRead, Label.isWrite]

@[oasis_helper] theorem Label.not_isWrite_and_isFence (l : Label) :
    ¬ (l.isWrite = true ∧ l.isFence = true) := by
  cases l <;> simp [Label.isWrite, Label.isFence]

@[oasis_helper] theorem Label.not_isRead_and_isFence (l : Label) :
    ¬ (l.isRead = true ∧ l.isFence = true) := by
  cases l <;> simp [Label.isRead, Label.isFence]

@[oasis_helper] theorem Mode.isRel_of_isSc {m : Mode} (h : m.isSc = true) : m.isRel = true := by
  cases m <;> simp_all [Mode.isSc, Mode.isRel, Mode.le]

@[oasis_helper] theorem Mode.isAcq_of_isSc {m : Mode} (h : m.isSc = true) : m.isAcq = true := by
  cases m <;> simp_all [Mode.isSc, Mode.isAcq, Mode.le]

/-- True iff mode `m` carries both acquire and release semantics (`acqRel` or `sc`). -/
def Mode.isAcqRel (m : Mode) : Bool :=
  m.isAcq && m.isRel

@[oasis_helper] theorem Mode.isAcqRel_of_isSc {m : Mode} (h : m.isSc = true) : m.isAcqRel = true := by
  simp [Mode.isAcqRel, Mode.isAcq_of_isSc h, Mode.isRel_of_isSc h]

@[oasis_helper] theorem Mode.isAcq_of_isAcqRel {m : Mode} (h : m.isAcqRel = true) : m.isAcq = true := by
  simp only [Mode.isAcqRel, Bool.and_eq_true] at h
  exact h.1

@[oasis_helper] theorem Mode.isRel_of_isAcqRel {m : Mode} (h : m.isAcqRel = true) : m.isRel = true := by
  simp only [Mode.isAcqRel, Bool.and_eq_true] at h
  exact h.2

@[oasis_helper] theorem rf_not_to_init {G : Graph} (hwf : G.WellFormed) {w r : Event}
    (hrf : G.rf w r) : r.tid ≠ initTid := by
  intro hinit
  have hrEv := (hwf.rfEvents w r hrf).2
  have hRead := (hwf.rfTypes w r hrf).2.1
  rcases hwf.initOnlyNaWrites r hrEv hinit with ⟨l, v, hlab⟩
  simp [hlab, Label.isRead] at hRead

@[oasis_helper] theorem mo_not_to_init {G : Graph} (hwf : G.WellFormed) {w₁ w₂ : Event}
    (hmo : G.mo w₁ w₂) : w₂.tid ≠ initTid := by
  intro h2
  have hEv := hwf.moEvents w₁ w₂ hmo
  have hTy := hwf.moTypes w₁ w₂ hmo
  by_cases h1 : w₁.tid = initTid
  · have heq := hwf.initUniqueLoc w₁ hEv.1 w₂ hEv.2 h1 h2 hTy.2.2
    rw [heq] at hmo
    exact hwf.moIrrefl w₂ hmo
  · have hback := hwf.moInitFirst w₂ hEv.2 w₁ hEv.1 h2 h1 hTy.1 (sameLoc_symm hTy.2.2)
    exact hwf.moIrrefl w₁ (hwf.moTrans w₁ w₂ w₁ hmo hback)

@[oasis_helper] theorem fr_not_to_init {G : Graph} (hwf : G.WellFormed) {r w : Event}
    (hfr : G.fr r w) : w.tid ≠ initTid :=
  let ⟨_, _, hmo⟩ := hfr
  mo_not_to_init hwf hmo

@[oasis_helper] theorem eco_not_to_init {G : Graph} (hwf : G.WellFormed) {a b : Event}
    (heco : G.eco a b) : b.tid ≠ initTid := by
  induction heco with
  | single h =>
    rcases h with (hrf | hmo) | hfr
    · exact rf_not_to_init hwf hrf
    · exact mo_not_to_init hwf hmo
    · exact fr_not_to_init hwf hfr
  | tail _ hbc _ =>
    rcases hbc with (hrf | hmo) | hfr
    · exact rf_not_to_init hwf hrf
    · exact mo_not_to_init hwf hmo
    · exact fr_not_to_init hwf hfr

@[oasis_helper] theorem fr_types {G : Graph} (hwf : G.WellFormed) {r w : Event} (hfr : G.fr r w) :
    r.lab.isRead = true ∧ w.lab.isWrite = true ∧ r.sameLoc w = true := by
  rcases hfr with ⟨w0, hrf, hmo⟩
  have hRf := hwf.rfTypes w0 r hrf
  have hMo := hwf.moTypes w0 w hmo
  exact ⟨hRf.2.1, hMo.2.1, sameLoc_trans (sameLoc_symm hRf.2.2.1) hMo.2.2⟩

@[oasis_helper] theorem eco_normal_form {G : Graph} (hwf : G.WellFormed) {a b : Event} (h : G.eco a b) :
    G.mo a b ∨ G.fr a b ∨ G.rf a b ∨ (G.mo ⨾ G.rf) a b ∨ (G.fr ⨾ G.rf) a b := by
  induction h with
  | single hstep =>
    rcases hstep with (hrf | hmo) | hfr
    · exact Or.inr (Or.inr (Or.inl hrf))
    · exact Or.inl hmo
    · exact Or.inr (Or.inl hfr)
  | @tail b c _ hbc ih =>
    rcases hbc with (hrf | hmo) | hfr
    · have hbW := (hwf.rfTypes b c hrf).1
      rcases ih with hMo | hFr | hRf | ⟨w, _, hRfW⟩ | ⟨w, _, hRfW⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hMo, hrf⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hFr, hrf⟩)))
      · exact absurd ⟨(hwf.rfTypes a b hRf).2.1, hbW⟩ b.lab.not_isRead_and_isWrite
      · exact absurd ⟨(hwf.rfTypes w b hRfW).2.1, hbW⟩ b.lab.not_isRead_and_isWrite
      · exact absurd ⟨(hwf.rfTypes w b hRfW).2.1, hbW⟩ b.lab.not_isRead_and_isWrite
    · have hbW := (hwf.moTypes b c hmo).1
      rcases ih with hMo | hFr | hRf | ⟨w, _, hRfW⟩ | ⟨w, _, hRfW⟩
      · exact Or.inl (hwf.moTrans a b c hMo hmo)
      · rcases hFr with ⟨w0, hrf0, hmo0⟩
        exact Or.inr (Or.inl ⟨w0, hrf0, hwf.moTrans w0 b c hmo0 hmo⟩)
      · exact absurd ⟨(hwf.rfTypes a b hRf).2.1, hbW⟩ b.lab.not_isRead_and_isWrite
      · exact absurd ⟨(hwf.rfTypes w b hRfW).2.1, hbW⟩ b.lab.not_isRead_and_isWrite
      · exact absurd ⟨(hwf.rfTypes w b hRfW).2.1, hbW⟩ b.lab.not_isRead_and_isWrite
    · have hbR := (fr_types hwf hfr).1
      rcases ih with hMo | hFr | hRf | ⟨w, hMo, hRf⟩ | ⟨w, hFr, hRf⟩
      · exact absurd ⟨hbR, (hwf.moTypes a b hMo).2.1⟩ b.lab.not_isRead_and_isWrite
      · exact absurd ⟨hbR, (fr_types hwf hFr).2.1⟩ b.lab.not_isRead_and_isWrite
      · rcases hfr with ⟨w0, hrf0, hmo0⟩
        have heq := hwf.rfFunc w0 a b hrf0 hRf
        exact Or.inl (heq ▸ hmo0)
      · rcases hfr with ⟨w0, hrf0, hmo0⟩
        have heq := hwf.rfFunc w0 w b hrf0 hRf
        exact Or.inl (hwf.moTrans a w c hMo (heq ▸ hmo0))
      · rcases hfr with ⟨w0, hrf0, hmo0⟩
        have heq := hwf.rfFunc w0 w b hrf0 hRf
        rcases hFr with ⟨w1, hrf1, hmo1⟩
        exact Or.inr (Or.inl ⟨w1, hrf1, hwf.moTrans w1 w c hmo1 (heq ▸ hmo0)⟩)

@[oasis_helper] theorem eco_trans {G : Graph} {a b c : Event} (hab : G.eco a b) (hbc : G.eco b c) : G.eco a c :=
  Rel.transGen_trans hab hbc

@[oasis_helper] theorem eco_irrefl {G : Graph} (hwf : G.WellFormed) (a : Event) : ¬ G.eco a a := by
  intro heco
  rcases eco_normal_form hwf heco with hMo | hFr | hRf | ⟨w, hMo, hRf⟩ | ⟨w, hFr, hRf⟩
  · exact hwf.moIrrefl a hMo
  · have hTy := fr_types hwf hFr
    exact a.lab.not_isRead_and_isWrite ⟨hTy.1, hTy.2.1⟩
  · have hTy := hwf.rfTypes a a hRf
    exact a.lab.not_isRead_and_isWrite ⟨hTy.2.1, hTy.1⟩
  · have hMoTy := hwf.moTypes a w hMo
    have hRfTy := hwf.rfTypes w a hRf
    exact a.lab.not_isRead_and_isWrite ⟨hRfTy.2.1, hMoTy.1⟩
  · rcases hFr with ⟨w0, hrf0, hmo0⟩
    have heq := hwf.rfFunc w0 w a hrf0 hRf
    rw [heq] at hmo0
    exact hwf.moIrrefl w hmo0

@[oasis_helper] theorem eco_sameLoc {G : Graph} (hwf : G.WellFormed) {a b : Event} (h : G.eco a b) :
    a.sameLoc b = true := by
  induction h with
  | single hstep =>
    rcases hstep with (hrf | hmo) | hfr
    · exact (hwf.rfTypes _ _ hrf).2.2.1
    · exact (hwf.moTypes _ _ hmo).2.2
    · exact (fr_types hwf hfr).2.2
  | tail _ hbc ih =>
    rcases hbc with (hrf | hmo) | hfr
    · exact sameLoc_trans ih (hwf.rfTypes _ _ hrf).2.2.1
    · exact sameLoc_trans ih (hwf.moTypes _ _ hmo).2.2
    · exact sameLoc_trans ih (fr_types hwf hfr).2.2

@[oasis_helper] theorem eco_events {G : Graph} (hwf : G.WellFormed) {a b : Event} (h : G.eco a b) :
    a ∈ G.events ∧ b ∈ G.events :=
  Graph.eco_supp hwf.rfEvents hwf.moEvents h

end WellFormedProps

/-! ## 2. Per-Location Coherence (`Acyclic (poLoc ∪ eco)`) and One-Thread Robustness -/

section CoherenceAndSingleThread

private def WriteAnchor (G : Graph) (a w : Event) : Prop :=
  (a.lab.isWrite = true ∧ a = w) ∨ (a.lab.isRead = true ∧ G.rf w a)

private theorem WriteAnchor.isWrite {G : Graph} (hwf : G.WellFormed) {a w : Event}
    (ha : WriteAnchor G a w) : w.lab.isWrite = true := by
  rcases ha with ⟨hw, hEq⟩ | ⟨_, hrf⟩
  · exact hEq ▸ hw
  · exact (hwf.rfTypes w a hrf).1

private theorem WriteAnchor.mem {G : Graph} (hwf : G.WellFormed) {a : Event} (haEv : a ∈ G.events)
    {w : Event} (ha : WriteAnchor G a w) : w ∈ G.events := by
  rcases ha with ⟨_, hEq⟩ | ⟨_, hrf⟩
  · exact hEq ▸ haEv
  · exact (hwf.rfEvents w a hrf).1

private theorem poLoc_eco_step_anchor {G : Graph} (hc : ConsistentNoNTA G)
    {a b wa wb : Event} (hstep : (G.poLoc ∪ᵣ G.eco) a b)
    (hwa : WriteAnchor G a wa) (hwb : WriteAnchor G b wb) :
    G.mo wa wb ∨
      (wa = wb ∧
        ((a.lab.isWrite = true ∧ b.lab.isRead = true) ∨
         (a.lab.isRead = true ∧ b.lab.isRead = true ∧ a.idx < b.idx))) := by
  have hwf := hc.wf
  have hbHbOfPo : ∀ {x y}, G.poLoc x y → G.hb x y := fun h => .single (.inl h.1)
  have ecoOfFr : ∀ {r w}, G.fr r w → G.eco r w := fun h => .single (.inr h)
  have ecoOfMo : ∀ {x y}, G.mo x y → G.eco x y := fun h => .single (.inl (.inr h))
  have ecoOfRf : ∀ {x y}, G.rf x y → G.eco x y := fun h => .single (.inl (.inl h))
  rcases hstep with hpoLoc | heco
  · have hhb : G.hb a b := hbHbOfPo hpoLoc
    have haMem : a ∈ G.events := hpoLoc.1.1
    have hbMem : b ∈ G.events := hpoLoc.1.2.1
    have hwaMem : wa ∈ G.events := hwa.mem hwf haMem
    have hwbMem : wb ∈ G.events := hwb.mem hwf hbMem
    have hwaW : wa.lab.isWrite = true := hwa.isWrite hwf
    have hwbW : wb.lab.isWrite = true := hwb.isWrite hwf
    rcases hwa with ⟨haW, hwaEq⟩ | ⟨haR, hrfA⟩
    · rcases hwb with ⟨hbW, hwbEq⟩ | ⟨hbR, hrfB⟩
      · rw [← hwaEq, ← hwbEq]
        by_cases heq : a = b
        · exact absurd (heq ▸ hpoLoc.1) (po_irrefl b)
        · rcases hwf.moTotal a haMem b hbMem heq haW hbW hpoLoc.2 with hmo | hmo
          · exact Or.inl hmo
          · exact absurd ⟨b, hhb, Or.inr (ecoOfMo hmo)⟩ (hc.coherence a)
      · rw [← hwaEq]
        have hsame := sameLoc_trans hpoLoc.2 (sameLoc_symm ((hwf.rfTypes wb b hrfB).2.2.1))
        by_cases heq : a = wb
        · exact Or.inr ⟨heq, Or.inl ⟨haW, hbR⟩⟩
        · rcases hwf.moTotal a haMem wb hwbMem heq haW hwbW hsame with hmo | hmo
          · exact Or.inl hmo
          · have hfr : G.fr b a := ⟨wb, hrfB, hmo⟩
            exact absurd ⟨b, hhb, Or.inr (ecoOfFr hfr)⟩ (hc.coherence a)
    · rcases hwb with ⟨hbW, hwbEq⟩ | ⟨hbR, hrfB⟩
      · rw [← hwbEq]
        have hsame := sameLoc_trans (hwf.rfTypes wa a hrfA).2.2.1 hpoLoc.2
        by_cases heq : wa = b
        · rw [heq] at hrfA
          exact absurd ⟨b, hhb, Or.inr (ecoOfRf hrfA)⟩ (hc.coherence a)
        · rcases hwf.moTotal wa hwaMem b hbMem heq hwaW hbW hsame with hmo | hmo
          · exact Or.inl hmo
          · have hecoBA : G.eco b a := eco_trans (ecoOfMo hmo) (ecoOfRf hrfA)
            exact absurd ⟨b, hhb, Or.inr hecoBA⟩ (hc.coherence a)
      · have hsame :=
          sameLoc_trans (hwf.rfTypes wa a hrfA).2.2.1
            (sameLoc_trans hpoLoc.2 (sameLoc_symm (hwf.rfTypes wb b hrfB).2.2.1))
        by_cases heq : wa = wb
        · exact Or.inr ⟨heq, Or.inr ⟨haR, hbR, hpoLoc.1.2.2.2⟩⟩
        · rcases hwf.moTotal wa hwaMem wb hwbMem heq hwaW hwbW hsame with hmo | hmo
          · exact Or.inl hmo
          · have hfr : G.fr b wa := ⟨wb, hrfB, hmo⟩
            have hecoBA : G.eco b a := eco_trans (ecoOfFr hfr) (ecoOfRf hrfA)
            exact absurd ⟨b, hhb, Or.inr hecoBA⟩ (hc.coherence a)
  · rcases eco_normal_form hwf heco with hMo | hFr | hRf | ⟨w, hMo, hRf⟩ | ⟨w, hFr, hRf⟩
    · have haTy := hwf.moTypes a b hMo
      rcases hwa with ⟨_, hwaEq⟩ | ⟨haR, _⟩
      · rcases hwb with ⟨_, hwbEq⟩ | ⟨hbR, _⟩
        · exact Or.inl (hwaEq ▸ hwbEq ▸ hMo)
        · exact absurd ⟨hbR, haTy.2.1⟩ b.lab.not_isRead_and_isWrite
      · exact absurd ⟨haR, haTy.1⟩ a.lab.not_isRead_and_isWrite
    · have haTy := fr_types hwf hFr
      rcases hwa with ⟨haW, _⟩ | ⟨_, hrfA⟩
      · exact absurd ⟨haTy.1, haW⟩ a.lab.not_isRead_and_isWrite
      · rcases hwb with ⟨_, hwbEq⟩ | ⟨hbR, _⟩
        · rcases hFr with ⟨w0, hrf0, hmo0⟩
          rw [hwf.rfFunc wa w0 a hrfA hrf0, ← hwbEq]
          exact Or.inl hmo0
        · exact absurd ⟨hbR, haTy.2.1⟩ b.lab.not_isRead_and_isWrite
    · have haTy := hwf.rfTypes a b hRf
      rcases hwa with ⟨haW, hwaEq⟩ | ⟨haR, _⟩
      · rcases hwb with ⟨hbW, _⟩ | ⟨hbR, hrfB⟩
        · exact absurd ⟨haTy.2.1, hbW⟩ b.lab.not_isRead_and_isWrite
        · rw [← hwaEq]
          exact Or.inr ⟨hwf.rfFunc a wb b hRf hrfB, Or.inl ⟨haW, hbR⟩⟩
      · exact absurd ⟨haR, haTy.1⟩ a.lab.not_isRead_and_isWrite
    · have hMoTy := hwf.moTypes a w hMo
      have hRfTy := hwf.rfTypes w b hRf
      rcases hwa with ⟨_, hwaEq⟩ | ⟨haR, _⟩
      · rcases hwb with ⟨hbW, _⟩ | ⟨_, hrfB⟩
        · exact absurd ⟨hRfTy.2.1, hbW⟩ b.lab.not_isRead_and_isWrite
        · rw [← hwaEq, hwf.rfFunc wb w b hrfB hRf]
          exact Or.inl hMo
      · exact absurd ⟨haR, hMoTy.1⟩ a.lab.not_isRead_and_isWrite
    · rcases hFr with ⟨w0, hrf0, hmo0⟩
      have hRfTy := hwf.rfTypes w b hRf
      rcases hwa with ⟨haW, _⟩ | ⟨_, hrfA⟩
      · exact absurd ⟨(hwf.rfTypes w0 a hrf0).2.1, haW⟩ a.lab.not_isRead_and_isWrite
      · rcases hwb with ⟨hbW, _⟩ | ⟨_, hrfB⟩
        · exact absurd ⟨hRfTy.2.1, hbW⟩ b.lab.not_isRead_and_isWrite
        · rw [hwf.rfFunc wa w0 a hrfA hrf0, ← hwf.rfFunc w wb b hRf hrfB]
          exact Or.inl hmo0

private theorem exists_anchor_of_step {G : Graph} (hwf : G.WellFormed)
    {a b : Event} (hstep : (G.poLoc ∪ᵣ G.eco) a b) :
    (∃ wa, WriteAnchor G a wa) ∧ (∃ wb, WriteAnchor G b wb) := by
  have anchorOf : ∀ {x}, x ∈ G.events → x.lab.isRead = true ∨ x.lab.isWrite = true →
      ∃ w, WriteAnchor G x w := by
    intro x hx hRW
    rcases hRW with hR | hW
    · rcases hwf.rfTotal x hx hR with ⟨w, _, hrf⟩
      exact ⟨w, Or.inr ⟨hR, hrf⟩⟩
    · exact ⟨x, Or.inl ⟨hW, rfl⟩⟩
  have rwOfLoc : ∀ {e : Event}, (∃ lx, e.lab.loc? = some lx) →
      e.lab.isRead = true ∨ e.lab.isWrite = true := by
    intro e ⟨lx, hlx⟩
    cases heLab : e.lab with
    | read _ _ _ => exact Or.inl rfl
    | write _ _ _ => exact Or.inr rfl
    | fence _ => simp [heLab, Label.loc?] at hlx
  rcases hstep with hpo | heco
  · rcases sameLoc_iff_loc.mp hpo.2 with ⟨l, hla, hlb⟩
    exact ⟨anchorOf hpo.1.1 (rwOfLoc ⟨l, hla⟩), anchorOf hpo.1.2.1 (rwOfLoc ⟨l, hlb⟩)⟩
  · have hevs := eco_events hwf heco
    rcases eco_normal_form hwf heco with hMo | hFr | hRf | ⟨_, hMo, hRf⟩ | ⟨_, hFr, hRf⟩
    · have ht := hwf.moTypes a b hMo
      exact ⟨anchorOf hevs.1 (Or.inr ht.1), anchorOf hevs.2 (Or.inr ht.2.1)⟩
    · have ht := fr_types hwf hFr
      exact ⟨anchorOf hevs.1 (Or.inl ht.1), anchorOf hevs.2 (Or.inr ht.2.1)⟩
    · have ht := hwf.rfTypes a b hRf
      exact ⟨anchorOf hevs.1 (Or.inr ht.1), anchorOf hevs.2 (Or.inl ht.2.1)⟩
    · exact ⟨anchorOf hevs.1 (Or.inr (hwf.moTypes _ _ hMo).1),
        anchorOf hevs.2 (Or.inl (hwf.rfTypes _ _ hRf).2.1)⟩
    · exact ⟨anchorOf hevs.1 (Or.inl (fr_types hwf hFr).1),
        anchorOf hevs.2 (Or.inl (hwf.rfTypes _ _ hRf).2.1)⟩

private theorem poLoc_eco_trans_anchor {G : Graph} (hc : ConsistentNoNTA G)
    {a b : Event} (ht : Relation.TransGen (G.poLoc ∪ᵣ G.eco) a b)
    {wa wb : Event} (hwa : WriteAnchor G a wa) (hwb : WriteAnchor G b wb) :
    G.mo wa wb ∨
      (wa = wb ∧
        ((a.lab.isWrite = true ∧ b.lab.isRead = true) ∨
         (a.lab.isRead = true ∧ b.lab.isRead = true ∧ a.idx < b.idx))) := by
  induction ht generalizing wb with
  | single hstep => exact poLoc_eco_step_anchor hc hstep hwa hwb
  | @tail c d htc hcd ih =>
    have ⟨wc, hwc⟩ := (exists_anchor_of_step hc.wf hcd).1
    rcases ih hwc with hMoAC | ⟨rfl, hKindAC⟩
    · rcases poLoc_eco_step_anchor hc hcd hwc hwb with hMoCD | ⟨rfl, _⟩
      · exact Or.inl (hc.wf.moTrans wa wc wb hMoAC hMoCD)
      · exact Or.inl hMoAC
    · rcases poLoc_eco_step_anchor hc hcd hwc hwb with hMoCD | ⟨rfl, hKindCD⟩
      · exact Or.inl hMoCD
      · refine Or.inr ⟨rfl, ?_⟩
        rcases hKindAC with ⟨haW, hcR⟩ | ⟨haR, hcR, hac⟩
        · rcases hKindCD with ⟨hcW, _⟩ | ⟨_, hdR, _⟩
          · exact absurd ⟨hcR, hcW⟩ c.lab.not_isRead_and_isWrite
          · exact Or.inl ⟨haW, hdR⟩
        · rcases hKindCD with ⟨hcW, _⟩ | ⟨_, hdR, hcdIdx⟩
          · exact absurd ⟨hcR, hcW⟩ c.lab.not_isRead_and_isWrite
          · exact Or.inr ⟨haR, hdR, Nat.lt_trans hac hcdIdx⟩

/-- Coherence (`Irreflexive (hb ⨾ eco^?)`) implies acyclicity of per-location program
    order and extended coherence order (`po|_loc ∪ eco`)
    (Lahav et al., PLDI 2017, Section 3). -/
@[oasis_helper] theorem coherence_acyclic_poLoc_union_eco {G : Graph} (hc : ConsistentNoNTA G) :
    Rel.Acyclic (G.poLoc ∪ᵣ G.eco) := by
  intro a hcyc
  have haFirst : ∀ {x y}, Relation.TransGen (G.poLoc ∪ᵣ G.eco) x y →
      ∃ z, (G.poLoc ∪ᵣ G.eco) x z := by
    intro x y hxy
    induction hxy with
    | single h => exact ⟨_, h⟩
    | tail _ _ ih => exact ih
  rcases haFirst hcyc with ⟨b, hab⟩
  rcases (exists_anchor_of_step hc.wf hab).1 with ⟨wa, hwa⟩
  rcases poLoc_eco_trans_anchor hc hcyc hwa hwa with hmo | ⟨_, hkind⟩
  · exact hc.wf.moIrrefl wa hmo
  · rcases hkind with ⟨hW, hR⟩ | ⟨_, _, hlt⟩
    · exact a.lab.not_isRead_and_isWrite ⟨hR, hW⟩
    · exact Nat.lt_irrefl a.idx hlt

private def singleThreadRankLt (a b : Event) : Prop :=
  (a.tid = initTid ∧ b.tid ≠ initTid) ∨
  (a.tid = b.tid ∧ a.idx < b.idx)

private theorem singleThreadRankLt_trans {a b c : Event}
    (hab : singleThreadRankLt a b) (hbc : singleThreadRankLt b c) :
    singleThreadRankLt a c := by
  rcases hab with ⟨ha0, hbN⟩ | ⟨habT, habI⟩
  · rcases hbc with ⟨hb0, _⟩ | ⟨hbcT, _⟩
    · exact absurd hb0 hbN
    · exact Or.inl ⟨ha0, fun hc0 => hbN (hbcT.trans hc0)⟩
  · rcases hbc with ⟨hb0, hcN⟩ | ⟨hbcT, hbcI⟩
    · exact Or.inl ⟨habT.trans hb0, hcN⟩
    · exact Or.inr ⟨habT.trans hbcT, Nat.lt_trans habI hbcI⟩

private theorem singleThreadRankLt_irrefl (a : Event) : ¬ singleThreadRankLt a a := by
  intro h
  rcases h with ⟨h0, hN⟩ | ⟨_, hI⟩
  · exact hN h0
  · exact Nat.lt_irrefl a.idx hI

@[oasis_helper] theorem scConsistent_of_acyclic_po_union_eco {G : Graph} (hc : ConsistentNoNTA G)
    (hAcyc : Rel.Acyclic (G.po ∪ᵣ G.eco)) : SCConsistent G :=
  ⟨hc.wf, hc.atomicity, Rel.acyclic_mono (fun _ _ hab => by
    rcases hab with ((hpo | hrf) | hmo) | hfr
    · exact Or.inl hpo
    · exact Or.inr (.single (.inl (.inl hrf)))
    · exact Or.inr (.single (.inl (.inr hmo)))
    · exact Or.inr (.single (.inr hfr))) hAcyc⟩

/-- Any execution graph with at most one non-init thread `t1` is SC-consistent under
    `ConsistentNoNTA`. -/
@[oasis_helper] theorem one_thread_robust {G : Graph} (t1 : Nat)
    (hOne : ∀ e ∈ G.events, e.tid = initTid ∨ e.tid = t1)
    (hc : ConsistentNoNTA G) : SCConsistent G := by
  refine scConsistent_of_acyclic_po_union_eco hc ?_
  have hStep : ∀ a b, (G.po ∪ᵣ G.eco) a b → singleThreadRankLt a b := by
    intro a b hab
    rcases hab with hpo | heco
    · exact Or.inr ⟨hpo.2.2.1, hpo.2.2.2⟩
    · have hevs := eco_events hc.wf heco
      have hbNeInit := eco_not_to_init hc.wf heco
      have hb1 : b.tid = t1 := (hOne b hevs.2).resolve_left hbNeInit
      by_cases ha0 : a.tid = initTid
      · exact Or.inl ⟨ha0, hbNeInit⟩
      · have ha1 : a.tid = t1 := (hOne a hevs.1).resolve_left ha0
        have hsame := eco_sameLoc hc.wf heco
        have hne : a ≠ b := fun heq => eco_irrefl hc.wf b (heq ▸ heco)
        rcases po_or_po_of_sameTid_ne hc.wf hevs.1 hevs.2 (ha1.trans hb1.symm) hne with
            hpoAB | hpoBA
        · exact Or.inr ⟨hpoAB.2.2.1, hpoAB.2.2.2⟩
        · exact absurd
            (.tail (.single (.inl ⟨hpoBA, sameLoc_symm hsame⟩)) (.inr heco))
            (coherence_acyclic_poLoc_union_eco hc b)
  intro a hcyc
  have hRank : ∀ {x y}, Relation.TransGen (G.po ∪ᵣ G.eco) x y → singleThreadRankLt x y := by
    intro x y hxy
    induction hxy with
    | single h => exact hStep _ _ h
    | tail _ hbc ih => exact singleThreadRankLt_trans ih (hStep _ _ hbc)
  exact singleThreadRankLt_irrefl a (hRank hcyc)

end CoherenceAndSingleThread

/-! ## 3. Shasha–Snir Critical-Cycle Reduction for Two Threads -/

section CriticalCycle

/-- Predicate stating that `G` contains at most the initialization thread plus `t1` and `t2`. -/
def TwoThreadGraph (G : Graph) (t1 t2 : Nat) : Prop :=
  ∀ e ∈ G.events, e.tid = initTid ∨ e.tid = t1 ∨ e.tid = t2

private inductive Path (R : Rel Event) : Event → Event → Nat → Prop
  | single {a b : Event} : R a b → Path R a b 1
  | cons {a b c : Event} (n : Nat) : R a b → Path R b c n → Path R a c (n + 1)

private theorem Path.trans {R : Rel Event} {a b c : Event} {m n : Nat}
    (p1 : Path R a b m) (p2 : Path R b c n) : Path R a c (m + n) := by
  induction p1 with
  | single h => simpa [Nat.one_add, Nat.add_comm] using Path.cons n h p2
  | cons k hxy _ ih =>
    have h := ih p2
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using Path.cons (k + n) hxy h

private theorem Path.pos {R : Rel Event} {a b : Event} {n : Nat} (p : Path R a b n) : 0 < n := by
  cases p <;> omega

private theorem path_of_transGen {R : Rel Event} {a b : Event} (ht : Relation.TransGen R a b) :
    ∃ n, 1 ≤ n ∧ Path R a b n := by
  induction ht with
  | single h => exact ⟨1, Nat.le_refl 1, .single h⟩
  | @tail c d _ hcd ih =>
    rcases ih with ⟨n, _, p⟩
    exact ⟨n + 1, by omega, p.trans (.single hcd)⟩

private def PoEcoPair (G : Graph) (a c : Event) : Prop :=
  ∃ b, G.po a b ∧ G.eco b c

private theorem sameTid_eco_reduction {G : Graph} (hc : ConsistentNoNTA G)
    {u v w : Event} (hpo : G.po u v) (heco : G.eco v w) (htid : v.tid = w.tid) :
    G.po u w := by
  have hevs := eco_events hc.wf heco
  have hsame := eco_sameLoc hc.wf heco
  have hne : v ≠ w := fun heq => eco_irrefl hc.wf w (heq ▸ heco)
  rcases po_or_po_of_sameTid_ne hc.wf hevs.1 hevs.2 htid hne with hvw | hwv
  · exact po_trans hpo hvw
  · exact absurd
      (.tail (.single (.inl ⟨hwv, sameLoc_symm hsame⟩)) (.inr heco))
      (coherence_acyclic_poLoc_union_eco hc w)

private theorem pairPath_target_ne_init {G : Graph} (hwf : G.WellFormed) :
    ∀ {x y : Event} {k : Nat}, Path (PoEcoPair G) x y k → y.tid ≠ initTid := by
  intro x y k p
  induction p with
  | single h =>
    rcases h with ⟨_, _, heco⟩
    exact eco_not_to_init hwf heco
  | cons _ _ _ ih => exact ih

private inductive AltFrom (G : Graph) : Bool → Event → Event → Nat → Prop
  | singlePo {a b : Event} : G.po a b → AltFrom G true a b 1
  | singleEco {a b : Event} : G.eco a b → AltFrom G false a b 1
  | consPo {a b c : Event} (n : Nat) :
      G.po a b → AltFrom G false b c n → AltFrom G true a c (n + 1)
  | consEco {a b c : Event} (n : Nat) :
      G.eco a b → AltFrom G true b c n → AltFrom G false a c (n + 1)

private theorem AltFrom.pos {G : Graph} {startPo : Bool} {a b : Event} {n : Nat}
    (h : AltFrom G startPo a b n) : 0 < n := by
  cases h <;> omega

private theorem AltFrom.toPath {G : Graph} {startPo : Bool} {a b : Event} {n : Nat}
    (h : AltFrom G startPo a b n) : Path (G.po ∪ᵣ G.eco) a b n := by
  induction h with
  | singlePo hpo => exact .single (.inl hpo)
  | singleEco heco => exact .single (.inr heco)
  | consPo n hpo _ ih => exact .cons n (.inl hpo) ih
  | consEco n heco _ ih => exact .cons n (.inr heco) ih

private theorem AltFrom.snocEco {G : Graph} {c : Event} :
    ∀ {n : Nat} {a b : Event},
      AltFrom G true a b (2 * n + 1) → G.eco b c → AltFrom G true a c (2 * n + 2)
  | 0, a, b, h, heco => by
    cases h with
    | singlePo hpo => exact .consPo 1 hpo (.singleEco heco)
    | consPo _ _ rest => exact absurd rest.pos (Nat.lt_irrefl 0)
  | n + 1, a, b, h, heco => by
    cases h with
    | consPo _ hpo rest =>
      cases rest with
      | consEco _ heco0 rest2 =>
        exact .consPo (2 * n + 3) hpo (.consEco (2 * n + 2) heco0 (AltFrom.snocEco rest2 heco))

private theorem AltFrom.splitLast_of_true_odd {G : Graph} :
    ∀ {n : Nat} {a b : Event}, AltFrom G true a b (2 * n + 1) →
      (n = 0 ∧ G.po a b) ∨
      (∃ m, n = m + 1 ∧ ∃ z, AltFrom G true a z (2 * m + 2) ∧ G.po z b)
  | 0, a, b, h => by
    cases h with
    | singlePo hpo => exact Or.inl ⟨rfl, hpo⟩
    | consPo _ _ rest => exact absurd rest.pos (Nat.lt_irrefl 0)
  | n + 1, a, b, h => by
    cases h with
    | consPo _ hpo rest =>
      cases rest with
      | consEco _ heco rest2 =>
        rcases splitLast_of_true_odd rest2 with ⟨rfl, hpoEnd⟩ | ⟨m, hmEq, z, hAltZ, hpoZ⟩
        · exact Or.inr ⟨0, rfl, _, .consPo 1 hpo (.singleEco heco), hpoEnd⟩
        · exact Or.inr ⟨m + 1, by omega, z,
            .consPo (2 * m + 3) hpo (.consEco (2 * m + 2) heco hAltZ), hpoZ⟩

private theorem AltFrom.splitLast_of_true_even {G : Graph} :
    ∀ {n : Nat} {a b : Event}, AltFrom G true a b (2 * n + 2) →
      ∃ z, AltFrom G true a z (2 * n + 1) ∧ G.eco z b
  | 0, a, b, h => by
    cases h with
    | consPo _ hpo rest =>
      cases rest with
      | singleEco heco => exact ⟨_, .singlePo hpo, heco⟩
      | consEco _ _ rest2 => exact absurd rest2.pos (Nat.lt_irrefl 0)
  | n + 1, a, b, h => by
    cases h with
    | consPo _ hpo rest =>
      cases rest with
      | consEco _ heco rest2 =>
        rcases splitLast_of_true_even rest2 with ⟨z, hAltZ, hecoZ⟩
        exact ⟨z, .consPo (2 * n + 2) hpo (.consEco (2 * n + 1) heco hAltZ), hecoZ⟩

private theorem collapse_to_alt {G : Graph} {a b : Event} {n : Nat}
    (p : Path (G.po ∪ᵣ G.eco) a b n) :
    (∃ k, k < n ∧ Path (G.po ∪ᵣ G.eco) a b k) ∨
      ∃ startPo : Bool, AltFrom G startPo a b n := by
  induction p with
  | single h =>
    rcases h with hpo | heco
    · exact Or.inr ⟨true, .singlePo hpo⟩
    · exact Or.inr ⟨false, .singleEco heco⟩
  | cons m hxy pyz ih =>
    rcases ih with ⟨k, hk, pk⟩ | ⟨bStart, hAlt⟩
    · exact Or.inl ⟨k + 1, Nat.add_lt_add_right hk 1, .cons k hxy pk⟩
    · rcases hxy with hpo | heco
      · cases hAlt with
        | singlePo hpo2 => exact Or.inl ⟨1, by omega, .single (.inl (po_trans hpo hpo2))⟩
        | singleEco heco2 => exact Or.inr ⟨true, .consPo 1 hpo (.singleEco heco2)⟩
        | consPo k hpo2 rest =>
          exact Or.inl ⟨k + 1, by omega, .cons k (.inl (po_trans hpo hpo2)) rest.toPath⟩
        | consEco k heco2 rest =>
          exact Or.inr ⟨true, .consPo (k + 1) hpo (.consEco k heco2 rest)⟩
      · cases hAlt with
        | singlePo hpo2 => exact Or.inr ⟨false, .consEco 1 heco (.singlePo hpo2)⟩
        | singleEco heco2 => exact Or.inl ⟨1, by omega, .single (.inr (eco_trans heco heco2))⟩
        | consPo k hpo2 rest =>
          exact Or.inr ⟨false, .consEco (k + 1) heco (.consPo k hpo2 rest)⟩
        | consEco k heco2 rest =>
          exact Or.inl ⟨k + 1, by omega, .cons k (.inr (eco_trans heco heco2)) rest.toPath⟩

private theorem pairPath_of_altFrom_true {G : Graph} :
    ∀ {n : Nat} {a b : Event}, AltFrom G true a b (2 * n + 2) → Path (PoEcoPair G) a b (n + 1)
  | 0, _, _, h => by
    cases h with
    | consPo _ hpo rest =>
      cases rest with
      | singleEco heco => exact .single ⟨_, hpo, heco⟩
      | consEco _ _ rest2 => exact absurd rest2.pos (Nat.lt_irrefl 0)
  | n + 1, _, _, h => by
    cases h with
    | consPo _ hpo rest =>
      cases rest with
      | consEco _ heco rest2 =>
        exact .cons (n + 1) ⟨_, hpo, heco⟩ (pairPath_of_altFrom_true rest2)

private theorem altCycle_reduce_to_pairPath {G : Graph} (hwf : G.WellFormed) :
    ∀ (n : Nat) (a : Event), Path (G.po ∪ᵣ G.eco) a a n →
      ∃ m x, 1 ≤ m ∧ Path (PoEcoPair G) x x m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a p
    match n, p with
    | 0, p => exact absurd p.pos (Nat.lt_irrefl 0)
    | 1, .single h =>
      rcases h with hpo | heco
      · exact absurd hpo (po_irrefl a)
      · exact absurd heco (eco_irrefl hwf a)
    | 1, .cons _ _ q => exact absurd q.pos (Nat.lt_irrefl 0)
    | n' + 2, p =>
      rcases collapse_to_alt p with ⟨k, hk, pk⟩ | ⟨bStart, hAlt⟩
      · exact ih k hk a pk
      · cases bStart with
        | true =>
          have hpar : (n' + 2) % 2 = 0 ∨ (n' + 2) % 2 = 1 := by omega
          rcases hpar with hev | hodd
          · have hk2 : n' + 2 = 2 * (n' / 2) + 2 := by omega
            rw [hk2] at hAlt
            exact ⟨n' / 2 + 1, a, by omega, pairPath_of_altFrom_true hAlt⟩
          · have hk2 : n' + 2 = 2 * ((n' + 1) / 2) + 1 := by omega
            rw [hk2] at hAlt
            rcases AltFrom.splitLast_of_true_odd hAlt with
              ⟨_, hpoAA⟩ | ⟨m, hmEq, z, hAltZ, hpoZA⟩
            · exact absurd hpoAA (po_irrefl a)
            · cases hAltZ with
              | consPo _ hpoAB rest =>
                exact ih (2 * m + 2) (by omega) z
                  (.cons (2 * m + 1) (.inl (po_trans hpoZA hpoAB)) rest.toPath)
        | false =>
          cases hAlt with
          | consEco _ heco rest =>
            have hpar : (n' + 1) % 2 = 0 ∨ (n' + 1) % 2 = 1 := by omega
            rcases hpar with hev | hodd
            · have hk2 : n' + 1 = 2 * ((n' - 1) / 2) + 2 := by omega
              rw [hk2] at rest
              rcases AltFrom.splitLast_of_true_even rest with ⟨z, hAltZ, hecoZA⟩
              exact ih (2 * ((n' - 1) / 2) + 2) (by omega) z
                (.cons (2 * ((n' - 1) / 2) + 1) (.inr (eco_trans hecoZA heco)) hAltZ.toPath)
            · have hk2 : n' + 1 = 2 * (n' / 2) + 1 := by omega
              rw [hk2] at rest
              exact ⟨n' / 2 + 1, _, by omega,
                pairPath_of_altFrom_true (AltFrom.snocEco rest heco)⟩

private theorem two_thread_pairCycle_reduce {G : Graph} (hc : ConsistentNoNTA G)
    {t1 t2 : Nat} (hTwo : TwoThreadGraph G t1 t2) :
    ∀ (m : Nat) (a : Event), Path (PoEcoPair G) a a m →
      ∃ u₁ v₁ u₂ v₂ : Event,
        u₁.tid = t1 ∧ v₁.tid = t1 ∧
        u₂.tid = t2 ∧ v₂.tid = t2 ∧
        G.poNeLoc u₁ v₁ ∧ G.eco v₁ u₂ ∧ G.poNeLoc u₂ v₂ ∧ G.eco v₂ u₁ := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro a p
    match m, p with
    | _, .single h =>
      rcases h with ⟨b, hpo, heco⟩
      have hsame := eco_sameLoc hc.wf heco
      exact absurd
        (.tail (.single (.inl ⟨hpo, sameLoc_symm hsame⟩)) (.inr heco))
        (coherence_acyclic_poLoc_union_eco hc a)
    | _, .cons mRest h12 pRest =>
      rcases h12 with ⟨v₁, hpo1, heco1⟩
      rename_i u₂
      by_cases htid12 : v₁.tid = u₂.tid
      · have hpoU12 := sameTid_eco_reduction hc hpo1 heco1 htid12
        match pRest with
        | .single h21 =>
          rcases h21 with ⟨v₂, hpo2, heco2⟩
          exact ih 1 (by omega) a (.single ⟨v₂, po_trans hpoU12 hpo2, heco2⟩)
        | .cons mTail h23 pTail =>
          rcases h23 with ⟨v₂, hpo2, heco2⟩
          exact ih (mTail + 1) (by omega) a
            (.cons mTail ⟨v₂, po_trans hpoU12 hpo2, heco2⟩ pTail)
      · match pRest with
        | .single h21 =>
          rcases h21 with ⟨v₂, hpo2, heco2⟩
          by_cases htid21 : v₂.tid = a.tid
          · have hpoU21 := sameTid_eco_reduction hc hpo2 heco2 htid21
            exact ih 1 (by omega) u₂ (.single ⟨v₁, po_trans hpoU21 hpo1, heco1⟩)
          · have hu1NeInit : a.tid ≠ initTid := eco_not_to_init hc.wf heco2
            have hu2NeInit : u₂.tid ≠ initTid := eco_not_to_init hc.wf heco1
            have hu1Tid : a.tid = t1 ∨ a.tid = t2 :=
              (hTwo a hpo1.1).resolve_left hu1NeInit
            have hu2Tid : u₂.tid = t1 ∨ u₂.tid = t2 :=
              (hTwo u₂ hpo2.1).resolve_left hu2NeInit
            have mkPoNeLoc : ∀ {x y z w : Event},
                G.po x y → G.eco y z → G.po z w → G.eco w x → G.poNeLoc x y := by
              intro x y z w hpxy heyz hpzw hewx
              refine ⟨hpxy, Bool.eq_false_iff.mpr fun hSameBool => ?_⟩
              have hzwLoc : z.sameLoc w = true :=
                sameLoc_trans (sameLoc_symm (eco_sameLoc hc.wf heyz))
                  (sameLoc_trans (sameLoc_symm hSameBool) (sameLoc_symm (eco_sameLoc hc.wf hewx)))
              have hcyc : Relation.TransGen (G.poLoc ∪ᵣ G.eco) x x :=
                .tail (.tail (.tail (.single (.inl ⟨hpxy, hSameBool⟩)) (.inr heyz))
                  (.inl ⟨hpzw, hzwLoc⟩)) (.inr hewx)
              exact coherence_acyclic_poLoc_union_eco hc x hcyc
            have hneLoc1 := mkPoNeLoc hpo1 heco1 hpo2 heco2
            have hneLoc2 := mkPoNeLoc hpo2 heco2 hpo1 heco1
            have hv1Eq : v₁.tid = a.tid := hpo1.2.2.1.symm
            have hv2Eq : v₂.tid = u₂.tid := hpo2.2.2.1.symm
            rcases hu1Tid with h11 | h12 <;> rcases hu2Tid with h21' | h22'
            · exact absurd (hv1Eq.trans (h11.trans h21'.symm)) htid12
            · exact ⟨a, v₁, u₂, v₂, h11, hv1Eq.trans h11, h22', hv2Eq.trans h22',
                hneLoc1, heco1, hneLoc2, heco2⟩
            · exact ⟨u₂, v₂, a, v₁, h21', hv2Eq.trans h21', h12, hv1Eq.trans h12,
                hneLoc2, heco2, hneLoc1, heco1⟩
            · exact absurd (hv1Eq.trans (h12.trans h22'.symm)) htid12
        | .cons mTail h23 pTail =>
          have hmTailPos : 0 < mTail := pTail.pos
          rcases h23 with ⟨v₂, hpo2, heco2⟩
          rename_i u₃
          by_cases htid23 : v₂.tid = u₃.tid
          · have hpoU23 := sameTid_eco_reduction hc hpo2 heco2 htid23
            match pTail with
            | .single h31 =>
              rcases h31 with ⟨v₃, hpo3, heco3⟩
              exact ih 2 (by omega) a
                (.cons 1 ⟨v₁, hpo1, heco1⟩ (.single ⟨v₃, po_trans hpoU23 hpo3, heco3⟩))
            | .cons mRest2 h34 pRest2 =>
              rcases h34 with ⟨v₃, hpo3, heco3⟩
              exact ih (mRest2 + 2) (by omega) a
                (.cons (mRest2 + 1) ⟨v₁, hpo1, heco1⟩
                  (.cons mRest2 ⟨v₃, po_trans hpoU23 hpo3, heco3⟩ pRest2))
          · have hv1Eq : v₁.tid = a.tid := hpo1.2.2.1.symm
            have hv2Eq : v₂.tid = u₂.tid := hpo2.2.2.1.symm
            have hu2NeInit : u₂.tid ≠ initTid := eco_not_to_init hc.wf heco1
            have hu3NeInit : u₃.tid ≠ initTid := eco_not_to_init hc.wf heco2
            have hu1NeInit : a.tid ≠ initTid := pairPath_target_ne_init hc.wf pTail
            have hu1Tid : a.tid = t1 ∨ a.tid = t2 := (hTwo a hpo1.1).resolve_left hu1NeInit
            have hu2Tid : u₂.tid = t1 ∨ u₂.tid = t2 := (hTwo u₂ hpo2.1).resolve_left hu2NeInit
            have hu3Mem : u₃ ∈ G.events := (eco_events hc.wf heco2).2
            have hu3Tid : u₃.tid = t1 ∨ u₃.tid = t2 := (hTwo u₃ hu3Mem).resolve_left hu3NeInit
            have hu13Tid : a.tid = u₃.tid := by
              rcases hu1Tid with h1 | h1 <;> rcases hu2Tid with h2 | h2 <;>
                rcases hu3Tid with h3 | h3
              · exact absurd (hv1Eq.trans (h1.trans h2.symm)) htid12
              · exact absurd (hv1Eq.trans (h1.trans h2.symm)) htid12
              · exact h1.trans h3.symm
              · exact absurd (hv2Eq.trans (h2.trans h3.symm)) htid23
              · exact absurd (hv2Eq.trans (h2.trans h3.symm)) htid23
              · exact h1.trans h3.symm
              · exact absurd (hv1Eq.trans (h1.trans h2.symm)) htid12
              · exact absurd (hv1Eq.trans (h1.trans h2.symm)) htid12
            rcases Nat.lt_trichotomy u₃.idx v₁.idx with hlt | heq | hgt
            · have hpo31 : G.po u₃ v₁ := ⟨hu3Mem, hpo1.2.1, hu13Tid.symm.trans hpo1.2.2.1, hlt⟩
              exact ih 2 (by omega) u₃
                (.cons 1 ⟨v₁, hpo31, heco1⟩ (.single ⟨v₂, hpo2, heco2⟩))
            · have hu3EqV1 : u₃ = v₁ :=
                hc.wf.tidIdxUnique u₃ hu3Mem v₁ hpo1.2.1 (hu13Tid.symm.trans hpo1.2.2.1) heq
              exact ih 1 (by omega) u₂
                (.single ⟨v₂, hpo2, eco_trans heco2 (hu3EqV1 ▸ heco1)⟩)
            · have hpo13 : G.po a u₃ := ⟨hpo1.1, hu3Mem, hu13Tid, Nat.lt_trans hpo1.2.2.2 hgt⟩
              match pTail with
              | .single h31 =>
                rcases h31 with ⟨v₃, hpo3, heco3⟩
                exact ih 1 (by omega) a (.single ⟨v₃, po_trans hpo13 hpo3, heco3⟩)
              | .cons mRest2 h34 pRest2 =>
                rcases h34 with ⟨v₃, hpo3, heco3⟩
                exact ih (mRest2 + 1) (by omega) a
                  (.cons mRest2 ⟨v₃, po_trans hpo13 hpo3, heco3⟩ pRest2)

/-- Shasha–Snir critical-cycle reduction (TOPLAS 1988) for RC11: in a two-thread graph
    `t1, t2` satisfying `ConsistentNoNTA`, any cycle in `po ∪ eco` contains a minimal
    4-event alternating cross-location cycle `u₁ —poNeLoc—> v₁ —eco—> u₂ —poNeLoc—> v₂ —eco—> u₁`
    with `u₁, v₁` on `t1` and `u₂, v₂` on `t2`. -/
@[oasis_helper] theorem two_thread_critical_cycle {G : Graph} (hc : ConsistentNoNTA G)
    {t1 t2 : Nat} (hTwo : TwoThreadGraph G t1 t2)
    (hNotAcyc : ¬ Rel.Acyclic (G.po ∪ᵣ G.eco)) :
    ∃ u₁ v₁ u₂ v₂ : Event,
      u₁.tid = t1 ∧ v₁.tid = t1 ∧
      u₂.tid = t2 ∧ v₂.tid = t2 ∧
      G.poNeLoc u₁ v₁ ∧ G.eco v₁ u₂ ∧ G.poNeLoc u₂ v₂ ∧ G.eco v₂ u₁ := by
  have hEx : ∃ a, Relation.TransGen (G.po ∪ᵣ G.eco) a a :=
    Classical.byContradiction fun hAll => hNotAcyc fun a ha => hAll ⟨a, ha⟩
  rcases hEx with ⟨a, ha⟩
  rcases path_of_transGen ha with ⟨n, _, p⟩
  rcases altCycle_reduce_to_pairPath hc.wf n a p with ⟨m, x, _, pm⟩
  exact two_thread_pairCycle_reduce hc hTwo m x pm

end CriticalCycle

/-! ## 4. Main Two-Thread Robustness Theorem (`ConsistentNoNTA → SCConsistent`) -/

section CriticalPairRobustness

/-- There exists a fence `f ∈ G.events` program-ordered strictly between `a` and `b` whose mode
    satisfies `pFence`. -/
def FenceBetween (G : Graph) (a b : Event) (pFence : Mode → Bool) : Prop :=
  ∃ f ∈ G.events, G.po a f ∧ G.po f b ∧ ∃ m, f.lab = .fence m ∧ pFence m = true

/-- All non-initialization accesses to memory location `loc` in `G` carry an atomic mode. -/
def AllAtomicAt (G : Graph) (loc : Nat) : Prop :=
  ∀ e ∈ G.events, e.tid ≠ initTid → e.lab.loc? = some loc → e.lab.isAtomic = true

/-- Critical-pair fence discipline across two threads `t1, t2` matching the six canonical
    two-thread RC11 shapes (`SB`, `2+2W`, `R`, `MP`, `S`, and `LB`).
    Each `MP`, `S`, and `LB` pair may be closed either by a full SC fence (`F_sc`) on both
    threads, or by release/acquire (respectively `acqRel`) fences when the synchronized
    reads-from location(s) are atomic (`AllAtomicAt`). -/
structure CriticalPairsFenced (G : Graph) (t1 t2 : Nat) : Prop where
  sb :
    ∀ u₁ v₁ u₂ v₂ : Event,
      u₁.tid ≠ initTid → u₂.tid ≠ initTid →
      (u₁.tid = t1 ∨ u₁.tid = t2) → (u₂.tid = t1 ∨ u₂.tid = t2) → u₁.tid ≠ u₂.tid →
      G.poNeLoc u₁ v₁ → G.poNeLoc u₂ v₂ →
      v₁.sameLoc u₂ = true → v₂.sameLoc u₁ = true →
      u₁.lab.isWrite = true → v₁.lab.isRead = true →
      u₂.lab.isWrite = true → v₂.lab.isRead = true →
      FenceBetween G u₁ v₁ Mode.isSc ∧ FenceBetween G u₂ v₂ Mode.isSc
  ww2 :
    ∀ u₁ v₁ u₂ v₂ : Event,
      u₁.tid ≠ initTid → u₂.tid ≠ initTid →
      (u₁.tid = t1 ∨ u₁.tid = t2) → (u₂.tid = t1 ∨ u₂.tid = t2) → u₁.tid ≠ u₂.tid →
      G.poNeLoc u₁ v₁ → G.poNeLoc u₂ v₂ →
      v₁.sameLoc u₂ = true → v₂.sameLoc u₁ = true →
      u₁.lab.isWrite = true → v₁.lab.isWrite = true →
      u₂.lab.isWrite = true → v₂.lab.isWrite = true →
      FenceBetween G u₁ v₁ Mode.isSc ∧ FenceBetween G u₂ v₂ Mode.isSc
  r :
    ∀ u₁ v₁ u₂ v₂ : Event,
      u₁.tid ≠ initTid → u₂.tid ≠ initTid →
      (u₁.tid = t1 ∨ u₁.tid = t2) → (u₂.tid = t1 ∨ u₂.tid = t2) → u₁.tid ≠ u₂.tid →
      G.poNeLoc u₁ v₁ → G.poNeLoc u₂ v₂ →
      v₁.sameLoc u₂ = true → v₂.sameLoc u₁ = true →
      u₁.lab.isWrite = true → v₁.lab.isWrite = true →
      u₂.lab.isWrite = true → v₂.lab.isRead = true →
      FenceBetween G u₁ v₁ Mode.isSc ∧ FenceBetween G u₂ v₂ Mode.isSc
  mp :
    ∀ u₁ v₁ u₂ v₂ : Event,
      u₁.tid ≠ initTid → u₂.tid ≠ initTid →
      (u₁.tid = t1 ∨ u₁.tid = t2) → (u₂.tid = t1 ∨ u₂.tid = t2) → u₁.tid ≠ u₂.tid →
      G.poNeLoc u₁ v₁ → G.poNeLoc u₂ v₂ →
      v₁.sameLoc u₂ = true → v₂.sameLoc u₁ = true →
      u₁.lab.isWrite = true → v₁.lab.isWrite = true →
      u₂.lab.isRead = true → v₂.lab.isRead = true →
      (FenceBetween G u₁ v₁ Mode.isSc ∧ FenceBetween G u₂ v₂ Mode.isSc) ∨
      ((∃ l, v₁.lab.loc? = some l ∧ AllAtomicAt G l) ∧
        FenceBetween G u₁ v₁ Mode.isRel ∧ FenceBetween G u₂ v₂ Mode.isAcq)
  s :
    ∀ u₁ v₁ u₂ v₂ : Event,
      u₁.tid ≠ initTid → u₂.tid ≠ initTid →
      (u₁.tid = t1 ∨ u₁.tid = t2) → (u₂.tid = t1 ∨ u₂.tid = t2) → u₁.tid ≠ u₂.tid →
      G.poNeLoc u₁ v₁ → G.poNeLoc u₂ v₂ →
      v₁.sameLoc u₂ = true → v₂.sameLoc u₁ = true →
      u₁.lab.isWrite = true → v₁.lab.isWrite = true →
      u₂.lab.isRead = true → v₂.lab.isWrite = true →
      (FenceBetween G u₁ v₁ Mode.isSc ∧ FenceBetween G u₂ v₂ Mode.isSc) ∨
      ((∃ l, v₁.lab.loc? = some l ∧ AllAtomicAt G l) ∧
        FenceBetween G u₁ v₁ Mode.isRel ∧ FenceBetween G u₂ v₂ Mode.isAcq)
  lb :
    ∀ u₁ v₁ u₂ v₂ : Event,
      u₁.tid ≠ initTid → u₂.tid ≠ initTid →
      (u₁.tid = t1 ∨ u₁.tid = t2) → (u₂.tid = t1 ∨ u₂.tid = t2) → u₁.tid ≠ u₂.tid →
      G.poNeLoc u₁ v₁ → G.poNeLoc u₂ v₂ →
      v₁.sameLoc u₂ = true → v₂.sameLoc u₁ = true →
      u₁.lab.isRead = true → v₁.lab.isWrite = true →
      u₂.lab.isRead = true → v₂.lab.isWrite = true →
      (FenceBetween G u₁ v₁ Mode.isSc ∧ FenceBetween G u₂ v₂ Mode.isSc) ∨
      ((∃ lx, v₁.lab.loc? = some lx ∧ AllAtomicAt G lx) ∧
       (∃ ly, u₁.lab.loc? = some ly ∧ AllAtomicAt G ly) ∧
        FenceBetween G u₁ v₁ Mode.isAcqRel ∧ FenceBetween G u₂ v₂ Mode.isAcqRel)

private def DirectSameThreadRF (G : Graph) (v u : Event) : Prop :=
  v.lab.isWrite = true ∧ u.lab.isRead = true ∧ G.eco v u ∧
  ∃ w' ∈ G.events, w'.tid = v.tid ∧ (v = w' ∨ G.poLoc v w') ∧
    w'.lab.isWrite = true ∧ G.rf w' u

private def DirectEdge (G : Graph) (v u : Event) : Prop :=
  G.mo v u ∨ G.fr v u ∨ DirectSameThreadRF G v u

private theorem DirectEdge.toEco {G : Graph} {v u : Event} (h : DirectEdge G v u) : G.eco v u := by
  rcases h with hMo | hFr | ⟨_, _, heco, _⟩
  · exact .single (.inl (.inr hMo))
  · exact .single (.inr hFr)
  · exact heco

private theorem normalize_eco_between_poNeLoc {G : Graph} (hc : ConsistentNoNTA G)
    {tA tB : Nat} (hTwo : TwoThreadGraph G tA tB)
    {uA vA uB vB : Event}
    (hvATid : vA.tid = tA) (huBTid : uB.tid = tB)
    (hpoA : G.poNeLoc uA vA) (heco : G.eco vA uB) (hpoB : G.poNeLoc uB vB) :
    ∃ vA' uB',
      vA'.tid = tA ∧ uB'.tid = tB ∧
      G.poNeLoc uA vA' ∧ G.poNeLoc uB' vB ∧
      vA'.sameLoc uB' = true ∧
      DirectEdge G vA' uB' := by
  have hwf := hc.wf
  have ecoOfFr : ∀ {r w}, G.fr r w → G.eco r w := fun h => .single (.inr h)
  have ecoOfMo : ∀ {x y}, G.mo x y → G.eco x y := fun h => .single (.inl (.inr h))
  have ecoOfRf : ∀ {x y}, G.rf x y → G.eco x y := fun h => .single (.inl (.inl h))
  rcases eco_normal_form hwf heco with hMo | hFr | hRf | ⟨w, hMo, hRf⟩ | ⟨w, hFr, hRf⟩
  · exact ⟨vA, uB, hvATid, huBTid, hpoA, hpoB, (hwf.moTypes _ _ hMo).2.2, Or.inl hMo⟩
  · exact ⟨vA, uB, hvATid, huBTid, hpoA, hpoB, (fr_types hwf hFr).2.2, Or.inr (Or.inl hFr)⟩
  · have hTy := hwf.rfTypes vA uB hRf
    exact ⟨vA, uB, hvATid, huBTid, hpoA, hpoB, hTy.2.2.1,
      Or.inr (Or.inr ⟨hTy.1, hTy.2.1, heco, vA, hpoA.1.2.1, rfl, Or.inl rfl, hTy.1, hRf⟩)⟩
  · have hwMem := (hwf.rfEvents w uB hRf).1
    have hMoTy := hwf.moTypes vA w hMo
    have hRfTy := hwf.rfTypes w uB hRf
    have hwNeInit : w.tid ≠ initTid := mo_not_to_init hwf hMo
    rcases (hTwo w hwMem).resolve_left hwNeInit with hwA | hwB
    · have hne : vA ≠ w := fun hEq => hwf.moIrrefl w (hEq ▸ hMo)
      have hpoLoc : G.poLoc vA w := by
        rcases po_or_po_of_sameTid_ne hwf hpoA.1.2.1 hwMem (hvATid.trans hwA.symm) hne with
            hvw | hwv
        · exact ⟨hvw, hMoTy.2.2⟩
        · exact absurd (.tail (.single (.inl ⟨hwv, sameLoc_symm hMoTy.2.2⟩))
            (.inr (ecoOfMo hMo))) (coherence_acyclic_poLoc_union_eco hc w)
      exact ⟨vA, uB, hvATid, huBTid, hpoA, hpoB, eco_sameLoc hwf heco,
        Or.inr (Or.inr ⟨hMoTy.1, hRfTy.2.1, heco, w, hwMem, hwA.trans hvATid.symm,
          Or.inr hpoLoc, hMoTy.2.1, hRf⟩)⟩
    · have hne : w ≠ uB := fun hEq =>
        w.lab.not_isRead_and_isWrite ⟨hEq ▸ hRfTy.2.1, hRfTy.1⟩
      have hpoLoc : G.poLoc w uB := by
        rcases po_or_po_of_sameTid_ne hwf hwMem hpoB.1.1 (hwB.trans huBTid.symm) hne with
            hwu | huw
        · exact ⟨hwu, hRfTy.2.2.1⟩
        · exact absurd (.tail (.single (.inl ⟨huw, sameLoc_symm hRfTy.2.2.1⟩))
            (.inr (ecoOfRf hRf))) (coherence_acyclic_poLoc_union_eco hc uB)
      exact ⟨vA, w, hvATid, hwB, hpoA, poNeLoc_of_poLoc_poNeLoc hpoLoc hpoB,
        hMoTy.2.2, Or.inl hMo⟩
  · have hwMem := (hwf.rfEvents w uB hRf).1
    have hFrTy := fr_types hwf hFr
    have hRfTy := hwf.rfTypes w uB hRf
    have hwNeInit : w.tid ≠ initTid := fr_not_to_init hwf hFr
    rcases (hTwo w hwMem).resolve_left hwNeInit with hwA | hwB
    · have hne : vA ≠ w := fun hEq =>
        w.lab.not_isRead_and_isWrite ⟨hEq ▸ hFrTy.1, hFrTy.2.1⟩
      have hpoLoc : G.poLoc vA w := by
        rcases po_or_po_of_sameTid_ne hwf hpoA.1.2.1 hwMem (hvATid.trans hwA.symm) hne with
            hvw | hwv
        · exact ⟨hvw, hFrTy.2.2⟩
        · exact absurd (.tail (.single (.inl ⟨hwv, sameLoc_symm hFrTy.2.2⟩))
            (.inr (ecoOfFr hFr))) (coherence_acyclic_poLoc_union_eco hc w)
      exact ⟨w, uB, hwA, huBTid, poNeLoc_of_poNeLoc_poLoc hpoA hpoLoc, hpoB,
        hRfTy.2.2.1, Or.inr (Or.inr ⟨hFrTy.2.1, hRfTy.2.1, ecoOfRf hRf,
          w, hwMem, rfl, Or.inl rfl, hFrTy.2.1, hRf⟩)⟩
    · have hne : w ≠ uB := fun hEq =>
        w.lab.not_isRead_and_isWrite ⟨hEq ▸ hRfTy.2.1, hRfTy.1⟩
      have hpoLoc : G.poLoc w uB := by
        rcases po_or_po_of_sameTid_ne hwf hwMem hpoB.1.1 (hwB.trans huBTid.symm) hne with
            hwu | huw
        · exact ⟨hwu, hRfTy.2.2.1⟩
        · exact absurd (.tail (.single (.inl ⟨huw, sameLoc_symm hRfTy.2.2.1⟩))
            (.inr (ecoOfRf hRf))) (coherence_acyclic_poLoc_union_eco hc uB)
      exact ⟨vA, w, hvATid, hwB, hpoA, poNeLoc_of_poLoc_poNeLoc hpoLoc hpoB,
        hFrTy.2.2, Or.inr (Or.inl hFr)⟩

private theorem contra_of_psc_F {G : Graph} (hc : ConsistentNoNTA G)
    {u₁ v₁ u₂ v₂ : Event}
    (hf1 : FenceBetween G u₁ v₁ Mode.isSc) (heco1 : G.eco v₁ u₂)
    (hf2 : FenceBetween G u₂ v₂ Mode.isSc) (heco2 : G.eco v₂ u₁) : False := by
  rcases hf1 with ⟨f₁, hf1Mem, hu1f, hf1v, m₁, hf1Lab, hm1⟩
  rcases hf2 with ⟨f₂, hf2Mem, hu2f, hf2v, m₂, hf2Lab, hm2⟩
  have hf1Sc : f₁.lab.isScFence = true := by
    simp [hf1Lab, Label.isScFence, Label.isFence, Label.isSc, Label.mode, hm1]
  have hf2Sc : f₂.lab.isScFence = true := by
    simp [hf2Lab, Label.isScFence, Label.isFence, Label.isSc, Label.mode, hm2]
  have hp12 : G.psc_F f₁ f₂ :=
    ⟨hf1Mem, hf1Sc, hf2Mem, hf2Sc, Or.inr ⟨v₁, .single (.inl hf1v), u₂, heco1, .single (.inl hu2f)⟩⟩
  have hp21 : G.psc_F f₂ f₁ :=
    ⟨hf2Mem, hf2Sc, hf1Mem, hf1Sc, Or.inr ⟨v₂, .single (.inl hf2v), u₁, heco2, .single (.inl hu1f)⟩⟩
  exact hc.sc f₁ (.tail (.single (.inr hp12)) (.inr hp21))

private theorem sw_of_fence_sameThreadRF {G : Graph} (hwf : G.WellFormed)
    {f₁ v u f₂ : Event}
    (hf1Mem : f₁ ∈ G.events) {m₁ : Mode} (hf1Lab : f₁.lab = .fence m₁) (hm1 : m₁.isRel = true)
    (hpo1 : G.po f₁ v)
    (hRF : DirectSameThreadRF G v u)
    {l : Nat} (hvLoc : v.lab.loc? = some l) (hAt : AllAtomicAt G l)
    (hvNeInit : v.tid ≠ initTid) (huNeInit : u.tid ≠ initTid)
    (hf2Mem : f₂ ∈ G.events) {m₂ : Mode} (hf2Lab : f₂.lab = .fence m₂) (hm2 : m₂.isAcq = true)
    (hpo2 : G.po u f₂) :
    G.sw f₁ f₂ := by
  rcases hRF with ⟨hvW, huR, _, w', hw'Mem, hw'Tid, hvw', hw'W, hrf⟩
  have hAtV : v.lab.isAtomic = true := hAt v hpo1.2.1 hvNeInit hvLoc
  have hvAtW : v.lab.isAtomicWrite = true := by simp [Label.isAtomicWrite, hvW, hAtV]
  have hw'Loc : w'.lab.loc? = some l := by
    rcases hvw' with rfl | hpoLoc
    · exact hvLoc
    · rcases sameLoc_iff_loc.mp hpoLoc.2 with ⟨l', hl1, hl2⟩
      have heq : l = l' := Option.some.inj (hvLoc.symm.trans hl1)
      exact heq ▸ hl2
  have hw'AtW : w'.lab.isAtomicWrite = true := by
    have ha := hAt w' hw'Mem (hw'Tid.symm ▸ hvNeInit) hw'Loc
    simp [Label.isAtomicWrite, hw'W, ha]
  have huLoc : u.lab.loc? = some l := by
    rcases sameLoc_iff_loc.mp (hwf.rfTypes w' u hrf).2.2.1 with ⟨l', hl1, hl2⟩
    have heq : l = l' := Option.some.inj (hw'Loc.symm.trans hl1)
    exact heq ▸ hl2
  have huAtR : u.lab.isAtomicRead = true := by
    have ha := hAt u hpo2.1 huNeInit huLoc
    simp [Label.isAtomicRead, huR, ha]
  have hf1Rel : f₁.lab.isRel = true := by simp [hf1Lab, Label.isRel, Label.mode, hm1]
  have hf2Acq : f₂.lab.isAcq = true := by simp [hf2Lab, Label.isAcq, Label.mode, hm2]
  have hrs : G.rs v w' := by
    refine ⟨hpo1.2.1, hvAtW, w', hw'Mem, hw'AtW, ?_, Or.inl rfl⟩
    rcases hvw' with rfl | hpoLoc
    · exact Or.inl rfl
    · exact Or.inr hpoLoc
  refine ⟨hf1Mem, hf2Mem, hf1Rel, hf2Acq, v, hpo1.2.1, Or.inr ⟨?_, hpo1⟩,
    w', hw'Mem, hrs, u, hpo2.1, huAtR, hrf, Or.inr ⟨?_, hpo2⟩⟩
  · simp [hf1Lab, Label.isFence]
  · simp [hf2Lab, Label.isFence]

/-- Two-thread RC11 robustness theorem: in any two-thread execution graph `G` satisfying
    `ConsistentNoNTA`, if every critical pair across the two threads matching `SB`, `2+2W`,
    `R`, `MP`, `S`, or `LB` carries its required fences, then `G` is sequentially consistent
    (`SCConsistent G`). -/
@[oasis_helper] theorem two_thread_robust_of_critical_pairs {G : Graph} (t1 t2 : Nat)
    (hTwo : TwoThreadGraph G t1 t2)
    (hCrit : CriticalPairsFenced G t1 t2)
    (hc : ConsistentNoNTA G) : SCConsistent G := by
  by_cases hEq : t1 = t2
  · subst hEq
    exact one_thread_robust t1 (fun e he => by
      rcases hTwo e he with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr h1
      · exact Or.inr h2) hc
  · refine scConsistent_of_acyclic_po_union_eco hc ?_
    intro a hCyc
    have hNotAcyc : ¬ Rel.Acyclic (G.po ∪ᵣ G.eco) := fun ha => ha a hCyc
    rcases two_thread_critical_cycle hc hTwo hNotAcyc with
      ⟨u₁, v₁, u₂, v₂, hu1T, hv1T, hu2T, hv2T, hpo1, heco1, hpo2, heco2⟩
    rcases normalize_eco_between_poNeLoc hc hTwo hv1T hu2T hpo1 heco1 hpo2 with
      ⟨v₁', u₂', hv1'T, hu2'T, hpo1', hpo2', hsame12, hde1⟩
    rcases normalize_eco_between_poNeLoc hc (fun e he => by
        rcases hTwo e he with h0 | h1 | h2
        · exact Or.inl h0
        · exact Or.inr (Or.inr h1)
        · exact Or.inr (Or.inl h2)) hv2T hu1T hpo2' heco2 hpo1' with
      ⟨v₂', u₁', hv2'T, hu1'T, hpo2'', hpo1'', hsame21, hde2⟩
    have htid12 : u₁'.tid ≠ u₂'.tid := by rw [hu1'T, hu2'T]; exact hEq
    have htid21 : u₂'.tid ≠ u₁'.tid := Ne.symm htid12
    have hu1NeInit : u₁'.tid ≠ initTid := eco_not_to_init hc.wf (DirectEdge.toEco hde2)
    have hu2NeInit : u₂'.tid ≠ initTid := eco_not_to_init hc.wf (DirectEdge.toEco hde1)
    have hv1NeInit : v₁'.tid ≠ initTid := by rw [← hpo1''.1.2.2.1]; exact hu1NeInit
    have hv2NeInit : v₂'.tid ≠ initTid := by rw [← hpo2''.1.2.2.1]; exact hu2NeInit
    have closeProducerConsumer :
        ∀ {pU pV cU cV : Event},
          pV.tid ≠ initTid → cU.tid ≠ initTid →
          G.poNeLoc pU pV → G.poNeLoc cU cV →
          DirectSameThreadRF G pV cU → G.eco cV pU →
          ((FenceBetween G pU pV Mode.isSc ∧ FenceBetween G cU cV Mode.isSc) ∨
           ((∃ l, pV.lab.loc? = some l ∧ AllAtomicAt G l) ∧
             FenceBetween G pU pV Mode.isRel ∧ FenceBetween G cU cV Mode.isAcq)) →
          False := by
      intro pU pV cU cV hpNe hcNe _ _ hRF hecoBack hRule
      rcases hRule with ⟨hfP, hfC⟩ | ⟨⟨l, hpLoc, hAt⟩, hfP, hfC⟩
      · exact contra_of_psc_F hc hfP hRF.2.2.1 hfC hecoBack
      · rcases hfP with ⟨f₁, hf1Mem, hpuf1, hf1pv, m₁, hf1Lab, hm1⟩
        rcases hfC with ⟨f₂, hf2Mem, hcuf2, hf2cv, m₂, hf2Lab, hm2⟩
        have hsw := sw_of_fence_sameThreadRF hc.wf hf1Mem hf1Lab hm1 hf1pv hRF
          hpLoc hAt hpNe hcNe hf2Mem hf2Lab hm2 hcuf2
        have hhb : G.hb pU cV :=
          .tail (.tail (.single (.inl hpuf1)) (.inr hsw)) (.inl hf2cv)
        exact hc.coherence pU ⟨cV, hhb, Or.inr hecoBack⟩
    have heco1' : G.eco v₁' u₂' := DirectEdge.toEco hde1
    have heco2' : G.eco v₂' u₁' := DirectEdge.toEco hde2
    rcases hde1 with hMo1 | hFr1 | hRf1 <;> rcases hde2 with hMo2 | hFr2 | hRf2
    · have ht1 := hc.wf.moTypes _ _ hMo1
      have ht2 := hc.wf.moTypes _ _ hMo2
      rcases hCrit.ww2 u₁' v₁' u₂' v₂' hu1NeInit hu2NeInit (Or.inl hu1'T) (Or.inr hu2'T) htid12
          hpo1'' hpo2'' hsame12 hsame21 ht2.2.1 ht1.1 ht1.2.1 ht2.1 with ⟨hf1, hf2⟩
      exact contra_of_psc_F hc hf1 heco1' hf2 heco2'
    · have ht1 := hc.wf.moTypes _ _ hMo1
      have ht2 := fr_types hc.wf hFr2
      rcases hCrit.r u₁' v₁' u₂' v₂' hu1NeInit hu2NeInit (Or.inl hu1'T) (Or.inr hu2'T) htid12
          hpo1'' hpo2'' hsame12 hsame21 ht2.2.1 ht1.1 ht1.2.1 ht2.1 with ⟨hf1, hf2⟩
      exact contra_of_psc_F hc hf1 heco1' hf2 heco2'
    · have ht1 := hc.wf.moTypes _ _ hMo1
      exact closeProducerConsumer hv2NeInit hu1NeInit hpo2'' hpo1'' hRf2 heco1'
        (hCrit.s u₂' v₂' u₁' v₁' hu2NeInit hu1NeInit (Or.inr hu2'T) (Or.inl hu1'T) htid21
          hpo2'' hpo1'' hsame21 hsame12 ht1.2.1 hRf2.1 hRf2.2.1 ht1.1)
    · have ht1 := fr_types hc.wf hFr1
      have ht2 := hc.wf.moTypes _ _ hMo2
      rcases hCrit.r u₂' v₂' u₁' v₁' hu2NeInit hu1NeInit (Or.inr hu2'T) (Or.inl hu1'T) htid21
          hpo2'' hpo1'' hsame21 hsame12 ht1.2.1 ht2.1 ht2.2.1 ht1.1 with ⟨hf2, hf1⟩
      exact contra_of_psc_F hc hf1 heco1' hf2 heco2'
    · have ht1 := fr_types hc.wf hFr1
      have ht2 := fr_types hc.wf hFr2
      rcases hCrit.sb u₁' v₁' u₂' v₂' hu1NeInit hu2NeInit (Or.inl hu1'T) (Or.inr hu2'T) htid12
          hpo1'' hpo2'' hsame12 hsame21 ht2.2.1 ht1.1 ht1.2.1 ht2.1 with ⟨hf1, hf2⟩
      exact contra_of_psc_F hc hf1 heco1' hf2 heco2'
    · have ht1 := fr_types hc.wf hFr1
      exact closeProducerConsumer hv2NeInit hu1NeInit hpo2'' hpo1'' hRf2 heco1'
        (hCrit.mp u₂' v₂' u₁' v₁' hu2NeInit hu1NeInit (Or.inr hu2'T) (Or.inl hu1'T) htid21
          hpo2'' hpo1'' hsame21 hsame12 ht1.2.1 hRf2.1 hRf2.2.1 ht1.1)
    · have ht2 := hc.wf.moTypes _ _ hMo2
      exact closeProducerConsumer hv1NeInit hu2NeInit hpo1'' hpo2'' hRf1 heco2'
        (hCrit.s u₁' v₁' u₂' v₂' hu1NeInit hu2NeInit (Or.inl hu1'T) (Or.inr hu2'T) htid12
          hpo1'' hpo2'' hsame12 hsame21 ht2.2.1 hRf1.1 hRf1.2.1 ht2.1)
    · have ht2 := fr_types hc.wf hFr2
      exact closeProducerConsumer hv1NeInit hu2NeInit hpo1'' hpo2'' hRf1 heco2'
        (hCrit.mp u₁' v₁' u₂' v₂' hu1NeInit hu2NeInit (Or.inl hu1'T) (Or.inr hu2'T) htid12
          hpo1'' hpo2'' hsame12 hsame21 ht2.2.1 hRf1.1 hRf1.2.1 ht2.1)
    · rcases hCrit.lb u₁' v₁' u₂' v₂' hu1NeInit hu2NeInit (Or.inl hu1'T) (Or.inr hu2'T) htid12
          hpo1'' hpo2'' hsame12 hsame21 hRf2.2.1 hRf1.1 hRf1.2.1 hRf2.1 with
          ⟨hf1, hf2⟩ | ⟨⟨lx, hv1Loc, hAtX⟩, ⟨ly, hu1Loc, hAtY⟩, hf1, hf2⟩
      · exact contra_of_psc_F hc hf1 heco1' hf2 heco2'
      · rcases hf1 with ⟨f₁, hf1Mem, hu1f, hf1v, m₁, hf1Lab, hm1⟩
        rcases hf2 with ⟨f₂, hf2Mem, hu2f, hf2v, m₂, hf2Lab, hm2⟩
        have hsw12 := sw_of_fence_sameThreadRF hc.wf hf1Mem hf1Lab (Mode.isRel_of_isAcqRel hm1)
          hf1v hRf1 hv1Loc hAtX hv1NeInit hu2NeInit hf2Mem hf2Lab (Mode.isAcq_of_isAcqRel hm2) hu2f
        have hvyLoc : v₂'.lab.loc? = some ly := by
          rcases sameLoc_iff_loc.mp hsame21 with ⟨l', hl1, hl2⟩
          have heq : ly = l' := Option.some.inj (hu1Loc.symm.trans hl2)
          exact heq ▸ hl1
        have hsw21 := sw_of_fence_sameThreadRF hc.wf hf2Mem hf2Lab (Mode.isRel_of_isAcqRel hm2)
          hf2v hRf2 hvyLoc hAtY hv2NeInit hu1NeInit hf1Mem hf1Lab (Mode.isAcq_of_isAcqRel hm1) hu1f
        have hhbSelf : G.hb f₁ f₁ := .tail (.single (.inr hsw12)) (.inr hsw21)
        exact hc.coherence f₁ ⟨f₁, hhbSelf, Or.inl rfl⟩

end CriticalPairRobustness

/-! ## 5. Trace-Level Corollaries Over `G.thread tid` -/

section TraceCorollaries

/-- Cross-location trace fence separation: every pair `(i < j)` on trace `tr` where `tr[i]`
    satisfies `pA`, `tr[j]` satisfies `pB`, and `tr[i].sameLoc tr[j] = false` contains an
    intervening fence `tr[k]` (`i < k < j`) satisfying `pFence`. -/
def TraceNeLocSeparated (pA pB : Label → Bool) (pFence : Mode → Bool)
    (tr : List Label) : Prop :=
  ∀ (i j : Nat) (hi : i < tr.length) (hj : j < tr.length),
    i < j → tr[i].sameLoc tr[j] = false → pA tr[i] = true → pB tr[j] = true →
    ∃ (k : Nat) (hk : k < tr.length),
      i < k ∧ k < j ∧ ∃ m, tr[k] = .fence m ∧ pFence m = true

/-- Unconditional trace fence separation (matching `PairsSeparatedByFence`). -/
def TracePairsSeparated (pA pB : Label → Bool) (pFence : Mode → Bool)
    (tr : List Label) : Prop :=
  ∀ (i j : Nat) (hi : i < tr.length) (hj : j < tr.length),
    i < j → pA tr[i] = true → pB tr[j] = true →
    ∃ (k : Nat) (hk : k < tr.length),
      i < k ∧ k < j ∧ ∃ m, tr[k] = .fence m ∧ pFence m = true

@[oasis_helper] theorem TraceNeLocSeparated.of_tracePairsSeparated {pA pB : Label → Bool}
    {pFence : Mode → Bool} {tr : List Label}
    (h : TracePairsSeparated pA pB pFence tr) :
    TraceNeLocSeparated pA pB pFence tr :=
  fun i j hi hj hij _ hpA hpB => h i j hi hj hij hpA hpB

/-- Executable boolean checker for `TraceNeLocSeparated`. -/
def checkTraceNeLocSeparated (pA pB : Label → Bool) (pFence : Mode → Bool)
    (tr : List Label) : Bool :=
  (List.range tr.length).all fun i =>
    (List.range tr.length).all fun j =>
      if _ : i < j then
        match tr[i]?, tr[j]? with
        | some a, some b =>
          if a.sameLoc b == false && pA a && pB b then
            (List.range tr.length).any fun k =>
              decide (i < k ∧ k < j) &&
              match tr[k]? with
              | some (.fence m) => pFence m
              | _ => false
          else true
        | _, _ => true
      else true

@[oasis_helper] theorem traceNeLocSeparated_iff_check {pA pB : Label → Bool} {pFence : Mode → Bool}
    {tr : List Label} :
    TraceNeLocSeparated pA pB pFence tr ↔
      checkTraceNeLocSeparated pA pB pFence tr = true := by
  constructor
  · intro h
    simp only [checkTraceNeLocSeparated, List.all_eq_true, List.mem_range]
    intro i hi j hj
    split
    · rename_i hij
      simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj]
      split
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases h i j hi hj hij hcond.1.1 hcond.1.2 hcond.2 with ⟨k, hk, hik, hkj, m, hfk, hpm⟩
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨k, hk, ⟨hik, hkj⟩, by simp [List.getElem?_eq_getElem hk, hfk, hpm]⟩
      · rfl
    · rfl
  · intro hc i j hi hj hij hSame hpA hpB
    simp only [checkTraceNeLocSeparated, List.all_eq_true, List.mem_range] at hc
    have hcell := hc i hi j hj
    simp only [hij, ↓reduceDIte, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      hSame, hpA, hpB, beq_self_eq_true, Bool.and_self, ↓reduceIte,
      List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hcell
    rcases hcell with ⟨k, hk, ⟨hik, hkj⟩, hfk⟩
    rw [List.getElem?_eq_getElem hk] at hfk
    cases hlab : tr[k] with
    | read _ _ _ | write _ _ _ => simp [hlab] at hfk
    | fence m => exact ⟨k, hk, hik, hkj, m, hlab, by simpa [hlab] using hfk⟩

instance instDecidableTraceNeLocSeparated (pA pB : Label → Bool) (pFence : Mode → Bool)
    (tr : List Label) : Decidable (TraceNeLocSeparated pA pB pFence tr) :=
  decidable_of_iff (checkTraceNeLocSeparated pA pB pFence tr = true)
    (by exact traceNeLocSeparated_iff_check.symm)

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
  | cons _ _ ih => simp [sortEventsByIdx, mem_insertEventByIdx, ih]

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
  | cons _ _ ih => exact pairwise_insertEventByIdx ih

private theorem idx_le_of_pairwise_lt {es : List Event}
    (hp : es.Pairwise (fun a b => a.idx ≤ b.idx))
    {i j : Nat} (hi : i < es.length) (hj : j < es.length) (hij : i < j) :
    es[i].idx ≤ es[j].idx :=
  (List.pairwise_iff_getElem.mp hp) i j hi hj hij

@[oasis_helper] theorem fenceBetween_of_traceNeLocSeparated {G : Graph} (hwf : G.WellFormed) {tid : Nat}
    {pA pB : Label → Bool} {pFence : Mode → Bool}
    (hSep : TraceNeLocSeparated pA pB pFence (G.thread tid))
    {a b : Event} (haTid : a.tid = tid) (hbTid : b.tid = tid)
    (hpo : G.poNeLoc a b) (hpA : pA a.lab = true) (hpB : pB b.lab = true)
    (hNoFenceA : ∀ m, pA (.fence m) = false)
    (hNoFenceB : ∀ m, pB (.fence m) = false) :
    FenceBetween G a b pFence := by
  have haMem : a ∈ G.threadEvents tid := by
    rw [Graph.threadEvents, mem_sortEventsByIdx, List.mem_filter]
    exact ⟨hpo.1.1, beq_iff_eq.mpr haTid⟩
  have hbMem : b ∈ G.threadEvents tid := by
    rw [Graph.threadEvents, mem_sortEventsByIdx, List.mem_filter]
    exact ⟨hpo.1.2.1, beq_iff_eq.mpr hbTid⟩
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
      exact Nat.lt_irrefl b.idx hpo.1.2.2.2
    · exfalso
      have hle := idx_le_of_pairwise_lt hPw hj hi hgt
      rw [hbj, hai] at hle
      exact Nat.not_lt_of_ge hle hpo.1.2.2.2
  have hiMap : i < (G.thread tid).length := by simpa [Graph.thread] using hi
  have hjMap : j < (G.thread tid).length := by simpa [Graph.thread] using hj
  have hSameI : (G.thread tid)[i].sameLoc (G.thread tid)[j] = false := by
    simpa [Graph.thread, Event.sameLoc, hai, hbj] using hpo.2
  have hpAi : pA (G.thread tid)[i] = true := by simpa [Graph.thread, hai] using hpA
  have hpBj : pB (G.thread tid)[j] = true := by simpa [Graph.thread, hbj] using hpB
  rcases hSep i j hiMap hjMap hij hSameI hpAi hpBj with ⟨k, hkMap, hik, hkj, m, hfk, hpF⟩
  have hk : k < (G.threadEvents tid).length := by simpa [Graph.thread] using hkMap
  let f := (G.threadEvents tid)[k]
  have hfListMem : f ∈ G.threadEvents tid := List.getElem_mem hk
  have hfFilter : f ∈ G.events.filter (fun e => e.tid == tid) :=
    (mem_sortEventsByIdx f _).mp hfListMem
  rcases List.mem_filter.mp hfFilter with ⟨hfEv, hfTidB⟩
  have hfTid : f.tid = tid := beq_iff_eq.mp hfTidB
  have hfLab : f.lab = .fence m := by simpa [Graph.thread, f] using hfk
  have hleAF : a.idx ≤ f.idx := by
    have := idx_le_of_pairwise_lt hPw hi hk hik
    simpa [hai, f] using this
  have hleFB : f.idx ≤ b.idx := by
    have := idx_le_of_pairwise_lt hPw hk hj hkj
    simpa [hbj, f] using this
  have hltAF : a.idx < f.idx := by
    rcases Nat.eq_or_lt_of_le hleAF with heq | hlt
    · exfalso
      have heqEv : a = f := hwf.tidIdxUnique a hpo.1.1 f hfEv (haTid.trans hfTid.symm) heq
      rw [heqEv, hfLab, hNoFenceA m] at hpA
      cases hpA
    · exact hlt
  have hltFB : f.idx < b.idx := by
    rcases Nat.eq_or_lt_of_le hleFB with heq | hlt
    · exfalso
      have heqEv : f = b := hwf.tidIdxUnique f hfEv b hpo.1.2.1 (hfTid.trans hbTid.symm) heq
      rw [← heqEv, hfLab, hNoFenceB m] at hpB
      cases hpB
    · exact hlt
  exact ⟨f, hfEv,
    ⟨hpo.1.1, hfEv, haTid.trans hfTid.symm, hltAF⟩,
    ⟨hfEv, hpo.1.2.1, hfTid.trans hbTid.symm, hltFB⟩,
    m, hfLab, hpF⟩

private theorem FenceBetween.mono {G : Graph} {u v : Event} {p1 p2 : Mode → Bool}
    (himp : ∀ m, p1 m = true → p2 m = true) (h : FenceBetween G u v p1) :
    FenceBetween G u v p2 := by
  rcases h with ⟨f, hm, hp1, hp2, m, hl, hp⟩
  exact ⟨f, hm, hp1, hp2, m, hl, himp m hp⟩

private theorem fenceBetween_twoThread {G : Graph} {t1 t2 : Nat} (hwf : G.WellFormed)
    {pA pB : Label → Bool} {pF : Mode → Bool}
    (hNFa : ∀ m, pA (.fence m) = false) (hNFb : ∀ m, pB (.fence m) = false)
    (hs1 : TraceNeLocSeparated pA pB pF (G.thread t1))
    (hs2 : TraceNeLocSeparated pA pB pF (G.thread t2))
    {a b : Event} (haT : a.tid = t1 ∨ a.tid = t2) (hpo : G.poNeLoc a b)
    (hpA : pA a.lab = true) (hpB : pB b.lab = true) :
    FenceBetween G a b pF := by
  rcases haT with rfl | rfl
  · exact fenceBetween_of_traceNeLocSeparated hwf hs1 rfl hpo.1.2.2.1.symm hpo hpA hpB hNFa hNFb
  · exact fenceBetween_of_traceNeLocSeparated hwf hs2 rfl hpo.1.2.2.1.symm hpo hpA hpB hNFa hNFb

/-- Standard RC11 fence discipline on an execution trace of atomic accesses:
    `W→W` (`sc`), `W→R` (`sc`), `R→W` (`acqRel`), and `R→R` (`acq`). -/
structure AtomicThreadTraceFenced (tr : List Label) : Prop where
  ww : TraceNeLocSeparated Label.isWrite Label.isWrite Mode.isSc tr
  wr : TraceNeLocSeparated Label.isWrite Label.isRead Mode.isSc tr
  rw : TraceNeLocSeparated Label.isRead Label.isWrite Mode.isAcqRel tr
  rr : TraceNeLocSeparated Label.isRead Label.isRead Mode.isAcq tr

instance instDecidableAtomicThreadTraceFenced (tr : List Label) :
    Decidable (AtomicThreadTraceFenced tr) :=
  decidable_of_iff
    (TraceNeLocSeparated Label.isWrite Label.isWrite Mode.isSc tr ∧
     TraceNeLocSeparated Label.isWrite Label.isRead Mode.isSc tr ∧
     TraceNeLocSeparated Label.isRead Label.isWrite Mode.isAcqRel tr ∧
     TraceNeLocSeparated Label.isRead Label.isRead Mode.isAcq tr)
    ⟨fun ⟨hww, hwr, hrw, hrr⟩ => ⟨hww, hwr, hrw, hrr⟩,
     fun ⟨hww, hwr, hrw, hrr⟩ => ⟨hww, hwr, hrw, hrr⟩⟩

/-- Two-thread RC11 robustness over `G.thread` traces when non-init memory accesses are atomic
    and each thread enforces `AtomicThreadTraceFenced`. -/
@[oasis_helper] theorem two_thread_robust_of_atomic_trace_fences {G : Graph} (t1 t2 : Nat)
    (hTwo : TwoThreadGraph G t1 t2)
    (hAtomic : ∀ e ∈ G.events, e.tid ≠ initTid → e.lab.isFence = false → e.lab.isAtomic = true)
    (hT1 : AtomicThreadTraceFenced (G.thread t1))
    (hT2 : AtomicThreadTraceFenced (G.thread t2))
    (hc : ConsistentNoNTA G) : SCConsistent G := by
  have hAtAll : ∀ l : Nat, AllAtomicAt G l := by
    intro l e heMem heNeInit hLoc
    refine hAtomic e heMem heNeInit ?_
    cases hLab : e.lab <;> simp [hLab, Label.loc?, Label.isFence] at hLoc ⊢
  let fBet : ∀ {pA pB pF}, (∀ m, pA (.fence m) = false) → (∀ m, pB (.fence m) = false) →
      TraceNeLocSeparated pA pB pF (G.thread t1) →
      TraceNeLocSeparated pA pB pF (G.thread t2) →
      ∀ {a b : Event}, (a.tid = t1 ∨ a.tid = t2) → G.poNeLoc a b →
        pA a.lab = true → pB b.lab = true → FenceBetween G a b pF :=
    fenceBetween_twoThread hc.wf
  have nfw : ∀ m, Label.isWrite (.fence m) = false := fun _ => rfl
  have nfr : ∀ m, Label.isRead (.fence m) = false := fun _ => rfl
  let fenceScToRel : ∀ {u v : Event}, FenceBetween G u v Mode.isSc → FenceBetween G u v Mode.isRel :=
    FenceBetween.mono fun _ => Mode.isRel_of_isSc
  let fenceAcqRelToAcq : ∀ {u v : Event},
      FenceBetween G u v Mode.isAcqRel → FenceBetween G u v Mode.isAcq :=
    FenceBetween.mono fun _ => Mode.isAcq_of_isAcqRel
  refine two_thread_robust_of_critical_pairs t1 t2 hTwo
    { sb := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 _ _ hu1 hv1 hu2 hv2 =>
        ⟨fBet nfw nfr hT1.wr hT2.wr ht1 hpo1 hu1 hv1,
         fBet nfw nfr hT1.wr hT2.wr ht2 hpo2 hu2 hv2⟩
      ww2 := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 _ _ hu1 hv1 hu2 hv2 =>
        ⟨fBet nfw nfw hT1.ww hT2.ww ht1 hpo1 hu1 hv1,
         fBet nfw nfw hT1.ww hT2.ww ht2 hpo2 hu2 hv2⟩
      r := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 _ _ hu1 hv1 hu2 hv2 =>
        ⟨fBet nfw nfw hT1.ww hT2.ww ht1 hpo1 hu1 hv1,
         fBet nfw nfr hT1.wr hT2.wr ht2 hpo2 hu2 hv2⟩
      mp := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 _ _ hu1 hv1 hu2 hv2 => by
        cases hv1Loc : v₁.lab.loc? with
        | none =>
          exfalso; cases hLab : v₁.lab <;> simp [hLab, Label.loc?, Label.isWrite] at hv1 hv1Loc
        | some l =>
          exact Or.inr ⟨⟨l, rfl, hAtAll l⟩,
            fenceScToRel (fBet nfw nfw hT1.ww hT2.ww ht1 hpo1 hu1 hv1),
            fBet nfr nfr hT1.rr hT2.rr ht2 hpo2 hu2 hv2⟩
      s := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 _ _ hu1 hv1 hu2 hv2 => by
        cases hv1Loc : v₁.lab.loc? with
        | none =>
          exfalso; cases hLab : v₁.lab <;> simp [hLab, Label.loc?, Label.isWrite] at hv1 hv1Loc
        | some l =>
          exact Or.inr ⟨⟨l, rfl, hAtAll l⟩,
            fenceScToRel (fBet nfw nfw hT1.ww hT2.ww ht1 hpo1 hu1 hv1),
            fenceAcqRelToAcq (fBet nfr nfw hT1.rw hT2.rw ht2 hpo2 hu2 hv2)⟩
      lb := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 _ _ hu1 hv1 hu2 hv2 => by
        cases hv1Loc : v₁.lab.loc? with
        | none =>
          exfalso; cases hLab : v₁.lab <;> simp [hLab, Label.loc?, Label.isWrite] at hv1 hv1Loc
        | some lx =>
          cases hu1Loc : u₁.lab.loc? with
          | none =>
            exfalso; cases hLab : u₁.lab <;> simp [hLab, Label.loc?, Label.isRead] at hu1 hu1Loc
          | some ly =>
            exact Or.inr ⟨⟨lx, rfl, hAtAll lx⟩, ⟨ly, rfl, hAtAll ly⟩,
              fBet nfr nfw hT1.rw hT2.rw ht1 hpo1 hu1 hv1,
              fBet nfr nfw hT1.rw hT2.rw ht2 hpo2 hu2 hv2⟩ } hc

/-- Exclusive single-writer property for location `loc` across two execution threads `t1, t2`:
    at most one of the two threads performs non-initialization writes to `loc`. -/
def SingleWriterLoc (G : Graph) (t1 t2 loc : Nat) : Prop :=
  (∀ e ∈ G.events, e.tid ≠ initTid → e.lab.isWrite = true → e.lab.loc? = some loc → e.tid = t1) ∨
  (∀ e ∈ G.events, e.tid ≠ initTid → e.lab.isWrite = true → e.lab.loc? = some loc → e.tid = t2)

/-- Label predicate for writes (including RMWs) whose location satisfies `locPred`. -/
def isWriteLocPred (locPred : Nat → Bool) (l : Label) : Bool :=
  l.isWrite && match l.loc? with
    | some loc => locPred loc
    | none => false

/-- Label predicate for reads (including RMWs) whose location satisfies `locPred`. -/
def isReadLocPred (locPred : Nat → Bool) (l : Label) : Bool :=
  l.isRead && match l.loc? with
    | some loc => locPred loc
    | none => false

/-- Single-writer-aware trace discipline: atomic single-writer synchronization channels
    (`isChan loc = true`) may use `F_rel` on `W→W(chan)` (and `F_acq` on `R(chan)→R`),
    while multi-writer/non-channel targets use `F_sc`. -/
structure SingleWriterTraceFenced (isChan : Nat → Bool) (tr : List Label) : Prop where
  wwChan   : TraceNeLocSeparated Label.isWrite (isWriteLocPred isChan) Mode.isRel tr
  wwOther  : TraceNeLocSeparated Label.isWrite (isWriteLocPred (fun l => !isChan l)) Mode.isSc tr
  wr       : TraceNeLocSeparated Label.isWrite Label.isRead Mode.isSc tr
  rwBothCh : TraceNeLocSeparated (isReadLocPred isChan) (isWriteLocPred isChan) Mode.isAcqRel tr
  rwOthSrc : TraceNeLocSeparated (isReadLocPred (fun l => !isChan l)) Label.isWrite Mode.isSc tr
  rwOthDst : TraceNeLocSeparated Label.isRead (isWriteLocPred (fun l => !isChan l)) Mode.isSc tr
  rrChan   : TraceNeLocSeparated (isReadLocPred isChan) Label.isRead Mode.isAcq tr
  rrOther  : TraceNeLocSeparated (isReadLocPred (fun l => !isChan l)) Label.isRead Mode.isSc tr

instance instDecidableSingleWriterTraceFenced (isChan : Nat → Bool) (tr : List Label) :
    Decidable (SingleWriterTraceFenced isChan tr) :=
  decidable_of_iff
    (TraceNeLocSeparated Label.isWrite (isWriteLocPred isChan) Mode.isRel tr ∧
     TraceNeLocSeparated Label.isWrite (isWriteLocPred (fun l => !isChan l)) Mode.isSc tr ∧
     TraceNeLocSeparated Label.isWrite Label.isRead Mode.isSc tr ∧
     TraceNeLocSeparated (isReadLocPred isChan) (isWriteLocPred isChan) Mode.isAcqRel tr ∧
     TraceNeLocSeparated (isReadLocPred (fun l => !isChan l)) Label.isWrite Mode.isSc tr ∧
     TraceNeLocSeparated Label.isRead (isWriteLocPred (fun l => !isChan l)) Mode.isSc tr ∧
     TraceNeLocSeparated (isReadLocPred isChan) Label.isRead Mode.isAcq tr ∧
     TraceNeLocSeparated (isReadLocPred (fun l => !isChan l)) Label.isRead Mode.isSc tr)
    ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩,
     fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ => ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- Two-thread RC11 robustness when every `isChan` location is atomic (`AllAtomicAt`) and
    single-writer (`SingleWriterLoc`), relaxing `W→W(chan)` from `F_sc` to `F_rel` even when
    other (non-channel) locations carry non-atomic accesses. -/
@[oasis_helper] theorem two_thread_robust_of_single_writer_trace_fences {G : Graph} (t1 t2 : Nat)
    (isChan : Nat → Bool)
    (hTwo : TwoThreadGraph G t1 t2)
    (hChanSpec : ∀ l, isChan l = true → AllAtomicAt G l ∧ SingleWriterLoc G t1 t2 l)
    (hT1 : SingleWriterTraceFenced isChan (G.thread t1))
    (hT2 : SingleWriterTraceFenced isChan (G.thread t2))
    (hc : ConsistentNoNTA G) : SCConsistent G := by
  by_cases hEq : t1 = t2
  · subst hEq
    exact one_thread_robust t1 (fun e he => by
      rcases hTwo e he with h0 | h1 | h2
      · exact Or.inl h0
      · exact Or.inr h1
      · exact Or.inr h2) hc
  · let fBet : ∀ {pA pB pF}, (∀ m, pA (.fence m) = false) → (∀ m, pB (.fence m) = false) →
        TraceNeLocSeparated pA pB pF (G.thread t1) →
        TraceNeLocSeparated pA pB pF (G.thread t2) →
        ∀ {a b : Event}, (a.tid = t1 ∨ a.tid = t2) → G.poNeLoc a b →
          pA a.lab = true → pB b.lab = true → FenceBetween G a b pF :=
      fenceBetween_twoThread hc.wf
    have nfw : ∀ m, Label.isWrite (.fence m) = false := fun _ => rfl
    have nfr : ∀ m, Label.isRead (.fence m) = false := fun _ => rfl
    have nfwP : ∀ p m, isWriteLocPred p (.fence m) = false := fun _ _ => rfl
    have nfrP : ∀ p m, isReadLocPred p (.fence m) = false := fun _ _ => rfl
    have locOfW : ∀ {e : Event}, e.lab.isWrite = true → ∃ l, e.lab.loc? = some l := by
      intro e hw
      cases hl : e.lab.loc? with
      | some l => exact ⟨l, rfl⟩
      | none => exfalso; cases hLab : e.lab <;> simp [hLab, Label.loc?, Label.isWrite] at hw hl
    have wwDisjNotChan : ∀ {w₁ w₂ : Event},
        w₁ ∈ G.events → w₂ ∈ G.events → w₁.tid ≠ initTid → w₂.tid ≠ initTid →
        w₁.tid ≠ w₂.tid → w₁.lab.isWrite = true → w₂.lab.isWrite = true →
        w₁.sameLoc w₂ = true → ∀ {l}, w₁.lab.loc? = some l → isChan l = false := by
      intro w1 w2 h1m h2m h1ni h2ni hne h1w h2w hsame l h1l
      rcases sameLoc_iff_loc.mp hsame with ⟨l', h1l', h2l'⟩
      have heq : l = l' := Option.some.inj (h1l.symm.trans h1l')
      have h2l : w2.lab.loc? = some l := heq ▸ h2l'
      cases hcB : isChan l with
      | false => rfl
      | true =>
        exfalso
        rcases (hChanSpec l hcB).2 with hSw1 | hSw2
        · exact hne ((hSw1 w1 h1m h1ni h1w h1l).trans (hSw1 w2 h2m h2ni h2w h2l).symm)
        · exact hne ((hSw2 w1 h1m h1ni h1w h1l).trans (hSw2 w2 h2m h2ni h2w h2l).symm)
    let fenceScToAcq : ∀ {u v : Event}, FenceBetween G u v Mode.isSc → FenceBetween G u v Mode.isAcq :=
      FenceBetween.mono fun _ => Mode.isAcq_of_isSc
    let fenceAcqRelToAcq : ∀ {u v : Event},
        FenceBetween G u v Mode.isAcqRel → FenceBetween G u v Mode.isAcq :=
      FenceBetween.mono fun _ => Mode.isAcq_of_isAcqRel
    have wwScAt : ∀ {u v : Event} {l}, (u.tid = t1 ∨ u.tid = t2) → G.poNeLoc u v →
        u.lab.isWrite = true → v.lab.isWrite = true → v.lab.loc? = some l → isChan l = false →
        FenceBetween G u v Mode.isSc := by
      intro u v l ht hpo hu hv hloc hnc
      have hvp : isWriteLocPred (fun x => !isChan x) v.lab = true := by
        simp [isWriteLocPred, hv, hloc, hnc]
      exact fBet nfw (nfwP _) hT1.wwOther hT2.wwOther ht hpo hu hvp
    have wwRelAt : ∀ {u v : Event} {l}, (u.tid = t1 ∨ u.tid = t2) → G.poNeLoc u v →
        u.lab.isWrite = true → v.lab.isWrite = true → v.lab.loc? = some l → isChan l = true →
        FenceBetween G u v Mode.isRel := by
      intro u v l ht hpo hu hv hloc hcB
      have hvp : isWriteLocPred isChan v.lab = true := by
        simp [isWriteLocPred, hv, hloc, hcB]
      exact fBet nfw (nfwP _) hT1.wwChan hT2.wwChan ht hpo hu hvp
    have rrChanAcq : ∀ {u v : Event} {l}, (u.tid = t1 ∨ u.tid = t2) → G.poNeLoc u v →
        u.lab.isRead = true → v.lab.isRead = true → u.lab.loc? = some l → isChan l = true →
        FenceBetween G u v Mode.isAcq := by
      intro u v l ht hpo hu hv hloc hcB
      have hup : isReadLocPred isChan u.lab = true := by
        simp [isReadLocPred, hu, hloc, hcB]
      exact fBet (nfrP _) nfr hT1.rrChan hT2.rrChan ht hpo hup hv
    have rrOtherSc : ∀ {u v : Event} {l}, (u.tid = t1 ∨ u.tid = t2) → G.poNeLoc u v →
        u.lab.isRead = true → v.lab.isRead = true → u.lab.loc? = some l → isChan l = false →
        FenceBetween G u v Mode.isSc := by
      intro u v l ht hpo hu hv hloc hnc
      have hup : isReadLocPred (fun x => !isChan x) u.lab = true := by
        simp [isReadLocPred, hu, hloc, hnc]
      exact fBet (nfrP _) nfr hT1.rrOther hT2.rrOther ht hpo hup hv
    have rwOtherSrcSc : ∀ {u v : Event} {l}, (u.tid = t1 ∨ u.tid = t2) → G.poNeLoc u v →
        u.lab.isRead = true → v.lab.isWrite = true → u.lab.loc? = some l → isChan l = false →
        FenceBetween G u v Mode.isSc := by
      intro u v l ht hpo hu hv hloc hnc
      have hup : isReadLocPred (fun x => !isChan x) u.lab = true := by
        simp [isReadLocPred, hu, hloc, hnc]
      exact fBet (nfrP _) nfw hT1.rwOthSrc hT2.rwOthSrc ht hpo hup hv
    have rwOtherDstSc : ∀ {u v : Event} {l}, (u.tid = t1 ∨ u.tid = t2) → G.poNeLoc u v →
        u.lab.isRead = true → v.lab.isWrite = true → v.lab.loc? = some l → isChan l = false →
        FenceBetween G u v Mode.isSc := by
      intro u v l ht hpo hu hv hloc hnc
      have hvp : isWriteLocPred (fun x => !isChan x) v.lab = true := by
        simp [isWriteLocPred, hv, hloc, hnc]
      exact fBet nfr (nfwP _) hT1.rwOthDst hT2.rwOthDst ht hpo hu hvp
    have rwBothChAcqRel : ∀ {u v : Event} {lx ly}, (u.tid = t1 ∨ u.tid = t2) → G.poNeLoc u v →
        u.lab.isRead = true → v.lab.isWrite = true →
        u.lab.loc? = some ly → v.lab.loc? = some lx →
        isChan ly = true → isChan lx = true →
        FenceBetween G u v Mode.isAcqRel := by
      intro u v lx ly ht hpo hu hv hly hlx hcy hcx
      have hup : isReadLocPred isChan u.lab = true := by
        simp [isReadLocPred, hu, hly, hcy]
      have hvp : isWriteLocPred isChan v.lab = true := by
        simp [isWriteLocPred, hv, hlx, hcx]
      exact fBet (nfrP _) (nfwP _) hT1.rwBothCh hT2.rwBothCh ht hpo hup hvp
    have sameLocLeft : ∀ {a b : Event} {l}, a.sameLoc b = true → b.lab.loc? = some l →
        a.lab.loc? = some l := by
      intro a b l hsame hb
      rcases sameLoc_iff_loc.mp hsame with ⟨l', ha', hb'⟩
      have heq : l = l' := Option.some.inj (hb.symm.trans hb')
      exact heq ▸ ha'
    refine two_thread_robust_of_critical_pairs t1 t2 hTwo
      { sb := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 _ _ hu1 hv1 hu2 hv2 =>
          ⟨fBet nfw nfr hT1.wr hT2.wr ht1 hpo1 hu1 hv1,
           fBet nfw nfr hT1.wr hT2.wr ht2 hpo2 hu2 hv2⟩
        ww2 := fun u₁ v₁ u₂ v₂ h1ni h2ni ht1 ht2 hne hpo1 hpo2 hsame12 hsame21 hu1 hv1 hu2 hv2 => by
          rcases locOfW hv1 with ⟨lx, hlx⟩
          rcases locOfW hv2 with ⟨ly, hly⟩
          have hv1ni : v₁.tid ≠ initTid := by rw [← hpo1.1.2.2.1]; exact h1ni
          have hv2ni : v₂.tid ≠ initTid := by rw [← hpo2.1.2.2.1]; exact h2ni
          have hncx := wwDisjNotChan hpo1.1.2.1 hpo2.1.1 hv1ni h2ni
            (by rw [← hpo1.1.2.2.1]; exact hne) hv1 hu2 hsame12 hlx
          have hncy := wwDisjNotChan hpo2.1.2.1 hpo1.1.1 hv2ni h1ni
            (by rw [← hpo2.1.2.2.1]; exact Ne.symm hne) hv2 hu1 hsame21 hly
          exact ⟨wwScAt ht1 hpo1 hu1 hv1 hlx hncx, wwScAt ht2 hpo2 hu2 hv2 hly hncy⟩
        r := fun u₁ v₁ u₂ v₂ h1ni h2ni ht1 ht2 hne hpo1 hpo2 hsame12 _ hu1 hv1 hu2 hv2 => by
          rcases locOfW hv1 with ⟨lx, hlx⟩
          have hv1ni : v₁.tid ≠ initTid := by rw [← hpo1.1.2.2.1]; exact h1ni
          have hncx := wwDisjNotChan hpo1.1.2.1 hpo2.1.1 hv1ni h2ni
            (by rw [← hpo1.1.2.2.1]; exact hne) hv1 hu2 hsame12 hlx
          exact ⟨wwScAt ht1 hpo1 hu1 hv1 hlx hncx,
            fBet nfw nfr hT1.wr hT2.wr ht2 hpo2 hu2 hv2⟩
        mp := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 hsame12 _ hu1 hv1 hu2 hv2 => by
          rcases locOfW hv1 with ⟨lx, hlx⟩
          have hu2Loc : u₂.lab.loc? = some lx := sameLocLeft (sameLoc_symm hsame12) hlx
          cases hcX : isChan lx with
          | true =>
            exact Or.inr ⟨⟨lx, hlx, (hChanSpec lx hcX).1⟩,
              wwRelAt ht1 hpo1 hu1 hv1 hlx hcX,
              rrChanAcq ht2 hpo2 hu2 hv2 hu2Loc hcX⟩
          | false =>
            exact Or.inl ⟨wwScAt ht1 hpo1 hu1 hv1 hlx hcX,
              rrOtherSc ht2 hpo2 hu2 hv2 hu2Loc hcX⟩
        s := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 hsame12 _ hu1 hv1 hu2 hv2 => by
          rcases locOfW hv1 with ⟨lx, hlx⟩
          rcases locOfW hv2 with ⟨ly, hly⟩
          have hu2Loc : u₂.lab.loc? = some lx := sameLocLeft (sameLoc_symm hsame12) hlx
          cases hcX : isChan lx with
          | true =>
            refine Or.inr ⟨⟨lx, hlx, (hChanSpec lx hcX).1⟩,
              wwRelAt ht1 hpo1 hu1 hv1 hlx hcX, ?_⟩
            cases hcY : isChan ly with
            | true =>
              exact fenceAcqRelToAcq (rwBothChAcqRel ht2 hpo2 hu2 hv2 hu2Loc hly hcX hcY)
            | false =>
              exact fenceScToAcq (rwOtherDstSc ht2 hpo2 hu2 hv2 hly hcY)
          | false =>
            exact Or.inl ⟨wwScAt ht1 hpo1 hu1 hv1 hlx hcX,
              rwOtherSrcSc ht2 hpo2 hu2 hv2 hu2Loc hcX⟩
        lb := fun u₁ v₁ u₂ v₂ _ _ ht1 ht2 _ hpo1 hpo2 hsame12 hsame21 hu1 hv1 hu2 hv2 => by
          rcases locOfW hv1 with ⟨lx, hlx⟩
          rcases locOfW hv2 with ⟨ly, hly⟩
          have hu2Loc : u₂.lab.loc? = some lx := sameLocLeft (sameLoc_symm hsame12) hlx
          have hu1Loc : u₁.lab.loc? = some ly := sameLocLeft (sameLoc_symm hsame21) hly
          cases hcX : isChan lx <;> cases hcY : isChan ly
          · exact Or.inl
              ⟨rwOtherDstSc ht1 hpo1 hu1 hv1 hlx hcX, rwOtherSrcSc ht2 hpo2 hu2 hv2 hu2Loc hcX⟩
          · exact Or.inl
              ⟨rwOtherDstSc ht1 hpo1 hu1 hv1 hlx hcX, rwOtherSrcSc ht2 hpo2 hu2 hv2 hu2Loc hcX⟩
          · exact Or.inl
              ⟨rwOtherSrcSc ht1 hpo1 hu1 hv1 hu1Loc hcY, rwOtherDstSc ht2 hpo2 hu2 hv2 hly hcY⟩
          · exact Or.inr ⟨⟨lx, hlx, (hChanSpec lx hcX).1⟩, ⟨ly, hu1Loc, (hChanSpec ly hcY).1⟩,
              rwBothChAcqRel ht1 hpo1 hu1 hv1 hu1Loc hlx hcY hcX,
              rwBothChAcqRel ht2 hpo2 hu2 hv2 hu2Loc hly hcX hcY⟩ } hc

end TraceCorollaries

/-! ## 6. Concrete Examples -/

section Examples

def exInitX : Event := ⟨initTid, 0, .write 0 0 .na⟩
def exInitY : Event := ⟨initTid, 1, .write 1 0 .na⟩

def exSbScW1 : Event := ⟨1, 0, .write 0 1 .rlx⟩
def exSbScF1 : Event := ⟨1, 1, .fence .sc⟩
def exSbScR1 : Event := ⟨1, 2, .read 1 1 .rlx⟩
def exSbScW2 : Event := ⟨2, 0, .write 1 1 .rlx⟩
def exSbScF2 : Event := ⟨2, 1, .fence .sc⟩
def exSbScR2 : Event := ⟨2, 2, .read 0 0 .rlx⟩

def exSbScEvents : List Event :=
  [exInitX, exInitY, exSbScW1, exSbScF1, exSbScR1, exSbScW2, exSbScF2, exSbScR2]

abbrev exSbScWitness : Graph :=
  Graph.ofLists exSbScEvents
    [(exSbScW2, exSbScR1), (exInitX, exSbScR2)]
    [(exInitX, exSbScW1), (exInitY, exSbScW2)]
    []

@[oasis_helper] theorem exSbScWitness_consistentNoNTA : ConsistentNoNTA exSbScWitness := by
  decide

/-- Every `ConsistentNoNTA` execution matching `SB+sc-fences` is `SCConsistent`. -/
@[oasis_helper] theorem exSbSc_robust {G : Graph} (hEv : G.events = exSbScEvents)
    (hc : ConsistentNoNTA G) : SCConsistent G := by
  have hTwoEv : ∀ e ∈ exSbScEvents, e.tid = initTid ∨ e.tid = 1 ∨ e.tid = 2 := by decide
  have hAtEv : ∀ e ∈ exSbScEvents,
      e.tid ≠ initTid → e.lab.isFence = false → e.lab.isAtomic = true := by decide
  have hTwo : TwoThreadGraph G 1 2 := fun e he => hTwoEv e (hEv ▸ he)
  have hAt : ∀ e ∈ G.events, e.tid ≠ initTid → e.lab.isFence = false → e.lab.isAtomic = true :=
    fun e he => hAtEv e (hEv ▸ he)
  have hT1 : AtomicThreadTraceFenced (G.thread 1) := by
    rw [Graph.thread, Graph.threadEvents, hEv]; decide
  have hT2 : AtomicThreadTraceFenced (G.thread 2) := by
    rw [Graph.thread, Graph.threadEvents, hEv]; decide
  exact two_thread_robust_of_atomic_trace_fences 1 2 hTwo hAt hT1 hT2 hc

@[oasis_helper] theorem exSbScWitness_sc : SCConsistent exSbScWitness :=
  exSbSc_robust rfl exSbScWitness_consistentNoNTA

def exMpIsChan : Nat → Bool
  | 0 => true
  | _ => false

def exMpWy : Event := ⟨1, 0, .write 1 1 .na⟩
def exMpFRel : Event := ⟨1, 1, .fence .rel⟩
def exMpWx : Event := ⟨1, 2, .write 0 1 .rlx⟩
def exMpRx : Event := ⟨2, 0, .read 0 1 .rlx⟩
def exMpFAcq : Event := ⟨2, 1, .fence .acq⟩
def exMpRy : Event := ⟨2, 2, .read 1 1 .na⟩

def exMpNaEvents : List Event :=
  [exInitX, exInitY, exMpWy, exMpFRel, exMpWx, exMpRx, exMpFAcq, exMpRy]

abbrev exMpNaWitness : Graph :=
  Graph.ofLists exMpNaEvents
    [(exMpWx, exMpRx), (exMpWy, exMpRy)]
    [(exInitX, exMpWx), (exInitY, exMpWy)]
    []

@[oasis_helper] theorem exMpNaWitness_consistentNoNTA : ConsistentNoNTA exMpNaWitness := by
  decide

/-- Every `ConsistentNoNTA` execution matching `MP+rel/acq-fences` with a non-atomic payload
    location (`1`) and a single-writer relaxed flag (`0`) is `SCConsistent`, using only `F_rel`
    on the producer and `F_acq` on the consumer. -/
@[oasis_helper] theorem exMpNa_robust {G : Graph} (hEv : G.events = exMpNaEvents)
    (hc : ConsistentNoNTA G) : SCConsistent G := by
  have hTwoEv : ∀ e ∈ exMpNaEvents, e.tid = initTid ∨ e.tid = 1 ∨ e.tid = 2 := by decide
  have hAt0Ev : ∀ e ∈ exMpNaEvents,
      e.tid ≠ initTid → e.lab.loc? = some 0 → e.lab.isAtomic = true := by decide
  have hSw0Ev : ∀ e ∈ exMpNaEvents,
      e.tid ≠ initTid → e.lab.isWrite = true → e.lab.loc? = some 0 → e.tid = 1 := by decide
  have hTwo : TwoThreadGraph G 1 2 := fun e he => hTwoEv e (hEv ▸ he)
  have hChan : ∀ l, exMpIsChan l = true → AllAtomicAt G l ∧ SingleWriterLoc G 1 2 l := by
    intro l hl
    cases l with
    | zero =>
      exact ⟨fun e he => hAt0Ev e (hEv ▸ he), Or.inl fun e he => hSw0Ev e (hEv ▸ he)⟩
    | succ _ => simp [exMpIsChan] at hl
  have hT1 : SingleWriterTraceFenced exMpIsChan (G.thread 1) := by
    rw [Graph.thread, Graph.threadEvents, hEv]; decide
  have hT2 : SingleWriterTraceFenced exMpIsChan (G.thread 2) := by
    rw [Graph.thread, Graph.threadEvents, hEv]; decide
  exact two_thread_robust_of_single_writer_trace_fences 1 2 exMpIsChan hTwo hChan hT1 hT2 hc

@[oasis_helper] theorem exMpNaWitness_sc : SCConsistent exMpNaWitness :=
  exMpNa_robust rfl exMpNaWitness_consistentNoNTA

end Examples

end LeanVirtio.Memory.RC11

