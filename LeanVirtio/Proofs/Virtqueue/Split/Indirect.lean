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
# Split Virtqueue Indirect Descriptor Table & LE Codec Proofs (§2.7.5.3)
-/
module

public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Proofs.Basic
import all LeanVirtio.Proofs.Basic
public import LeanVirtio.Proofs.Virtqueue.Split.Chain
import all LeanVirtio.Proofs.Virtqueue.Split.Chain
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Packed

@[expose] public section

namespace LeanVirtio.Strong

open LeanVirtio

private theorem splitDescStride_eq : splitDescStride = 16 := rfl

@[simp, oasis_helper]
theorem encodeSplitDescLE_length (d : SplitDesc) : (encodeSplitDescLE d).length = 16 := rfl

-- Verify that the codec and the named spans agree for every field, not just in total size.
example (d : SplitDesc) :
    let fieldBytes (field : SplitDescField) :=
      let unique : splitDescLayout.HasUniqueField field := by cases field <;> decide
      let span := splitDescLayout.fieldSpan field unique
      ((encodeSplitDescLE d).drop span.offset).take span.width.bytes
    fieldBytes .addr = encodeLE64 d.addr ∧
    fieldBytes .len = encodeLE32 d.len ∧
    fieldBytes .flags = encodeLE16 d.flags ∧
    fieldBytes .next = encodeLE16 d.next :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact round-trip decoding theorem for 16-byte little-endian Split descriptors (§2.7.5). -/
@[oasis_helper] theorem decodeSplitDescLE_encodeSplitDescLE (d : SplitDesc) :
    decodeSplitDescLE (encodeSplitDescLE d) = some d := by
  have h1 := decodeLE64_encodeLE64 d.addr
  have h2 := decodeLE32_encodeLE32 d.len
  have h3 := decodeLE16_encodeLE16 d.flags
  have h4 := decodeLE16_encodeLE16 d.next
  unfold encodeSplitDescLE decodeSplitDescLE
  simp only [encodeLE64, encodeLE32, encodeLE16, List.cons_append, List.nil_append] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

/-- Decoding a Split descriptor requires exactly 16 bytes. Its field widths bound each value. -/
@[oasis_helper] theorem decodeSplitDescLE_bounds {bytes : List UInt8} {d : SplitDesc}
    (h : decodeSplitDescLE bytes = some d) :
    bytes.length = 16 ∧ d.addr.toNat < U64_MOD ∧ d.len.toNat < U32_MOD ∧
    d.flags.toNat < U16_MOD ∧ d.next.toNat < U16_MOD := by
  unfold decodeSplitDescLE at h
  split at h
  · exact ⟨rfl, d.addr.isLt, d.len.isLt, d.flags.isLt, d.next.isLt⟩
  · contradiction

@[oasis_helper] theorem splitRingInOrderNextOk_iff (size idx : Nat) (d : SplitDesc) :
    splitRingInOrderNextOk size idx d = true ↔
      (d.hasNext = true → d.next.toNat = (if idx + 1 = size then 0 else idx + 1)) := by
  unfold splitRingInOrderNextOk
  cases d.hasNext <;> simp

@[oasis_helper] theorem splitIndirectInOrderNextOk_iff (idx : Nat) (d : SplitDesc) :
    splitIndirectInOrderNextOk idx d = true ↔
      (d.hasNext = true → d.next.toNat = idx + 1) := by
  unfold splitIndirectInOrderNextOk
  cases d.hasNext <;> simp

/-! ## Bidirectional `iff` Characterization of Split Indirect Table Walker (§2.7.5.3) -/

namespace SplitIndirectAux

def LaterRead (pol : ChainPolicy) (d : SplitDesc) : Prop :=
  d.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)

@[oasis_helper] theorem not_readAfterWrite_iff {pol : ChainPolicy} {a b : SplitDesc} :
    ¬ ReadAfterWrite pol a b ↔ (SplitChainAux.EarlierWrite pol a → ¬ LaterRead pol b) :=
  SplitChainAux.not_readAfterWrite_iff

/-- Structural link relation for a Split indirect table of `tableEntries` slots (re-exported from `Spec.Indirect`). -/
abbrev IndLinks := SplitIndirectChainLinks

/-- Acceptance conditions on suffix `tr` of a Split indirect table. -/
def AccFrom (pol : ChainPolicy) (ram : RamLayout) (inOrder : Bool) (sw : Bool) (total : Nat)
    (tr : List (Nat × SplitDesc)) : Prop :=
  let ds := tr.map Prod.snd
  (∀ p ∈ tr, SplitIndirectEntryLocalOk ram inOrder p.1 p.2) ∧
  (sw = true → ∀ d ∈ ds, ¬ LaterRead pol d) ∧
  ds.Pairwise (fun a b => ¬ ReadAfterWrite pol a b) ∧
  total + (ds.map (fun d => d.len.toNat)).sum ≤ U32_MOD

@[oasis_helper] theorem accFrom_cons {pol : ChainPolicy} {ram : RamLayout} {inOrder : Bool} {sw : Bool} {total : Nat}
    {idx : Nat} {d : SplitDesc} {rest : List (Nat × SplitDesc)} :
    AccFrom pol ram inOrder sw total ((idx, d) :: rest) ↔
      SplitIndirectEntryLocalOk ram inOrder idx d ∧
      ¬ (sw = true ∧ LaterRead pol d) ∧
      AccFrom pol ram inOrder (sw || SplitChainAux.earlierWriteBool pol d) (total + d.len.toNat) rest := by
  unfold AccFrom
  simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.pairwise_cons, List.sum_cons]
  constructor
  · rintro ⟨⟨hl, hls⟩, hsw, ⟨hd, hp⟩, ht⟩
    refine ⟨hl, fun ⟨h1, h2⟩ => (hsw h1).1 h2, hls, ?_, hp, by omega⟩
    intro h e he
    cases hsw' : sw
    · rw [hsw', Bool.false_or, SplitChainAux.earlierWriteBool_eq_true_iff] at h
      exact (not_readAfterWrite_iff.mp (hd e he)) h
    · exact (hsw hsw').2 e he
  · rintro ⟨hl, hsw, hls, hsw', hp, ht⟩
    refine ⟨⟨hl, hls⟩, fun h => ⟨fun h2 => hsw ⟨h, h2⟩, hsw' (by simp [h])⟩,
      ⟨fun e he => not_readAfterWrite_iff.mpr (fun hw => hsw' (by
        rw [Bool.or_eq_true, SplitChainAux.earlierWriteBool_eq_true_iff]; exact Or.inr hw) e he), hp⟩, by omega⟩

@[oasis_helper] theorem segOk_iff (ram : RamLayout) (d : SplitDesc) :
    (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true ↔
      (d.len.toNat > 0 → ram.Covers d.toRange) := by
  by_cases h : d.len.toNat > 0
  · rw [ite_eq_left h, RamLayout.validRange_iff]
    exact ⟨fun hc _ => hc, fun hc => hc h⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ hp => False.elim (h hp), fun _ => rfl⟩

@[oasis_helper] theorem inOrderCheck_iff (inOrder : Bool) (idx : Nat) (d : SplitDesc) :
    (inOrder && d.hasNext && decide (d.next.toNat != idx + 1)) = false ↔
      (inOrder = true → d.hasNext = true → d.next.toNat = idx + 1) := by
  cases inOrder <;> cases d.hasNext <;> simp

@[oasis_helper] theorem readAfterWrite_check_iff (pol : ChainPolicy) (sw : Bool) (d : SplitDesc) :
    (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false ↔
      ¬ (sw = true ∧ LaterRead pol d) := by
  unfold LaterRead
  cases sw <;> cases d.isWrite <;> cases pol.zeroLenReadAfterWriteIsViolation <;> simp

@[oasis_helper] theorem directInOrderCheck_iff (inOrder : Bool) (size idx : Nat) (d : SplitDesc) :
    (inOrder && !splitRingInOrderNextOk size idx d) = false ↔
      (inOrder = true → d.hasNext = true → d.next.toNat = (if idx + 1 = size then 0 else idx + 1)) := by
  cases inOrder with
  | false => simp
  | true =>
    simp [splitRingInOrderNextOk_iff]

/-- Core inductive characterization of `walkSplitIndirectTable`. -/
@[oasis_helper] theorem walkSplitIndirectTable_ok_iff_aux
    (pol : ChainPolicy) (ram : RamLayout) (inOrder : Bool) (tableEntries : Nat) (indRd : SplitIndirectOracle) :
    ∀ fuel step indIdx sw readAcc writeAcc total vc,
      (walkSplitIndirectTable pol ram inOrder tableEntries indRd
        fuel step indIdx sw readAcc writeAcc total = .ok vc ↔
        ∃ tr, tr.length ≤ fuel ∧
          IndLinks tableEntries indRd step indIdx tr ∧
          AccFrom pol ram inOrder sw total tr ∧
          vc = SplitChainAux.resultFrom step readAcc writeAcc total (tr.map Prod.snd)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro step indIdx sw readAcc writeAcc total vc
    unfold walkSplitIndirectTable
    simp only [reduceCtorEq, Nat.le_zero_eq, List.length_eq_zero_iff, false_iff]
    rintro ⟨tr, rfl, hlinks, _, _⟩
    exact hlinks
  | succ fuel' ih =>
    intro step indIdx sw readAcc writeAcc total vc
    unfold walkSplitIndirectTable
    by_cases hbnd : indIdx < tableEntries
    · rw [ite_eq_right (by omega)]
      cases hrd : indRd step indIdx with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨tr, _, hlinks, _, _⟩
        cases tr with
        | nil => exact hlinks
        | cons p rest =>
          rcases hlinks with ⟨rfl, _, h1, _⟩
          rw [hrd] at h1
          cases h1
      | some d =>
        simp only []
        by_cases hind : d.isIndirect = false
        · rw [ite_eq_right (by simp [hind])]
          by_cases hio : (inOrder && d.hasNext && decide (d.next.toNat != indIdx + 1)) = false
          · rw [ite_eq_right (by rw [hio]; decide)]
            by_cases hseg : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true
            · rw [ite_eq_right (by simp [hseg])]
              by_cases hraw : (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false
              · rw [ite_eq_right (by rw [hraw]; decide)]
                by_cases htot : total + d.len.toNat ≤ U32_MOD
                · rw [ite_eq_right (by omega)]
                  have hloc : SplitIndirectEntryLocalOk ram inOrder indIdx d :=
                    ⟨hind, (inOrderCheck_iff inOrder indIdx d).mp hio, (segOk_iff ram d).mp hseg⟩
                  have hnraw : ¬ (sw = true ∧ LaterRead pol d) :=
                    (readAfterWrite_check_iff pol sw d).mp hraw
                  cases hnext : d.hasNext with
                  | false =>
                    rw [ite_eq_right (by decide)]
                    constructor
                    · intro hok
                      injection hok with hvc
                      refine ⟨[(indIdx, d)], by simp, ⟨rfl, hbnd, hrd, Or.inl ⟨rfl, hnext⟩⟩, ?_, ?_⟩
                      · refine accFrom_cons.mpr ⟨hloc, hnraw, ?_⟩
                        unfold AccFrom
                        simp [htot]
                      · rw [← hvc, List.map_cons, List.map_nil, SplitChainAux.resultFrom_cons, SplitChainAux.resultFrom_nil]
                    · rintro ⟨tr, _, hlinks, _, hvc⟩
                      cases tr with
                      | nil => exact False.elim hlinks
                      | cons p rest =>
                        rcases p with ⟨idx', d'⟩
                        rcases hlinks with ⟨rfl, _, hrd', hrest⟩
                        rw [hrd] at hrd'
                        injection hrd' with hd_eq
                        subst hd_eq
                        rcases hrest with ⟨rfl, _⟩ | ⟨hn, _⟩
                        · rw [hvc, List.map_cons, List.map_nil, SplitChainAux.resultFrom_cons, SplitChainAux.resultFrom_nil]
                        · rw [hnext] at hn
                          cases hn
                  | true =>
                    rw [ite_eq_left rfl]
                    rw [ih (step + 1) d.next.toNat
                      (sw || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
                      _ _ (total + d.len.toNat) vc]
                    constructor
                    · rintro ⟨rest, hlen, hlinks, hacc, rfl⟩
                      refine ⟨(indIdx, d) :: rest, by simp [hlen],
                        ⟨rfl, hbnd, hrd, Or.inr ⟨hnext, hlinks⟩⟩,
                        accFrom_cons.mpr ⟨hloc, hnraw, hacc⟩, ?_⟩
                      rw [List.map_cons, SplitChainAux.resultFrom_cons]
                    · rintro ⟨tr, hlen, hlinks, hacc, hvc⟩
                      cases tr with
                      | nil => exact False.elim hlinks
                      | cons p rest =>
                        rcases p with ⟨idx', d'⟩
                        rcases hlinks with ⟨rfl, _, hrd', hrest⟩
                        rw [hrd] at hrd'
                        injection hrd' with hd_eq
                        subst hd_eq
                        rcases hrest with ⟨rfl, hn⟩ | ⟨_, hlinks'⟩
                        · rw [hnext] at hn
                          cases hn
                        · have ⟨_, _, hacc'⟩ := accFrom_cons.mp hacc
                          refine ⟨rest, by simp at hlen; omega, hlinks', hacc', ?_⟩
                          rw [hvc, List.map_cons, SplitChainAux.resultFrom_cons]
                · rw [ite_eq_left (by omega)]
                  simp only [reduceCtorEq, false_iff]
                  rintro ⟨tr, _, hlinks, hacc, _⟩
                  cases tr with
                  | nil => exact hlinks
                  | cons p rest =>
                    rcases p with ⟨idx', d'⟩
                    rcases hlinks with ⟨rfl, _, hrd', _⟩
                    rw [hrd] at hrd'
                    injection hrd' with hd_eq
                    subst hd_eq
                    have ⟨_, _, hacc'⟩ := accFrom_cons.mp hacc
                    unfold AccFrom at hacc'
                    omega
              · rw [ite_eq_left (by revert hraw; cases (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) <;> simp)]
                simp only [reduceCtorEq, false_iff]
                rintro ⟨tr, _, hlinks, hacc, _⟩
                cases tr with
                | nil => exact hlinks
                | cons p rest =>
                  rcases p with ⟨idx', d'⟩
                  rcases hlinks with ⟨rfl, _, hrd', _⟩
                  rw [hrd] at hrd'
                  injection hrd' with hd_eq
                  subst hd_eq
                  have ⟨_, hnraw, _⟩ := accFrom_cons.mp hacc
                  exact hraw ((readAfterWrite_check_iff pol sw d).mpr hnraw)
            · rw [ite_eq_left (by revert hseg; cases (if d.len.toNat > 0 then ram.validRange d.toRange else true) <;> simp)]
              simp only [reduceCtorEq, false_iff]
              rintro ⟨tr, _, hlinks, hacc, _⟩
              cases tr with
              | nil => exact hlinks
              | cons p rest =>
                rcases p with ⟨idx', d'⟩
                rcases hlinks with ⟨rfl, _, hrd', _⟩
                rw [hrd] at hrd'
                injection hrd' with hd_eq
                subst hd_eq
                have ⟨hloc, _, _⟩ := accFrom_cons.mp hacc
                exact hseg ((segOk_iff ram d).mpr hloc.2.2)
          · rw [ite_eq_left (by revert hio; cases (inOrder && d.hasNext && decide (d.next.toNat != indIdx + 1)) <;> simp)]
            simp only [reduceCtorEq, false_iff]
            rintro ⟨tr, _, hlinks, hacc, _⟩
            cases tr with
            | nil => exact hlinks
            | cons p rest =>
              rcases p with ⟨idx', d'⟩
              rcases hlinks with ⟨hidx_eq, _, hrd', _⟩
              dsimp only [] at hidx_eq
              subst hidx_eq
              rw [hrd] at hrd'
              injection hrd' with hd_eq
              subst hd_eq
              have ⟨hloc, _, _⟩ := accFrom_cons.mp hacc
              exact hio ((inOrderCheck_iff inOrder idx' d).mpr hloc.2.1)
        · rw [ite_eq_left (by revert hind; cases d.isIndirect <;> simp)]
          simp only [reduceCtorEq, false_iff]
          rintro ⟨tr, _, hlinks, hacc, _⟩
          cases tr with
          | nil => exact hlinks
          | cons p rest =>
            rcases p with ⟨idx', d'⟩
            rcases hlinks with ⟨rfl, _, hrd', _⟩
            rw [hrd] at hrd'
            injection hrd' with hd_eq
            subst hd_eq
            have ⟨hloc, _, _⟩ := accFrom_cons.mp hacc
            exact hind hloc.1
    · rw [ite_eq_left (by omega)]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨tr, _, hlinks, _, _⟩
      cases tr with
      | nil => exact hlinks
      | cons p rest =>
        rcases hlinks with ⟨rfl, hb, _⟩
        exact hbnd hb

end SplitIndirectAux

/-- Top-level bidirectional `iff` equivalence (§2.7.5.3):
    `walkSplitIndirectTable` from entry `0` succeeds with `.ok vc` iff there exists an indirect
    descriptor trace `tr` of length `≤ fuel` starting at index `0` satisfying `IndLinks`,
    `SplitIndirectTableAccepted`, and producing `vc`. -/
@[oasis_helper] theorem walkSplitIndirectTable_ok_iff
    (pol : ChainPolicy) (ram : RamLayout) (inOrder : Bool) (tableEntries : Nat)
    (indRd : SplitIndirectOracle) (fuel step : Nat) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (initBytes : Nat) (vc : ValidatedChain) :
    walkSplitIndirectTable pol ram inOrder tableEntries indRd
      fuel step 0 seenWrite readAcc writeAcc initBytes = .ok vc ↔
      ∃ tr, tr.length ≤ fuel ∧
        SplitIndirectAux.IndLinks tableEntries indRd step 0 tr ∧
        SplitIndirectTableAccepted pol ram inOrder seenWrite initBytes tr ∧
        vc = SplitChainAux.resultFrom step readAcc writeAcc initBytes (tr.map Prod.snd) := by
  rw [SplitIndirectAux.walkSplitIndirectTable_ok_iff_aux]
  rfl

/-- §2.7.5.3.2 (`split.indirect.device_table_handling`):
    `walkSplitChainWithIndirect` ignores `VIRTQ_DESC_F_WRITE` on a direct indirect-pointer
    descriptor (`d.isIndirect = true`): toggling `VIRTQ_DESC_F_WRITE` on the indirect pointer
    descriptor produces the exact same `Except SplitIndirectError ValidatedChain` result! -/
@[oasis_helper] theorem walkSplitChainWithIndirect_ignores_write_on_indirect_ptr
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (d1 d2 : SplitDesc)
    (hind1 : d1.isIndirect = true) (hind2 : d2.isIndirect = true)
    (hnext : d1.hasNext = d2.hasNext)
    (haddr : d1.addr = d2.addr) (hlen : d1.len = d2.len)
    (indRd : SplitIndirectOracle) (fuel : Nat) (step currIdx : Nat)
    (seenWrite : Bool) (readAcc writeAcc : List GuestRange) (totalBytes : Nat) :
    let rd1 : SplitDescOracle := fun s i => if s == step && i == currIdx then some d1 else none
    let rd2 : SplitDescOracle := fun s i => if s == step && i == currIdx then some d2 else none
    walkSplitChainWithIndirect pol cfg ram rd1 indRd
      (fuel + 1) step currIdx seenWrite readAcc writeAcc totalBytes =
    walkSplitChainWithIndirect pol cfg ram rd2 indRd
      (fuel + 1) step currIdx seenWrite readAcc writeAcc totalBytes := by
  intro rd1 rd2
  unfold walkSplitChainWithIndirect
  by_cases hb : currIdx >= cfg.size
  · simp [hb]
  · have h1 : rd1 step currIdx = some d1 := by simp [rd1]
    have h2 : rd2 step currIdx = some d2 := by simp [rd2]
    have hreg : d1.toRange = d2.toRange := by
      unfold SplitDesc.toRange
      rw [haddr, hlen]
    simp [hb, h1, h2, hind1, hind2, hnext, hlen, hreg]

@[oasis_helper] theorem indLinks_iff_chainLinks (tableEntries : Nat) (indRd : SplitIndirectOracle) :
    ∀ step idx tr,
      SplitIndirectAux.IndLinks tableEntries indRd step idx tr ↔
        SplitIndirectChainLinks tableEntries indRd step idx tr :=
  fun _ _ _ => Iff.rfl

/-- Inductive bidirectional `iff` characterization of `walkSplitChainWithIndirect` (§2.7.5.3.2). -/
@[oasis_helper] theorem walkSplitChainWithIndirect_ok_iff
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle) :
    ∀ fuel step currIdx seenWrite readAcc writeAcc totalBytes vc,
      (walkSplitChainWithIndirect pol cfg ram directRd indRd
        fuel step currIdx seenWrite readAcc writeAcc totalBytes = .ok vc ↔
        SplitChainWithIndirectRel pol cfg ram directRd indRd
          fuel step currIdx seenWrite readAcc writeAcc totalBytes vc) := by
  intro fuel
  induction fuel with
  | zero =>
    intro step currIdx seenWrite readAcc writeAcc totalBytes vc
    unfold walkSplitChainWithIndirect
    simp only [reduceCtorEq, false_iff]
    intro h
    cases h
  | succ fuel' ih =>
    intro step currIdx seenWrite readAcc writeAcc totalBytes vc
    unfold walkSplitChainWithIndirect
    dsimp +instances only [splitDescStride_eq]
    by_cases hbnd : currIdx < cfg.size
    · rw [ite_eq_right (by omega)]
      cases hrd : directRd step currIdx with
      | none =>
        simp only [reduceCtorEq, false_iff]
        intro h
        cases h with
        | direct_last _ hrd' => rw [hrd] at hrd'; cases hrd'
        | direct_cons _ hrd' => rw [hrd] at hrd'; cases hrd'
        | terminal_indirect _ hrd' => rw [hrd] at hrd'; cases hrd'
      | some d =>
        simp only []
        cases hind : d.isIndirect with
        | true =>
          rw [ite_eq_left rfl]
          constructor
          · intro hok
            by_cases hfeat : cfg.features.indirectDesc = true
            · rw [ite_eq_right (by simp [hfeat])] at hok
              by_cases hnext : d.hasNext = false
              · rw [ite_eq_right (by simp [hnext])] at hok
                by_cases hlen : d.len.toNat > 0 ∧ d.len.toNat % 16 = 0
                · have hlen_cond : (d.len.toNat == 0 || d.len.toNat % 16 != 0) = false := by
                    simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
                    omega
                  rw [ite_eq_right (by rw [hlen_cond]; decide)] at hok
                  by_cases hram : ram.validRange d.toRange = true
                  · rw [ite_eq_right (by simp [hram])] at hok
                    cases hwalk : walkSplitIndirectTable pol ram cfg.features.inOrder (d.len.toNat / 16) indRd
                        (min (fuel' + 1) (d.len.toNat / 16)) (step + 1) 0 seenWrite readAcc writeAcc totalBytes with
                    | error e => rw [hwalk] at hok; cases hok
                    | ok indVc =>
                      rw [hwalk] at hok
                      injection hok with hvc
                      subst hvc
                      obtain ⟨indTr, htr_len, htr_links, htr_acc, hindVc⟩ :=
                        (walkSplitIndirectTable_ok_iff pol ram cfg.features.inOrder (d.len.toNat / 16) indRd
                          (min (fuel' + 1) (d.len.toNat / 16)) (step + 1) seenWrite readAcc writeAcc totalBytes indVc).mp hwalk
                      have hne : indTr.length ≥ 1 := by
                        cases indTr with
                        | nil => exact False.elim htr_links
                        | cons _ _ => simp
                      have hcov : ram.Covers d.toRange := (RamLayout.validRange_iff _ _).mp hram
                      have hptr : SplitIndirectPtrValid cfg ram d :=
                        ⟨hind, hfeat, hnext, hlen, hcov⟩
                      have heq_vc :
                          { indVc with
                            stepsVisited := indVc.stepsVisited - 1
                            indirectTableRange := some d.toRange } =
                          { splitChainAccumView step readAcc writeAcc totalBytes (indTr.map Prod.snd) with
                            indirectTableRange := some d.toRange } := by
                        rw [hindVc]
                        unfold SplitChainAux.resultFrom splitChainAccumView
                        simp only [List.length_map]
                        congr 1
                        omega
                      rw [heq_vc]
                      exact SplitChainWithIndirectRel.terminal_indirect hbnd hrd hptr htr_len htr_links htr_acc
                  · rw [ite_eq_left (by revert hram; cases ram.validRange d.toRange <;> simp)] at hok
                    cases hok
                · have hlen_cond : (d.len.toNat == 0 || d.len.toNat % 16 != 0) = true := by
                    simp [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
                    omega
                  rw [ite_eq_left hlen_cond] at hok
                  cases hok
              · rw [ite_eq_left (by revert hnext; cases d.hasNext <;> simp)] at hok
                cases hok
            · rw [ite_eq_left (by revert hfeat; cases cfg.features.indirectDesc <;> simp)] at hok
              cases hok
          · intro hrel
            cases hrel with
            | direct_last _ hrd' hnotInd =>
              rw [hrd] at hrd'; injection hrd' with heq; subst heq; rw [hind] at hnotInd; cases hnotInd
            | direct_cons _ hrd' hnotInd =>
              rw [hrd] at hrd'; injection hrd' with heq; subst heq; rw [hind] at hnotInd; cases hnotInd
            | terminal_indirect _ hrd' hptr htr_len hlinks' htr_acc =>
              rw [hrd] at hrd'; injection hrd' with heq; subst heq
              rcases hptr with ⟨_, hfeat, hnext, hlen, hcov⟩
              have hlen_cond : (d.len.toNat == 0 || d.len.toNat % 16 != 0) = false := by
                simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
                omega
              have hram : ram.validRange d.toRange = true :=
                (RamLayout.validRange_iff _ _).mpr hcov
              rw [ite_eq_right (by simp [hfeat]), ite_eq_right (by simp [hnext]),
                  ite_eq_right (by rw [hlen_cond]; decide), ite_eq_right (by simp [hram])]
              have hwalk := (walkSplitIndirectTable_ok_iff pol ram cfg.features.inOrder (d.len.toNat / 16) indRd
                (min (fuel' + 1) (d.len.toNat / 16)) (step + 1) seenWrite readAcc writeAcc totalBytes _).mpr
                ⟨_, htr_len, hlinks', htr_acc, rfl⟩
              rw [hwalk]
              unfold SplitChainAux.resultFrom splitChainAccumView
              simp only [Except.ok.injEq, List.length_map]
              congr 1
              omega
        | false =>
          rw [ite_eq_right (by decide)]
          by_cases hio_chk : (cfg.features.inOrder && !splitRingInOrderNextOk cfg.size currIdx d) = false
          · rw [ite_eq_right (by rw [hio_chk]; decide)]
            have hio_prop := (SplitIndirectAux.directInOrderCheck_iff cfg.features.inOrder cfg.size currIdx d).mp hio_chk
            constructor
            · intro hok
              by_cases hseg : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true
              · rw [ite_eq_right (by simp [hseg])] at hok
                by_cases hraw : (seenWrite && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false
                · rw [ite_eq_right (by rw [hraw]; decide)] at hok
                  by_cases htot : totalBytes + d.len.toNat ≤ U32_MOD
                  · rw [ite_eq_right (by omega)] at hok
                    have hseg' : d.len.toNat > 0 → ram.Covers d.toRange :=
                      (SplitIndirectAux.segOk_iff ram d).mp hseg
                    have hnraw : ¬ (seenWrite = true ∧ d.isWrite = false ∧
                        (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)) :=
                      (SplitIndirectAux.readAfterWrite_check_iff pol seenWrite d).mp hraw
                    cases hnext : d.hasNext with
                    | false =>
                      rw [ite_eq_right (by simp [hnext])] at hok
                      injection hok with hvc
                      rw [← hvc]
                      exact SplitChainWithIndirectRel.direct_last hbnd hrd hind hseg' hnraw htot hnext
                    | true =>
                      rw [ite_eq_left (by simp [hnext])] at hok
                      have htail := (ih (step + 1) d.next.toNat
                        (seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
                        _ _ (totalBytes + d.len.toNat) vc).mp hok
                      exact SplitChainWithIndirectRel.direct_cons hbnd hrd hind
                        (fun hio => hio_prop hio hnext) hseg' hnraw htot hnext htail
                  · rw [ite_eq_left (by omega)] at hok
                    cases hok
                · rw [ite_eq_left (by revert hraw; cases (seenWrite && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) <;> simp)] at hok
                  cases hok
              · rw [ite_eq_left (by revert hseg; cases (if d.len.toNat > 0 then ram.validRange d.toRange else true) <;> simp)] at hok
                cases hok
            · intro hrel
              cases hrel with
              | terminal_indirect _ hrd' hptr =>
                rw [hrd] at hrd'; injection hrd' with heq; subst heq
                have hi := hptr.is_indirect
                rw [hind] at hi; cases hi
              | direct_last _ hrd' _ hseg' hnraw htot hnoNext =>
                rw [hrd] at hrd'; injection hrd' with heq; subst heq
                have hseg := (SplitIndirectAux.segOk_iff ram d).mpr hseg'
                have hraw := (SplitIndirectAux.readAfterWrite_check_iff pol seenWrite d).mpr hnraw
                rw [ite_eq_right (by simp [hseg]), ite_eq_right (by rw [hraw]; decide),
                    ite_eq_right (by omega), ite_eq_right (by simp [hnoNext])]
              | direct_cons _ hrd' _ _ hseg' hnraw htot hhasNext htail =>
                rw [hrd] at hrd'; injection hrd' with heq; subst heq
                have hseg := (SplitIndirectAux.segOk_iff ram d).mpr hseg'
                have hraw := (SplitIndirectAux.readAfterWrite_check_iff pol seenWrite d).mpr hnraw
                rw [ite_eq_right (by simp [hseg]), ite_eq_right (by rw [hraw]; decide),
                    ite_eq_right (by omega), ite_eq_left (by simp [hhasNext])]
                exact (ih (step + 1) d.next.toNat
                  (seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
                  _ _ (totalBytes + d.len.toNat) vc).mpr htail
          · rw [ite_eq_left (by revert hio_chk; cases (cfg.features.inOrder && !splitRingInOrderNextOk cfg.size currIdx d) <;> simp)]
            simp only [reduceCtorEq, false_iff]
            intro hrel
            cases hrel with
            | terminal_indirect _ hrd' hptr =>
              rw [hrd] at hrd'; injection hrd' with heq; subst heq
              have hi := hptr.is_indirect
              rw [hind] at hi; cases hi
            | direct_last _ hrd' _ _ _ _ hnoNext =>
              rw [hrd] at hrd'; injection hrd' with heq; subst heq
              exact hio_chk ((SplitIndirectAux.directInOrderCheck_iff cfg.features.inOrder cfg.size currIdx d).mpr
                (fun _ hn => by rw [hnoNext] at hn; cases hn))
            | direct_cons _ hrd' _ hinOrd _ _ _ hhasNext _ =>
              rw [hrd] at hrd'; injection hrd' with heq; subst heq
              exact hio_chk ((SplitIndirectAux.directInOrderCheck_iff cfg.features.inOrder cfg.size currIdx d).mpr
                (fun hio _ => hinOrd hio))
    · rw [ite_eq_left (by omega)]
      simp only [reduceCtorEq, false_iff]
      intro hrel
      cases hrel with
      | direct_last hb => exact hbnd hb
      | direct_cons hb => exact hbnd hb
      | terminal_indirect hb => exact hbnd hb

/-- §2.7.5.3.2 (`split.indirect.device_table_handling`): Bidirectional `iff` equivalence between
    executable `chainSpecWithIndirect` and declarative `SplitDeviceIndirectChainAccepted`. -/
@[model_check "split.indirect.device_table_handling", oasis_helper]
theorem chainSpecWithIndirect_ok_iff
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (headIdx : Nat) (vc : ValidatedChain) :
    chainSpecWithIndirect pol cfg ram directRd indRd headIdx = .ok vc ↔
      SplitDeviceIndirectChainAccepted pol cfg ram directRd indRd headIdx vc :=
  walkSplitChainWithIndirect_ok_iff pol cfg ram directRd indRd cfg.size 0 headIdx false [] [] 0 vc

/-- §2.7.5.3.2 (`split.indirect.device_table_handling`): the device handles zero or more normal
    chained direct descriptors followed by a single terminal `VIRTQ_DESC_F_INDIRECT` descriptor
    (`vc.indirectTableRange.isSome = true` selects `terminal_indirect` derivations). -/
@[oasis "split.indirect.device_table_handling" obligation]
theorem chainSpecWithIndirect_accepts_direct_prefix_then_indirect
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (headIdx : Nat) (vc : ValidatedChain)
    (hacc : SplitDeviceIndirectChainAccepted pol cfg ram directRd indRd headIdx vc)
    (_hind : vc.indirectTableRange.isSome = true) :
    chainSpecWithIndirect pol cfg ram directRd indRd headIdx = .ok vc :=
  (chainSpecWithIndirect_ok_iff pol cfg ram directRd indRd headIdx vc).mpr hacc

private theorem xor_two_and_one (n : BitVec 16) : (n ^^^ 2#16) &&& 1#16 = n &&& 1#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases i with
  | zero => simp
  | succ k =>
    have h1 : (1#16 : BitVec 16).getLsbD (k + 1) = false := by
      simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
    simp [h1]

private theorem xor_two_and_four (n : BitVec 16) : (n ^^^ 2#16) &&& 4#16 = n &&& 4#16 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases i with
  | zero => simp
  | succ k1 =>
    cases k1 with
    | zero => simp
    | succ k2 =>
      cases k2 with
      | zero => simp
      | succ k3 =>
        have h4 : (4#16 : BitVec 16).getLsbD (k3 + 3) = false := by
          simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
        simp [h4]

private theorem walkSplitChainWithIndirect_ignores_ptr_write_flag
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (toggle : StepIdx → Nat → Bool) :
    ∀ (fuel : Nat) (step : StepIdx) (currIdx : Nat) (seenWrite : Bool)
      (readAcc writeAcc : List GuestRange) (totalBytes : Nat),
      walkSplitChainWithIndirect pol cfg ram
        (fun s idx => (directRd s idx).map (fun d =>
          if d.isIndirect && toggle s idx then
            { d with flags := d.flags ^^^ VIRTQ_DESC_F_WRITE }
          else d))
        indRd fuel step currIdx seenWrite readAcc writeAcc totalBytes =
      walkSplitChainWithIndirect pol cfg ram directRd indRd
        fuel step currIdx seenWrite readAcc writeAcc totalBytes := by
  intro fuel
  induction fuel with
  | zero =>
    intros; rfl
  | succ fuel' ih =>
    intro step currIdx seenWrite readAcc writeAcc totalBytes
    unfold walkSplitChainWithIndirect
    by_cases hbnd : currIdx >= cfg.size
    · simp [hbnd]
    · simp only [hbnd, ↓reduceIte]
      cases hrd : directRd step currIdx with
      | none => rfl
      | some d =>
        simp only [Option.map_some]
        cases hind : d.isIndirect with
        | false =>
          simp only [hind, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [ih]
        | true =>
          cases toggle step currIdx with
          | false =>
            simp only [hind, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
          | true =>
            have hind' : ({ d with flags := d.flags ^^^ VIRTQ_DESC_F_WRITE } : SplitDesc).isIndirect = true := by
              simpa only [SplitDesc.isIndirect, VIRTQ_DESC_F_INDIRECT, VIRTQ_DESC_F_WRITE, BitVec.ofNat_eq_ofNat, xor_two_and_four] using hind
            have hnext' : ({ d with flags := d.flags ^^^ VIRTQ_DESC_F_WRITE } : SplitDesc).hasNext = d.hasNext := by
              simp only [SplitDesc.hasNext, VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_WRITE, BitVec.ofNat_eq_ofNat, xor_two_and_one]
            have hreg' : ({ d with flags := d.flags ^^^ VIRTQ_DESC_F_WRITE } : SplitDesc).toRange = d.toRange := rfl
            simp only [Bool.and_true, ↓reduceIte, hind', hnext', hreg']

/-- §2.7.5.3.2 (`split.indirect.device_table_handling`): Universally quantified refinement proving
    that toggling `VIRTQ_DESC_F_WRITE` (`flags ^^^ VIRTQ_DESC_F_WRITE`) on any indirect pointer
    descriptor (`d.isIndirect = true`) returned by `directRd` leaves `chainSpecWithIndirect`
    completely identical across all inputs and outcomes. -/
@[oasis "split.indirect.device_table_handling" obligation]
theorem chainSpecWithIndirect_ignores_ptr_write_flag
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (toggle : StepIdx → Nat → Bool) (headIdx : Nat) :
    chainSpecWithIndirect pol cfg ram
      (fun step idx => (directRd step idx).map (fun d =>
        if d.isIndirect && toggle step idx then
          { d with flags := d.flags ^^^ VIRTQ_DESC_F_WRITE }
        else d))
      indRd headIdx =
    chainSpecWithIndirect pol cfg ram directRd indRd headIdx :=
  walkSplitChainWithIndirect_ignores_ptr_write_flag pol cfg ram directRd indRd toggle
    cfg.size 0 headIdx false [] [] 0

/-- §2.7.5.3 (`split.desc.indirect_negotiated`): When `VIRTIO_F_INDIRECT_DESC` is NOT negotiated
    (`cfg.features.indirectDesc = false`), `chainSpecWithIndirect` rejects any direct head
    descriptor carrying `VIRTQ_DESC_F_INDIRECT` with `.error .unnegotiatedIndirect`. -/
@[model_check "split.desc.indirect_negotiated", oasis_helper]
theorem chainSpecWithIndirect_rejects_indirect_when_unnegotiated
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (headIdx : Nat) (d : SplitDesc)
    (hBnd : headIdx < cfg.size)
    (hNoFeat : cfg.features.indirectDesc = false)
    (hRd : directRd 0 headIdx = some d) (hInd : d.isIndirect = true) :
    chainSpecWithIndirect pol cfg ram directRd indRd headIdx =
      .error (.unnegotiatedIndirect 0 headIdx) := by
  unfold chainSpecWithIndirect
  cases hszEq : cfg.size with
  | zero => omega
  | succ fuel' =>
    unfold walkSplitChainWithIndirect
    have hGe : ¬ (cfg.size ≤ headIdx) := by omega
    simp [hGe, hRd, hInd, hNoFeat]

private theorem rel_no_indirect_when_unnegotiated
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : SplitDescOracle} {indRd : SplitIndirectOracle}
    {fuel step currIdx : Nat} {seenWrite : Bool}
    {readAcc writeAcc : List GuestRange} {totalBytes : Nat} {vc : ValidatedChain}
    (hNoFeat : cfg.features.indirectDesc = false)
    (hrel : SplitChainWithIndirectRel pol cfg ram directRd indRd
      fuel step currIdx seenWrite readAcc writeAcc totalBytes vc) :
    vc.indirectTableRange = none := by
  induction hrel with
  | direct_last => rfl
  | direct_cons _ _ _ _ _ _ _ _ _ ih => exact ih
  | terminal_indirect _ _ hptr =>
    have hf := hptr.feature_negotiated
    rw [hNoFeat] at hf
    cases hf

/-- §2.7.5.3.1 (`split.desc.indirect_negotiated`): when `VIRTIO_F_INDIRECT_DESC` is not
    negotiated, no chain accepted by `chainSpecWithIndirect` uses an indirect descriptor table at
    any depth. -/
@[oasis "split.desc.indirect_negotiated" obligation]
theorem chainSpecWithIndirect_ok_no_indirect_when_unnegotiated
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (headIdx : Nat) (vc : ValidatedChain)
    (hNoFeat : cfg.features.indirectDesc = false)
    (hOk : chainSpecWithIndirect pol cfg ram directRd indRd headIdx = .ok vc) :
    vc.indirectTableRange = none :=
  rel_no_indirect_when_unnegotiated hNoFeat
    ((chainSpecWithIndirect_ok_iff pol cfg ram directRd indRd headIdx vc).mp hOk)

/-- Split conservation theorem:
    When `cfg.features.inOrder = false` and no direct descriptor returned by `directRd` sets
    `VIRTQ_DESC_F_INDIRECT`, `chainSpecWithIndirect` accepts `vc` if and only if
    `chainSpec` accepts `vc`. -/
@[oasis_helper] theorem chainSpecWithIndirect_ok_iff_chainSpec_of_no_indirect
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (hnoInOrder : cfg.features.inOrder = false)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (hnoInd : ∀ step idx d, directRd step idx = some d → d.isIndirect = false)
    (headIdx : Nat) (vc : ValidatedChain) :
    chainSpecWithIndirect pol cfg ram directRd indRd headIdx = .ok vc ↔
      chainSpec pol cfg ram directRd headIdx = .ok vc := by
  suffices haux : ∀ fuel step currIdx sw rAcc wAcc tot,
      walkSplitChainWithIndirect pol cfg ram directRd indRd fuel step currIdx sw rAcc wAcc tot = .ok vc ↔
        walkSplitChain pol cfg ram directRd fuel step currIdx sw rAcc wAcc tot = .ok vc from
    haux cfg.size 0 headIdx false [] [] 0
  intro fuel
  induction fuel with
  | zero =>
    intros
    simp [walkSplitChainWithIndirect, walkSplitChain]
  | succ fuel' ih =>
    intro step currIdx sw rAcc wAcc tot
    unfold walkSplitChainWithIndirect walkSplitChain
    by_cases hbnd : currIdx ≥ cfg.size
    · simp [hbnd]
    · simp only [hbnd, ↓reduceIte, hnoInOrder, Bool.false_and]
      cases hrd : directRd step currIdx with
      | none => simp
      | some d =>
        have hind : d.isIndirect = false := hnoInd step currIdx d hrd
        simp only [hind, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        by_cases hlen0 : d.len.toNat > 0
        · simp only [hlen0, ↓reduceIte, decide_true, Bool.or_true, Bool.and_true]
          cases hram : ram.validRange d.toRange with
          | false =>
            cases sw && !d.isWrite <;>
              by_cases htot : tot + d.len.toNat > U32_MOD <;>
              simp [htot]
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases hraw : (sw && !d.isWrite) with
            | true => simp
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              by_cases htot : tot + d.len.toNat > U32_MOD
              · simp [htot]
              · simp only [htot, ↓reduceIte]
                cases d.hasNext <;> simp [ih]
        · simp only [hlen0, decide_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.or_false, Bool.false_and, Bool.and_false]
          cases sw && !d.isWrite && pol.zeroLenReadAfterWriteIsViolation
          · simp only [Bool.false_eq_true, ↓reduceIte]
            by_cases htot : tot + d.len.toNat > U32_MOD
            · simp [htot]
            · simp only [htot, ↓reduceIte]
              cases d.hasNext <;> simp [ih]
          · simp

end LeanVirtio.Strong
