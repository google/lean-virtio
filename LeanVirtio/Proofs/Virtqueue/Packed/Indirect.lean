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
# Packed Virtqueue Indirect Descriptor Table & LE Codec Proofs (§2.8.7, §2.8.19)
-/
module

public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public import LeanVirtio.Proofs.Basic
import all LeanVirtio.Proofs.Basic
public import LeanVirtio.Proofs.Virtqueue.Packed.Chain
import all LeanVirtio.Proofs.Virtqueue.Packed.Chain
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio.Strong

open LeanVirtio

private theorem packedDescStride_eq : packedDescStride = 16 := rfl

@[simp, oasis_helper]
theorem encodePackedDescLE_length (d : PackedDesc) : (encodePackedDescLE d).length = 16 := rfl

-- Verify that the codec and the named spans agree for every field, not just in total size.
example (d : PackedDesc) :
    let fieldBytes (field : PackedDescField) :=
      let unique : packedDescLayout.HasUniqueField field := by cases field <;> decide
      let span := packedDescLayout.fieldSpan field unique
      ((encodePackedDescLE d).drop span.offset).take span.width.bytes
    fieldBytes .addr = encodeLE64 d.addr ∧
    fieldBytes .len = encodeLE32 d.len ∧
    fieldBytes .id = encodeLE16 d.id ∧
    fieldBytes .flags = encodeLE16 d.flags :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Exact round-trip decoding theorem for 16-byte little-endian Packed descriptors (§2.8.15). -/
@[oasis_helper] theorem decodePackedDescLE_encodePackedDescLE (d : PackedDesc) :
    decodePackedDescLE (encodePackedDescLE d) = some d := by
  have h1 := decodeLE64_encodeLE64 d.addr
  have h2 := decodeLE32_encodeLE32 d.len
  have h3 := decodeLE16_encodeLE16 d.id
  have h4 := decodeLE16_encodeLE16 d.flags
  unfold encodePackedDescLE decodePackedDescLE
  simp only [encodeLE64, encodeLE32, encodeLE16, List.cons_append, List.nil_append] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

/-- Decoding a Packed descriptor requires exactly 16 bytes. Its field widths bound each value. -/
@[oasis_helper] theorem decodePackedDescLE_bounds {bytes : List UInt8} {d : PackedDesc}
    (h : decodePackedDescLE bytes = some d) :
    bytes.length = 16 ∧ d.addr.toNat < U64_MOD ∧ d.len.toNat < U32_MOD ∧
    d.id.toNat < U16_MOD ∧ d.flags.toNat < U16_MOD := by
  unfold decodePackedDescLE at h
  split at h
  · exact ⟨rfl, d.addr.isLt, d.len.isLt, d.id.isLt, d.flags.isLt⟩
  · contradiction

/-- §2.8.19: Driver-side flag validity for a Packed indirect descriptor entry permits only
    `VIRTQ_DESC_F_WRITE` (or no flags set). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedIndirectEntryFlagsOk_iff (d : PackedDesc) :
    packedIndirectEntryFlagsOk d = true ↔
      (d.flags = 0#16 ∨ d.flags = VIRTQ_DESC_F_WRITE) := by
  unfold packedIndirectEntryFlagsOk
  simp [Bool.or_eq_true, beq_iff_eq]

/-- §2.8.19: Every valid Packed indirect table descriptor has `hasNext = false` and `isIndirect = false`. -/
@[oasis_helper] theorem packedIndirectEntryFlagsOk_implies_no_next_no_indirect {d : PackedDesc}
    (h : packedIndirectEntryFlagsOk d = true) :
    d.hasNext = false ∧ d.isIndirect = false := by
  rcases (packedIndirectEntryFlagsOk_iff d).mp h with h0 | hw
  · simp [PackedDesc.hasNext, PackedDesc.isIndirect, h0, VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_INDIRECT]
  · simp [PackedDesc.hasNext, PackedDesc.isIndirect, hw, VIRTQ_DESC_F_WRITE, VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_INDIRECT]

/-! ## Bidirectional `iff` Characterization of Packed Indirect Table Walker (§2.8.7, §2.8.19) -/

namespace PackedIndirectAux

def EarlierWrite (pol : ChainPolicy) (d : PackedDesc) : Prop :=
  d.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)

def earlierWriteBool (pol : ChainPolicy) (d : PackedDesc) : Bool :=
  d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))

@[oasis_helper] theorem earlierWriteBool_eq_true_iff (pol : ChainPolicy) (d : PackedDesc) :
    earlierWriteBool pol d = true ↔ EarlierWrite pol d := by
  unfold earlierWriteBool EarlierWrite
  simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

def LaterRead (pol : ChainPolicy) (d : PackedDesc) : Prop :=
  d.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)

@[oasis_helper] theorem not_packedReadAfterWrite_iff {pol : ChainPolicy} {a b : PackedDesc} :
    ¬ PackedReadAfterWrite pol a b ↔ (EarlierWrite pol a → ¬ LaterRead pol b) := by
  unfold PackedReadAfterWrite EarlierWrite LaterRead
  constructor
  · intro h ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact h ⟨ha1, ha2, hb1, hb2⟩
  · intro h ⟨ha1, ha2, hb1, hb2⟩
    exact h ⟨ha1, ha2⟩ ⟨hb1, hb2⟩

/-- Sequential table fetch of `remaining` entries starting at `indIdx` (re-exported from `Spec.Indirect`). -/
abbrev TableEntriesAt := PackedIndirectTableEntriesAt

/-- Acceptance conditions on suffix `ds` of a Packed indirect table. -/
def AccFrom (pol : ChainPolicy) (ram : RamLayout) (sw : Bool)
    (ds : List PackedDesc) : Prop :=
  (∀ d ∈ ds, PackedIndirectEntryLocalOk ram d) ∧
  (sw = true → ∀ d ∈ ds, ¬ LaterRead pol d) ∧
  ds.Pairwise (fun a b => ¬ PackedReadAfterWrite pol a b)

/-- Result accumulator for suffix `ds` of a Packed indirect table. -/
def resultFrom (tableEntries : Nat) (headBufferId : BitVec 16) (nextAvail : PackedIndex) (ptrReg : GuestRange)
    (readAcc writeAcc : List GuestRange) (total : Nat) (ds : List PackedDesc) : ValidatedPackedChain where
  wireId             := headBufferId
  readable           := readAcc ++ (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange
  writable           := writeAcc ++ (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange
  totalBytes         := total + (ds.map (fun d => d.len.toNat)).sum
  nextAvail          := nextAvail
  stepsVisited       := tableEntries
  indirectTableRange := some ptrReg

@[oasis_helper] theorem TableEntriesAt_length_eq {tableEntries : Nat} {indRd : PackedIndirectOracle} :
    ∀ {step idx rem : Nat} {ds : List PackedDesc},
      TableEntriesAt tableEntries indRd step idx rem ds → ds.length = rem
  | _, _, 0, _, rfl => rfl
  | _, _, _ + 1, _, ⟨_, _, _, rfl, _, h⟩ => congrArg (· + 1) (TableEntriesAt_length_eq h)

@[oasis_helper] theorem accFrom_nil {pol : ChainPolicy} {ram : RamLayout} {sw : Bool} :
    AccFrom pol ram sw [] := ⟨by simp, by simp, List.Pairwise.nil⟩

@[oasis_helper] theorem accFrom_cons {pol : ChainPolicy} {ram : RamLayout} {sw : Bool}
    {d : PackedDesc} {ds : List PackedDesc} :
    AccFrom pol ram sw (d :: ds) ↔
      PackedIndirectEntryLocalOk ram d ∧ ¬ (sw = true ∧ LaterRead pol d) ∧
      AccFrom pol ram (sw || earlierWriteBool pol d) ds := by
  unfold AccFrom
  simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons]
  constructor
  · rintro ⟨⟨hl, hls⟩, hsw, ⟨hd, hp⟩⟩
    refine ⟨hl, fun ⟨h1, h2⟩ => (hsw h1).1 h2, hls, ?_, hp⟩
    intro h e he
    cases hsw' : sw
    · rw [hsw', Bool.false_or, earlierWriteBool_eq_true_iff] at h
      exact (not_packedReadAfterWrite_iff.mp (hd e he)) h
    · exact (hsw hsw').2 e he
  · rintro ⟨hl, hsw, hls, hsw', hp⟩
    refine ⟨⟨hl, hls⟩, fun h => ⟨fun h2 => hsw ⟨h, h2⟩, hsw' (by simp [h])⟩,
      ⟨fun e he => not_packedReadAfterWrite_iff.mpr (fun hw => hsw' (by
        rw [Bool.or_eq_true, earlierWriteBool_eq_true_iff]; exact Or.inr hw) e he), hp⟩⟩

@[oasis_helper] theorem accFrom_init_iff {pol : ChainPolicy} {ram : RamLayout} {ds : List PackedDesc} :
    AccFrom pol ram false ds ↔ PackedIndirectTableAccepted pol ram ds := by
  unfold AccFrom PackedIndirectTableAccepted
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, fun h => absurd h Bool.false_ne_true, h3⟩

@[oasis_helper] theorem resultFrom_cons (tableEntries : Nat) (headBufferId : BitVec 16) (nextAvail : PackedIndex) (ptrReg : GuestRange)
    (readAcc writeAcc : List GuestRange) (total : Nat) (d : PackedDesc) (ds : List PackedDesc) :
    resultFrom tableEntries headBufferId nextAvail ptrReg readAcc writeAcc total (d :: ds) =
      resultFrom tableEntries headBufferId nextAvail ptrReg
        (if (!d.isWrite && decide (d.len.toNat > 0)) = true then readAcc ++ [d.toRange] else readAcc)
        (if (d.isWrite && decide (d.len.toNat > 0)) = true then writeAcc ++ [d.toRange] else writeAcc)
        (total + d.len.toNat) ds := by
  unfold resultFrom
  simp only [List.filter_cons]
  split <;> split <;> simp [List.append_assoc] <;> omega

@[oasis_helper] theorem segOk_iff (ram : RamLayout) (d : PackedDesc) :
    (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true ↔
      (d.len.toNat > 0 → ram.Covers d.toRange) := by
  by_cases h : d.len.toNat > 0
  · rw [ite_eq_left h, RamLayout.validRange_iff]
    exact ⟨fun hc _ => hc, fun hc => hc h⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ hp => False.elim (h hp), fun _ => rfl⟩

@[oasis_helper] theorem readAfterWrite_check_iff (pol : ChainPolicy) (sw : Bool) (d : PackedDesc) :
    (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false ↔
      ¬ (sw = true ∧ LaterRead pol d) := by
  unfold LaterRead
  cases sw <;> cases d.isWrite <;> cases pol.zeroLenReadAfterWriteIsViolation <;> simp

/-- Core inductive characterization of `walkPackedIndirectTable` for arbitrary accumulator state. -/
@[oasis_helper] theorem walkPackedIndirectTable_ok_iff_aux
    (pol : ChainPolicy) (ram : RamLayout) (tableEntries : Nat) (indRd : PackedIndirectOracle)
    (headBufferId : BitVec 16) (nextAvail : PackedIndex) (ptrReg : GuestRange) :
    ∀ remaining step indIdx sw readAcc writeAcc total vc,
      (walkPackedIndirectTable pol ram tableEntries indRd headBufferId nextAvail ptrReg
        step indIdx remaining sw readAcc writeAcc total = .ok vc ↔
        ∃ ds, TableEntriesAt tableEntries indRd step indIdx remaining ds ∧
          AccFrom pol ram sw ds ∧
          vc = resultFrom tableEntries headBufferId nextAvail ptrReg readAcc writeAcc total ds) := by
  intro remaining
  induction remaining with
  | zero =>
    intro step indIdx sw readAcc writeAcc total vc
    unfold walkPackedIndirectTable
    constructor
    · intro h
      injection h with hvc
      refine ⟨[], rfl, accFrom_nil, ?_⟩
      unfold resultFrom
      simpa using hvc.symm
    · rintro ⟨ds, rfl, _, rfl⟩
      unfold resultFrom
      simp
  | succ rem' ih =>
    intro step indIdx sw readAcc writeAcc total vc
    unfold walkPackedIndirectTable
    by_cases hbnd : indIdx < tableEntries
    · rw [ite_eq_right (by omega)]
      cases hrd : indRd step indIdx with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨ds, ⟨_, d, rest, _, h1, _⟩, _, _⟩
        rw [hrd] at h1
        cases h1
      | some d =>
        simp only []
        by_cases hfl : packedIndirectEntryDeviceFlagsOk d = true
        · rw [ite_eq_right (by simp [hfl])]
          by_cases hseg : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true
          · rw [ite_eq_right (by simp [hseg])]
            by_cases hraw : (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false
            · rw [ite_eq_right (by rw [hraw]; decide)]
              rw [ih (step + 1) (indIdx + 1)
                (sw || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
                _ _ (total + d.len.toNat) vc]
              have hloc : PackedIndirectEntryLocalOk ram d :=
                ⟨hfl, (segOk_iff ram d).mp hseg⟩
              have hnraw : ¬ (sw = true ∧ LaterRead pol d) :=
                (readAfterWrite_check_iff pol sw d).mp hraw
              constructor
              · rintro ⟨rest, htr, hacc, rfl⟩
                refine ⟨d :: rest, ⟨hbnd, d, rest, rfl, hrd, htr⟩, ?_, ?_⟩
                · exact accFrom_cons.mpr ⟨hloc, hnraw, hacc⟩
                · exact (resultFrom_cons tableEntries headBufferId nextAvail ptrReg readAcc writeAcc total d rest).symm
              · rintro ⟨ds, ⟨_, d', rest, rfl, hrd', htr⟩, hacc, hvc⟩
                rw [hrd] at hrd'
                injection hrd' with hd_eq
                subst hd_eq
                have ⟨_, _, hacc'⟩ := accFrom_cons.mp hacc
                refine ⟨rest, htr, hacc', ?_⟩
                rw [hvc, resultFrom_cons]
            · rw [ite_eq_left (by revert hraw; cases (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) <;> simp)]
              simp only [reduceCtorEq, false_iff]
              rintro ⟨ds, ⟨_, d', rest, rfl, hrd', _⟩, hacc, _⟩
              rw [hrd] at hrd'
              injection hrd' with hd_eq
              subst hd_eq
              have ⟨_, hnraw, _⟩ := accFrom_cons.mp hacc
              exact hraw ((readAfterWrite_check_iff pol sw d).mpr hnraw)
          · rw [ite_eq_left (by revert hseg; cases (if d.len.toNat > 0 then ram.validRange d.toRange else true) <;> simp)]
            simp only [reduceCtorEq, false_iff]
            rintro ⟨ds, ⟨_, d', rest, rfl, hrd', _⟩, hacc, _⟩
            rw [hrd] at hrd'
            injection hrd' with hd_eq
            subst hd_eq
            have ⟨hloc, _, _⟩ := accFrom_cons.mp hacc
            exact hseg ((segOk_iff ram d).mpr hloc.2)
        · rw [ite_eq_left (by revert hfl; cases packedIndirectEntryDeviceFlagsOk d <;> simp)]
          simp only [reduceCtorEq, false_iff]
          rintro ⟨ds, ⟨_, d', rest, rfl, hrd', _⟩, hacc, _⟩
          rw [hrd] at hrd'
          injection hrd' with hd_eq
          subst hd_eq
          have ⟨hloc, _, _⟩ := accFrom_cons.mp hacc
          exact hfl hloc.1
    · rw [ite_eq_left (by omega)]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨ds, ⟨hb, _⟩, _, _⟩
      exact hbnd hb

end PackedIndirectAux

/-- Top-level bidirectional `iff` equivalence (§2.8.7, §2.8.19):
    `walkPackedIndirectTable` from the initial accumulator state succeeds with `.ok vc` iff there
    exists a sequential descriptor list `ds` of length `tableEntries` fetched from `indRd` starting
    at `step` that satisfies `PackedIndirectTableAccepted pol ram ds` and
    `vc = packedIndirectChainView headBufferId nextAvail ptrReg ds`. -/
@[oasis_helper] theorem walkPackedIndirectTable_ok_iff
    (pol : ChainPolicy) (ram : RamLayout) (tableEntries : Nat) (indRd : PackedIndirectOracle)
    (headBufferId : BitVec 16) (nextAvail : PackedIndex) (ptrReg : GuestRange) (step : StepIdx)
    (vc : ValidatedPackedChain) :
    walkPackedIndirectTable pol ram tableEntries indRd headBufferId nextAvail ptrReg
      step 0 tableEntries false [] [] 0 = .ok vc ↔
      ∃ ds, PackedIndirectAux.TableEntriesAt tableEntries indRd step 0 tableEntries ds ∧
        PackedIndirectTableAccepted pol ram ds ∧
        vc = packedIndirectChainView headBufferId nextAvail ptrReg ds := by
  rw [PackedIndirectAux.walkPackedIndirectTable_ok_iff_aux pol ram tableEntries indRd
        headBufferId nextAvail ptrReg tableEntries step 0 false [] [] 0 vc]
  constructor
  · rintro ⟨ds, htr, hacc, rfl⟩
    have hlen := PackedIndirectAux.TableEntriesAt_length_eq htr
    refine ⟨ds, htr, PackedIndirectAux.accFrom_init_iff.mp hacc, ?_⟩
    unfold PackedIndirectAux.resultFrom packedIndirectChainView
    simp [hlen]
  · rintro ⟨ds, htr, hacc, rfl⟩
    have hlen := PackedIndirectAux.TableEntriesAt_length_eq htr
    refine ⟨ds, htr, PackedIndirectAux.accFrom_init_iff.mpr hacc, ?_⟩
    unfold PackedIndirectAux.resultFrom packedIndirectChainView
    simp [hlen]

/-- Spatial confinement corollary for Packed indirect tables: every readable and writable buffer
    range returned by `walkPackedIndirectTable` is covered by guest RAM (`ram.Covers r`). -/
@[oasis_helper] theorem walkPackedIndirectTable_regions_covered
    {pol : ChainPolicy} {ram : RamLayout} {tableEntries : Nat} {indRd : PackedIndirectOracle}
    {headBufferId : BitVec 16} {nextAvail : PackedIndex} {ptrReg : GuestRange} {step : StepIdx}
    {vc : ValidatedPackedChain}
    (hok : walkPackedIndirectTable pol ram tableEntries indRd headBufferId nextAvail ptrReg
            step 0 tableEntries false [] [] 0 = .ok vc) :
    (∀ r ∈ vc.readable, ram.Covers r) ∧ (∀ r ∈ vc.writable, ram.Covers r) := by
  obtain ⟨ds, _, ⟨hloc, _⟩, rfl⟩ :=
    (walkPackedIndirectTable_ok_iff pol ram tableEntries indRd headBufferId nextAvail ptrReg step vc).mp hok
  unfold packedIndirectChainView
  constructor
  · intro r hr
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hr
    obtain ⟨d, ⟨hd_mem, _, hd_pos⟩, rfl⟩ := hr
    exact (hloc d hd_mem).2 hd_pos
  · intro r hr
    simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨d, ⟨hd_mem, _, hd_pos⟩, rfl⟩ := hr
    exact (hloc d hd_mem).2 hd_pos

/-- §2.8.19 (`packed.indirect.table_and_chaining_rules`): Bidirectional `iff` equivalence between
    executable `packedIndirectAndChainingRulesCheck` and declarative `PackedIndirectAndChainingRulesOk`. -/
@[model_check "packed.indirect.table_and_chaining_rules",
  model_check "packed.indirect.negotiated",
  model_check "packed.sg.max_list_len_queue_size", oasis_helper]
theorem packedIndirectAndChainingRulesCheck_iff
    (cfg : VqConfig) (directList indTable : List PackedDesc) :
    packedIndirectAndChainingRulesCheck cfg directList indTable = true ↔
      PackedIndirectAndChainingRulesOk cfg directList indTable := by
  unfold packedIndirectAndChainingRulesCheck
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff,
    List.any_eq_false, List.all_eq_true, decide_eq_false_iff_not, decide_eq_true_eq,
    packedIndirectEntryFlagsOk_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨?_, ?_, h3, h4⟩
    · rintro ⟨d, hd, hind⟩
      rcases h1 with hnone | hfeat
      · exact False.elim (hnone d hd hind)
      · exact hfeat
    · intro hchain d hd
      rcases h2 with ⟨hnoNext, hlenLe⟩ | hallNoInd
      · exfalso
        rcases hchain with ⟨d', hd', hn⟩ | hgt
        · exact hnoNext d' hd' hn
        · exact hlenLe hgt
      · exact hallNoInd d hd
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨⟨⟨?_, ?_⟩, h3⟩, h4⟩
    · by_cases hex : ∃ d ∈ directList, d.isIndirect = true
      · exact Or.inr (h1 hex)
      · exact Or.inl (fun d hd hi => hex ⟨d, hd, hi⟩)
    · by_cases hch : (∃ d ∈ directList, d.hasNext = true) ∨ directList.length > 1
      · exact Or.inr (h2 hch)
      · exact Or.inl ⟨fun d hd hn => hch (Or.inl ⟨d, hd, hn⟩), fun hgt => hch (Or.inr hgt)⟩

/-- Driver indirect/chaining rule check enforces `VIRTIO_F_INDIRECT_DESC` negotiation whenever any
    direct descriptor sets `VIRTQ_DESC_F_INDIRECT` (§2.8.19). -/
@[oasis "packed.indirect.negotiated" obligation]
theorem packedIndirectAndChainingRulesCheck_indirect_negotiated
    {cfg : VqConfig} {directList indTable : List PackedDesc}
    (h : packedIndirectAndChainingRulesCheck cfg directList indTable = true)
    (hex : ∃ d ∈ directList, d.isIndirect = true) :
    cfg.features.indirectDesc = true :=
  ((packedIndirectAndChainingRulesCheck_iff cfg directList indTable).mp h).indirect_negotiated hex

/-- Driver indirect/chaining rule check forbids `VIRTQ_DESC_F_INDIRECT` in any direct list linked
    by `VIRTQ_DESC_F_NEXT` (§2.8.19). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedIndirectAndChainingRulesCheck_no_indirect_in_chained_list
    {cfg : VqConfig} {directList indTable : List PackedDesc}
    (h : packedIndirectAndChainingRulesCheck cfg directList indTable = true)
    (hchain : (∃ d ∈ directList, d.hasNext = true) ∨ directList.length > 1) :
    ∀ d ∈ directList, d.isIndirect = false :=
  ((packedIndirectAndChainingRulesCheck_iff cfg directList indTable).mp h).no_indirect_in_chained_list hchain

/-- Driver indirect/chaining rule check forbids any flag except `VIRTQ_DESC_F_WRITE` on entries of
    a Packed indirect descriptor table (§2.8.19). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedIndirectAndChainingRulesCheck_entries_write_only_flag
    {cfg : VqConfig} {directList indTable : List PackedDesc}
    (h : packedIndirectAndChainingRulesCheck cfg directList indTable = true) :
    ∀ d ∈ indTable, d.flags = 0#16 ∨ d.flags = VIRTQ_DESC_F_WRITE :=
  ((packedIndirectAndChainingRulesCheck_iff cfg directList indTable).mp h).indirect_entries_write_only_flag

/-- Driver indirect/chaining rule check bounds the indirect descriptor table length by `cfg.size`
    (§2.8.7, §2.8.17). -/
@[oasis "packed.sg.max_list_len_queue_size" obligation]
theorem packedIndirectAndChainingRulesCheck_table_within_ring
    {cfg : VqConfig} {directList indTable : List PackedDesc}
    (h : packedIndirectAndChainingRulesCheck cfg directList indTable = true) :
    indTable.length ≤ cfg.size :=
  ((packedIndirectAndChainingRulesCheck_iff cfg directList indTable).mp h).indirect_table_within_ring

/-! ## Packed Direct & Indirect Walker `iff` Characterizations and Layer 1 Conservation -/

/-- §2.8.7 (`packed.indirect.negotiated`): `walkPackedDirectChainNoIndirect` rejects any
    available descriptor carrying `VIRTQ_DESC_F_INDIRECT` whenever `VIRTIO_F_INDIRECT_DESC`
    is NOT negotiated (`cfg.features.indirectDesc = false`). -/
@[oasis_helper] theorem walkPackedDirectChainNoIndirect_rejects_indirect_when_unnegotiated
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : PackedDescOracle)
    (fuel step : Nat) (curr : PackedIndex) (sw : Bool)
    (rAcc wAcc : List GuestRange) (tot : Nat) (d : PackedDesc)
    (hBnd : curr.index < cfg.size) (hNoFeat : cfg.features.indirectDesc = false)
    (hRd : rd step curr.index = some d) (hAv : d.isAvailable curr.wrapCounter = true)
    (hInd : d.isIndirect = true) :
    walkPackedDirectChainNoIndirect pol cfg ram rd (fuel + 1) step curr sw rAcc wAcc tot =
      .error (.unnegotiatedIndirect step curr.index) := by
  unfold walkPackedDirectChainNoIndirect
  have hGe : ¬ (curr.index ≥ cfg.size) := by omega
  simp [hGe, hRd, hAv, hInd, hNoFeat]

/-- Exact acceptance equivalence between `walkPackedDirectChainNoIndirect` and `walkPackedChain`
    for arbitrary accumulator states: both walkers accept identical inputs with identical outputs
    (differing only in typed error provenance on rejected chains). -/
@[oasis_helper] theorem walkPackedDirectChainNoIndirect_ok_iff_walkPackedChain
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : PackedDescOracle) :
    ∀ fuel step curr sw rAcc wAcc tot optVc,
      walkPackedDirectChainNoIndirect pol cfg ram rd fuel step curr sw rAcc wAcc tot = .ok optVc ↔
        walkPackedChain pol cfg ram rd fuel step curr sw rAcc wAcc tot = .ok optVc := by
  intro fuel
  induction fuel with
  | zero =>
    intros
    simp [walkPackedDirectChainNoIndirect, walkPackedChain]
  | succ fuel' ih =>
    intro step curr sw rAcc wAcc tot optVc
    unfold walkPackedDirectChainNoIndirect walkPackedChain
    by_cases hbnd : curr.index ≥ cfg.size
    · simp [hbnd]
    · simp only [hbnd, ↓reduceIte]
      cases hrd : rd step curr.index with
      | none => simp
      | some d =>
        simp only []
        cases hav : d.isAvailable curr.wrapCounter with
        | false =>
          simp only [Bool.not_false, ↓reduceIte]
          cases step == 0 <;> simp
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hind : d.isIndirect with
          | true =>
            cases cfg.features.indirectDesc <;> simp
          | false =>
            simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
            by_cases hlen0 : d.len.toNat > 0
            · simp only [hlen0, ↓reduceIte, decide_true, Bool.or_true, Bool.and_true]
              cases hram : ram.validRange d.toRange with
              | false =>
                cases sw && !d.isWrite <;> simp
              | true =>
                simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
                cases hraw : (sw && !d.isWrite) with
                | true => simp
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  cases d.hasNext <;> simp [ih]
            · simp only [hlen0, decide_false, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Bool.or_false, Bool.false_and]
              cases sw && !d.isWrite && pol.zeroLenReadAfterWriteIsViolation
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases d.hasNext <;> simp [ih]
              · simp

/-- §2.8.7, §2.8.19 (`packed.indirect.table_and_chaining_rules`): Bidirectional `iff` equivalence
    between executable `packedChainSpecWithIndirect` returning `.ok (some vc)` and declarative
    `PackedDeviceIndirectChainAccepted`. -/
@[model_check "packed.indirect.table_and_chaining_rules",
  model_check "packed.sg.max_list_len_queue_size", oasis_helper]
theorem packedChainSpecWithIndirect_ok_some_iff
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) (vc : ValidatedPackedChain) :
    packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc) ↔
      PackedDeviceIndirectChainAccepted pol cfg ram directRd indRd avail vc := by
  unfold packedChainSpecWithIndirect PackedDeviceIndirectChainAccepted
  dsimp +instances only [packedDescStride_eq]
  by_cases hsz : cfg.size = 0
  · simp [hsz]
  · have hsz_pos : cfg.size > 0 := Nat.pos_of_ne_zero hsz
    have hsz_beq : (cfg.size == 0) = false := beq_eq_false_iff_ne.mpr hsz
    rw [ite_eq_right (by rw [hsz_beq]; decide)]
    by_cases hbnd : avail.index < cfg.size
    · rw [ite_eq_right (by omega)]
      cases hrd0 : directRd 0 avail.index with
      | none =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, _, ⟨ptr, _, h1, _⟩ | ⟨ds, last, htr, _, hlast, _⟩⟩
        · exact h1
        · cases ds with
          | nil => simp at hlast
          | cons d0 rest =>
            have hf := htr.fetched 0 (by simp)
            simp [PackedIndex.advance] at hf
            rw [hrd0] at hf; cases hf
      | some d0 =>
        simp only []
        cases hav : d0.isAvailable avail.wrapCounter with
        | false =>
          simp only [Bool.not_false, ↓reduceIte, Except.ok.injEq, reduceCtorEq, false_iff]
          rintro ⟨_, _, ⟨ptr, _, h1, hptr, _⟩ | ⟨ds, last, htr, _, hlast, _⟩⟩
          · injection h1 with heq; subst heq
            have ha := hptr.is_available; rw [hav] at ha; cases ha
          · cases ds with
            | nil => simp at hlast
            | cons d0' rest =>
              have hf := htr.fetched 0 (by simp)
              have ha := htr.available 0 (by simp)
              simp [PackedIndex.advance] at hf ha
              rw [hrd0] at hf; injection hf with heq; subst heq
              rw [hav] at ha; cases ha
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hind : d0.isIndirect with
          | true =>
            simp only [↓reduceIte]
            constructor
            · intro hok
              by_cases hfeat : cfg.features.indirectDesc = true
              · rw [ite_eq_right (by simp [hfeat])] at hok
                by_cases hnext : d0.hasNext = false
                · rw [ite_eq_right (by simp [hnext])] at hok
                  by_cases hlen : d0.len.toNat > 0 ∧ d0.len.toNat % 16 = 0
                  · have hlen_cond : (d0.len.toNat == 0 || d0.len.toNat % 16 != 0) = false := by
                      simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]; omega
                    rw [ite_eq_right (by rw [hlen_cond]; decide)] at hok
                    by_cases hent : d0.len.toNat / 16 ≤ cfg.size
                    · rw [ite_eq_right (by omega)] at hok
                      by_cases hram : ram.validRange d0.toRange = true
                      · rw [ite_eq_right (by simp [hram])] at hok
                        cases hw : walkPackedIndirectTable pol ram (d0.len.toNat / 16) indRd d0.id
                            (avail.stepOne cfg.size) d0.toRange 1 0 (d0.len.toNat / 16) false [] [] 0 with
                        | error e => rw [hw] at hok; cases hok
                        | ok vc' =>
                          rw [hw] at hok
                          injection hok with hsome
                          injection hsome with hvc
                          subst hvc
                          obtain ⟨ds, htr, hacc, hview⟩ :=
                            (walkPackedIndirectTable_ok_iff pol ram (d0.len.toNat / 16) indRd
                              d0.id (avail.stepOne cfg.size) d0.toRange 1 vc').mp hw
                          refine ⟨hsz_pos, hbnd, Or.inl ⟨d0, ds, rfl,
                            ⟨hav, hind, hfeat, hnext, hlen, hent, (RamLayout.validRange_iff _ _).mp hram⟩,
                            htr, hacc, hview⟩⟩
                      · rw [ite_eq_left (by revert hram; cases ram.validRange d0.toRange <;> simp)] at hok
                        cases hok
                    · rw [ite_eq_left (by omega)] at hok
                      cases hok
                  · have hlen_cond : (d0.len.toNat == 0 || d0.len.toNat % 16 != 0) = true := by
                      simp [Bool.or_eq_true, beq_iff_eq, bne_iff_ne]; omega
                    rw [ite_eq_left hlen_cond] at hok
                    cases hok
                · rw [ite_eq_left (by revert hnext; cases d0.hasNext <;> simp)] at hok
                  cases hok
              · rw [ite_eq_left (by revert hfeat; cases cfg.features.indirectDesc <;> simp)] at hok
                cases hok
            · rintro ⟨_, _, ⟨ptr, ds, h1, hptr, htr, hacc, hvc⟩ | ⟨ds, last, htr, hacc, hlast, _⟩⟩
              · injection h1 with heq; subst heq
                rcases hptr with ⟨_, _, hfeat, hnext, hlen, hent, hcov⟩
                have hlen_cond : (d0.len.toNat == 0 || d0.len.toNat % 16 != 0) = false := by
                  simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]; omega
                have hram : ram.validRange d0.toRange = true :=
                  (RamLayout.validRange_iff _ _).mpr hcov
                rw [ite_eq_right (by simp [hfeat]), ite_eq_right (by simp [hnext]),
                    ite_eq_right (by rw [hlen_cond]; decide), ite_eq_right (by omega),
                    ite_eq_right (by simp [hram])]
                have hw := (walkPackedIndirectTable_ok_iff pol ram (d0.len.toNat / 16) indRd
                  d0.id (avail.stepOne cfg.size) d0.toRange 1 vc).mpr ⟨ds, htr, hacc, hvc⟩
                rw [hw]
              · cases ds with
                | nil => simp at hlast
                | cons d0' rest =>
                  have hf := htr.fetched 0 (by simp)
                  simp [PackedIndex.advance] at hf
                  rw [hrd0] at hf; injection hf with heq; subst heq
                  have hnoInd := (hacc.local_ok d0 List.mem_cons_self).1
                  rw [hind] at hnoInd; cases hnoInd
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hconv :
                walkPackedDirectChainNoIndirect pol cfg ram directRd cfg.size 0 avail false [] [] 0 = .ok (some vc) ↔
                  packedChainSpec pol cfg ram directRd avail = .ok (some vc) := by
              unfold packedChainSpec
              exact walkPackedDirectChainNoIndirect_ok_iff_walkPackedChain
                pol cfg ram directRd cfg.size 0 avail false [] [] 0 (some vc)
            rw [hconv, packedChainSpec_ok_some_iff]
            constructor
            · rintro ⟨ds, htr, hacc, hlast, hview⟩
              cases hgl : ds.getLast? with
              | none => rw [hgl] at hlast; simp at hlast
              | some last =>
                rw [hgl, Option.map_some, Option.some.injEq] at hlast
                have hlast_w : last.id = vc.wireId := BitVec.eq_of_toNat_eq (by simpa [ValidatedPackedChain.bufferId] using hlast)
                rw [← hlast_w] at hview
                exact ⟨hsz_pos, hbnd, Or.inr ⟨ds, last, htr, hacc, hgl, hview⟩⟩
            · rintro ⟨_, _, ⟨ptr, _, h1, hptr, _⟩ | ⟨ds, last, htr, hacc, hgl, hview⟩⟩
              · injection h1 with heq; subst heq
                have hi := hptr.is_indirect; rw [hind] at hi; cases hi
              · refine ⟨ds, htr, hacc, ?_, ?_⟩
                · rw [hgl, hview]; rfl
                · rw [hview]; rfl
    · rw [ite_eq_left (by omega)]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, hb, _⟩
      exact hbnd hb

/-- Exact `.ok none` characterization for `packedChainSpecWithIndirect`: returns `.ok none` iff
    `cfg.size > 0`, `avail.index < cfg.size`, and the head descriptor at `avail` is unavailable. -/
@[oasis_helper] theorem packedChainSpecWithIndirect_ok_none_iff
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) :
    packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok none ↔
      cfg.size > 0 ∧ avail.index < cfg.size ∧
      ∃ d, directRd 0 avail.index = some d ∧ d.isAvailable avail.wrapCounter = false := by
  unfold packedChainSpecWithIndirect
  by_cases hsz : cfg.size = 0
  · simp [hsz]
  · have hsz_pos : cfg.size > 0 := Nat.pos_of_ne_zero hsz
    have hsz_beq : (cfg.size == 0) = false := beq_eq_false_iff_ne.mpr hsz
    rw [ite_eq_right (by rw [hsz_beq]; decide)]
    by_cases hbnd : avail.index < cfg.size
    · rw [ite_eq_right (by omega)]
      cases hrd0 : directRd 0 avail.index with
      | none => simp
      | some d0 =>
        simp only [Option.some.injEq]
        cases hav : d0.isAvailable avail.wrapCounter with
        | false =>
          simp [hsz_pos, hbnd, hav]
        | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          cases hind : d0.isIndirect with
          | true =>
            simp only [↓reduceIte]
            constructor
            · intro hok
              split at hok <;> try cases hok
              split at hok <;> try cases hok
              split at hok <;> try cases hok
              split at hok <;> try cases hok
              split at hok <;> try cases hok
              split at hok <;> cases hok
            · rintro ⟨_, _, d, rfl, ha⟩
              rw [hav] at ha; cases ha
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hconv :
                walkPackedDirectChainNoIndirect pol cfg ram directRd cfg.size 0 avail false [] [] 0 = .ok none ↔
                  packedChainSpec pol cfg ram directRd avail = .ok none := by
              unfold packedChainSpec
              exact walkPackedDirectChainNoIndirect_ok_iff_walkPackedChain
                pol cfg ram directRd cfg.size 0 avail false [] [] 0 none
            rw [hconv, packedChainSpec_ok_none_iff]
            simp [hrd0, hav]
    · rw [ite_eq_left (by omega)]
      simp only [reduceCtorEq, false_iff]
      rintro ⟨_, hb, _⟩
      exact hbnd hb

/-- §2.8.7 (`packed.indirect.negotiated`): When `VIRTIO_F_INDIRECT_DESC` is NOT negotiated
    (`cfg.features.indirectDesc = false`), `packedChainSpecWithIndirect` rejects any available
    head descriptor carrying `VIRTQ_DESC_F_INDIRECT` with `.error .unnegotiatedIndirect`. -/
@[model_check "packed.indirect.negotiated", oasis_helper]
theorem packedChainSpecWithIndirect_rejects_indirect_when_unnegotiated
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) (d : PackedDesc)
    (hBnd : avail.index < cfg.size)
    (hNoFeat : cfg.features.indirectDesc = false)
    (hRd : directRd 0 avail.index = some d)
    (hAv : d.isAvailable avail.wrapCounter = true)
    (hInd : d.isIndirect = true) :
    packedChainSpecWithIndirect pol cfg ram directRd indRd avail =
      .error (.unnegotiatedIndirect 0 avail.index) := by
  unfold packedChainSpecWithIndirect
  have hSzNe : (cfg.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  have hGe : ¬ (avail.index ≥ cfg.size) := by omega
  simp [hSzNe, hGe, hRd, hAv, hInd, hNoFeat]

/-- Packed conservation theorem:
    Whenever the head descriptor at `avail` does not set `VIRTQ_DESC_F_INDIRECT` (or is
    unavailable), `packedChainSpecWithIndirect` accepts `optVc` if and only if `packedChainSpec`
    accepts `optVc`. -/
@[oasis_helper] theorem packedChainSpecWithIndirect_ok_iff_packedChainSpec_of_no_indirect
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex)
    (hnoInd : ∀ d, directRd 0 avail.index = some d → d.isAvailable avail.wrapCounter = true → d.isIndirect = false)
    (optVc : Option ValidatedPackedChain) :
    packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok optVc ↔
      packedChainSpec pol cfg ram directRd avail = .ok optVc := by
  cases optVc with
  | none =>
    rw [packedChainSpecWithIndirect_ok_none_iff, packedChainSpec_ok_none_iff]
  | some vc =>
    rw [packedChainSpecWithIndirect_ok_some_iff, packedChainSpec_ok_some_iff]
    unfold PackedDeviceIndirectChainAccepted
    constructor
    · rintro ⟨_, _, ⟨ptr, _, hrd0, hptr, _⟩ | ⟨ds, last, htr, hacc, hgl, hview⟩⟩
      · exfalso
        have hi := hnoInd ptr hrd0 hptr.is_available
        rw [hptr.is_indirect] at hi; cases hi
      · refine ⟨ds, htr, hacc, ?_, ?_⟩
        · rw [hgl, hview]; rfl
        · rw [hview]; rfl
    · rintro ⟨ds, htr, hacc, hlast, hview⟩
      cases hgl : ds.getLast? with
      | none => rw [hgl] at hlast; simp at hlast
      | some last =>
        rw [hgl, Option.map_some, Option.some.injEq] at hlast
        have hlast_w : last.id = vc.wireId := BitVec.eq_of_toNat_eq (by simpa [ValidatedPackedChain.bufferId] using hlast)
        rw [← hlast_w] at hview
        have hne : ds.length > 0 := by
          cases ds with
          | nil => simp at hgl
          | cons _ _ => simp
        have hsz_pos : cfg.size > 0 := Nat.lt_of_lt_of_le hne htr.length_le
        exact ⟨hsz_pos, htr.cur_lt, Or.inr ⟨ds, last, htr, hacc, hgl, hview⟩⟩

/-! ## Public Single-Obligation Corollaries for `packedChainSpecWithIndirect` -/

private theorem walkPackedDirectChainNoIndirect_prefix_error
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : PackedDescOracle)
    {e : PackedIndirectError} :
    ∀ (ds : List PackedDesc) (fuel step : Nat) (cur : PackedIndex) (sw : Bool)
      (ra wa : List GuestRange) (tb : Nat),
      ds.length < fuel →
      cur.index < cfg.size →
      (∀ (k : Nat) (hk : k < ds.length),
        rd (step + k) (cur.advance cfg.size k).index = some ds[k]) →
      (∀ (k : Nat) (hk : k < ds.length),
        ds[k].isAvailable (cur.advance cfg.size k).wrapCounter = true) →
      (∀ d ∈ ds, d.hasNext = true) →
      PackedChainAux.Acc pol ram sw ds →
      walkPackedDirectChainNoIndirect pol cfg ram rd (fuel - ds.length) (step + ds.length)
        (cur.advance cfg.size ds.length)
        (ds.foldl (fun acc d => acc || PackedChainAux.earlierWriteBool pol d) sw)
        (ds.foldl (fun acc d => if !d.isWrite && d.len.toNat > 0 then acc ++ [d.toRange] else acc) ra)
        (ds.foldl (fun acc d => if d.isWrite && d.len.toNat > 0 then acc ++ [d.toRange] else acc) wa)
        (ds.foldl (fun acc d => acc + d.len.toNat) tb) = .error e →
      walkPackedDirectChainNoIndirect pol cfg ram rd fuel step cur sw ra wa tb = .error e
  | [], fuel, step, cur, sw, ra, wa, tb, _, _, _, _, _, _, htail => by
    simpa [PackedIndex.advance] using htail
  | d :: ds, fuel, step, cur, sw, ra, wa, tb, hlen, hcur, hfetch, hav, hnext, hacc, htail => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by simp at hlen; omega⟩
    have hrd0 : rd step cur.index = some d := by
      have h := hfetch 0 (by simp)
      simpa [PackedIndex.advance] using h
    have hav0 : d.isAvailable cur.wrapCounter = true := by
      have h := hav 0 (by simp)
      simpa [PackedIndex.advance] using h
    have hnx0 : d.hasNext = true := hnext d List.mem_cons_self
    obtain ⟨hind0, hseg0, hraw0⟩ := hacc.head
    have hge : ¬ (cur.index ≥ cfg.size) := by omega
    have hseg_ok : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true :=
      (PackedIndirectAux.segOk_iff ram d).mpr hseg0
    have hraw_ok : (sw && !d.isWrite &&
        (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false :=
      (PackedChainAux.raw_bool_false_iff pol sw d).mpr hraw0
    unfold walkPackedDirectChainNoIndirect
    simp only [hge, ite_false, hrd0, hav0, Bool.not_true, Bool.false_eq_true, hind0,
      hseg_ok, hraw_ok, hnx0, ite_true]
    have hcur' : (cur.stepOne cfg.size).index < cfg.size :=
      (LeanVirtio.PackedIndex.stepOne_wf ⟨hcur, by omega⟩).1
    have hsub : f' + 1 - (d :: ds).length = f' - ds.length := by simp
    have hstep_eq : step + (d :: ds).length = step + 1 + ds.length := by simp; omega
    have hadv_eq : cur.advance cfg.size (d :: ds).length = (cur.stepOne cfg.size).advance cfg.size ds.length := by
      simp [PackedChainAux.stepOne_advance]
    rw [hsub, hstep_eq, hadv_eq] at htail
    refine walkPackedDirectChainNoIndirect_prefix_error pol cfg ram rd ds f' (step + 1)
      (cur.stepOne cfg.size)
      (sw || PackedChainAux.earlierWriteBool pol d)
      (if !d.isWrite && d.len.toNat > 0 then ra ++ [d.toRange] else ra)
      (if d.isWrite && d.len.toNat > 0 then wa ++ [d.toRange] else wa)
      (tb + d.len.toNat)
      (by simp at hlen; omega) hcur' ?_ ?_ (fun x hx => hnext x (List.mem_cons_of_mem _ hx))
      hacc.tail ?_
    · intro k hk
      have := hfetch (k + 1) (by simp; omega)
      rw [PackedChainAux.stepOne_advance, Nat.add_assoc, Nat.add_comm 1 k]
      exact this
    · intro k hk
      have := hav (k + 1) (by simp; omega)
      rw [PackedChainAux.stepOne_advance]
      exact this
    · simpa [PackedChainAux.earlierWriteBool, List.foldl_cons] using htail

/-- §2.8.19 (`packed.indirect.negotiated`): When `VIRTIO_F_INDIRECT_DESC` is NOT negotiated,
    `packedChainSpecWithIndirect` also rejects a mid-chain descriptor carrying
    `VIRTQ_DESC_F_INDIRECT` after a valid non-empty direct prefix. -/
private theorem packedChainSpecWithIndirect_rejects_midchain_indirect_when_unnegotiated
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {ds : List PackedDesc} {d_ind : PackedDesc}
    (hne : ds ≠ [])
    (hlen : ds.length < cfg.size)
    (hcur : avail.index < cfg.size)
    (hNoFeat : cfg.features.indirectDesc = false)
    (hfetch : ∀ (k : Nat) (hk : k < ds.length),
      directRd k (avail.advance cfg.size k).index = some ds[k])
    (hav : ∀ (k : Nat) (hk : k < ds.length),
      ds[k].isAvailable (avail.advance cfg.size k).wrapCounter = true)
    (hnext : ∀ d ∈ ds, d.hasNext = true)
    (hacc : PackedChainAccepted pol ram ds)
    (h_rd_ind : directRd ds.length (avail.advance cfg.size ds.length).index = some d_ind)
    (h_av_ind : d_ind.isAvailable (avail.advance cfg.size ds.length).wrapCounter = true)
    (h_ind : d_ind.isIndirect = true) :
    packedChainSpecWithIndirect pol cfg ram directRd indRd avail =
      .error (.unnegotiatedIndirect ds.length (avail.advance cfg.size ds.length).index) := by
  cases ds with
  | nil => exact absurd rfl hne
  | cons d0 rest =>
    have hSzNe : (cfg.size == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hrd0 : directRd 0 avail.index = some d0 := by
      have h := hfetch 0 (by simp)
      simpa [PackedIndex.advance] using h
    have hav0 : d0.isAvailable avail.wrapCounter = true := by
      have h := hav 0 (by simp)
      simpa [PackedIndex.advance] using h
    have hind0 : d0.isIndirect = false := (hacc.local_ok d0 List.mem_cons_self).1
    have hge : ¬ (avail.index ≥ cfg.size) := by omega
    unfold packedChainSpecWithIndirect
    simp only [hSzNe, hge, hrd0, hav0, hind0, Bool.false_eq_true, Bool.not_true, ite_false]
    refine walkPackedDirectChainNoIndirect_prefix_error pol cfg ram directRd (d0 :: rest)
      cfg.size 0 avail false [] [] 0 hlen hcur
      (fun k hk => by simpa using hfetch k hk) hav hnext
      { local_ok := hacc.local_ok, order := hacc.order,
        ctx := fun _ _ h => by simp [PackedChainAux.RawCtx] at h } ?_
    obtain ⟨f, hf⟩ : ∃ f, cfg.size - (d0 :: rest).length = f + 1 :=
      ⟨cfg.size - (d0 :: rest).length - 1, by omega⟩
    rw [hf]
    have hidx_u : (avail.advance cfg.size (d0 :: rest).length).index < cfg.size :=
      (LeanVirtio.PackedIndex.advance_wf ⟨hcur, by omega⟩ (d0 :: rest).length).1
    simpa using walkPackedDirectChainNoIndirect_rejects_indirect_when_unnegotiated
      pol cfg ram directRd f (d0 :: rest).length
      (avail.advance cfg.size (d0 :: rest).length) _ _ _ _ d_ind
      hidx_u hNoFeat h_rd_ind h_av_ind h_ind

private theorem packedChainSpecWithIndirect_ok_indirect_elim
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    ∃ ds, PackedIndirectPtrValid cfg ram avail.wrapCounter ptr ∧
      PackedIndirectTableEntriesAt (ptr.len.toNat / 16) indRd 1 0 (ptr.len.toNat / 16) ds ∧
      PackedIndirectTableAccepted pol ram ds ∧
      vc = packedIndirectChainView ptr.id (avail.stepOne cfg.size) ptr.toRange ds := by
  obtain ⟨_, _, ⟨ptr', ds, h1, hptr, htr, hacc, hvc⟩ | ⟨ds, _, htr, hacc, hgl, _⟩⟩ :=
    (packedChainSpecWithIndirect_ok_some_iff pol cfg ram directRd indRd avail vc).mp h_ok
  · rw [h_rd] at h1
    injection h1 with heq
    subst heq
    exact ⟨ds, hptr, htr, hacc, hvc⟩
  · cases ds with
    | nil => simp at hgl
    | cons d0 _ =>
      have hf := htr.fetched 0 (by simp)
      simp [PackedIndex.advance] at hf
      rw [h_rd] at hf
      injection hf with heq
      subst heq
      have hno := (hacc.local_ok ptr List.mem_cons_self).1
      rw [h_ind] at hno
      cases hno

/-- An accepted indirect-pointer head descriptor is available under the current wrap counter
    (§2.8.1, §2.8.15). -/
@[oasis "packed.desc.use_only_available" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_ptr_available
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    ptr.isAvailable avail.wrapCounter = true :=
  let ⟨_, hptr, _, _, _⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  hptr.is_available

/-- Any accepted indirect-pointer head descriptor has `VIRTQ_DESC_F_NEXT` cleared (§2.8.19). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_ptr_no_next
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    ptr.hasNext = false :=
  let ⟨_, hptr, _, _, _⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  hptr.no_next

/-- An accepted Packed indirect descriptor table has strictly positive byte length (§2.8.7). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_table_len_pos
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    0 < ptr.len.toNat :=
  let ⟨_, hptr, _, _, _⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  hptr.table_len_aligned.1

/-- An accepted Packed indirect descriptor table has byte length divisible by `16`
    (`sizeof(struct pvirtq_desc)`, §2.8.7). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_table_len_aligned
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    ptr.len.toNat % 16 = 0 :=
  let ⟨_, hptr, _, _, _⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  hptr.table_len_aligned.2

/-- An accepted Packed indirect descriptor table lies within guest RAM (§2.8.7). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_table_in_ram
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    ram.Covers ptr.toRange :=
  let ⟨_, hptr, _, _, _⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  hptr.table_in_ram

/-- For an accepted Packed indirect descriptor table, the next available cursor advances by one
    ring slot (the single indirect-pointer descriptor, §2.8.6, §2.8.7). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_nextAvail
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    vc.nextAvail = avail.stepOne cfg.size := by
  obtain ⟨_, _, _, _, hvc⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  rw [hvc]
  rfl

/-- In a direct descriptor with `VIRTQ_DESC_F_INDIRECT` set, `VIRTQ_DESC_F_WRITE` is reserved
    and ignored by the device (§2.8.7). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_ignores_ptr_write_flag
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    packedChainSpecWithIndirect pol cfg ram
      (fun s i => if s == 0 && i == avail.index then
        some { ptr with flags := ptr.flags ^^^ VIRTQ_DESC_F_WRITE } else directRd s i)
      indRd avail = .ok (some vc) := by
  let ptr' : PackedDesc := { ptr with flags := ptr.flags ^^^ VIRTQ_DESC_F_WRITE }
  have hmask : ∀ (f : BitVec 16) (m : BitVec 16), (m &&& VIRTQ_DESC_F_WRITE) = 0#16 →
      ((f ^^^ VIRTQ_DESC_F_WRITE) &&& m) = (f &&& m) := by
    intro f m hm
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hmi := congrArg (fun v => v.getLsbD i) hm
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at hmi ⊢
    rw [BitVec.getLsbD_xor]
    cases hm_b : m.getLsbD i <;> simp_all
  have hav_eq : ptr'.isAvailable avail.wrapCounter = ptr.isAvailable avail.wrapCounter := by
    unfold PackedDesc.isAvailable PackedDesc.availBit PackedDesc.usedBit
    rw [hmask ptr.flags VIRTQ_DESC_F_AVAIL (by decide),
      hmask ptr.flags VIRTQ_DESC_F_USED (by decide)]
  have hind_eq : ptr'.isIndirect = ptr.isIndirect := by
    unfold PackedDesc.isIndirect
    rw [hmask ptr.flags VIRTQ_DESC_F_INDIRECT (by decide)]
  have hnx_eq : ptr'.hasNext = ptr.hasNext := by
    unfold PackedDesc.hasNext
    rw [hmask ptr.flags VIRTQ_DESC_F_NEXT (by decide)]
  obtain ⟨ds, hptr, htr, hacc, hvc⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  obtain ⟨hsz, hbnd, _⟩ :=
    (packedChainSpecWithIndirect_ok_some_iff pol cfg ram directRd indRd avail vc).mp h_ok
  rw [packedChainSpecWithIndirect_ok_some_iff]
  refine ⟨hsz, hbnd, Or.inl ⟨ptr', ds, by simp [ptr'], ?_, htr, hacc, hvc⟩⟩
  exact {
    is_available := by rw [hav_eq]; exact hptr.is_available
    is_indirect := by rw [hind_eq]; exact hptr.is_indirect
    feature_negotiated := hptr.feature_negotiated
    no_next := by rw [hnx_eq]; exact hptr.no_next
    table_len_aligned := hptr.table_len_aligned
    entries_within_size := hptr.entries_within_size
    table_in_ram := hptr.table_in_ram
  }

/-- For an accepted Packed indirect descriptor table, the resulting buffer ID comes from the
    direct indirect-pointer descriptor, ignoring reserved `id` fields in table entries (§2.8.7). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_bufferId_from_ptr
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    vc.wireId = ptr.id := by
  obtain ⟨_, _, _, _, hvc⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  rw [hvc]
  rfl

/-- An accepted Packed indirect descriptor table has at most `cfg.size` entries (§2.8.7, §2.8.17). -/
@[oasis "packed.sg.max_list_len_queue_size" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_table_within_size
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true) :
    ptr.len.toNat / 16 ≤ cfg.size :=
  let ⟨_, hptr, _, _, _⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  hptr.entries_within_size

private theorem tableEntriesAt_get {tableEntries : Nat} {indRd : PackedIndirectOracle} :
    ∀ {step idx rem : Nat} {ds : List PackedDesc} (k : Nat) (hk : k < ds.length),
      PackedIndirectTableEntriesAt tableEntries indRd step idx rem ds →
      indRd (step + k) (idx + k) = some ds[k]
  | _, _, 0, _, _, hk, htr => by
    subst htr
    simp at hk
  | step, idx, _ + 1, _, k, hk, ⟨_, d, rest, hds, h1, hrest⟩ => by
    subst hds
    cases k with
    | zero => simpa using h1
    | succ k' =>
      have h := tableEntriesAt_get k' (by simp at hk; omega) hrest
      have hs : step + 1 + k' = step + (k' + 1) := by omega
      have hi : idx + 1 + k' = idx + (k' + 1) := by omega
      rw [hs, hi] at h
      exact h

/-- Every accepted Packed indirect descriptor table places device-writable descriptors after
    device-readable descriptors under policy `pol` (§2.8.17, `AMB-01`). -/
@[oasis "packed.sg.writable_after_readable" obligation]
theorem packedChainSpecWithIndirect_ok_indirect_writable_after_readable
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {ptr : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some ptr) (h_ind : ptr.isIndirect = true)
    {i j : Nat} (hij : i < j) (hj : j < ptr.len.toNat / 16)
    {d_i d_j : PackedDesc}
    (h_ri : indRd (1 + i) i = some d_i)
    (h_rj : indRd (1 + j) j = some d_j) :
    ¬ PackedReadAfterWrite pol d_i d_j := by
  obtain ⟨ds, _, htr, hacc, _⟩ := packedChainSpecWithIndirect_ok_indirect_elim h_ok h_rd h_ind
  have hlen : ds.length = ptr.len.toNat / 16 := PackedIndirectAux.TableEntriesAt_length_eq htr
  rw [← hlen] at hj
  have hi : i < ds.length := Nat.lt_trans hij hj
  have hfi := tableEntriesAt_get i hi htr
  have hfj := tableEntriesAt_get j hj htr
  simp only [Nat.zero_add] at hfi hfj
  rw [h_ri] at hfi
  rw [h_rj] at hfj
  injection hfi with hei
  injection hfj with hej
  rw [hei, hej]
  exact List.pairwise_iff_getElem.mp hacc.2 i j hi hj hij

/-- Any direct Packed chain accepted by `packedChainSpecWithIndirect` contains no descriptor with
    `VIRTQ_DESC_F_INDIRECT` set (§2.8.19). -/
@[oasis "packed.indirect.table_and_chaining_rules" obligation]
theorem packedChainSpecWithIndirect_ok_direct_no_indirect
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {directRd : PackedDescOracle} {indRd : PackedIndirectOracle}
    {avail : PackedIndex} {vc : ValidatedPackedChain} {head : PackedDesc}
    (h_ok : packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc))
    (h_rd : directRd 0 avail.index = some head) (h_not_ind : head.isIndirect = false)
    {k : Nat} (hk : k < vc.stepsVisited) :
    ∃ d, directRd k (avail.advance cfg.size k).index = some d ∧ d.isIndirect = false := by
  obtain ⟨_, _, ⟨ptr, _, h1, hptr, _⟩ | ⟨ds, _, htr, hacc, _, hvc⟩⟩ :=
    (packedChainSpecWithIndirect_ok_some_iff pol cfg ram directRd indRd avail vc).mp h_ok
  · rw [h_rd] at h1
    injection h1 with heq
    subst heq
    have hi := hptr.is_indirect
    rw [h_not_ind] at hi
    cases hi
  · have hlen : vc.stepsVisited = ds.length := congrArg ValidatedPackedChain.stepsVisited hvc
    rw [hlen] at hk
    exact ⟨ds[k], htr.fetched k hk, (hacc.local_ok ds[k] (List.getElem_mem hk)).1⟩

end LeanVirtio.Strong
