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

@[simp]
theorem encodePackedDescLE_length (d : PackedDesc) : (encodePackedDescLE d).length = 16 := rfl

/-- Exact round-trip decoding theorem for 16-byte little-endian Packed descriptors (§2.8.15). -/
theorem decodePackedDescLE_encodePackedDescLE (d : PackedDesc)
    (haddr : d.addr < U64_MOD) (hlen : d.len < U32_MOD)
    (hid : d.id < U16_MOD) (hflags : d.flags < U16_MOD) :
    decodePackedDescLE (encodePackedDescLE d) = some d := by
  have h1 := decodeU64LE_encodeU64LE d.addr haddr
  have h2 := decodeU32LE_encodeU32LE d.len hlen
  have h3 := decodeU16LE_encodeU16LE d.id hid
  have h4 := decodeU16LE_encodeU16LE d.flags hflags
  unfold encodePackedDescLE decodePackedDescLE
  unfold encodeU64LE encodeU32LE at h1 h2 ⊢
  unfold encodeU16LE at h3 h4 ⊢
  simp only [List.cons_append, List.nil_append] at h1 h2 h3 h4 ⊢
  rw [h1, h2, h3, h4]

/-- Every Packed descriptor decoded from 16 little-endian bytes has field values strictly within
    their architectural bit-widths (`addr < 2^64`, `len < 2^32`, `id < 2^16`, `flags < 2^16`). -/
theorem decodePackedDescLE_bounds {bytes : List UInt8} {d : PackedDesc}
    (h : decodePackedDescLE bytes = some d) :
    bytes.length = 16 ∧ d.addr < U64_MOD ∧ d.len < U32_MOD ∧ d.id < U16_MOD ∧ d.flags < U16_MOD := by
  match bytes with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
    simp only [decodePackedDescLE, Option.some.injEq] at h
    subst h
    exact ⟨rfl, decodeU64LE_lt _ _ _ _ _ _ _ _, decodeU32LE_lt _ _ _ _, decodeU16LE_lt _ _, decodeU16LE_lt _ _⟩
  | [] => simp [decodePackedDescLE] at h
  | [_] => simp [decodePackedDescLE] at h
  | [_, _] => simp [decodePackedDescLE] at h
  | [_, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _] => simp [decodePackedDescLE] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [decodePackedDescLE] at h

theorem packedIndirectEntryFlagsOk_iff (d : PackedDesc) :
    packedIndirectEntryFlagsOk d = true ↔
      (d.flags = 0 ∨ d.flags = VIRTQ_DESC_F_WRITE) := by
  unfold packedIndirectEntryFlagsOk
  simp [Bool.or_eq_true, beq_iff_eq]

/-- §2.8.19: Every valid Packed indirect table descriptor has `hasNext = false` and `isIndirect = false`. -/
theorem packedIndirectEntryFlagsOk_implies_no_next_no_indirect {d : PackedDesc}
    (h : packedIndirectEntryFlagsOk d = true) :
    d.hasNext = false ∧ d.isIndirect = false := by
  rcases (packedIndirectEntryFlagsOk_iff d).mp h with h0 | hw
  · simp [PackedDesc.hasNext, PackedDesc.isIndirect, h0, VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_INDIRECT]
  · simp [PackedDesc.hasNext, PackedDesc.isIndirect, hw, VIRTQ_DESC_F_WRITE, VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_INDIRECT]

/-! ## Bidirectional `iff` Characterization of Packed Indirect Table Walker (§2.8.7, §2.8.19) -/

namespace PackedIndirectAux

def EarlierWrite (pol : ChainPolicy) (d : PackedDesc) : Prop :=
  d.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len > 0)

def earlierWriteBool (pol : ChainPolicy) (d : PackedDesc) : Bool :=
  d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len > 0))

theorem earlierWriteBool_eq_true_iff (pol : ChainPolicy) (d : PackedDesc) :
    earlierWriteBool pol d = true ↔ EarlierWrite pol d := by
  unfold earlierWriteBool EarlierWrite
  simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

def LaterRead (pol : ChainPolicy) (d : PackedDesc) : Prop :=
  d.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len > 0)

theorem not_packedReadAfterWrite_iff {pol : ChainPolicy} {a b : PackedDesc} :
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
def resultFrom (tableEntries : Nat) (headBufferId : Nat) (nextAvail : PackedIndex) (ptrReg : GuestRange)
    (readAcc writeAcc : List GuestRange) (total : Nat) (ds : List PackedDesc) : ValidatedPackedChain where
  bufferId           := headBufferId
  readable           := readAcc ++ (ds.filter (fun d => !d.isWrite && d.len > 0)).map PackedDesc.toRange
  writable           := writeAcc ++ (ds.filter (fun d => d.isWrite && d.len > 0)).map PackedDesc.toRange
  totalBytes         := total + (ds.map PackedDesc.len).sum
  nextAvail          := nextAvail
  stepsVisited       := tableEntries
  indirectTableRange := some ptrReg

theorem TableEntriesAt_length_eq {tableEntries : Nat} {indRd : PackedIndirectOracle} :
    ∀ {step idx rem : Nat} {ds : List PackedDesc},
      TableEntriesAt tableEntries indRd step idx rem ds → ds.length = rem
  | _, _, 0, _, rfl => rfl
  | _, _, _ + 1, _, ⟨_, _, _, rfl, _, h⟩ => congrArg (· + 1) (TableEntriesAt_length_eq h)

theorem accFrom_nil {pol : ChainPolicy} {ram : RamLayout} {sw : Bool} :
    AccFrom pol ram sw [] := ⟨by simp, by simp, List.Pairwise.nil⟩

theorem accFrom_cons {pol : ChainPolicy} {ram : RamLayout} {sw : Bool}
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

theorem accFrom_init_iff {pol : ChainPolicy} {ram : RamLayout} {ds : List PackedDesc} :
    AccFrom pol ram false ds ↔ PackedIndirectTableAccepted pol ram ds := by
  unfold AccFrom PackedIndirectTableAccepted
  constructor
  · rintro ⟨h1, -, h3⟩
    exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩
    exact ⟨h1, fun h => absurd h Bool.false_ne_true, h3⟩

theorem resultFrom_cons (tableEntries headBufferId : Nat) (nextAvail : PackedIndex) (ptrReg : GuestRange)
    (readAcc writeAcc : List GuestRange) (total : Nat) (d : PackedDesc) (ds : List PackedDesc) :
    resultFrom tableEntries headBufferId nextAvail ptrReg readAcc writeAcc total (d :: ds) =
      resultFrom tableEntries headBufferId nextAvail ptrReg
        (if (!d.isWrite && decide (d.len > 0)) = true then readAcc ++ [d.toRange] else readAcc)
        (if (d.isWrite && decide (d.len > 0)) = true then writeAcc ++ [d.toRange] else writeAcc)
        (total + d.len) ds := by
  unfold resultFrom
  simp only [List.filter_cons]
  split <;> split <;> simp [List.append_assoc] <;> omega

theorem segOk_iff (ram : RamLayout) (d : PackedDesc) :
    (if d.len > 0 then ram.validRange d.toRange else true) = true ↔
      (d.len > 0 → ram.Covers d.toRange) := by
  by_cases h : d.len > 0
  · rw [ite_eq_left h, RamLayout.validRange_iff]
    exact ⟨fun hc _ => hc, fun hc => hc h⟩
  · rw [ite_eq_right h]
    exact ⟨fun _ hp => False.elim (h hp), fun _ => rfl⟩

theorem readAfterWrite_check_iff (pol : ChainPolicy) (sw : Bool) (d : PackedDesc) :
    (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len > 0))) = false ↔
      ¬ (sw = true ∧ LaterRead pol d) := by
  unfold LaterRead
  cases sw <;> cases d.isWrite <;> cases pol.zeroLenReadAfterWriteIsViolation <;> simp

/-- Core inductive characterization of `walkPackedIndirectTable` for arbitrary accumulator state. -/
theorem walkPackedIndirectTable_ok_iff_aux
    (pol : ChainPolicy) (ram : RamLayout) (tableEntries : Nat) (indRd : PackedIndirectOracle)
    (headBufferId : Nat) (nextAvail : PackedIndex) (ptrReg : GuestRange) :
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
          by_cases hseg : (if d.len > 0 then ram.validRange d.toRange else true) = true
          · rw [ite_eq_right (by simp [hseg])]
            by_cases hraw : (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len > 0))) = false
            · rw [ite_eq_right (by rw [hraw]; decide)]
              rw [ih (step + 1) (indIdx + 1)
                (sw || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len > 0))))
                _ _ (total + d.len) vc]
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
            · rw [ite_eq_left (by revert hraw; cases (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len > 0))) <;> simp)]
              simp only [reduceCtorEq, false_iff]
              rintro ⟨ds, ⟨_, d', rest, rfl, hrd', _⟩, hacc, _⟩
              rw [hrd] at hrd'
              injection hrd' with hd_eq
              subst hd_eq
              have ⟨_, hnraw, _⟩ := accFrom_cons.mp hacc
              exact hraw ((readAfterWrite_check_iff pol sw d).mpr hnraw)
          · rw [ite_eq_left (by revert hseg; cases (if d.len > 0 then ram.validRange d.toRange else true) <;> simp)]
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
theorem walkPackedIndirectTable_ok_iff
    (pol : ChainPolicy) (ram : RamLayout) (tableEntries : Nat) (indRd : PackedIndirectOracle)
    (headBufferId : Nat) (nextAvail : PackedIndex) (ptrReg : GuestRange) (step : StepIdx)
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
theorem walkPackedIndirectTable_regions_covered
    {pol : ChainPolicy} {ram : RamLayout} {tableEntries : Nat} {indRd : PackedIndirectOracle}
    {headBufferId : Nat} {nextAvail : PackedIndex} {ptrReg : GuestRange} {step : StepIdx}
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
@[oasis "packed.indirect.table_and_chaining_rules" refinement]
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

/-! ## Packed Direct & Indirect Walker `iff` Characterizations and Layer 1 Conservation -/

/-- §2.8.7 (`packed.indirect.negotiated`): `walkPackedDirectChainNoIndirect` rejects any
    available descriptor carrying `VIRTQ_DESC_F_INDIRECT` whenever `VIRTIO_F_INDIRECT_DESC`
    is NOT negotiated (`cfg.features.indirectDesc = false`). -/
@[oasis "packed.indirect.negotiated" refinement]
theorem walkPackedDirectChainNoIndirect_rejects_indirect_when_unnegotiated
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
theorem walkPackedDirectChainNoIndirect_ok_iff_walkPackedChain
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
            by_cases hlen0 : d.len > 0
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
@[oasis "packed.indirect.table_and_chaining_rules" refinement]
theorem packedChainSpecWithIndirect_ok_some_iff
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) (vc : ValidatedPackedChain) :
    packedChainSpecWithIndirect pol cfg ram directRd indRd avail = .ok (some vc) ↔
      PackedDeviceIndirectChainAccepted pol cfg ram directRd indRd avail vc := by
  unfold packedChainSpecWithIndirect PackedDeviceIndirectChainAccepted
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
                  by_cases hlen : d0.len > 0 ∧ d0.len % 16 = 0
                  · have hlen_cond : (d0.len == 0 || d0.len % 16 != 0) = false := by
                      simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]; omega
                    rw [ite_eq_right (by rw [hlen_cond]; decide)] at hok
                    by_cases hent : d0.len / 16 ≤ cfg.size
                    · rw [ite_eq_right (by omega)] at hok
                      by_cases hram : ram.validRange d0.toRange = true
                      · rw [ite_eq_right (by simp [hram])] at hok
                        cases hw : walkPackedIndirectTable pol ram (d0.len / 16) indRd d0.id
                            (avail.stepOne cfg.size) d0.toRange 1 0 (d0.len / 16) false [] [] 0 with
                        | error e => rw [hw] at hok; cases hok
                        | ok vc' =>
                          rw [hw] at hok
                          injection hok with hsome
                          injection hsome with hvc
                          subst hvc
                          obtain ⟨ds, htr, hacc, hview⟩ :=
                            (walkPackedIndirectTable_ok_iff pol ram (d0.len / 16) indRd
                              d0.id (avail.stepOne cfg.size) d0.toRange 1 vc').mp hw
                          refine ⟨hsz_pos, hbnd, Or.inl ⟨d0, ds, rfl,
                            ⟨hav, hind, hfeat, hnext, hlen, hent, (RamLayout.validRange_iff _ _).mp hram⟩,
                            htr, hacc, hview⟩⟩
                      · rw [ite_eq_left (by revert hram; cases ram.validRange d0.toRange <;> simp)] at hok
                        cases hok
                    · rw [ite_eq_left (by omega)] at hok
                      cases hok
                  · have hlen_cond : (d0.len == 0 || d0.len % 16 != 0) = true := by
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
                have hlen_cond : (d0.len == 0 || d0.len % 16 != 0) = false := by
                  simp [Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]; omega
                have hram : ram.validRange d0.toRange = true :=
                  (RamLayout.validRange_iff _ _).mpr hcov
                rw [ite_eq_right (by simp [hfeat]), ite_eq_right (by simp [hnext]),
                    ite_eq_right (by rw [hlen_cond]; decide), ite_eq_right (by omega),
                    ite_eq_right (by simp [hram])]
                have hw := (walkPackedIndirectTable_ok_iff pol ram (d0.len / 16) indRd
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
                rw [← hlast] at hview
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
theorem packedChainSpecWithIndirect_ok_none_iff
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
@[oasis "packed.indirect.negotiated" refinement]
theorem packedChainSpecWithIndirect_rejects_indirect_when_unnegotiated
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) (d : PackedDesc)
    (hSz : 0 < cfg.size) (hBnd : avail.index < cfg.size)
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
theorem packedChainSpecWithIndirect_ok_iff_packedChainSpec_of_no_indirect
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
        rw [← hlast] at hview
        have hne : ds.length > 0 := by
          cases ds with
          | nil => simp at hgl
          | cons _ _ => simp
        have hsz_pos : cfg.size > 0 := Nat.lt_of_lt_of_le hne htr.length_le
        exact ⟨hsz_pos, htr.cur_lt, Or.inr ⟨ds, last, htr, hacc, hgl, hview⟩⟩

end LeanVirtio.Strong
