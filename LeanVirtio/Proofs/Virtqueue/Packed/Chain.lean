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
# Packed Virtqueue Chain Formation Proofs (§2.8.6, §2.8.17)
-/
module

public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
import all LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio

/-- Packed Virtqueue mid-chain truncation rejection (§2.8.6, §2.8.17, `AMB-03`). -/
@[oasis "packed.sg.mid_chain_unavailability" interpretation, oasis_helper]
theorem T1_packed_mid_chain_unavailable_rejected
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : PackedDescOracle)
    (fuel : Nat)
    (step : Nat)
    (cur : PackedIndex)
    (seenWritable : Bool)
    (readAcc writeAcc : List GuestRange)
    (totalBytes : Nat)
    (d : PackedDesc)
    (h_mid : step > 0)
    (h_idx : cur.index < cfg.size)
    (h_rd : rd step cur.index = some d)
    (h_unavail : d.isAvailable cur.wrapCounter = false) :
    walkPackedChain pol cfg ram rd (fuel + 1) step cur seenWritable readAcc writeAcc totalBytes =
      .error (.MidChainUnavailable cur.index) := by
  unfold walkPackedChain
  have h_not_ge : ¬(cur.index ≥ cfg.size) := by omega
  have h_step_ne : (step == 0) = false := by
    cases step with
    | zero => omega
    | succ _ => rfl
  simp [h_not_ge, h_rd, h_unavail, h_step_ne]

/-- Induction lemma for Packed chain terminal `bufferId` provenance (§2.8.6). -/
@[oasis_helper] theorem walkPackedChain_terminal_id
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : PackedDescOracle)
    (fuel : Nat)
    (step : StepIdx)
    (cur : PackedIndex)
    (seenWritable : Bool)
    (readAcc writeAcc : List GuestRange)
    (totalBytes : Nat)
    (chain : ValidatedPackedChain)
    (h_ok : walkPackedChain pol cfg ram rd fuel step cur seenWritable readAcc writeAcc totalBytes = .ok (some chain)) :
    ∃ (termStep : Nat) (termIdx : Nat) (termWrap : Bool) (d_last : PackedDesc),
      step ≤ termStep ∧
      termStep < step + fuel ∧
      termIdx < cfg.size ∧
      rd termStep termIdx = some d_last ∧
      d_last.isAvailable termWrap = true ∧
      d_last.hasNext = false ∧
      chain.bufferId = d_last.id.toNat := by
  induction fuel generalizing step cur seenWritable readAcc writeAcc totalBytes with
  | zero =>
    simp [walkPackedChain] at h_ok
  | succ fuel' ih =>
    unfold walkPackedChain at h_ok
    dsimp only [] at h_ok
    split at h_ok
    · cases h_ok
    · rename_i h_not_ge
      have h_idx_lt : cur.index < cfg.size := Nat.lt_of_not_le h_not_ge
      cases h_rd : rd step cur.index with
      | none =>
        rw [h_rd] at h_ok
        cases h_ok
      | some d =>
        rw [h_rd] at h_ok
        dsimp only [] at h_ok
        split at h_ok
        · split at h_ok <;> cases h_ok
        · rename_i h_not_unavail
          have h_avail : d.isAvailable cur.wrapCounter = true := by
            cases h_av : d.isAvailable cur.wrapCounter
            · exfalso; apply h_not_unavail; simp [h_av]
            · rfl
          split at h_ok
          · cases h_ok
          · split at h_ok
            · cases h_ok
            · split at h_ok
              · cases h_ok
              · split at h_ok
                · cases h_ok
                · split at h_ok
                  · rename_i h_next
                    obtain ⟨ts, ti, tw, dl, hle, hlt, hti, hrd_l, hav_l, hnx_l, hid_l⟩ :=
                      ih (step + 1) (cur.stepOne cfg.size)
                        (seenWritable || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
                        (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc)
                        (if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc)
                        (totalBytes + d.len.toNat) h_ok
                    dsimp [StepIdx] at *
                    exact ⟨ts, ti, tw, dl, by omega, by omega, hti, hrd_l, hav_l, hnx_l, hid_l⟩
                  · rename_i h_next
                    injection h_ok with h_some
                    injection h_some with h_chain
                    subst h_chain
                    have h_no_next : d.hasNext = false :=
                      Bool.eq_false_iff.mpr h_next
                    dsimp [StepIdx] at *
                    exact ⟨step, cur.index, cur.wrapCounter, d, Nat.le_refl _, by omega,
                      h_idx_lt, h_rd, h_avail, h_no_next, rfl⟩

/-- Every accepted Packed chain extracts its `bufferId` from a valid, in-bounds, available terminal
    descriptor with `VIRTQ_DESC_F_NEXT` cleared (§2.8.6). -/
@[oasis_helper] theorem T1_packed_accepted_has_valid_id
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : PackedDescOracle)
    (avail : PackedIndex)
    (chain : ValidatedPackedChain)
    (h_ok : packedChainSpec pol cfg ram rd avail = .ok (some chain)) :
    ∃ (step : Nat) (idx : Nat) (wrap : Bool) (d_last : PackedDesc),
      step < cfg.size ∧
      idx < cfg.size ∧
      rd step idx = some d_last ∧
      d_last.isAvailable wrap = true ∧
      d_last.hasNext = false ∧
      chain.bufferId = d_last.id.toNat := by
  unfold packedChainSpec at h_ok
  obtain ⟨ts, ti, tw, dl, _, hlt, hti, hrd_l, hav_l, hnx_l, hid_l⟩ :=
    walkPackedChain_terminal_id pol cfg ram rd cfg.size 0 avail false [] [] 0 chain h_ok
  exact ⟨ts, ti, tw, dl, by omega, hti, hrd_l, hav_l, hnx_l, hid_l⟩

end LeanVirtio

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## Declarative description of a packed descriptor list -/

-- Promoted to `LeanVirtio.Spec.Declarative`; re-exported in `LeanVirtio.Strong` for compatibility.
export LeanVirtio (
  PackedChainTrace PackedReadAfterWrite PackedDescLocalOk PackedChainAccepted packedChainView
)

/-! ## Proof infrastructure

The walker is characterized from an arbitrary intermediate state (step, cursor, accumulators) by
induction on the fuel; the main theorems instantiate the initial state. -/

namespace PackedChainAux

/-! ### Cursor arithmetic -/

/-- One cursor step followed by `k` more is `k + 1` steps. -/
@[oasis_helper] theorem stepOne_advance (x : PackedIndex) (s k : Nat) :
    (x.stepOne s).advance s k = x.advance s (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun y => LeanVirtio.PackedIndex.stepOne y s) ih

/-! ### The walker's checks as propositions -/

/-- Whether `d` triggers the "writable seen" state under `pol` (§2.8.17, AMB-01). -/
def earlierWriteBool (pol : ChainPolicy) (d : PackedDesc) : Bool :=
  d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))

@[oasis_helper] theorem earlierWriteBool_eq_true_iff (pol : ChainPolicy) (d : PackedDesc) :
    earlierWriteBool pol d = true ↔
      (d.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)) := by
  unfold earlierWriteBool
  simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- The walker's read-after-write check for `d` when `sw` records whether a device-writable
    descriptor was seen earlier. -/
def RawCtx (pol : ChainPolicy) (sw : Bool) (d : PackedDesc) : Prop :=
  sw = true ∧ d.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)

/-- The read-after-write check passes. -/
@[oasis_helper] theorem raw_bool_false_iff (pol : ChainPolicy) (sw : Bool) (d : PackedDesc) :
    (sw && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false ↔
      ¬ RawCtx pol sw d := by
  unfold RawCtx
  cases sw <;> cases d.isWrite <;> cases pol.zeroLenReadAfterWriteIsViolation <;> simp

/-- The guest-RAM check passes. -/
@[oasis_helper] theorem seg_bool_false_iff (ram : RamLayout) (d : PackedDesc) :
    (decide (d.len.toNat > 0) && !ram.validRange d.toRange) = false ↔
      (d.len.toNat > 0 → ram.Covers d.toRange) := by
  rw [← RamLayout.validRange_iff]
  cases ram.validRange d.toRange <;> simp

/-! ### One walker step -/

/-- One walker step on an available, acceptable descriptor `d`. -/
@[oasis_helper] theorem walk_succ_eq {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout} {rd : PackedDescOracle}
    {fuel step : Nat} {cur : PackedIndex} {sw : Bool} {ra wa : List GuestRange} {tb : Nat}
    {d : PackedDesc}
    (hidx : cur.index < cfg.size) (hrd : rd step cur.index = some d)
    (havail : d.isAvailable cur.wrapCounter = true)
    (hind : d.isIndirect = false)
    (hraw : ¬ RawCtx pol sw d)
    (hseg : d.len.toNat > 0 → ram.Covers d.toRange) :
    walkPackedChain pol cfg ram rd (fuel + 1) step cur sw ra wa tb =
      if d.hasNext then
        walkPackedChain pol cfg ram rd fuel (step + 1) (cur.stepOne cfg.size) (sw || earlierWriteBool pol d)
          (if !d.isWrite && d.len.toNat > 0 then ra ++ [d.toRange] else ra)
          (if d.isWrite && d.len.toNat > 0 then wa ++ [d.toRange] else wa) (tb + d.len.toNat)
      else
        .ok (some { wireId := d.id
                    readable := if !d.isWrite && d.len.toNat > 0 then ra ++ [d.toRange] else ra
                    writable := if d.isWrite && d.len.toNat > 0 then wa ++ [d.toRange] else wa
                    totalBytes := tb + d.len.toNat
                    nextAvail := cur.stepOne cfg.size
                    stepsVisited := step + 1 }) := by
  have h1 : ¬ (cur.index ≥ cfg.size) := by omega
  have h7 := (raw_bool_false_iff pol sw d).2 hraw
  have h9 := (seg_bool_false_iff ram d).2 hseg
  simp only [walkPackedChain, earlierWriteBool, h1, ite_false, hrd, havail, Bool.not_true,
    Bool.false_eq_true, hind, Bool.false_and, h7, h9]

/-- What a successful walker step reveals about the descriptor at the cursor: either it is
    unavailable at the first step (empty ring), or it passed every check. -/
@[oasis_helper] theorem walk_succ_ok_dest {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {fuel step : Nat} {cur : PackedIndex} {sw : Bool}
    {ra wa : List GuestRange} {tb : Nat} {r : Option ValidatedPackedChain}
    (h : walkPackedChain pol cfg ram rd (fuel + 1) step cur sw ra wa tb = .ok r) :
    cur.index < cfg.size ∧ ∃ d, rd step cur.index = some d ∧
      ((d.isAvailable cur.wrapCounter = false ∧ step = 0 ∧ r = none) ∨
       (d.isAvailable cur.wrapCounter = true ∧
        d.isIndirect = false ∧ ¬ RawCtx pol sw d ∧
        (d.len.toNat > 0 → ram.Covers d.toRange))) := by
  by_cases hidx : cur.index ≥ cfg.size
  · simp [walkPackedChain, hidx] at h
  refine ⟨by omega, ?_⟩
  cases hrd : rd step cur.index with
  | none => simp [walkPackedChain, hidx, hrd] at h
  | some d =>
    refine ⟨d, rfl, ?_⟩
    simp only [walkPackedChain, hidx, ite_false, hrd] at h
    cases hav : d.isAvailable cur.wrapCounter
    · left
      simp only [hav, Bool.not_false, ite_true] at h
      by_cases hs : step = 0
      · subst hs
        simp at h
        exact ⟨rfl, rfl, h.symm⟩
      · simp [hs] at h
    · right
      simp only [hav, Bool.not_true, Bool.false_eq_true, ite_false] at h
      refine ⟨rfl, ?_⟩
      cases hind : d.isIndirect
      · simp only [hind, Bool.false_and, Bool.false_eq_true, ite_false] at h
        refine ⟨rfl, ?_⟩
        cases hraw : (sw && !d.isWrite &&
            (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0)))
        · simp only [hraw, Bool.false_eq_true, ite_false] at h
          refine ⟨(raw_bool_false_iff pol sw d).1 hraw, ?_⟩
          cases hseg : (decide (d.len.toNat > 0) && !ram.validRange d.toRange)
          · exact (seg_bool_false_iff ram d).1 hseg
          · simp [hseg] at h
        · simp [hraw] at h
      · simp only [hind, Bool.true_and, ite_true] at h
        split at h <;> cases h

/-- A walker step that returns a list passed every check on the descriptor at the cursor. -/
@[oasis_helper] theorem walk_succ_some_dest {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {fuel step : Nat} {cur : PackedIndex} {sw : Bool}
    {ra wa : List GuestRange} {tb : Nat} {chain : ValidatedPackedChain}
    (h : walkPackedChain pol cfg ram rd (fuel + 1) step cur sw ra wa tb = .ok (some chain)) :
    cur.index < cfg.size ∧ ∃ d, rd step cur.index = some d ∧
      d.isAvailable cur.wrapCounter = true ∧
      d.isIndirect = false ∧ ¬ RawCtx pol sw d ∧
      (d.len.toNat > 0 → ram.Covers d.toRange) := by
  obtain ⟨hidx, d, hrd, ⟨-, -, hr⟩ | hok⟩ := walk_succ_ok_dest h
  · cases hr
  · exact ⟨hidx, d, hrd, hok⟩

/-- A walker at a step after the first never reports an empty ring. -/
@[oasis_helper] theorem walk_ne_ok_none (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : PackedDescOracle) :
    ∀ (fuel step : Nat) (cur : PackedIndex) (sw : Bool) (ra wa : List GuestRange) (tb : Nat),
      0 < step → walkPackedChain pol cfg ram rd fuel step cur sw ra wa tb ≠ .ok none := by
  intro fuel
  induction fuel with
  | zero =>
    intro step cur sw ra wa tb _ h
    simp [walkPackedChain] at h
  | succ fuel ih =>
    intro step cur sw ra wa tb hstep h
    obtain ⟨hidx, d, hrd, ⟨-, hs, -⟩ | ⟨havail, hind, hraw, hseg⟩⟩ := walk_succ_ok_dest h
    · omega
    · rw [walk_succ_eq hidx hrd havail hind hraw hseg] at h
      by_cases hn : d.hasNext = true
      · rw [ite_eq_left hn] at h
        exact ih _ _ _ _ _ _ (by omega) h
      · rw [ite_eq_right hn] at h
        cases h

/-! ### Descriptor lists read from an arbitrary walker state -/

@[oasis_helper] theorem getLast?_cons_of_ne {α : Type} {d : α} {ds : List α} (h : ds ≠ []) :
    (d :: ds).getLast? = ds.getLast? := by
  cases ds with
  | nil => exact absurd rfl h
  | cons b l => exact List.getLast?_cons_cons

/-- `PackedChainTrace` generalized to a walk that starts at step `step` (without the length bound,
    which the fuel provides). -/
structure Tr (cfg : VqConfig) (rd : PackedDescOracle) (step : Nat) (cur : PackedIndex)
    (ds : List PackedDesc) : Prop where
  cur_lt : cur.index < cfg.size
  fetched : ∀ (k : Nat) (h : k < ds.length),
    rd (step + k) (cur.advance cfg.size k).index = some ds[k]
  available : ∀ (k : Nat) (h : k < ds.length),
    ds[k].isAvailable (cur.advance cfg.size k).wrapCounter = true
  linked : ∀ (k : Nat) (h : k + 1 < ds.length), ds[k].hasNext = true
  last : ds.getLast?.map PackedDesc.hasNext = some false

/-- A trace is never empty: its last descriptor has NEXT clear. -/
@[oasis_helper] theorem Tr.ne_nil {cfg : VqConfig} {rd : PackedDescOracle} {step : Nat} {cur : PackedIndex}
    {ds : List PackedDesc} (h : Tr cfg rd step cur ds) : ds ≠ [] := by
  intro hc
  have := h.last
  subst hc
  simp at this

/-- A one-descriptor trace. -/
@[oasis_helper] theorem Tr.single {cfg : VqConfig} {rd : PackedDescOracle} {step : Nat} {cur : PackedIndex}
    {d : PackedDesc} (hidx : cur.index < cfg.size) (hrd : rd step cur.index = some d)
    (havail : d.isAvailable cur.wrapCounter = true) (hn : d.hasNext = false) :
    Tr cfg rd step cur [d] where
  cur_lt := hidx
  fetched := by
    intro k hk
    cases k with
    | zero => exact hrd
    | succ k => simp at hk
  available := by
    intro k hk
    cases k with
    | zero => exact havail
    | succ k => simp at hk
  linked := by
    intro k hk
    simp at hk
  last := by simp [hn]

/-- Prepend the descriptor at the cursor to a trace that starts one step later. -/
@[oasis_helper] theorem Tr.cons {cfg : VqConfig} {rd : PackedDescOracle} {step : Nat} {cur : PackedIndex}
    {d : PackedDesc} {ds : List PackedDesc} (hidx : cur.index < cfg.size)
    (hrd : rd step cur.index = some d) (havail : d.isAvailable cur.wrapCounter = true)
    (hn : d.hasNext = true) (h : Tr cfg rd (step + 1) (cur.stepOne cfg.size) ds) :
    Tr cfg rd step cur (d :: ds) where
  cur_lt := hidx
  fetched := by
    intro k hk
    cases k with
    | zero => exact hrd
    | succ k =>
      have := h.fetched k (by simp at hk; omega)
      rw [stepOne_advance, Nat.add_assoc, Nat.add_comm 1 k] at this
      exact this
  available := by
    intro k hk
    cases k with
    | zero => exact havail
    | succ k =>
      have := h.available k (by simp at hk; omega)
      rw [stepOne_advance] at this
      exact this
  linked := by
    intro k hk
    cases k with
    | zero => exact hn
    | succ k => exact h.linked k (by simp at hk; omega)
  last := by
    rw [getLast?_cons_of_ne h.ne_nil]
    exact h.last

/-- The first descriptor of a trace is the available descriptor at the cursor. -/
@[oasis_helper] theorem Tr.head {cfg : VqConfig} {rd : PackedDescOracle} {step : Nat} {cur : PackedIndex}
    {d : PackedDesc} {ds : List PackedDesc} (h : Tr cfg rd step cur (d :: ds)) :
    rd step cur.index = some d ∧ d.isAvailable cur.wrapCounter = true :=
  ⟨h.fetched 0 (by simp), h.available 0 (by simp)⟩

/-- The rest of a trace is a trace from the next cursor, one step later. -/
@[oasis_helper] theorem Tr.tail {cfg : VqConfig} {rd : PackedDescOracle} {step : Nat} {cur : PackedIndex}
    {d : PackedDesc} {ds : List PackedDesc} (h : Tr cfg rd step cur (d :: ds)) (hne : ds ≠ []) :
    Tr cfg rd (step + 1) (cur.stepOne cfg.size) ds where
  cur_lt := (LeanVirtio.PackedIndex.stepOne_wf ⟨h.cur_lt, by have := h.cur_lt; omega⟩).1
  fetched := by
    intro k hk
    have := h.fetched (k + 1) (by simp; omega)
    rw [stepOne_advance, Nat.add_assoc, Nat.add_comm 1 k]
    exact this
  available := by
    intro k hk
    have := h.available (k + 1) (by simp; omega)
    rw [stepOne_advance]
    exact this
  linked := by
    intro k hk
    exact h.linked (k + 1) (by simp; omega)
  last := by
    have := h.last
    rw [getLast?_cons_of_ne hne] at this
    exact this

/-- A descriptor followed by more descriptors has NEXT set. -/
@[oasis_helper] theorem Tr.hasNext_of_ne {cfg : VqConfig} {rd : PackedDescOracle} {step : Nat}
    {cur : PackedIndex} {d : PackedDesc} {ds : List PackedDesc} (h : Tr cfg rd step cur (d :: ds))
    (hne : ds ≠ []) : d.hasNext = true :=
  h.linked 0 (by cases ds with | nil => exact absurd rfl hne | cons _ _ => simp)

/-- The only descriptor of a one-descriptor trace has NEXT clear. -/
@[oasis_helper] theorem Tr.hasNext_of_nil {cfg : VqConfig} {rd : PackedDescOracle} {step : Nat}
    {cur : PackedIndex} {d : PackedDesc} (h : Tr cfg rd step cur [d]) : d.hasNext = false := by
  have := h.last
  simpa using this

/-- `PackedChainAccepted` generalized to walker accumulators: `sw` records whether a
    device-writable descriptor was seen. -/
structure Acc (pol : ChainPolicy) (ram : RamLayout) (sw : Bool)
    (ds : List PackedDesc) : Prop where
  local_ok : ∀ d ∈ ds, PackedDescLocalOk ram d
  order : ds.Pairwise (fun a b => ¬ PackedReadAfterWrite pol a b)
  ctx : ∀ d ∈ ds, ¬ RawCtx pol sw d

/-- The empty list is accepted. -/
@[oasis_helper] theorem Acc.nil {pol : ChainPolicy} {ram : RamLayout} {sw : Bool} :
    Acc pol ram sw [] where
  local_ok := by simp
  order := List.Pairwise.nil
  ctx := by simp

/-- Prepend a descriptor that passes the walker's checks. -/
@[oasis_helper] theorem Acc.cons {pol : ChainPolicy} {ram : RamLayout} {sw : Bool} {d : PackedDesc}
    {ds : List PackedDesc}
    (hind : d.isIndirect = false)
    (hseg : d.len.toNat > 0 → ram.Covers d.toRange) (hraw : ¬ RawCtx pol sw d)
    (h : Acc pol ram (sw || earlierWriteBool pol d) ds) : Acc pol ram sw (d :: ds) where
  local_ok := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨hind, hseg⟩
    · exact h.local_ok x hx
  order := by
    refine List.pairwise_cons.2 ⟨?_, h.order⟩
    intro x hx ⟨hw, hdw_z, hxw, hz⟩
    exact h.ctx x hx ⟨by
      rw [Bool.or_eq_true, earlierWriteBool_eq_true_iff]
      exact Or.inr ⟨hw, hdw_z⟩, hxw, hz⟩
  ctx := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hraw
    · intro ⟨hsw, hxw, hz⟩
      exact h.ctx x hx ⟨by simp [hsw], hxw, hz⟩

/-- The first descriptor of an accepted list passes the walker's checks. -/
@[oasis_helper] theorem Acc.head {pol : ChainPolicy} {ram : RamLayout} {sw : Bool} {d : PackedDesc}
    {ds : List PackedDesc} (h : Acc pol ram sw (d :: ds)) :
    d.isIndirect = false ∧ (d.len.toNat > 0 → ram.Covers d.toRange) ∧ ¬ RawCtx pol sw d := by
  have hmem : d ∈ d :: ds := by simp
  have hloc := h.local_ok d hmem
  exact ⟨hloc.1, hloc.2, h.ctx d hmem⟩

/-- The rest of an accepted list is accepted from the updated accumulators. -/
@[oasis_helper] theorem Acc.tail {pol : ChainPolicy} {ram : RamLayout} {sw : Bool} {d : PackedDesc}
    {ds : List PackedDesc} (h : Acc pol ram sw (d :: ds)) :
    Acc pol ram (sw || earlierWriteBool pol d) ds where
  local_ok := fun x hx => h.local_ok x (List.mem_cons_of_mem _ hx)
  order := (List.pairwise_cons.1 h.order).2
  ctx := by
    intro x hx ⟨hsw, hxw, hz⟩
    cases hs : sw
    · rw [hs, Bool.false_or, earlierWriteBool_eq_true_iff] at hsw
      exact (List.pairwise_cons.1 h.order).1 x hx ⟨hsw.1, hsw.2, hxw, hz⟩
    · exact h.ctx x (List.mem_cons_of_mem _ hx) ⟨hs, hxw, hz⟩

/-- The walker's result for the descriptors `ds` on top of the accumulators `step`, `ra`, `wa`, `tb`. -/
def viewAcc (cfg : VqConfig) (step : Nat) (cur : PackedIndex) (ra wa : List GuestRange) (tb : Nat) (bid : BitVec 16)
    (ds : List PackedDesc) : ValidatedPackedChain where
  wireId := bid
  readable := ra ++ (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange
  writable := wa ++ (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange
  totalBytes := tb + (ds.map (fun d => d.len.toNat)).sum
  nextAvail := cur.advance cfg.size ds.length
  stepsVisited := step + ds.length

/-- No more descriptors: the accumulators are the result. -/
@[oasis_helper] theorem viewAcc_nil (cfg : VqConfig) (step : Nat) (cur : PackedIndex) (ra wa : List GuestRange) (tb : Nat) (bid : BitVec 16) :
    viewAcc cfg step cur ra wa tb bid [] =
      { wireId := bid, readable := ra, writable := wa, totalBytes := tb,
        nextAvail := cur, stepsVisited := step } := by
  simp [viewAcc]
  rfl

/-- Consuming one descriptor moves it into the accumulators and the cursor one slot on. -/
@[oasis_helper] theorem viewAcc_cons (cfg : VqConfig) (step : Nat) (cur : PackedIndex) (ra wa : List GuestRange) (tb : Nat) (bid : BitVec 16)
    (d : PackedDesc) (ds : List PackedDesc) :
    viewAcc cfg step cur ra wa tb bid (d :: ds) =
      viewAcc cfg (step + 1) (cur.stepOne cfg.size)
        (if !d.isWrite && d.len.toNat > 0 then ra ++ [d.toRange] else ra)
        (if d.isWrite && d.len.toNat > 0 then wa ++ [d.toRange] else wa) (tb + d.len.toNat) bid ds := by
  unfold viewAcc
  simp only [List.length_cons, stepOne_advance, List.map_cons, List.sum_cons, Nat.add_assoc,
    List.filter_cons]
  cases d.isWrite <;> by_cases hl : d.len.toNat > 0 <;> simp [hl] <;> omega

/-- From the initial accumulators the result is `packedChainView`. -/
@[oasis_helper] theorem viewAcc_init (cfg : VqConfig) (cur : PackedIndex) (bid : BitVec 16) (ds : List PackedDesc) :
    viewAcc cfg 0 cur [] [] 0 bid ds = packedChainView cfg cur bid ds := by
  simp [viewAcc, packedChainView]

/-! ### Exact characterization from an arbitrary walker state -/

/-- Exact characterization of the walker from an arbitrary intermediate state: it returns a list
    exactly when the descriptors read from the cursor form a trace of at most `fuel` descriptors
    that passes every check given the accumulated flag `sw`. -/
@[oasis_helper] theorem walk_some_iff (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : PackedDescOracle) :
    ∀ (fuel step : Nat) (cur : PackedIndex) (sw : Bool) (ra wa : List GuestRange) (tb : Nat)
      (chain : ValidatedPackedChain),
      walkPackedChain pol cfg ram rd fuel step cur sw ra wa tb = .ok (some chain) ↔
        ∃ ds, Tr cfg rd step cur ds ∧ ds.length ≤ fuel ∧ Acc pol ram sw ds ∧
          ds.getLast?.map (fun d => d.id.toNat) = some chain.bufferId ∧
          chain = viewAcc cfg step cur ra wa tb chain.wireId ds := by
  intro fuel
  induction fuel with
  | zero =>
    intro step cur sw ra wa tb chain
    constructor
    · intro h
      simp [walkPackedChain] at h
    · rintro ⟨ds, htr, hlen, -⟩
      exact absurd (List.eq_nil_of_length_eq_zero (by omega)) htr.ne_nil
  | succ fuel ih =>
    intro step cur sw ra wa tb chain
    constructor
    · intro h
      obtain ⟨hidx, d, hrd, havail, hind, hraw, hseg⟩ := walk_succ_some_dest h
      rw [walk_succ_eq hidx hrd havail hind hraw hseg] at h
      by_cases hn : d.hasNext = true
      · rw [ite_eq_left hn] at h
        obtain ⟨ds, htr, hlen, hacc, hlast, hview⟩ := (ih _ _ _ _ _ _ _).1 h
        refine ⟨d :: ds, Tr.cons hidx hrd havail hn htr, by simp; omega,
          Acc.cons hind hseg hraw hacc, ?_, ?_⟩
        · rw [getLast?_cons_of_ne htr.ne_nil]
          exact hlast
        · rw [viewAcc_cons]
          exact hview
      · rw [ite_eq_right hn] at h
        have hn' : d.hasNext = false := by simpa using hn
        have hc := Option.some.inj (Except.ok.inj h)
        subst hc
        refine ⟨[d], Tr.single hidx hrd havail hn', by simp,
          Acc.cons hind hseg hraw Acc.nil, by simp [ValidatedPackedChain.bufferId], ?_⟩
        rw [viewAcc_cons, viewAcc_nil]
    · rintro ⟨ds, htr, hlen, hacc, hlast, hview⟩
      cases ds with
      | nil => exact absurd rfl htr.ne_nil
      | cons d ds =>
        obtain ⟨hrd, havail⟩ := htr.head
        obtain ⟨hind, hseg, hraw⟩ := hacc.head
        rw [walk_succ_eq htr.cur_lt hrd havail hind hraw hseg]
        by_cases hne : ds = []
        · subst hne
          have hn := htr.hasNext_of_nil
          rw [ite_eq_right (by simp [hn])]
          have hbid : d.id = chain.wireId := by
            apply BitVec.eq_of_toNat_eq
            simpa [ValidatedPackedChain.bufferId] using hlast
          rw [hview, viewAcc_cons, viewAcc_nil, hbid]
        · have hn := htr.hasNext_of_ne hne
          rw [ite_eq_left hn]
          apply (ih _ _ _ _ _ _ _).2
          refine ⟨ds, htr.tail hne, by simp at hlen; omega, hacc.tail, ?_, ?_⟩
          · rw [← getLast?_cons_of_ne hne (d := d)]
            exact hlast
          · rw [← viewAcc_cons]
            exact hview

/-! ### Byte accounting -/

@[oasis_helper] theorem totalRangeBytes_cons (r : GuestRange) (rs : List GuestRange) :
    totalRangeBytes (r :: rs) = r.len + totalRangeBytes rs := rfl

/-- The lengths of a descriptor list split into readable, writable and zero-length parts. -/
@[oasis_helper] theorem sum_len_eq (ds : List PackedDesc) :
    (ds.map (fun d => d.len.toNat)).sum =
      totalRangeBytes ((ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange) +
      totalRangeBytes ((ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases d.isWrite <;> by_cases hl : d.len.toNat > 0 <;>
      simp [hl, totalRangeBytes_cons, PackedDesc.toRange] at ih ⊢ <;> omega

/-- Partition lemma for `PackedReadAfterWrite` (cut at the first effective device-writable descriptor). -/
@[oasis_helper] theorem reads_then_writes_aux (pol : ChainPolicy) :
    ∀ (ds : List PackedDesc), ds.Pairwise (fun a b => ¬ PackedReadAfterWrite pol a b) →
      ∃ rs ws, ds = rs ++ ws ∧
        (∀ d ∈ rs, d.isWrite = false ∨ (d.len.toNat = 0 ∧ pol.zeroLenReadAfterWriteIsViolation = false)) ∧
        (∀ d ∈ ws, d.isWrite = true ∨ (d.len.toNat = 0 ∧ pol.zeroLenReadAfterWriteIsViolation = false))
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | d :: ds, h => by
    rw [List.pairwise_cons] at h
    by_cases hew : d.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)
    · refine ⟨[], d :: ds, rfl, by simp, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hew.1
      · have hne := h.1 e he
        cases hw : e.isWrite
        · right
          cases hz : pol.zeroLenReadAfterWriteIsViolation
          · refine ⟨?_, rfl⟩
            by_cases hl : e.len.toNat > 0
            · exact absurd ⟨hew.1, hew.2, hw, Or.inr hl⟩ hne
            · omega
          · exact absurd ⟨hew.1, hew.2, hw, Or.inl hz⟩ hne
        · exact Or.inl rfl
    · obtain ⟨rs, ws, heq, hrs, hws⟩ := reads_then_writes_aux pol ds h.2
      refine ⟨d :: rs, ws, by rw [heq]; rfl, ?_, hws⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · cases hw : e.isWrite
        · exact Or.inl rfl
        · right
          cases hz : pol.zeroLenReadAfterWriteIsViolation
          · refine ⟨?_, rfl⟩
            by_cases hl : e.len.toNat > 0
            · exact absurd ⟨hw, Or.inr hl⟩ hew
            · omega
          · exact absurd ⟨hw, Or.inl hz⟩ hew
      · exact hrs e he

end PackedChainAux

open PackedChainAux

/-! ## Exact characterization -/

/-- **Main supporting characterization.** The packed walker returns a list exactly when the
    declarative description holds. Individual normative obligations are exported as separate
    public corollaries below. -/
@[model_check "packed.chaining.flags_and_buffer_id",
  model_check "packed.desc.use_only_available",
  model_check "packed.sg.max_list_len_queue_size",
  model_check "packed.sg.use_in_chained_order",
  model_check "packed.sg.writable_after_readable", oasis_helper]
theorem packedChainSpec_ok_some_iff (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : PackedDescOracle) (cur : PackedIndex) (chain : ValidatedPackedChain) :
    packedChainSpec pol cfg ram rd cur = .ok (some chain) ↔
      ∃ ds, PackedChainTrace cfg rd cur ds ∧ PackedChainAccepted pol ram ds ∧
        ds.getLast?.map (fun d => d.id.toNat) = some chain.bufferId ∧
        chain = packedChainView cfg cur chain.wireId ds := by
  unfold packedChainSpec
  rw [walk_some_iff]
  constructor
  · rintro ⟨ds, htr, hlen, hacc, hlast, hview⟩
    refine ⟨ds, ?_, ?_, hlast, ?_⟩
    · exact { cur_lt := htr.cur_lt
              fetched := fun k hk => by simpa using htr.fetched k hk
              available := htr.available
              linked := htr.linked
              last := htr.last
              length_le := hlen }
    · exact { local_ok := hacc.local_ok
              order := hacc.order }
    · rw [viewAcc_init] at hview
      exact hview
  · rintro ⟨ds, htr, hacc, hlast, hview⟩
    refine ⟨ds, ?_, htr.length_le, ?_, hlast, ?_⟩
    · exact { cur_lt := htr.cur_lt
              fetched := fun k hk => by simpa using htr.fetched k hk
              available := htr.available
              linked := htr.linked
              last := htr.last }
    · exact { local_ok := hacc.local_ok
              order := hacc.order
              ctx := fun _ _ h => by simp [RawCtx] at h }
    · rw [viewAcc_init]
      exact hview

/-- The walker reports an empty ring exactly when the descriptor at the cursor itself is not
    available. In particular it never reports "empty" after consuming part of a list (AMB-03). -/
@[oasis "packed.sg.mid_chain_unavailability" interpretation, oasis_helper]
theorem packedChainSpec_ok_none_iff (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : PackedDescOracle) (cur : PackedIndex) :
    packedChainSpec pol cfg ram rd cur = .ok none ↔
      0 < cfg.size ∧ cur.index < cfg.size ∧
      ∃ d, rd 0 cur.index = some d ∧ d.isAvailable cur.wrapCounter = false := by
  unfold packedChainSpec
  constructor
  · intro h
    obtain ⟨n, hn⟩ : ∃ n, cfg.size = n + 1 := by
      cases hs : cfg.size with
      | zero =>
        rw [hs] at h
        simp [walkPackedChain] at h
      | succ n => exact ⟨n, rfl⟩
    rw [hn] at h
    obtain ⟨hidx, d, hrd, ⟨hav, -, -⟩ | ⟨havail, hind, hraw, hseg⟩⟩ := walk_succ_ok_dest h
    · exact ⟨by omega, hidx, d, hrd, hav⟩
    · rw [walk_succ_eq hidx hrd havail hind hraw hseg] at h
      by_cases hnx : d.hasNext = true
      · rw [ite_eq_left hnx] at h
        exact absurd h (walk_ne_ok_none _ _ _ _ _ _ _ _ _ _ _ (by omega))
      · rw [ite_eq_right hnx] at h
        cases h
  · rintro ⟨hpos, hidx, d, hrd, havail⟩
    obtain ⟨n, hn⟩ : ∃ n, cfg.size = n + 1 := ⟨cfg.size - 1, by omega⟩
    rw [hn]
    have h1 : ¬ (cur.index ≥ cfg.size) := by omega
    simp [walkPackedChain, h1, hrd, havail]

/-! ## Corollaries -/

/-- Every buffer of an accepted packed list is non-empty guest RAM. -/
@[oasis_helper] theorem packedChainSpec_ok_confined {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    ∀ seg ∈ chain.readable ++ chain.writable, seg.len > 0 ∧ ram.Covers seg := by
  obtain ⟨ds, _, hacc, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).1 h
  have hr : chain.readable =
      (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange :=
    congrArg ValidatedPackedChain.readable hview
  have hw : chain.writable =
      (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange :=
    congrArg ValidatedPackedChain.writable hview
  intro seg hseg
  rw [hr, hw, List.mem_append, List.mem_map, List.mem_map] at hseg
  rcases hseg with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [List.mem_filter] at hd
    have hl : d.len.toNat > 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      exact hd.2.2
    exact ⟨hl, (hacc.local_ok d hd.1).2 hl⟩
  · rw [List.mem_filter] at hd
    have hl : d.len.toNat > 0 := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
      exact hd.2.2
    exact ⟨hl, (hacc.local_ok d hd.1).2 hl⟩

/-- The device's next cursor is the start cursor advanced by the list length `n`,
    with `1 ≤ n ≤ Queue Size`, and is again a valid cursor. -/
@[oasis_helper] theorem packedChainSpec_ok_nextAvail {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    ∃ n, 1 ≤ n ∧ n ≤ cfg.size ∧ chain.nextAvail = cur.advance cfg.size n ∧
      chain.nextAvail.WF cfg.size := by
  obtain ⟨ds, htr, _, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).1 h
  have hn : chain.nextAvail = cur.advance cfg.size ds.length :=
    congrArg ValidatedPackedChain.nextAvail hview
  have hpos : 1 ≤ ds.length := by
    cases ds with
    | nil =>
      have := htr.last
      simp at this
    | cons _ _ => simp
  refine ⟨ds.length, hpos, htr.length_le, hn, ?_⟩
  rw [hn]
  exact LeanVirtio.PackedIndex.advance_wf ⟨htr.cur_lt, by have := htr.cur_lt; omega⟩ ds.length

/-- Zero-length descriptors contribute nothing to the total length. -/
@[oasis_helper] theorem packedChainSpec_ok_totalBytes_eq {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    chain.totalBytes = totalRangeBytes chain.readable + totalRangeBytes chain.writable := by
  obtain ⟨ds, _, _, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).1 h
  rw [hview]
  exact sum_len_eq ds

/-- §2.8.17 as a list shape: an accepted Packed descriptor list satisfies `¬ PackedReadAfterWrite pol`
    pairwise and splits into a device-readable prefix followed by a device-writable suffix;
    zero-length descriptors of opposite polarity may appear only under the permissive `AMB-01`
    reading. -/
@[oasis_helper] theorem packedChainSpec_ok_reads_then_writes {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    ∃ ds, PackedChainTrace cfg rd cur ds ∧
      ds.Pairwise (fun a b => ¬ PackedReadAfterWrite pol a b) ∧
      ∃ rs ws, ds = rs ++ ws ∧
        (∀ d ∈ rs, d.isWrite = false ∨
          (d.len.toNat = 0 ∧ pol.zeroLenReadAfterWriteIsViolation = false)) ∧
        (∀ d ∈ ws, d.isWrite = true ∨
          (d.len.toNat = 0 ∧ pol.zeroLenReadAfterWriteIsViolation = false)) := by
  obtain ⟨ds, htr, hacc, -, -⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).1 h
  exact ⟨ds, htr, hacc.order, PackedChainAux.reads_then_writes_aux pol ds hacc.order⟩

/-- Whether the ring is empty does not depend on the policy. -/
@[oasis_helper] theorem packedChainSpec_ok_none_policy_independent (p q : ChainPolicy) (cfg : VqConfig)
    (ram : RamLayout) (rd : PackedDescOracle) (cur : PackedIndex) :
    packedChainSpec p cfg ram rd cur = .ok none ↔ packedChainSpec q cfg ram rd cur = .ok none := by
  rw [packedChainSpec_ok_none_iff, packedChainSpec_ok_none_iff]

/-! ## Arbitrary-State `.ok none`, Spatial Confinement & Strong Soundness -/

/-- Exact characterization of `walkPackedChain ... = .ok none` from any intermediate state
    (`§2.8.6`, `AMB-03`). -/
@[oasis "packed.sg.mid_chain_unavailability" interpretation, oasis_helper]
theorem walkPackedChain_eq_ok_none_iff
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : PackedDescOracle)
    (fuel step : Nat) (cur : PackedIndex) (sw : Bool) (ra wa : List GuestRange) (tb : Nat) :
    walkPackedChain pol cfg ram rd fuel step cur sw ra wa tb = .ok none ↔
      0 < fuel ∧ step = 0 ∧ cur.index < cfg.size ∧
      ∃ d, rd 0 cur.index = some d ∧ d.isAvailable cur.wrapCounter = false := by
  cases fuel with
  | zero =>
    simp [walkPackedChain]
  | succ fuel' =>
    constructor
    · intro h
      obtain ⟨hidx, d, hrd, ⟨hav, hs, -⟩ | ⟨havail, hind, hraw, hseg⟩⟩ := walk_succ_ok_dest h
      · subst hs
        exact ⟨by omega, rfl, hidx, d, hrd, hav⟩
      · rw [walk_succ_eq hidx hrd havail hind hraw hseg] at h
        by_cases hnx : d.hasNext = true
        · rw [ite_eq_left hnx] at h
          exact absurd h (walk_ne_ok_none _ _ _ _ _ _ _ _ _ _ _ (by omega))
        · rw [ite_eq_right hnx] at h
          cases h
    · rintro ⟨_, rfl, hidx, d, hrd, havail⟩
      have h1 : ¬ (cur.index ≥ cfg.size) := by omega
      simp [walkPackedChain, h1, hrd, havail]

/-- Every byte address in the readable or writable buffers of an accepted Packed chain lies in a
    well-formed guest RAM range and is `< U64_MOD`. -/
@[oasis_helper] theorem T2_packed_spatial_confinement
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : PackedDescOracle)
    (cur : PackedIndex) (chain : ValidatedPackedChain)
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain))
    (a : Nat) (h_in : a ∈ flatRanges chain.readable ∨ a ∈ flatRanges chain.writable) :
    ram.ContainsAddr a ∧ a < U64_MOD := by
  have hmem : a ∈ flatRanges (chain.readable ++ chain.writable) := by
    rw [flatRanges_append, List.mem_append]
    exact h_in
  rw [mem_flatRanges_iff] at hmem
  obtain ⟨seg, hseg, ha_seg⟩ := hmem
  rw [GuestRange.mem_flat_iff] at ha_seg
  have hcov := (packedChainSpec_ok_confined h_ok seg hseg).2 a ha_seg
  exact ⟨hcov, hcov.lt_U64⟩

/-- Order-preserving partition lemma: for any accepted Packed descriptor list, all positive-length
    readable descriptors precede all positive-length writable descriptors, so
    `readable ++ writable` preserves the exact scatter-gather order (§2.8.17, §2.8.18). -/
@[oasis_helper] theorem T1_packed_trace_regions_in_order
    {cfg : VqConfig} {cur : PackedIndex} {bid : BitVec 16}
    {pol : ChainPolicy} {ram : RamLayout} {ds : List PackedDesc}
    (hacc : PackedChainAccepted pol ram ds) :
    (ds.filter (fun d => decide (d.len.toNat > 0))).map PackedDesc.toRange =
      (packedChainView cfg cur bid ds).readable ++ (packedChainView cfg cur bid ds).writable := by
  unfold packedChainView
  dsimp
  rw [← List.map_append]
  congr 1
  have hord := hacc.order
  clear hacc
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    rw [List.pairwise_cons] at hord
    obtain ⟨hall, hrest_pw⟩ := hord
    have ih' := ih hrest_pw
    by_cases hlen : d.len.toNat > 0
    · cases hw : d.isWrite
      · simp only [List.filter_cons, hlen, hw, decide_true, Bool.not_false, Bool.true_and,
          Bool.false_and, Bool.false_eq_true, ite_true, ite_false, List.cons_append]
        exact congrArg (d :: ·) ih'
      · have hrest_read_empty :
            rest.filter (fun x => !x.isWrite && decide (x.len.toNat > 0)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_and]
          intro hxw hxlen
          exact hall x hx ⟨hw, Or.inr hlen, hxw, Or.inr hxlen⟩
        have hrest_eq :
            rest.filter (fun x => decide (x.len.toNat > 0)) =
            rest.filter (fun x => x.isWrite && decide (x.len.toNat > 0)) := by
          rw [ih', hrest_read_empty, List.nil_append]
        simp only [List.filter_cons, hlen, hw, decide_true, Bool.not_true, Bool.false_and,
          Bool.true_and, Bool.false_eq_true, ite_false, ite_true, hrest_read_empty,
          List.nil_append, hrest_eq]
    · simp only [List.filter_cons, hlen, decide_false, Bool.and_false, Bool.false_eq_true,
        ite_false]
      exact ih'

/-- High-level strengthened soundness theorem for `packedChainSpec` combining byte conservation,
    buffer confinement, terminal descriptor `bufferId` provenance (§2.8.6), and `nextAvail`
    advancement (§2.8.6). -/
@[oasis_helper] theorem T1_packed_chainSpec_sound_strong
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : PackedDescOracle)
    (avail : PackedIndex) (chain : ValidatedPackedChain)
    (h_ok : packedChainSpec pol cfg ram rd avail = .ok (some chain)) :
    chain.totalBytes = totalRangeBytes chain.readable + totalRangeBytes chain.writable ∧
    (∀ r ∈ chain.readable, ram.Covers r ∧ r.len > 0) ∧
    (∀ w ∈ chain.writable, ram.Covers w ∧ w.len > 0) ∧
    (∃ steps, 1 ≤ steps ∧ steps ≤ cfg.size ∧
      chain.readable.length + chain.writable.length ≤ steps ∧
      chain.nextAvail = avail.advance cfg.size steps ∧
      ∃ d_last, rd (steps - 1) (avail.advance cfg.size (steps - 1)).index = some d_last ∧
        d_last.isAvailable (avail.advance cfg.size (steps - 1)).wrapCounter = true ∧
        d_last.hasNext = false ∧
        chain.bufferId = d_last.id.toNat) := by
  obtain ⟨ds, htr, hacc, hlast_id, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd avail chain).1 h_ok
  have htot := packedChainSpec_ok_totalBytes_eq h_ok
  have hconf := packedChainSpec_ok_confined h_ok
  refine ⟨htot, ?_, ?_, ?_⟩
  · intro r hr
    have := hconf r (List.mem_append_left _ hr)
    exact ⟨this.2, this.1⟩
  · intro w hw
    have := hconf w (List.mem_append_right _ hw)
    exact ⟨this.2, this.1⟩
  · have hne : ds ≠ [] := by
      intro hnil
      have := htr.last
      simp [hnil] at this
    have hpos : 1 ≤ ds.length := List.length_pos_iff.mpr hne
    refine ⟨ds.length, hpos, htr.length_le, ?_,
      congrArg ValidatedPackedChain.nextAvail hview, ?_⟩
    · rw [congrArg ValidatedPackedChain.readable hview,
          congrArg ValidatedPackedChain.writable hview]
      simp only [packedChainView, List.length_map]
      have hlen_eq :
          (ds.filter (fun d => !d.isWrite && decide (d.len.toNat > 0))).length +
          (ds.filter (fun d => d.isWrite && decide (d.len.toNat > 0))).length =
          (ds.filter (fun d => decide (d.len.toNat > 0))).length := by
        have hmap := congrArg List.length (T1_packed_trace_regions_in_order (cfg := cfg) (cur := avail) (bid := chain.wireId) hacc)
        simp only [packedChainView, List.length_append, List.length_map] at hmap
        exact hmap.symm
      rw [hlen_eq]
      exact List.length_filter_le _ _
    · have hk_lt : ds.length - 1 < ds.length := by omega
      refine ⟨ds[ds.length - 1], htr.fetched (ds.length - 1) hk_lt,
        htr.available (ds.length - 1) hk_lt, ?_, ?_⟩
      · have hlast_eq : ds.getLast? = some ds[ds.length - 1] := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk_lt]
        have h1 := htr.last
        rw [hlast_eq] at h1
        simpa using h1
      · have hlast_eq : ds.getLast? = some ds[ds.length - 1] := by
          rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hk_lt]
        rw [hlast_eq] at hlast_id
        simpa [eq_comm] using hlast_id

/-! ## Public Single-Obligation Corollaries -/

/-- When the descriptor at the current head cursor is unavailable, `packedChainSpec` does not use
    it and reports an empty ring (`.ok none`, §2.8.15). -/
@[oasis "packed.desc.use_only_available" obligation]
theorem packedChainSpec_head_unavailable_none
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {d : PackedDesc}
    (h_idx : cur.index < cfg.size) (h_rd : rd 0 cur.index = some d)
    (h_unavail : d.isAvailable cur.wrapCounter = false) :
    packedChainSpec pol cfg ram rd cur = .ok none :=
  (packedChainSpec_ok_none_iff pol cfg ram rd cur).mpr ⟨by omega, h_idx, d, h_rd, h_unavail⟩

/-- Every accepted Packed descriptor list contains at least one descriptor (§2.8). -/
@[oasis "packed.chaining.flags_and_buffer_id" obligation]
theorem packedChainSpec_ok_nonempty
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    1 ≤ chain.stepsVisited := by
  obtain ⟨ds, htr, _, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  rw [hview]
  change 1 ≤ ds.length
  cases ds with
  | nil =>
    have := htr.last
    simp at this
  | cons _ _ => simp

/-- Every non-final descriptor in an accepted Packed descriptor list has `VIRTQ_DESC_F_NEXT` set
    (§2.8.6). -/
@[oasis "packed.chaining.flags_and_buffer_id" obligation]
theorem packedChainSpec_ok_non_last_hasNext
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain))
    {k : Nat} (hk : k + 1 < chain.stepsVisited) :
    ∃ d, rd k (cur.advance cfg.size k).index = some d ∧ d.hasNext = true := by
  obtain ⟨ds, htr, _, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  have hlen : chain.stepsVisited = ds.length := congrArg ValidatedPackedChain.stepsVisited hview
  rw [hlen] at hk
  exact ⟨ds[k], htr.fetched k (by omega), htr.linked k hk⟩

/-- The final descriptor in an accepted Packed descriptor list has `VIRTQ_DESC_F_NEXT` cleared
    (§2.8.6). -/
@[oasis "packed.chaining.flags_and_buffer_id" obligation]
theorem packedChainSpec_ok_last_no_hasNext
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    ∃ d, rd (chain.stepsVisited - 1) (cur.advance cfg.size (chain.stepsVisited - 1)).index = some d ∧
      d.hasNext = false := by
  obtain ⟨ds, htr, _, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  have hlen : chain.stepsVisited = ds.length := congrArg ValidatedPackedChain.stepsVisited hview
  have hne : ds ≠ [] := by
    intro hnil
    have := htr.last
    simp [hnil] at this
  have hlt : ds.length - 1 < ds.length := by
    have := List.length_pos_iff.mpr hne
    omega
  rw [hlen]
  refine ⟨ds[ds.length - 1], htr.fetched (ds.length - 1) hlt, ?_⟩
  have hlast_eq : ds.getLast? = some ds[ds.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
  have h1 := htr.last
  rw [hlast_eq] at h1
  simpa using h1

/-- The `bufferId` of an accepted Packed chain comes from the terminal descriptor at
    `cur.advance cfg.size (chain.stepsVisited - 1)` (§2.8.6). -/
@[oasis "packed.chaining.flags_and_buffer_id" obligation]
theorem packedChainSpec_ok_bufferId_from_last
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    ∃ d_last, rd (chain.stepsVisited - 1)
        (cur.advance cfg.size (chain.stepsVisited - 1)).index = some d_last ∧
      chain.bufferId = d_last.id.toNat := by
  obtain ⟨ds, htr, _, hlast_id, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  have hlen : chain.stepsVisited = ds.length := congrArg ValidatedPackedChain.stepsVisited hview
  have hne : ds ≠ [] := by
    intro hnil
    have := htr.last
    simp [hnil] at this
  have hlt : ds.length - 1 < ds.length := by
    have := List.length_pos_iff.mpr hne
    omega
  rw [hlen]
  refine ⟨ds[ds.length - 1], htr.fetched (ds.length - 1) hlt, ?_⟩
  have hlast_eq : ds.getLast? = some ds[ds.length - 1] := by
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlt]
  rw [hlast_eq] at hlast_id
  simpa [eq_comm] using hlast_id

/-- After accepting a Packed descriptor list, the next available cursor skips forward by the
    number of descriptors in the list (§2.8.6). -/
@[oasis "packed.chaining.flags_and_buffer_id" obligation]
theorem packedChainSpec_ok_nextAvail_eq
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    chain.nextAvail = cur.advance cfg.size chain.stepsVisited := by
  obtain ⟨ds, _, _, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  rw [hview]
  rfl

/-- Every descriptor in an accepted Packed descriptor list is available under the expected ring
    wrap counter (§2.8.1, §2.8.15). -/
@[oasis "packed.desc.use_only_available" obligation]
theorem packedChainSpec_ok_all_available
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain))
    {k : Nat} (hk : k < chain.stepsVisited) :
    ∃ d, rd k (cur.advance cfg.size k).index = some d ∧
      d.isAvailable (cur.advance cfg.size k).wrapCounter = true := by
  obtain ⟨ds, htr, _, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  have hlen : chain.stepsVisited = ds.length := congrArg ValidatedPackedChain.stepsVisited hview
  rw [hlen] at hk
  exact ⟨ds[k], htr.fetched k hk, htr.available k hk⟩

/-- An accepted Packed descriptor list is never longer than `cfg.size` (§2.8.17). -/
@[oasis "packed.sg.max_list_len_queue_size" obligation]
theorem packedChainSpec_ok_length_le_size
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    chain.stepsVisited ≤ cfg.size := by
  obtain ⟨ds, htr, _, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  rw [hview]
  exact htr.length_le

/-- An accepted Packed descriptor list contains no device-readable descriptor after a
    device-writable descriptor under policy `pol` (§2.8.17, `AMB-01`). -/
@[oasis "packed.sg.writable_after_readable" obligation]
theorem packedChainSpec_ok_writable_after_readable
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain))
    {i j : Nat} (hij : i < j) (hj : j < chain.stepsVisited)
    {d_i d_j : PackedDesc}
    (h_ri : rd i (cur.advance cfg.size i).index = some d_i)
    (h_rj : rd j (cur.advance cfg.size j).index = some d_j) :
    ¬ PackedReadAfterWrite pol d_i d_j := by
  obtain ⟨ds, htr, hacc, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  have hlen : chain.stepsVisited = ds.length := congrArg ValidatedPackedChain.stepsVisited hview
  rw [hlen] at hj
  have hi : i < ds.length := Nat.lt_trans hij hj
  have hfi := htr.fetched i hi
  have hfj := htr.fetched j hj
  rw [h_ri] at hfi
  rw [h_rj] at hfj
  injection hfi with hei
  injection hfj with hej
  rw [hei, hej]
  exact List.pairwise_iff_getElem.mp hacc.order i j hi hj hij

/-- An accepted Packed chain presents its positive-length buffers in the exact ring order in which
    the descriptors were fetched (§2.8.18). -/
@[oasis "packed.sg.use_in_chained_order" obligation]
theorem packedChainSpec_ok_regions_in_chained_order
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : PackedDescOracle} {cur : PackedIndex} {chain : ValidatedPackedChain}
    (h_ok : packedChainSpec pol cfg ram rd cur = .ok (some chain)) :
    ∃ (ds : List PackedDesc), ds.length = chain.stepsVisited ∧
      (∀ (k : Nat) (_ : k < ds.length), rd k (cur.advance cfg.size k).index = some ds[k]) ∧
      chain.readable ++ chain.writable =
        (ds.filter (fun d => decide (d.len.toNat > 0))).map PackedDesc.toRange := by
  obtain ⟨ds, htr, hacc, _, hview⟩ := (packedChainSpec_ok_some_iff pol cfg ram rd cur chain).mp h_ok
  have hlen : ds.length = chain.stepsVisited := (congrArg ValidatedPackedChain.stepsVisited hview).symm
  refine ⟨ds, hlen, htr.fetched, ?_⟩
  rw [hview]
  exact (T1_packed_trace_regions_in_order (cfg := cfg) (cur := cur) (bid := chain.wireId) hacc).symm

end LeanVirtio.Strong
