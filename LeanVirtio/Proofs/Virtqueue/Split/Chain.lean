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
# Split Virtqueue Chain Formation & Policy Refinement Proofs (§2.7.4.2, §2.7.5)
-/
module

public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
import all LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
public import LeanVirtio.Proofs.Virtqueue.Split.Layout
import all LeanVirtio.Proofs.Virtqueue.Split.Layout
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Packed

@[expose] public section

namespace LeanVirtio

/-! ## Part 1: Chain Formation Theorems (§2.7.4.2, §2.7.5, §2.8.6, §2.8.17) -/

/-- Invariant maintained across every recursive step of `walkSplitChain`. -/
@[oasis_helper] theorem walkSplitChain_sound
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : SplitDescOracle)
    (fuel : Nat)
    (step : StepIdx)
    (idx : Nat)
    (seenWritable : Bool)
    (readAcc writeAcc : List GuestRange)
    (totalBytes : Nat)
    (chain : ValidatedChain)
    (h_read_valid : ∀ r ∈ readAcc, r.len > 0 ∧ ram.validRange r = true)
    (h_write_valid : ∀ w ∈ writeAcc, w.len > 0 ∧ ram.validRange w = true)
    (h_ok : walkSplitChain pol cfg ram rd fuel step idx seenWritable readAcc writeAcc totalBytes = .ok chain) :
    chain.totalBytes ≤ U32_MOD ∧
    (∀ r ∈ chain.readable, r.len > 0 ∧ ram.validRange r = true) ∧
    (∀ w ∈ chain.writable, w.len > 0 ∧ ram.validRange w = true) ∧
    (seenWritable = true → chain.readable = readAcc) ∧
    step < chain.stepsVisited ∧
    chain.stepsVisited ≤ step + fuel := by
  induction fuel generalizing step idx seenWritable readAcc writeAcc totalBytes with
  | zero =>
    simp [walkSplitChain] at h_ok
  | succ fuel' ih =>
    unfold walkSplitChain at h_ok
    dsimp only [] at h_ok
    split at h_ok
    · simp at h_ok
    · split at h_ok
      · simp at h_ok
      · rename_i h_idx d h_rd
        split at h_ok
        · simp at h_ok
        · rename_i h_flags
          split at h_ok
          · simp at h_ok
          · rename_i h_ind
            split at h_ok
            · simp at h_ok
            · rename_i h_rw
              split at h_ok
              · simp at h_ok
              · rename_i h_tot
                split at h_ok
                · simp at h_ok
                · rename_i h_seg
                  have h_read_next : ∀ r ∈ (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc),
                      r.len > 0 ∧ ram.validRange r = true := by
                    split
                    · rename_i hcond
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      intro r hr
                      rw [List.mem_append, List.mem_singleton] at hr
                      rcases hr with hr_old | rfl
                      · exact h_read_valid r hr_old
                      · refine ⟨hcond.2, ?_⟩
                        have h_not : ¬(d.len.toNat > 0 && !ram.validRange d.toRange) = true := h_seg
                        cases hv : ram.validRange d.toRange
                        · exfalso
                          apply h_not
                          simp [hcond.2, hv]
                        · rfl
                    · exact h_read_valid
                  have h_write_next : ∀ w ∈ (if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc),
                      w.len > 0 ∧ ram.validRange w = true := by
                    split
                    · rename_i hcond
                      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
                      intro w hw
                      rw [List.mem_append, List.mem_singleton] at hw
                      rcases hw with hw_old | rfl
                      · exact h_write_valid w hw_old
                      · refine ⟨hcond.2, ?_⟩
                        have h_not : ¬(d.len.toNat > 0 && !ram.validRange d.toRange) = true := h_seg
                        cases hv : ram.validRange d.toRange
                        · exfalso
                          apply h_not
                          simp [hcond.2, hv]
                        · rfl
                    · exact h_write_valid
                  split at h_ok
                  · have h_sub := ih (step + 1) d.next.toNat
                      (seenWritable || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
                      (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc)
                      (if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc)
                      (totalBytes + d.len.toNat) h_read_next h_write_next h_ok
                    rcases h_sub with ⟨htot_lt, hr_v, hw_v, h_sw, h_step_lt, h_step_le⟩
                    dsimp [StepIdx] at *
                    refine ⟨htot_lt, hr_v, hw_v, ?_, by omega, by omega⟩
                    intro hsw_true
                    have h_read_unchanged :
                        (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc) = readAcc := by
                      cases hdw : d.isWrite
                      · have hz : ¬ d.len.toNat > 0 := fun hp => h_rw (by simp [hsw_true, hdw, hp])
                        simp [hz]
                      · simp
                    rw [h_sw (by simp [hsw_true]), h_read_unchanged]
                  · cases h_ok
                    dsimp [StepIdx] at *
                    refine ⟨by omega, h_read_next, h_write_next, ?_, by omega, by omega⟩
                    intro hsw_true
                    cases hdw : d.isWrite
                    · have hz : ¬ d.len.toNat > 0 := fun hp => h_rw (by simp [hsw_true, hdw, hp])
                      simp [hz]
                    · simp

/-- Top-level Split chain formation soundness (§2.7.5). -/
@[oasis_helper] theorem T1_split_chainSpec_sound
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : SplitDescOracle)
    (head : Nat)
    (chain : ValidatedChain)
    (h_ok : chainSpec pol cfg ram rd head = .ok chain) :
    chain.totalBytes ≤ U32_MOD ∧
    (∀ r ∈ chain.readable, r.len > 0 ∧ ram.validRange r = true) ∧
    (∀ w ∈ chain.writable, w.len > 0 ∧ ram.validRange w = true) ∧
    1 ≤ chain.stepsVisited ∧
    chain.stepsVisited ≤ cfg.size := by
  unfold chainSpec at h_ok
  have h_sub := walkSplitChain_sound pol cfg ram rd cfg.size 0 head false [] [] 0 chain
    (by simp) (by simp) h_ok
  rcases h_sub with ⟨htot, hr, hw, _, hlt, hle⟩
  dsimp [StepIdx] at *
  exact ⟨htot, hr, hw, by omega, by omega⟩

/-- §2.7.5.3.1: an accepted Split descriptor chain visits at most `cfg.size` descriptors. -/
@[oasis "split.desc.max_chain_len_queue_size" obligation]
theorem split_chainSpec_steps_le_queue_size
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (head : Nat) (chain : ValidatedChain)
    (h_ok : chainSpec pol cfg ram rd head = .ok chain) :
    chain.stepsVisited ≤ cfg.size :=
  (T1_split_chainSpec_sound pol cfg ram rd head chain h_ok).2.2.2.2

/-- §2.7.5.2: an accepted Split descriptor chain has total byte length at most `2^32`. -/
@[oasis "split.desc.total_len_and_no_loops" obligation]
theorem split_chainSpec_totalBytes_le_u32
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (head : Nat) (chain : ValidatedChain)
    (h_ok : chainSpec pol cfg ram rd head = .ok chain) :
    chain.totalBytes ≤ U32_MOD :=
  (T1_split_chainSpec_sound pol cfg ram rd head chain h_ok).1

/-- §2.7.5 (implied): every non-empty buffer in an accepted Split descriptor chain lies inside
    guest RAM without 64-bit address wrap. -/
@[oasis "split.desc.index_bounds_and_ram" obligation]
theorem split_chainSpec_buffers_in_ram
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (head : Nat) (chain : ValidatedChain)
    (h_ok : chainSpec pol cfg ram rd head = .ok chain) :
    ∀ b ∈ chain.readable ++ chain.writable, ram.Covers b := by
  have h := T1_split_chainSpec_sound pol cfg ram rd head chain h_ok
  intro b hb
  rw [List.mem_append] at hb
  rcases hb with hr | hw
  · exact RamLayout.validRange_sound (h.2.1 b hr).2
  · exact RamLayout.validRange_sound (h.2.2.1 b hw).2

/-- Under the strict AMB-01 reading, a zero-length read-only descriptor after a writable one
    is rejected (§2.7.4.2). -/
@[oasis_helper] theorem T1_zero_len_readonly_after_writable_rejected
    (pol : ChainPolicy)
    (h_strict : pol.zeroLenReadAfterWriteIsViolation = true)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : SplitDescOracle)
    (fuel : Nat)
    (step : StepIdx)
    (idx : Nat)
    (readAcc writeAcc : List GuestRange)
    (totalBytes : Nat)
    (d : SplitDesc)
    (h_idx : idx < cfg.size)
    (h_rd : rd step idx = some d)
    (h_ind : d.isIndirect = false)
    (h_ro : d.isWrite = false)
    (_h_zero_len : d.len = 0) :
    walkSplitChain pol cfg ram rd (fuel + 1) step idx true readAcc writeAcc totalBytes =
      .error (.WriteFollowedByRead idx) := by
  unfold walkSplitChain
  have h_not_ge : ¬(idx ≥ cfg.size) := by omega
  simp [h_not_ge, h_rd, h_ind, h_ro, h_strict]

/-- Single-descriptor request completeness (§2.7.5). -/
@[oasis_helper] theorem T1_split_chainSpec_complete_single
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : SplitDescOracle)
    (head : Nat)
    (d : SplitDesc)
    (h_sz : cfg.size > 0)
    (h_head : head < cfg.size)
    (h_rd : rd 0 head = some d)
    (h_ind : d.isIndirect = false)
    (_h_len_pos : d.len.toNat > 0)
    (h_len_cap : d.len.toNat ≤ U32_MOD)
    (h_seg : ram.validRange d.toRange = true)
    (h_last : d.hasNext = false) :
    ∃ chain : ValidatedChain,
      chainSpec pol cfg ram rd head = .ok chain ∧
      chain.totalBytes = d.len.toNat ∧
      chain.stepsVisited = 1 := by
  cases h_fuel : cfg.size with
  | zero => omega
  | succ fuel' =>
    unfold chainSpec
    rw [h_fuel]
    unfold walkSplitChain
    dsimp only []
    have h_idx_ok : ¬(cfg.size ≤ head) := by omega
    have h_len_ok : ¬(U32_MOD < d.len.toNat) := by omega
    have h_seg_ok : ¬((decide (d.len.toNat > 0) && !ram.validRange d.toRange) = true) := by
      simp [h_seg]
    refine ⟨{
      readable := if !d.isWrite && d.len.toNat > 0 then [d.toRange] else []
      writable := if d.isWrite && d.len.toNat > 0 then [d.toRange] else []
      totalBytes := d.len.toNat
      stepsVisited := 1
    }, ?_, rfl, rfl⟩
    simp [h_idx_ok, h_len_ok, h_rd, h_ind, h_seg_ok, h_last]

/-! ## Part 1b: Policy Refinement (`AMB-01`) -/

/-- Generalized accumulator lemma for `walkSplitChain_stricter` allowing `seenW_q = true → seenW_p = true`. -/
@[oasis_helper] theorem walkSplitChain_stricter_aux
    {p q : ChainPolicy} (h : p.Stricter q)
    (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (fuel : Nat) (step : StepIdx) (idx : Nat) (seenW_p seenW_q : Bool)
    (hsw : seenW_q = true → seenW_p = true)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (chain : ValidatedChain)
    (h_ok : walkSplitChain p cfg ram rd fuel step idx seenW_p readAcc writeAcc totalBytes = .ok chain) :
    walkSplitChain q cfg ram rd fuel step idx seenW_q readAcc writeAcc totalBytes = .ok chain := by
  have hz : q.zeroLenReadAfterWriteIsViolation = true → p.zeroLenReadAfterWriteIsViolation = true := h
  induction fuel generalizing step idx seenW_p seenW_q readAcc writeAcc totalBytes with
  | zero => simp [walkSplitChain] at h_ok
  | succ fuel' ih =>
    unfold walkSplitChain at h_ok ⊢
    dsimp only [] at h_ok ⊢
    by_cases hidx : idx ≥ cfg.size
    · simp [hidx] at h_ok
    · simp only [hidx, ite_false] at h_ok ⊢
      cases hrd : rd step idx with
      | none => simp [hrd] at h_ok
      | some d =>
        simp only [hrd] at h_ok ⊢
        by_cases hflag : (d.isIndirect && !cfg.features.indirectDesc) = true
        · simp [hflag] at h_ok
        · simp only [hflag, Bool.false_eq_true, ite_false] at h_ok ⊢
          by_cases hind : d.isIndirect = true
          · simp [hind] at h_ok
          · simp only [hind, Bool.false_eq_true, ite_false] at h_ok ⊢
            by_cases hprw : (seenW_p && !d.isWrite && (p.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = true
            · simp [hprw] at h_ok
            · have hrw : ¬ (seenW_q && !d.isWrite &&
                  (q.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = true := by
                intro hc
                apply hprw
                simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
                obtain ⟨⟨h1, h2⟩, h3⟩ := hc
                exact ⟨⟨hsw h1, h2⟩, h3.elim (fun h => Or.inl (hz h)) Or.inr⟩
              simp only [hprw, hrw] at h_ok ⊢
              by_cases htot : totalBytes + d.len.toNat > U32_MOD
              · simp [htot] at h_ok
              · simp only [htot, ite_false] at h_ok ⊢
                by_cases hseg : (decide (d.len.toNat > 0) && !ram.validRange d.toRange) = true
                · simp [hseg] at h_ok
                · simp only [hseg] at h_ok ⊢
                  by_cases hn : d.hasNext = true
                  · simp only [hn, ite_true] at h_ok ⊢
                    refine ih _ _ _ _ ?_ _ _ _ h_ok
                    intro hnext
                    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hnext ⊢
                    rcases hnext with hsq | ⟨hdw, hqz | hdl⟩
                    · exact Or.inl (hsw hsq)
                    · exact Or.inr ⟨hdw, Or.inl (hz hqz)⟩
                    · exact Or.inr ⟨hdw, Or.inr hdl⟩
                  · simp only [hn, Bool.false_eq_true, ite_false] at h_ok ⊢
                    exact h_ok

/-- A stricter policy accepts only chains that the laxer policy accepts, with the same result. -/
@[oasis_helper] theorem walkSplitChain_stricter
    {p q : ChainPolicy} (h : p.Stricter q)
    (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (fuel : Nat) (step : StepIdx) (idx : Nat) (seenWritable : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (chain : ValidatedChain)
    (h_ok : walkSplitChain p cfg ram rd fuel step idx seenWritable readAcc writeAcc totalBytes = .ok chain) :
    walkSplitChain q cfg ram rd fuel step idx seenWritable readAcc writeAcc totalBytes = .ok chain :=
  walkSplitChain_stricter_aux h cfg ram rd fuel step idx seenWritable seenWritable (fun h => h)
    readAcc writeAcc totalBytes chain h_ok

@[oasis_helper] theorem ChainPolicy.strict_amb01_stricter :
    (ChainPolicy.oasis true).Stricter (ChainPolicy.oasis false) :=
  fun _ => rfl

/-- AMB-01 on the walker itself: under the permissive reading a zero-length read-only
    descriptor after a writable one is not a violation and the walk continues. -/
@[model_check "split.framing.writable_after_readable", oasis_helper]
theorem T1_zero_len_readonly_after_writable_permissive
    (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (fuel : Nat) (step : StepIdx) (idx : Nat)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (d : SplitDesc)
    (h_idx : idx < cfg.size)
    (h_rd : rd step idx = some d)
    (h_ind : d.isIndirect = false)
    (h_ro : d.isWrite = false)
    (h_zero_len : d.len = 0)
    (h_tot : totalBytes ≤ U32_MOD)
    (h_last : d.hasNext = false) :
    walkSplitChain (.oasis false) cfg ram rd (fuel + 1) step idx true readAcc writeAcc totalBytes =
      .ok { readable := readAcc, writable := writeAcc, totalBytes := totalBytes,
            stepsVisited := step + 1 } := by
  unfold walkSplitChain
  have h_not_ge : ¬(idx ≥ cfg.size) := by omega
  simp [h_not_ge, h_rd, h_ind, h_ro, h_zero_len, h_last, ChainPolicy.oasis]
  omega

end LeanVirtio

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## Declarative description of a split descriptor chain -/

-- Promoted to `LeanVirtio.Spec.Declarative`; re-exported in `LeanVirtio.Strong` for compatibility.
export LeanVirtio (
  SplitDescLocalOk ReadAfterWrite SplitChainTrace SplitChainAccepted splitChainView
)

/-! ## Proof infrastructure

The walker is characterized for an arbitrary walk state (fuel, step, index, accumulators) by the
remaining suffix of the chain (`walk_ok_iff`), using a structural form of the trace (`Links`) that
is then shown equivalent to the index form used by `SplitChainTrace`. -/

namespace SplitChainAux

/-- A descriptor that triggers the "writable seen" state under policy `pol` (§2.7.4.2, AMB-01). -/
def EarlierWrite (pol : ChainPolicy) (d : SplitDesc) : Prop :=
  d.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)

def earlierWriteBool (pol : ChainPolicy) (d : SplitDesc) : Bool :=
  d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))

@[oasis_helper] theorem earlierWriteBool_eq_true_iff (pol : ChainPolicy) (d : SplitDesc) :
    earlierWriteBool pol d = true ↔ EarlierWrite pol d := by
  unfold earlierWriteBool EarlierWrite
  simp [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]

/-- A descriptor that §2.7.4.2 (under policy `pol`) forbids after a device-writable one. -/
def LaterRead (pol : ChainPolicy) (d : SplitDesc) : Prop :=
  d.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)

/-- `ReadAfterWrite` in terms of `EarlierWrite` and `LaterRead`. -/
@[oasis_helper] theorem not_readAfterWrite_iff {pol : ChainPolicy} {a b : SplitDesc} :
    ¬ ReadAfterWrite pol a b ↔ (EarlierWrite pol a → ¬ LaterRead pol b) := by
  unfold ReadAfterWrite EarlierWrite LaterRead
  constructor
  · intro h ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    exact h ⟨ha1, ha2, hb1, hb2⟩
  · intro h ⟨ha1, ha2, hb1, hb2⟩
    exact h ⟨ha1, ha2⟩ ⟨hb1, hb2⟩

/-- Structural form of a trace whose first entry is fetched at walk step `step` from table
    index `idx`. -/
def Links (cfg : VqConfig) (rd : SplitDescOracle) : Nat → Nat → List (Nat × SplitDesc) → Prop
  | _, _, [] => False
  | step, idx, p :: rest => p.1 = idx ∧ idx < cfg.size ∧ rd step idx = some p.2 ∧
      ((rest = [] ∧ p.2.hasNext = false) ∨
        (p.2.hasNext = true ∧ Links cfg rd (step + 1) p.2.next.toNat rest))

/-- Acceptance conditions on the remaining descriptors `ds` of a chain, given the walker's
    context: whether a device-writable descriptor was already seen (`sw`) and the number of bytes
    so far (`total`). -/
def AccFrom (pol : ChainPolicy) (ram : RamLayout) (sw : Bool) (total : Nat)
    (ds : List SplitDesc) : Prop :=
  (∀ d ∈ ds, SplitDescLocalOk ram d) ∧
  (sw = true → ∀ d ∈ ds, ¬ LaterRead pol d) ∧
  ds.Pairwise (fun a b => ¬ ReadAfterWrite pol a b) ∧
  total + (ds.map (fun d => d.len.toNat)).sum ≤ U32_MOD

/-- The walker's result for the remaining descriptors `ds`, given its accumulators. -/
def resultFrom (step : Nat) (readAcc writeAcc : List GuestRange) (total : Nat)
    (ds : List SplitDesc) : ValidatedChain where
  readable := readAcc ++ (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange
  writable := writeAcc ++ (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange
  totalBytes := total + (ds.map (fun d => d.len.toNat)).sum
  stepsVisited := step + ds.length

@[oasis_helper] theorem accFrom_nil {pol : ChainPolicy} {ram : RamLayout} {sw : Bool} {total : Nat} :
    AccFrom pol ram sw total [] ↔ total ≤ U32_MOD := by
  simp [AccFrom]

/-- Peeling one descriptor off the suffix, exactly as one walker step updates its context. -/
@[oasis_helper] theorem accFrom_cons {pol : ChainPolicy} {ram : RamLayout} {sw : Bool} {total : Nat}
    {d : SplitDesc} {ds : List SplitDesc} :
    AccFrom pol ram sw total (d :: ds) ↔
      SplitDescLocalOk ram d ∧ ¬ (sw = true ∧ LaterRead pol d) ∧
      AccFrom pol ram (sw || earlierWriteBool pol d) (total + d.len.toNat) ds := by
  unfold AccFrom
  simp only [List.mem_cons, forall_eq_or_imp, List.pairwise_cons, List.map_cons, List.sum_cons]
  constructor
  · rintro ⟨⟨hl, hls⟩, hsw, ⟨hd, hp⟩, ht⟩
    refine ⟨hl, fun ⟨h1, h2⟩ => (hsw h1).1 h2, hls, ?_, hp, by omega⟩
    intro h e he
    cases hsw' : sw
    · rw [hsw', Bool.false_or, earlierWriteBool_eq_true_iff] at h
      exact (not_readAfterWrite_iff.mp (hd e he)) h
    · exact (hsw hsw').2 e he
  · rintro ⟨hl, hsw, hls, hsw', hp, ht⟩
    refine ⟨⟨hl, hls⟩, fun h => ⟨fun h2 => hsw ⟨h, h2⟩, hsw' (by simp [h])⟩,
      ⟨fun e he => not_readAfterWrite_iff.mpr (fun hw => hsw' (by
        rw [Bool.or_eq_true, earlierWriteBool_eq_true_iff]; exact Or.inr hw) e he), hp⟩, by omega⟩

/-- From the initial walker context, `AccFrom` is `SplitChainAccepted`. -/
@[oasis_helper] theorem accFrom_init_iff {pol : ChainPolicy} {ram : RamLayout} {ds : List SplitDesc} :
    AccFrom pol ram false 0 ds ↔ SplitChainAccepted pol ram ds := by
  unfold AccFrom
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    exact ⟨h1, h3, by omega⟩
  · rintro ⟨h1, h3, h4⟩
    exact ⟨h1, fun h => absurd h Bool.false_ne_true, h3, by omega⟩

@[oasis_helper] theorem resultFrom_nil (step : Nat) (readAcc writeAcc : List GuestRange) (total : Nat) :
    resultFrom step readAcc writeAcc total [] =
      { readable := readAcc, writable := writeAcc, totalBytes := total, stepsVisited := step } := by
  simp [resultFrom]

/-- Peeling one descriptor off the suffix, exactly as one walker step updates its accumulators. -/
@[oasis_helper] theorem resultFrom_cons (step : Nat) (readAcc writeAcc : List GuestRange) (total : Nat)
    (d : SplitDesc) (ds : List SplitDesc) :
    resultFrom step readAcc writeAcc total (d :: ds) =
      resultFrom (step + 1)
        (if (!d.isWrite && decide (d.len.toNat > 0)) = true then readAcc ++ [d.toRange] else readAcc)
        (if (d.isWrite && decide (d.len.toNat > 0)) = true then writeAcc ++ [d.toRange] else writeAcc)
        (total + d.len.toNat) ds := by
  unfold resultFrom
  cases h1 : (!d.isWrite && decide (d.len.toNat > 0)) <;> cases h2 : (d.isWrite && decide (d.len.toNat > 0)) <;>
    simp [h1, h2, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- From the initial walker accumulators, `resultFrom` is `splitChainView`. -/
@[oasis_helper] theorem resultFrom_init (ds : List SplitDesc) : resultFrom 0 [] [] 0 ds = splitChainView ds := by
  simp [resultFrom, splitChainView]

@[oasis_helper] theorem ite_error_eq_ok {c : Prop} [Decidable c] {e : ChainErr}
    {x : Except ChainErr ValidatedChain} {v : ValidatedChain} :
    ((if c then Except.error e else x) = Except.ok v) ↔ (¬ c ∧ x = Except.ok v) := by
  by_cases h : c <;> simp [h]

/-- One step of the walker, with its checks stated declaratively. -/
@[oasis_helper] theorem walk_succ_ok_iff (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle) (n step idx : Nat) (sw : Bool) (ra wa : List GuestRange) (tot : Nat)
    (chain : ValidatedChain) :
    walkSplitChain pol cfg ram rd (n + 1) step idx sw ra wa tot = .ok chain ↔
    idx < cfg.size ∧ ∃ d, rd step idx = some d ∧ SplitDescLocalOk ram d ∧
      ¬ (sw = true ∧ LaterRead pol d) ∧ tot + d.len.toNat ≤ U32_MOD ∧
      (if d.hasNext = true then
        walkSplitChain pol cfg ram rd n (step + 1) d.next.toNat (sw || earlierWriteBool pol d)
          (if (!d.isWrite && decide (d.len.toNat > 0)) = true then ra ++ [d.toRange] else ra)
          (if (d.isWrite && decide (d.len.toNat > 0)) = true then wa ++ [d.toRange] else wa)
          (tot + d.len.toNat) = .ok chain
      else
        chain = resultFrom (step + 1)
          (if (!d.isWrite && decide (d.len.toNat > 0)) = true then ra ++ [d.toRange] else ra)
          (if (d.isWrite && decide (d.len.toNat > 0)) = true then wa ++ [d.toRange] else wa)
          (tot + d.len.toNat) []) := by
  rw [walkSplitChain.eq_2]
  by_cases hidx : idx < cfg.size
  · have hge : ¬ (idx ≥ cfg.size) := by omega
    rw [ite_eq_right hge]
    cases hrd : rd step idx with
    | none => simp
    | some d =>
      simp only [hidx, true_and, Option.some.injEq, exists_eq_left', ite_error_eq_ok]
      have hflags : (¬ (d.isIndirect && !cfg.features.indirectDesc) = true ∧ ¬ d.isIndirect = true) ↔
          d.isIndirect = false := by
        cases d.isIndirect <;> cases cfg.features.indirectDesc <;> simp
      have hrw : ¬ (sw && !d.isWrite &&
            (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = true ↔
          ¬ (sw = true ∧ LaterRead pol d) := by
        unfold LaterRead
        cases sw <;> cases d.isWrite <;> cases pol.zeroLenReadAfterWriteIsViolation <;> simp
      have hseg : ¬ (decide (d.len.toNat > 0) && !ram.validRange d.toRange) = true ↔
          (d.len.toNat > 0 → ram.Covers d.toRange) := by
        rw [← RamLayout.validRange_iff]
        cases ram.validRange d.toRange <;> simp
      unfold SplitDescLocalOk
      rw [resultFrom_nil]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6⟩
        have hf2 := hflags.mp ⟨h1, h2⟩
        refine ⟨⟨hf2, hseg.mp h5⟩, hrw.mp h3, by omega, ?_⟩
        split at h6
        · rename_i hn
          rw [ite_eq_left hn]
          exact h6
        · rename_i hn
          rw [ite_eq_right hn]
          cases h6
          rfl
      · rintro ⟨⟨hf2, hcov⟩, h3, h4, h6⟩
        have ⟨h1, h2⟩ := hflags.mpr hf2
        refine ⟨h1, h2, hrw.mpr h3, by omega, hseg.mpr hcov, ?_⟩
        split at h6
        · rename_i hn
          rw [ite_eq_left hn]
          exact h6
        · rename_i hn
          rw [ite_eq_right hn, h6]
  · have hge : idx ≥ cfg.size := by omega
    rw [ite_eq_left hge]
    simp [hidx]

/-- The walker from an arbitrary state, characterized by the remaining suffix `tr` of the chain. -/
@[oasis_helper] theorem walk_ok_iff (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle) :
    ∀ (fuel step idx : Nat) (sw : Bool) (ra wa : List GuestRange) (tot : Nat)
      (chain : ValidatedChain),
    walkSplitChain pol cfg ram rd fuel step idx sw ra wa tot = .ok chain ↔
    ∃ tr, Links cfg rd step idx tr ∧ tr.length ≤ fuel ∧ AccFrom pol ram sw tot (tr.map Prod.snd) ∧
      chain = resultFrom step ra wa tot (tr.map Prod.snd) := by
  intro fuel
  induction fuel with
  | zero =>
    intro step idx sw ra wa tot chain
    rw [walkSplitChain.eq_1]
    constructor
    · intro h
      cases h
    · rintro ⟨tr, hl, hlen, -, -⟩
      cases tr with
      | nil => exact hl.elim
      | cons p rest => simp at hlen
  | succ n ih =>
    intro step idx sw ra wa tot chain
    rw [walk_succ_ok_iff]
    constructor
    · rintro ⟨hidx, d, hrd, hloc, hrw, htot, hrest⟩
      by_cases hn : d.hasNext = true
      · rw [ite_eq_left hn, ih] at hrest
        obtain ⟨tr, hl, hlen, hacc, rfl⟩ := hrest
        refine ⟨(idx, d) :: tr, ⟨rfl, hidx, hrd, Or.inr ⟨hn, hl⟩⟩, by simp; omega, ?_, ?_⟩
        · simp only [List.map_cons]
          exact accFrom_cons.mpr ⟨hloc, hrw, hacc⟩
        · simp only [List.map_cons]
          rw [resultFrom_cons]
      · rw [ite_eq_right hn] at hrest
        subst hrest
        refine ⟨[(idx, d)], ⟨rfl, hidx, hrd, Or.inl ⟨rfl, by simpa using hn⟩⟩, by simp, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil]
          exact accFrom_cons.mpr ⟨hloc, hrw, accFrom_nil.mpr htot⟩
        · simp only [List.map_cons, List.map_nil]
          rw [resultFrom_cons]
    · rintro ⟨tr, hl, hlen, hacc, rfl⟩
      cases tr with
      | nil => exact hl.elim
      | cons p rest =>
        obtain ⟨i, d⟩ := p
        obtain ⟨hp1, hidx, hrd, hnext⟩ := hl
        simp only at hp1 hrd hnext
        subst hp1
        simp only [List.map_cons] at hacc ⊢
        obtain ⟨hloc, hrw, hacc'⟩ := accFrom_cons.mp hacc
        refine ⟨hidx, d, hrd, hloc, hrw, ?_, ?_⟩
        · have := hacc'.2.2.2
          omega
        · rw [resultFrom_cons]
          rcases hnext with ⟨rfl, hn⟩ | ⟨hn, hl'⟩
          · rw [ite_eq_right (by simp [hn])]
            rfl
          · rw [ite_eq_left hn, ih]
            simp only [List.length_cons] at hlen
            exact ⟨rest, hl', by omega, hacc', rfl⟩

/-- `chainSpec` in terms of the structural trace. -/
@[oasis_helper] theorem chainSpec_ok_iff_links (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle) (head : Nat) (chain : ValidatedChain) :
    chainSpec pol cfg ram rd head = .ok chain ↔
      ∃ tr, Links cfg rd 0 head tr ∧ tr.length ≤ cfg.size ∧
        SplitChainAccepted pol ram (tr.map Prod.snd) ∧
        chain = splitChainView (tr.map Prod.snd) := by
  unfold chainSpec
  rw [walk_ok_iff]
  simp only [accFrom_init_iff, resultFrom_init]

/-- `Links` implies the index form of a trace (every condition of `SplitChainTrace` but the
    length bound), with the first entry fetched at step `step`. -/
@[oasis_helper] theorem links_to_index (cfg : VqConfig) (rd : SplitDescOracle) :
    ∀ (tr : List (Nat × SplitDesc)) (step idx : Nat), Links cfg rd step idx tr →
      tr.head?.map Prod.fst = some idx ∧ (∀ p ∈ tr, p.1 < cfg.size) ∧
      (∀ (k : Nat) (h : k < tr.length), rd (step + k) tr[k].1 = some tr[k].2) ∧
      (∀ (k : Nat) (h : k + 1 < tr.length), tr[k].2.hasNext = true ∧ tr[k].2.next.toNat = tr[k+1].1) ∧
      tr.getLast?.map (fun p => p.2.hasNext) = some false := by
  intro tr
  induction tr with
  | nil =>
    intro step idx h
    exact h.elim
  | cons p rest ih =>
    intro step idx h
    obtain ⟨hp, hidx, hrd, hnext⟩ := h
    rcases hnext with ⟨rfl, hn⟩ | ⟨hn, hl⟩
    · refine ⟨by simp [hp], by simp [hp, hidx], ?_, ?_, by simp [hn]⟩
      · intro k hk
        have hk0 : k = 0 := by simp at hk; omega
        subst hk0
        simpa [hp] using hrd
      · intro k hk
        simp at hk
    · obtain ⟨hhead, hin, hfetch, hlink, hlast⟩ := ih (step + 1) p.2.next.toNat hl
      cases rest with
      | nil => exact hl.elim
      | cons q rest' =>
        simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
        refine ⟨by simp [hp], ?_, ?_, ?_, ?_⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr
          · rw [hp]
            exact hidx
          · exact hin r hr
        · intro k hk
          cases k with
          | zero => simpa [hp] using hrd
          | succ k =>
            have := hfetch k (by simp at hk ⊢; omega)
            simp only [List.getElem_cons_succ]
            rw [show step + (k + 1) = step + 1 + k by omega]
            exact this
        · intro k hk
          cases k with
          | zero =>
            simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            exact ⟨hn, hhead.symm⟩
          | succ k =>
            have := hlink k (by simp at hk ⊢; omega)
            simpa only [List.getElem_cons_succ] using this
        · rw [List.getLast?_cons_cons]
          exact hlast

/-- Converse of `links_to_index`. -/
@[oasis_helper] theorem index_to_links (cfg : VqConfig) (rd : SplitDescOracle) :
    ∀ (tr : List (Nat × SplitDesc)) (step idx : Nat),
      tr.head?.map Prod.fst = some idx → (∀ p ∈ tr, p.1 < cfg.size) →
      (∀ (k : Nat) (h : k < tr.length), rd (step + k) tr[k].1 = some tr[k].2) →
      (∀ (k : Nat) (h : k + 1 < tr.length), tr[k].2.hasNext = true ∧ tr[k].2.next.toNat = tr[k+1].1) →
      tr.getLast?.map (fun p => p.2.hasNext) = some false → Links cfg rd step idx tr := by
  intro tr
  induction tr with
  | nil =>
    intro step idx hhead
    simp at hhead
  | cons p rest ih =>
    intro step idx hhead hin hfetch hlink hlast
    simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hhead
    have hidx : idx < cfg.size := hhead ▸ hin p List.mem_cons_self
    have hrd : rd step idx = some p.2 := by
      have := hfetch 0 (by simp)
      simpa [hhead] using this
    refine ⟨hhead, hidx, hrd, ?_⟩
    cases rest with
    | nil =>
      left
      exact ⟨rfl, by simpa using hlast⟩
    | cons q rest' =>
      right
      have h0 := hlink 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at h0
      refine ⟨h0.1, ih (step + 1) p.2.next.toNat ?_ ?_ ?_ ?_ ?_⟩
      · simp [h0.2]
      · intro r hr
        exact hin r (List.mem_cons_of_mem _ hr)
      · intro k hk
        have := hfetch (k + 1) (by simp at hk ⊢; omega)
        simp only [List.getElem_cons_succ] at this
        rw [show step + 1 + k = step + (k + 1) by omega]
        exact this
      · intro k hk
        have := hlink (k + 1) (by simp at hk ⊢; omega)
        simpa only [List.getElem_cons_succ] using this
      · rw [List.getLast?_cons_cons] at hlast
        exact hlast

/-- `SplitChainTrace` is `Links` from step 0 plus the Queue Size bound. -/
@[oasis_helper] theorem trace_iff_links {cfg : VqConfig} {rd : SplitDescOracle} {head : Nat}
    {tr : List (Nat × SplitDesc)} :
    SplitChainTrace cfg rd head tr ↔ Links cfg rd 0 head tr ∧ tr.length ≤ cfg.size := by
  constructor
  · intro h
    exact ⟨index_to_links cfg rd tr 0 head h.head_eq h.inBounds
      (fun k hk => by simpa using h.fetched k hk) h.linked h.last, h.length_le⟩
  · rintro ⟨hl, hlen⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := links_to_index cfg rd tr 0 head hl
    exact ⟨h1, h2, fun k hk => by simpa using h3 k hk, h4, h5, hlen⟩

/-- `Links` determines the trace: each entry is the value fetched at the index named by the
    previous entry, and NEXT decides whether the trace continues. -/
@[oasis_helper] theorem links_unique {cfg : VqConfig} {rd : SplitDescOracle} :
    ∀ (tr₁ tr₂ : List (Nat × SplitDesc)) (step idx : Nat),
      Links cfg rd step idx tr₁ → Links cfg rd step idx tr₂ → tr₁ = tr₂ := by
  intro tr₁
  induction tr₁ with
  | nil =>
    intro tr₂ step idx h₁
    exact h₁.elim
  | cons p r₁ ih =>
    intro tr₂ step idx h₁ h₂
    cases tr₂ with
    | nil => exact h₂.elim
    | cons q r₂ =>
      obtain ⟨hp, -, hrdp, hn₁⟩ := h₁
      obtain ⟨hq, -, hrdq, hn₂⟩ := h₂
      have h2 : p.2 = q.2 := Option.some.inj (hrdp.symm.trans hrdq)
      have hpq : p = q := Prod.ext (hp.trans hq.symm) h2
      subst hpq
      rcases hn₁ with ⟨rfl, hf⟩ | ⟨ht, hl₁⟩ <;> rcases hn₂ with ⟨rfl, hf'⟩ | ⟨ht', hl₂⟩
      · rfl
      · rw [hf] at ht'
        cases ht'
      · rw [hf'] at ht
        cases ht
      · rw [ih r₂ (step + 1) p.2.next.toNat hl₁ hl₂]

end SplitChainAux

/-! ## Exact characterization -/

/-- **Main theorem.** The split walker accepts exactly the chains described declaratively, and
    returns exactly their device view. Implies soundness (all bounds of `T1_split_chainSpec_sound`)
    and completeness for chains of any length (generalizing `T1_split_chainSpec_complete_single`). -/
@[model_check "split.desc.index_bounds_and_ram",
  model_check "split.desc.max_chain_len_queue_size",
  model_check "split.desc.total_len_and_no_loops",
  model_check "split.framing.writable_after_readable", oasis_helper]
theorem chainSpec_ok_iff (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle) (head : Nat) (chain : ValidatedChain) :
    chainSpec pol cfg ram rd head = .ok chain ↔
      ∃ tr, SplitChainTrace cfg rd head tr ∧ SplitChainAccepted pol ram (tr.map Prod.snd) ∧
        chain = splitChainView (tr.map Prod.snd) := by
  rw [SplitChainAux.chainSpec_ok_iff_links]
  constructor
  · rintro ⟨tr, hl, hlen, hacc, rfl⟩
    exact ⟨tr, SplitChainAux.trace_iff_links.mpr ⟨hl, hlen⟩, hacc, rfl⟩
  · rintro ⟨tr, htr, hacc, rfl⟩
    obtain ⟨hl, hlen⟩ := SplitChainAux.trace_iff_links.mp htr
    exact ⟨tr, hl, hlen, hacc, rfl⟩

/-- The chain is uniquely determined by the head index and the fetched descriptors. -/
@[oasis_helper] theorem _root_.LeanVirtio.SplitChainTrace.unique {cfg : VqConfig} {rd : SplitDescOracle} {head : Nat}
    {tr₁ tr₂ : List (Nat × SplitDesc)}
    (h₁ : SplitChainTrace cfg rd head tr₁) (h₂ : SplitChainTrace cfg rd head tr₂) : tr₁ = tr₂ :=
  SplitChainAux.links_unique tr₁ tr₂ 0 head (SplitChainAux.trace_iff_links.mp h₁).1
    (SplitChainAux.trace_iff_links.mp h₂).1

abbrev SplitChainTrace.unique := @LeanVirtio.SplitChainTrace.unique

/-! ## Corollaries -/

namespace SplitChainAux

/-- The verdict depends on the queue configuration only through the Queue Size. In particular,
    negotiating INDIRECT never makes a chain acceptable: indirect tables are outside the model, so
    only the error reported for an INDIRECT descriptor depends on the feature bit. -/
@[oasis_helper] theorem chainSpec_ok_iff_of_size_eq (pol : ChainPolicy) {cfg cfg' : VqConfig}
    (hsize : cfg.size = cfg'.size) (ram : RamLayout) (rd : SplitDescOracle) (head : Nat)
    (chain : ValidatedChain) :
    chainSpec pol cfg ram rd head = .ok chain ↔ chainSpec pol cfg' ram rd head = .ok chain := by
  have key : ∀ {c c' : VqConfig} (tr : List (Nat × SplitDesc)), c.size = c'.size →
      SplitChainTrace c rd head tr → SplitChainTrace c' rd head tr := by
    intro c c' tr hs h
    exact ⟨h.head_eq, fun p hp => hs ▸ h.inBounds p hp, h.fetched, h.linked, h.last,
      hs ▸ h.length_le⟩
  rw [chainSpec_ok_iff, chainSpec_ok_iff]
  constructor
  · rintro ⟨tr, htr, hacc, rfl⟩
    exact ⟨tr, key tr hsize htr, hacc, rfl⟩
  · rintro ⟨tr, htr, hacc, rfl⟩
    exact ⟨tr, key tr hsize.symm htr, hacc, rfl⟩

@[oasis_helper] theorem totalRangeBytes_cons (r : GuestRange) (rs : List GuestRange) :
    totalRangeBytes (r :: rs) = r.len + totalRangeBytes rs := rfl

/-- The total length splits into the bytes of the non-empty readable and writable buffers. -/
@[oasis_helper] theorem sum_len_eq (ds : List SplitDesc) :
    (ds.map (fun d => d.len.toNat)).sum =
      totalRangeBytes ((ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange) +
      totalRangeBytes ((ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    cases hw : d.isWrite <;> by_cases hl : d.len.toNat > 0 <;>
      simp [hw, hl, totalRangeBytes_cons, SplitDesc.toRange, ih] <;> omega

/-- §2.7.4.2 ordering as a list shape: cut the chain before its first effective device-writable
    descriptor (`EarlierWrite pol d`). -/
@[oasis_helper] theorem reads_then_writes_aux (pol : ChainPolicy) :
    ∀ (ds : List SplitDesc), ds.Pairwise (fun a b => ¬ ReadAfterWrite pol a b) →
      ∃ rs ws, ds = rs ++ ws ∧
        (∀ d ∈ rs, d.isWrite = false ∨ (d.len.toNat = 0 ∧ pol.zeroLenReadAfterWriteIsViolation = false)) ∧
        (∀ d ∈ ws, d.isWrite = true ∨ (d.len.toNat = 0 ∧ pol.zeroLenReadAfterWriteIsViolation = false))
  | [], _ => ⟨[], [], rfl, by simp, by simp⟩
  | d :: ds, h => by
    rw [List.pairwise_cons] at h
    by_cases hew : EarlierWrite pol d
    · refine ⟨[], d :: ds, rfl, by simp, ?_⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Or.inl hew.1
      · have hne := (not_readAfterWrite_iff.mp (h.1 e he)) hew
        unfold LaterRead at hne
        cases hw : e.isWrite
        · right
          cases hz : pol.zeroLenReadAfterWriteIsViolation
          · refine ⟨?_, rfl⟩
            by_cases hl : e.len.toNat > 0
            · exact absurd ⟨hw, Or.inr hl⟩ hne
            · omega
          · exact absurd ⟨hw, Or.inl hz⟩ hne
        · exact Or.inl rfl
    · obtain ⟨rs, ws, heq, hrs, hws⟩ := reads_then_writes_aux pol ds h.2
      refine ⟨d :: rs, ws, by rw [heq]; rfl, ?_, hws⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · unfold EarlierWrite at hew
        cases hw : e.isWrite
        · exact Or.inl rfl
        · right
          cases hz : pol.zeroLenReadAfterWriteIsViolation
          · refine ⟨?_, rfl⟩
            by_cases hl : e.len.toNat > 0
            · exact absurd ⟨hw, Or.inr hl⟩ hew
            · omega
          · exact absurd ⟨hw, Or.inl hz⟩ hew
      · exact hrs e he

/-- Pigeonhole: a duplicate-free list of naturals below `n` has at most `n` elements. -/
@[oasis_helper] theorem length_le_of_nodup : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) → l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (Nat.not_lt_zero x)
  | n + 1, l, hnd, h => by
    by_cases hn : n ∈ l
    · have h1 := List.length_erase_of_mem hn
      have h2 := length_le_of_nodup n (l.erase n) (hnd.erase n) (fun x hx => by
        rw [hnd.mem_erase_iff] at hx
        have := h x hx.2
        omega)
      omega
    · have h2 := length_le_of_nodup n l hnd (fun x hx => by
        have h1 := h x hx
        have h3 : x ≠ n := fun e => hn (e ▸ hx)
        omega)
      omega

/-- In a chain read from a static table, the entry `j` positions before the end cannot repeat an
    earlier table index: from a repeat, the chain would continue identically until the copy of the
    last entry, which has NEXT clear, appears at a position that must have NEXT set. -/
@[oasis_helper] theorem no_repeat {tr : List (Nat × SplitDesc)} {tbl : Nat → Option SplitDesc}
    (hfetch : ∀ (k : Nat) (h : k < tr.length), tbl tr[k].1 = some tr[k].2)
    (hlink : ∀ (k : Nat) (h : k + 1 < tr.length),
      tr[k].2.hasNext = true ∧ tr[k].2.next.toNat = tr[k+1].1)
    (hlast : tr.getLast?.map (fun p => p.2.hasNext) = some false) :
    ∀ (m i j : Nat) (hij : i < j) (hj : j < tr.length), tr.length = j + 1 + m →
      tr[i].1 ≠ tr[j].1 := by
  intro m
  induction m with
  | zero =>
    intro i j hij hj hm heq
    have h2 : tr[i].2 = tr[j].2 := by
      have a := hfetch i (by omega)
      have b := hfetch j hj
      rw [heq, b] at a
      exact (Option.some.inj a).symm
    have hlastj : tr[j].2.hasNext = false := by
      rw [List.getLast?_eq_getElem?] at hlast
      have hj' : tr.length - 1 = j := by omega
      rw [hj', List.getElem?_eq_getElem hj] at hlast
      simpa using hlast
    have := (hlink i (by omega)).1
    rw [h2, hlastj] at this
    exact Bool.false_ne_true this
  | succ m ih =>
    intro i j hij hj hm heq
    have h2 : tr[i].2 = tr[j].2 := by
      have a := hfetch i (by omega)
      have b := hfetch j hj
      rw [heq, b] at a
      exact (Option.some.inj a).symm
    have hi1 := (hlink i (by omega)).2
    have hj1 := (hlink j (by omega)).2
    exact ih (i + 1) (j + 1) (by omega) (by omega) (by omega) (by rw [← hi1, ← hj1, h2])

/-- Index form of `no_repeat`. -/
@[oasis_helper] theorem nodup_of_static {tr : List (Nat × SplitDesc)} {tbl : Nat → Option SplitDesc}
    (hfetch : ∀ (k : Nat) (h : k < tr.length), tbl tr[k].1 = some tr[k].2)
    (hlink : ∀ (k : Nat) (h : k + 1 < tr.length),
      tr[k].2.hasNext = true ∧ tr[k].2.next.toNat = tr[k+1].1)
    (hlast : tr.getLast?.map (fun p => p.2.hasNext) = some false) :
    (tr.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map]
  exact no_repeat hfetch hlink hlast (tr.length - 1 - j) i j hij hj (by omega)

end SplitChainAux

/-- The head index of an accepted chain is a valid table index (needed for `used.id`). -/
@[oasis_helper] theorem chainSpec_ok_head_lt {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : SplitDescOracle} {head : Nat} {chain : ValidatedChain}
    (h : chainSpec pol cfg ram rd head = .ok chain) : head < cfg.size := by
  obtain ⟨tr, hl, -, -, -⟩ := (SplitChainAux.chainSpec_ok_iff_links ..).mp h
  cases tr with
  | nil => exact hl.elim
  | cons p rest => exact hl.2.1

/-- Zero-length descriptors contribute nothing: the total length is exactly the number of bytes
    in the readable and writable buffers the device sees. -/
@[oasis_helper] theorem chainSpec_ok_totalBytes_eq {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : SplitDescOracle} {head : Nat} {chain : ValidatedChain}
    (h : chainSpec pol cfg ram rd head = .ok chain) :
    chain.totalBytes = totalRangeBytes chain.readable + totalRangeBytes chain.writable := by
  obtain ⟨tr, -, -, rfl⟩ := (chainSpec_ok_iff ..).mp h
  exact SplitChainAux.sum_len_eq _

/-- Pure link-following index projection along `rd` starting from `head` (no bounds, RAM,
    policy, or length checks). -/
def splitChainIndex (rd : SplitDescOracle) (head : Nat) (step : Nat) : Option Nat :=
  match step with
  | 0 => some head
  | k + 1 => do
    let idx ← splitChainIndex rd head k
    let d ← rd k idx
    if d.hasNext then some d.next.toNat else none

/-- Pure descriptor projection at step `step` along `rd` starting from `head`. -/
def splitChainDesc (rd : SplitDescOracle) (head step : Nat) : Option SplitDesc :=
  (splitChainIndex rd head step).bind (rd step)

private theorem splitChainIndex_eq_getElem {cfg : VqConfig} {rd : SplitDescOracle} {head : Nat}
    {tr : List (Nat × SplitDesc)} (htr : SplitChainTrace cfg rd head tr) :
    ∀ k (hk : k < tr.length), splitChainIndex rd head k = some tr[k].1 := by
  intro k
  induction k with
  | zero =>
    intro hk
    have hh := htr.head_eq
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hk] at hh
    simp only [Option.map_some, Option.some.injEq] at hh
    simp [splitChainIndex, hh]
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    have hfetch := htr.fetched k (by omega)
    have hlink := htr.linked k hk
    simp [splitChainIndex, hprev, hfetch, hlink.1, hlink.2]

private theorem splitChainIndex_none_of_ge {cfg : VqConfig} {rd : SplitDescOracle} {head : Nat}
    {tr : List (Nat × SplitDesc)} (htr : SplitChainTrace cfg rd head tr) :
    ∀ k, tr.length ≤ k → splitChainIndex rd head k = none := by
  have hlen : 0 < tr.length := by
    cases tr with
    | nil => have := htr.head_eq; simp at this
    | cons _ _ => simp
  have hbase : splitChainIndex rd head tr.length = none := by
    have hlast_idx : tr.length - 1 < tr.length := by omega
    rw [show tr.length = (tr.length - 1) + 1 by omega]
    have hprev := splitChainIndex_eq_getElem htr (tr.length - 1) hlast_idx
    have hfetch := htr.fetched (tr.length - 1) hlast_idx
    have hlast := htr.last
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hlast_idx] at hlast
    simp only [Option.map_some, Option.some.injEq] at hlast
    simp [splitChainIndex, hprev, hfetch, hlast]
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction m with
  | zero => simpa using hbase
  | succ m ih =>
    simp [splitChainIndex, ih]

private theorem splitChainIndex_eq_of_trace {cfg : VqConfig} {rd : SplitDescOracle} {head : Nat}
    {tr : List (Nat × SplitDesc)} (htr : SplitChainTrace cfg rd head tr)
    {k idx : Nat} (hidx : splitChainIndex rd head k = some idx) :
    ∃ hk : k < tr.length, idx = tr[k].1 := by
  rcases Nat.lt_or_ge k tr.length with hk | hge
  · exact ⟨hk, Option.some.inj (hidx.symm.trans (splitChainIndex_eq_getElem htr k hk))⟩
  · have hn := splitChainIndex_none_of_ge htr k hge
    rw [hn] at hidx
    cases hidx

/-- §2.7.5 (implied): every descriptor index traversed by an accepted Split chain is strictly
    less than `cfg.size`. -/
@[oasis "split.desc.index_bounds_and_ram" obligation]
theorem split_chainSpec_indices_in_bounds
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (head : Nat) (chain : ValidatedChain)
    (h_ok : chainSpec pol cfg ram rd head = .ok chain)
    (k idx : Nat) (hidx : splitChainIndex rd head k = some idx) :
    idx < cfg.size := by
  obtain ⟨tr, htr, -, -⟩ := (chainSpec_ok_iff pol cfg ram rd head chain).mp h_ok
  obtain ⟨hk, rfl⟩ := splitChainIndex_eq_of_trace htr hidx
  exact htr.inBounds tr[k] (List.getElem_mem hk)

/-- §2.7.4.2 (`split.framing.writable_after_readable`): in an accepted Split chain, no
    device-readable descriptor follows a device-writable descriptor (parameterized by `AMB-01`
    policy `pol`). -/
@[oasis "split.framing.writable_after_readable" obligation]
theorem split_chainSpec_writable_after_readable
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (head : Nat) (chain : ValidatedChain)
    (h_ok : chainSpec pol cfg ram rd head = .ok chain)
    (i j : Nat) (hij : i < j) (di dj : SplitDesc)
    (hdi : splitChainDesc rd head i = some di)
    (hdj : splitChainDesc rd head j = some dj) :
    ¬ ReadAfterWrite pol di dj := by
  obtain ⟨tr, htr, hacc, -⟩ := (chainSpec_ok_iff pol cfg ram rd head chain).mp h_ok
  unfold splitChainDesc at hdi hdj
  cases hi : splitChainIndex rd head i with
  | none => simp [hi] at hdi
  | some idxi =>
    cases hj : splitChainIndex rd head j with
    | none => simp [hj] at hdj
    | some idxj =>
      simp [hi] at hdi
      simp [hj] at hdj
      obtain ⟨hki, rfl⟩ := splitChainIndex_eq_of_trace htr hi
      obtain ⟨hkj, rfl⟩ := splitChainIndex_eq_of_trace htr hj
      have hfi := htr.fetched i hki
      have hfj := htr.fetched j hkj
      have hdei : tr[i].2 = di := Option.some.inj (hfi.symm.trans hdi)
      have hdej : tr[j].2 = dj := Option.some.inj (hfj.symm.trans hdj)
      have hpw := List.pairwise_iff_getElem.mp hacc.order i j
        (by simpa using hki) (by simpa using hkj) hij
      simpa [hdei, hdej] using hpw

/-- §2.7.4.2 as a list shape: an accepted chain is a block of device-readable descriptors followed
    by a block of device-writable descriptors; zero-length descriptors of the opposite polarity
    may appear only under the permissive AMB-01 reading. -/
@[oasis_helper] theorem chainSpec_ok_reads_then_writes {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : SplitDescOracle} {head : Nat} {chain : ValidatedChain}
    (h : chainSpec pol cfg ram rd head = .ok chain) :
    ∃ tr, SplitChainTrace cfg rd head tr ∧
      ∃ rs ws, tr.map Prod.snd = rs ++ ws ∧
        (∀ d ∈ rs, d.isWrite = false ∨
          (d.len.toNat = 0 ∧ pol.zeroLenReadAfterWriteIsViolation = false)) ∧
        (∀ d ∈ ws, d.isWrite = true ∨
          (d.len.toNat = 0 ∧ pol.zeroLenReadAfterWriteIsViolation = false)) := by
  obtain ⟨tr, htr, hacc, -⟩ := (chainSpec_ok_iff ..).mp h
  exact ⟨tr, htr, SplitChainAux.reads_then_writes_aux pol _ hacc.order⟩

/-- With a descriptor table that does not change during the walk, a chain never visits the same
    table entry twice (§2.7.5.2: "this implies that loops in the descriptor chain are forbidden!").
    Holds for any trace, accepted or not. -/
@[oasis "split.desc.total_len_and_no_loops" obligation]
theorem _root_.LeanVirtio.SplitChainTrace.nodup_of_static {cfg : VqConfig} {rd : SplitDescOracle} {head : Nat}
    {tr : List (Nat × SplitDesc)} (tbl : Nat → Option SplitDesc)
    (h_static : ∀ s i, rd s i = tbl i) (h : SplitChainTrace cfg rd head tr) :
    (tr.map Prod.fst).Nodup :=
  SplitChainAux.nodup_of_static (tbl := tbl)
    (fun k hk => by rw [← h_static k]; exact h.fetched k hk) h.linked h.last

abbrev SplitChainTrace.nodup_of_static := @LeanVirtio.SplitChainTrace.nodup_of_static

/-- Fuel adequacy: for a descriptor table that does not change during the walk, the Queue Size
    bound is implied by the link structure, so the walker's fuel (`cfg.size`) never rejects a chain
    that OASIS allows. The right-hand side has no length bound. -/
@[oasis_helper] theorem chainSpec_ok_iff_static (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (tbl : Nat → Option SplitDesc) (head : Nat) (chain : ValidatedChain) :
    chainSpec pol cfg ram (fun _ i => tbl i) head = .ok chain ↔
      ∃ tr : List (Nat × SplitDesc),
        tr.head?.map Prod.fst = some head ∧
        (∀ p ∈ tr, p.1 < cfg.size ∧ tbl p.1 = some p.2) ∧
        (∀ (k : Nat) (h : k + 1 < tr.length),
          tr[k].2.hasNext = true ∧ tr[k].2.next.toNat = tr[k+1].1) ∧
        tr.getLast?.map (fun p => p.2.hasNext) = some false ∧
        SplitChainAccepted pol ram (tr.map Prod.snd) ∧
        chain = splitChainView (tr.map Prod.snd) := by
  rw [chainSpec_ok_iff]
  constructor
  · rintro ⟨tr, htr, hacc, rfl⟩
    refine ⟨tr, htr.head_eq, fun p hp => ⟨htr.inBounds p hp, ?_⟩, htr.linked, htr.last, hacc, rfl⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    exact htr.fetched k hk
  · rintro ⟨tr, hhead, hin, hlink, hlast, hacc, rfl⟩
    have hfetch : ∀ (k : Nat) (h : k < tr.length), tbl tr[k].1 = some tr[k].2 :=
      fun k hk => (hin _ (List.getElem_mem hk)).2
    have hnd := SplitChainAux.nodup_of_static hfetch hlink hlast
    have hlen : tr.length ≤ cfg.size := by
      have := SplitChainAux.length_le_of_nodup cfg.size (tr.map Prod.fst) hnd (fun x hx => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        exact (hin p hp).1)
      simpa using this
    exact ⟨tr, ⟨hhead, fun p hp => (hin p hp).1, hfetch, hlink, hlast, hlen⟩, hacc, rfl⟩

/-- Single fetch: the verdict on an accepted chain depends only on the entries the walker fetched.
    Any oracle that returns the same values at the visited `(step, index)` pairs gives the same
    result, whatever it returns elsewhere (e.g. after a concurrent guest write). -/
@[oasis_helper] theorem chainSpec_ok_congr {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd rd' : SplitDescOracle} {head : Nat} {chain : ValidatedChain}
    (h : chainSpec pol cfg ram rd head = .ok chain)
    {tr : List (Nat × SplitDesc)} (htr : SplitChainTrace cfg rd head tr)
    (hagree : ∀ (k : Nat) (hk : k < tr.length), rd' k tr[k].1 = rd k tr[k].1) :
    chainSpec pol cfg ram rd' head = .ok chain := by
  obtain ⟨tr₀, htr₀, hacc, rfl⟩ := (chainSpec_ok_iff ..).mp h
  have heq : tr₀ = tr := htr₀.unique htr
  rw [heq] at hacc ⊢
  have htr' : SplitChainTrace cfg rd' head tr :=
    ⟨htr.head_eq, htr.inBounds, fun k hk => (hagree k hk).trans (htr.fetched k hk), htr.linked,
      htr.last, htr.length_le⟩
  exact (chainSpec_ok_iff ..).mpr ⟨tr, htr', hacc, rfl⟩

/-! ## Exact policy gaps -/

/-- Exactly what the strict AMB-01 reading rejects beyond the permissive one: any device-readable
    descriptor (even zero-length) after a device-writable one. -/
@[oasis_helper] theorem chainSpec_strict_ok_iff (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (head : Nat) (chain : ValidatedChain) :
    chainSpec (.oasis true) cfg ram rd head = .ok chain ↔
      chainSpec (.oasis false) cfg ram rd head = .ok chain ∧
      ∃ tr, SplitChainTrace cfg rd head tr ∧
        (tr.map Prod.snd).Pairwise (fun a b => ¬ (a.isWrite = true ∧ b.isWrite = false)) := by
  constructor
  · intro h
    refine ⟨walkSplitChain_stricter ChainPolicy.strict_amb01_stricter _ _ _ _ _ _ _ _ _ _ _ h, ?_⟩
    obtain ⟨tr, htr, hacc, -⟩ := (chainSpec_ok_iff ..).mp h
    exact ⟨tr, htr, hacc.order.imp (fun hab ⟨ha, hb⟩ => hab ⟨ha, Or.inl rfl, hb, Or.inl rfl⟩)⟩
  · rintro ⟨h, tr, htr, hord⟩
    obtain ⟨tr₀, htr₀, hacc, rfl⟩ := (chainSpec_ok_iff ..).mp h
    have heq : tr₀ = tr := htr₀.unique htr
    rw [heq] at hacc ⊢
    exact (chainSpec_ok_iff ..).mpr ⟨tr, htr, ⟨hacc.local_ok,
      hord.imp (fun hab hraw => hab ⟨hraw.1, hraw.2.2.1⟩), hacc.total⟩, rfl⟩

/-! ## Used ring (§2.7.8) -/

/-- For an accepted chain, a used element for its head can be built exactly when the reported
    length is at most the writable capacity and fits `le32 len`. -/
@[oasis_helper] theorem chainSpec_ok_usedElem_isSome_iff {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : SplitDescOracle} {head : Nat} {chain : ValidatedChain}
    (h : chainSpec pol cfg ram rd head = .ok chain) (hsz : cfg.size ≤ MAX_QUEUE_SIZE) (b : Nat) :
    (mkUsedElem head b (totalRangeBytes chain.writable)).isSome = true ↔
      b ≤ totalRangeBytes chain.writable ∧ b < U32_MOD := by
  have hhead := chainSpec_ok_head_lt h
  have hq : head < MAX_QUEUE_SIZE := by omega
  unfold mkUsedElem
  by_cases hc : b ≤ totalRangeBytes chain.writable ∧ b < U32_MOD
  · simp [hq, hc.1, hc.2]
  · simp only [hc, iff_false]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      exact absurd ⟨hcond.1.2, hcond.2⟩ hc
    · simp

/-- Whenever the written byte count fits `le32 len` (`b < U32_MOD`) and stays within the writable
    capacity (`b ≤ totalRangeBytes chain.writable`), it can be reported in the used ring. -/
@[oasis_helper] theorem chainSpec_ok_usedElem_reportable {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : SplitDescOracle} {head : Nat} {chain : ValidatedChain}
    (h : chainSpec pol cfg ram rd head = .ok chain) (hsz : cfg.size ≤ MAX_QUEUE_SIZE)
    (b : Nat) (hb : b ≤ totalRangeBytes chain.writable) (hb_u32 : b < U32_MOD) :
    ∃ e, mkUsedElem head b (totalRangeBytes chain.writable) = some e ∧
      e.id.toNat = head ∧ e.len.toNat = b := by
  have hsome := (chainSpec_ok_usedElem_isSome_iff h hsz b).mpr ⟨hb, hb_u32⟩
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hsome
  obtain ⟨-, -, -, hid, hlen⟩ := T4_mkUsedElem_bounds_exact _ _ _ e he
  exact ⟨e, he, hid, hlen⟩

namespace SplitChainAux

/-- Two device-writable descriptors of 2^31 bytes each: 2^32 writable bytes in total. -/
def fullWriteOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x1_0000_0000, len := 0x8000_0000,
                   flags := VIRTQ_DESC_F_NEXT ||| VIRTQ_DESC_F_WRITE, next := 1 }
  | 1, 1 => some { addr := 0x1_8000_0000, len := 0x8000_0000,
                   flags := VIRTQ_DESC_F_WRITE, next := 0 }
  | _, _ => none

/-- 8 GiB of guest RAM in two back-to-back ranges, covering both buffers of `fullWriteOracle`. -/
def fullWriteRam : RamLayout :=
  { ranges := [⟨0x0, 0x1_8000_0000⟩, ⟨0x1_8000_0000, 0x8000_0000⟩] }

/-- Any queue with more than two entries works. -/
def fullWriteCfg : VqConfig :=
  { size := 256, descAddr := 0x1000, driverAreaAddr := 0x3000, deviceAreaAddr := 0x4000 }

end SplitChainAux

/-- Under OASIS this fails: OASIS accepts a chain with 2^32 writable bytes, and a device that
    writes all of them cannot report that in `le32 len`. -/
@[oasis "split.desc.total_len_and_no_loops" ambiguity, oasis_helper]
theorem oasis_full_write_unreportable :
    ∃ (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle) (head : Nat) (chain : ValidatedChain),
      chainSpec (.oasis true) cfg ram rd head = .ok chain ∧
      totalRangeBytes chain.writable = U32_MOD ∧
      mkUsedElem head U32_MOD (totalRangeBytes chain.writable) = none :=
  ⟨SplitChainAux.fullWriteCfg, SplitChainAux.fullWriteRam, SplitChainAux.fullWriteOracle, 0,
    { readable := []
      writable := [⟨0x1_0000_0000, 0x8000_0000⟩, ⟨0x1_8000_0000, 0x8000_0000⟩]
      totalBytes := U32_MOD
      stepsVisited := 2 },
    rfl, rfl, rfl⟩

/-! ## Fuel Monotonicity, Order Preservation, Strengthened Soundness & AMB-01 Dichotomy -/

/-- Fuel monotonicity for `walkSplitChain`: once `walkSplitChain` succeeds with fuel `f₁`,
    increasing the fuel to any `f₂ ≥ f₁` leaves the returned `ValidatedChain` unchanged. -/
@[oasis_helper] theorem walkSplitChain_ok_fuel_mono
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout} {rd : SplitDescOracle}
    {f₁ f₂ : Nat} (hf : f₁ ≤ f₂)
    {step idx : Nat} {sw : Bool} {ra wa : List GuestRange} {tot : Nat}
    {chain : ValidatedChain}
    (h : walkSplitChain pol cfg ram rd f₁ step idx sw ra wa tot = .ok chain) :
    walkSplitChain pol cfg ram rd f₂ step idx sw ra wa tot = .ok chain := by
  obtain ⟨tr, hl, hlen, hacc, hres⟩ :=
    (SplitChainAux.walk_ok_iff pol cfg ram rd f₁ step idx sw ra wa tot chain).1 h
  exact (SplitChainAux.walk_ok_iff pol cfg ram rd f₂ step idx sw ra wa tot chain).2
    ⟨tr, hl, Nat.le_trans hlen hf, hacc, hres⟩

/-- Fuel irrelevance for `chainSpec`: if a chain is accepted with `chain.stepsVisited ≤ f`,
    any fuel `f` produces the exact same `ValidatedChain` as `chainSpec` (`fuel = cfg.size`). -/
@[oasis_helper] theorem chainSpec_fuel_irrelevant
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout} {rd : SplitDescOracle}
    {head : Nat} {chain : ValidatedChain}
    (h : chainSpec pol cfg ram rd head = .ok chain)
    {f : Nat} (hf : chain.stepsVisited ≤ f) :
    walkSplitChain pol cfg ram rd f 0 head false [] [] 0 = .ok chain := by
  obtain ⟨tr, hl, _, hacc, hres⟩ :=
    (SplitChainAux.walk_ok_iff pol cfg ram rd cfg.size 0 head false [] [] 0 chain).1 h
  have hsteps : tr.length ≤ f := by
    rw [SplitChainAux.resultFrom_init] at hres
    subst hres
    simpa [splitChainView] using hf
  exact (SplitChainAux.walk_ok_iff pol cfg ram rd f 0 head false [] [] 0 chain).2
    ⟨tr, hl, hsteps, hacc, hres⟩

/-- Any successful `walkSplitChain` from the initial state whose visited length is at most
    `cfg.size` is accepted by `chainSpec` (the converse of `chainSpec_fuel_irrelevant`). -/
@[oasis_helper] theorem chainSpec_of_walk
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout} {rd : SplitDescOracle}
    {f head : Nat} {chain : ValidatedChain}
    (h : walkSplitChain pol cfg ram rd f 0 head false [] [] 0 = .ok chain)
    (hsteps : chain.stepsVisited ≤ cfg.size) :
    chainSpec pol cfg ram rd head = .ok chain := by
  obtain ⟨tr, hl, _, hacc, hres⟩ :=
    (SplitChainAux.walk_ok_iff pol cfg ram rd f 0 head false [] [] 0 chain).1 h
  have hlen : tr.length ≤ cfg.size := by
    rw [SplitChainAux.resultFrom_init] at hres
    subst hres
    simpa [splitChainView] using hsteps
  exact (SplitChainAux.walk_ok_iff pol cfg ram rd cfg.size 0 head false [] [] 0 chain).2
    ⟨tr, hl, hlen, hacc, hres⟩

/-- Order-preserving partition lemma: for any accepted Split descriptor list, all positive-length
    readable descriptors precede all positive-length writable descriptors, so
    `readable ++ writable` preserves the exact scatter-gather order (§2.7.4.2). -/
@[oasis_helper] theorem T1_split_trace_regions_in_order
    {pol : ChainPolicy} {ram : RamLayout} {ds : List SplitDesc}
    (hacc : SplitChainAccepted pol ram ds) :
    (ds.filter (fun d => decide (d.len.toNat > 0))).map SplitDesc.toRange =
      (splitChainView ds).readable ++ (splitChainView ds).writable := by
  unfold splitChainView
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

/-- Under the strict AMB-01 reading (`pol.zeroLenReadAfterWriteIsViolation = true`), an accepted
    chain splits into a purely readable prefix (`isWrite = false`) followed by a purely writable
    suffix (`isWrite = true`), with no zero-length readable descriptors in the suffix (§2.7.4.2). -/
@[oasis_helper] theorem chainSpec_readable_then_writable_strict
    {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : SplitDescOracle} {head : Nat} {chain : ValidatedChain}
    (hpol : pol.zeroLenReadAfterWriteIsViolation = true)
    (h : chainSpec pol cfg ram rd head = .ok chain) :
    ∃ tr, SplitChainTrace cfg rd head tr ∧
      ∃ rs ws, tr.map Prod.snd = rs ++ ws ∧
        (∀ d ∈ rs, d.isWrite = false) ∧
        (∀ d ∈ ws, d.isWrite = true) := by
  obtain ⟨tr, htr, rs, ws, heq, hrs, hws⟩ := chainSpec_ok_reads_then_writes h
  refine ⟨tr, htr, rs, ws, heq, fun d hd => ?_, fun d hd => ?_⟩
  · rcases hrs d hd with hr | ⟨_, hfalse⟩
    · exact hr
    · rw [hpol] at hfalse; cases hfalse
  · rcases hws d hd with hw | ⟨_, hfalse⟩
    · exact hw
    · rw [hpol] at hfalse; cases hfalse

/-- High-level strengthened soundness theorem for `chainSpec` combining head bounds, byte
    conservation, buffer confinement, bounded steps, and positive region lengths. -/
@[oasis_helper] theorem T1_split_chainSpec_sound_strong
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (head : Nat) (chain : ValidatedChain)
    (h_ok : chainSpec pol cfg ram rd head = .ok chain) :
    head < cfg.size ∧
    chain.totalBytes = totalRangeBytes chain.readable + totalRangeBytes chain.writable ∧
    chain.totalBytes ≤ U32_MOD ∧
    1 ≤ chain.stepsVisited ∧ chain.stepsVisited ≤ cfg.size ∧
    chain.readable.length + chain.writable.length ≤ chain.stepsVisited ∧
    (∀ r ∈ chain.readable, ram.Covers r ∧ r.len > 0) ∧
    (∀ w ∈ chain.writable, ram.Covers w ∧ w.len > 0) := by
  have hbase := T1_split_chainSpec_sound pol cfg ram rd head chain h_ok
  have hhead := chainSpec_ok_head_lt h_ok
  have htot := chainSpec_ok_totalBytes_eq h_ok
  obtain ⟨tr, _, hacc, hview⟩ := (chainSpec_ok_iff pol cfg ram rd head chain).1 h_ok
  have hlen_sum : chain.readable.length + chain.writable.length ≤ chain.stepsVisited := by
    rw [hview]
    have hord_eq := congrArg List.length (T1_split_trace_regions_in_order hacc)
    simp only [List.length_map, List.length_append] at hord_eq
    simp only [splitChainView, List.length_map] at hord_eq ⊢
    have hfilt := List.length_filter_le (fun d : SplitDesc => decide (d.len.toNat > 0)) (tr.map Prod.snd)
    simp only [List.length_map] at hfilt
    omega
  exact ⟨hhead, htot, hbase.1, hbase.2.2.2.1, hbase.2.2.2.2, hlen_sum,
    fun r hr => ⟨RamLayout.validRange_sound (hbase.2.1 r hr).2, (hbase.2.1 r hr).1⟩,
    fun w hw => ⟨RamLayout.validRange_sound (hbase.2.2.1 w hw).2, (hbase.2.2.1 w hw).1⟩⟩

/-- Exact characterization of when the strict and permissive AMB-01 read-after-write checks differ:
    they differ on `(earlier, later)` if and only if `earlier` is writable, `later` is readable,
    and `earlier.len = 0 ∨ later.len = 0` (§2.7.4.2, AMB-01). -/
@[oasis "split.framing.writable_after_readable" ambiguity, oasis_helper]
theorem AMB_01_check_differs_iff (earlier later : SplitDesc) :
    (ReadAfterWrite (.oasis true) earlier later ↔ ¬ ReadAfterWrite (.oasis false) earlier later) ↔
      (earlier.isWrite = true ∧ later.isWrite = false ∧ (earlier.len.toNat = 0 ∨ later.len.toNat = 0)) := by
  unfold ReadAfterWrite ChainPolicy.oasis
  dsimp
  cases earlier.isWrite <;> cases later.isWrite <;> simp <;> omega

/-- **Scope of AMB-01.** For a driver that never submits zero-length descriptors, the strict and
    the permissive reading of §2.7.4.2 accept exactly the same chains with the same result: the
    ambiguity is observable only through zero-length descriptors. -/
@[oasis_helper] theorem AMB_01_irrelevant_without_zero_length (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle)
    (hrd : ∀ (s : StepIdx) (i : Nat) (d : SplitDesc), rd s i = some d → d.len.toNat > 0)
    (head : Nat) (chain : ValidatedChain) :
    chainSpec (.oasis true) cfg ram rd head = .ok chain ↔
      chainSpec (.oasis false) cfg ram rd head = .ok chain := by
  rw [chainSpec_strict_ok_iff]
  constructor
  · exact And.left
  · intro h
    refine ⟨h, ?_⟩
    obtain ⟨tr, htr, hacc, -⟩ := (chainSpec_ok_iff (.oasis false) cfg ram rd head chain).mp h
    refine ⟨tr, htr, ?_⟩
    have hmem_pos : ∀ d ∈ tr.map Prod.snd, d.len.toNat > 0 := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hd
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
      exact hrd k tr[k].1 tr[k].2 (htr.fetched k hk)
    exact List.Pairwise.imp_of_mem
      (fun {a b} ha hb hab ⟨ha_w, hbw⟩ =>
        hab ⟨ha_w, Or.inr (hmem_pos a ha), hbw, Or.inr (hmem_pos b hb)⟩) hacc.order

/-- **AMB-01 Universal Walker Theorem**:
    Whenever the permissive OASIS reading (`ChainPolicy.oasis false`) accepts a Split chain,
    either the strict OASIS reading (`ChainPolicy.oasis true`) accepts with the *exact same*
    `ValidatedChain`, or it rejects specifically with `.error (.WriteFollowedByRead idx)`. -/
@[oasis "split.framing.writable_after_readable" ambiguity, oasis_helper]
theorem AMB_01_split_walker_dichotomy
    (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle) (head : Nat)
    (chain : ValidatedChain)
    (h_ok : chainSpec (.oasis false) cfg ram rd head = .ok chain) :
    chainSpec (.oasis true) cfg ram rd head = .ok chain ∨
    ∃ idx, chainSpec (.oasis true) cfg ram rd head = .error (.WriteFollowedByRead idx) := by
  suffices hgen : ∀ fuel step idx sw_f sw_t rAcc wAcc tot,
      (sw_f = true → sw_t = true) →
      walkSplitChain (.oasis false) cfg ram rd fuel step idx sw_f rAcc wAcc tot = .ok chain →
      walkSplitChain (.oasis true) cfg ram rd fuel step idx sw_t rAcc wAcc tot = .ok chain ∨
      ∃ badIdx, walkSplitChain (.oasis true) cfg ram rd fuel step idx sw_t rAcc wAcc tot =
        .error (.WriteFollowedByRead badIdx) from
    hgen cfg.size 0 head false false [] [] 0 id h_ok
  intro fuel
  induction fuel with
  | zero =>
    intro step idx sw_f sw_t rAcc wAcc tot _ h
    simp [walkSplitChain] at h
  | succ fuel' ih =>
    intro step idx sw_f sw_t rAcc wAcc tot hsw h
    unfold walkSplitChain at h ⊢
    dsimp only [] at h ⊢
    by_cases hidx : idx ≥ cfg.size
    · simp [hidx] at h
    · simp only [hidx, ite_false] at h ⊢
      cases hrd : rd step idx with
      | none => simp [hrd] at h
      | some d =>
        simp only [hrd] at h ⊢
        by_cases hfl : (d.isIndirect && !cfg.features.indirectDesc) = true
        · simp [hfl] at h
        · simp only [hfl, Bool.false_eq_true, ite_false] at h ⊢
          by_cases hind : d.isIndirect = true
          · simp [hind] at h
          · simp only [hind, Bool.false_eq_true, ite_false] at h ⊢
            by_cases hrw_f : (sw_f && !d.isWrite &&
                ((ChainPolicy.oasis false).zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = true
            · simp [hrw_f] at h
            · simp only [hrw_f, Bool.false_eq_true, ite_false] at h
              by_cases hrw_t : (sw_t && !d.isWrite &&
                  ((ChainPolicy.oasis true).zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = true
              · simp [hrw_t]
              · simp only [hrw_t, Bool.false_eq_true, ite_false]
                by_cases htot : tot + d.len.toNat > U32_MOD
                · simp [htot] at h
                · simp only [htot, ite_false] at h ⊢
                  by_cases hseg : (decide (d.len.toNat > 0) && !ram.validRange d.toRange) = true
                  · simp [hseg] at h
                  · simp only [hseg, Bool.false_eq_true, ite_false] at h ⊢
                    by_cases hn : d.hasNext = true
                    · simp only [hn, ite_true] at h ⊢
                      apply ih _ _ _ _ _ _ _ ?_ h
                      intro hswf'
                      simp only [ChainPolicy.oasis, Bool.or_eq_true, Bool.and_eq_true,
                        Bool.false_or, true_or] at hswf' ⊢
                      exact hswf'.elim (fun h1 => Or.inl (hsw h1)) (fun h2 => Or.inr ⟨h2.1, trivial⟩)
                    · simp only [hn, Bool.false_eq_true, ite_false] at h ⊢
                      exact Or.inl h

end LeanVirtio.Strong
