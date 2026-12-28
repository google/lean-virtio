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
# Fast Interval Consumer Contracts & Pre-Transition Notification Obligations

Re-exports the `O(#intervals)` guest physical address interval containment evaluators
(`FastConsumerMemOp`, `consumerMemOpCheckFast`, `consumerAccessTraceCheckFast`) and
pre-transition 3-valued Split notification obligation (`SplitNotifyObligation3`,
`splitStatefulNotifyObligation`) from `Oracle.Virtqueue.FastEval`, and proves:
1. Exact equivalence to the locked `LeanVirtio.consumerAccessTraceCheck` and
   `LeanVirtio.ConsumerAccessTraceValid` in `LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean`.
2. Exact correspondence to `LeanVirtio.splitStatefulShouldNotify`,
   `LeanVirtio.splitUsedNotifyObligation`, and `LeanVirtio.stepSplitQueue`.
-/

module

public import LeanVirtio.Spec.Virtqueue
import all LeanVirtio.Spec.Virtqueue
public import LeanVirtio.Oracle.Virtqueue.FastEval
import all LeanVirtio.Oracle.Virtqueue.FastEval
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed

@[expose] public section

open LeanVirtio

namespace LeanVirtio.Oracle

/-! ## 1. `O(#intervals)` Interval Containment Soundness & Completeness -/

@[oasis_helper] theorem inRangeBool_eq_true_iff (r : GuestRange) (a : Nat) :
    inRangeBool r a = true ↔ a ∈ r.flat := by
  simp [inRangeBool, GuestRange.mem_flat_iff, GuestRange.containsAddr]

@[oasis_helper] theorem le_foldMaxEnd (init : Nat) (rs : List GuestRange) :
    init ≤ foldMaxEnd init rs := by
  induction rs generalizing init with
  | nil => exact Nat.le_refl init
  | cons r rs ih =>
    exact Nat.le_trans (Nat.le_max_left init (r.addr + r.len)) (ih _)

@[oasis_helper] theorem mem_le_foldMaxEnd (init : Nat) (rs : List GuestRange) {r : GuestRange}
    (hr : r ∈ rs) : r.addr + r.len ≤ foldMaxEnd init rs := by
  induction rs generalizing init with
  | nil => cases hr
  | cons x xs ih =>
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hmem
    · exact Nat.le_trans (Nat.le_max_right init (r.addr + r.len)) (le_foldMaxEnd _ xs)
    · exact ih _ hmem

@[oasis_helper] theorem foldMaxEnd_attainedAux (best : GuestRange) (cs : List GuestRange) :
    ∃ r, (r = best ∨ r ∈ cs) ∧ r.addr + r.len = foldMaxEnd (best.addr + best.len) cs := by
  induction cs generalizing best with
  | nil => exact ⟨best, Or.inl rfl, rfl⟩
  | cons x xs ih =>
    by_cases hle : best.addr + best.len ≤ x.addr + x.len
    · have hmax : max (best.addr + best.len) (x.addr + x.len) = x.addr + x.len :=
        Nat.max_eq_right hle
      simp only [foldMaxEnd, hmax]
      obtain ⟨r, hr, heq⟩ := ih x
      refine ⟨r, ?_, heq⟩
      rcases hr with rfl | hmem
      · exact Or.inr List.mem_cons_self
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
    · have hmax : max (best.addr + best.len) (x.addr + x.len) = best.addr + best.len :=
        Nat.max_eq_left (by omega)
      simp only [foldMaxEnd, hmax]
      obtain ⟨r, hr, heq⟩ := ih best
      refine ⟨r, ?_, heq⟩
      rcases hr with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons_of_mem _ hmem)

@[oasis_helper] theorem filter_length_add_not {α : Type} (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    cases hp : p x <;> simp [List.filter, hp] <;> omega

@[oasis_helper] theorem intervalCoveredByFuel_sound :
    ∀ (fuel : Nat) (allowed : List GuestRange) (cur stop : Nat),
      intervalCoveredByFuel fuel allowed cur stop = true →
      ∀ a, cur ≤ a → a < stop → a ∈ flatRanges allowed := by
  intro fuel
  induction fuel with
  | zero =>
    intro allowed cur stop h a hlo hhi
    simp [intervalCoveredByFuel] at h
    omega
  | succ fuel ih =>
    intro allowed cur stop h a hlo hhi
    unfold intervalCoveredByFuel at h
    split at h
    · omega
    · split at h
      · simp at h
      · rename_i c cs hcov
        obtain ⟨rStar, hrStarOr, hrStarEnd⟩ := foldMaxEnd_attainedAux c cs
        have hrStarInCov : rStar ∈ allowed.filter (fun r => inRangeBool r cur) := by
          rw [hcov]
          rcases hrStarOr with rfl | hmem
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ hmem
        have ⟨hrStarAllowed, hrStarCur⟩ := List.mem_filter.mp hrStarInCov
        have hrStarFlat : cur ∈ rStar.flat := (inRangeBool_eq_true_iff rStar cur).mp hrStarCur
        rw [GuestRange.mem_flat_iff] at hrStarFlat
        unfold GuestRange.containsAddr at hrStarFlat
        let next := foldMaxEnd (c.addr + c.len) cs
        by_cases haNext : a < next
        · rw [mem_flatRanges_iff]
          refine ⟨rStar, hrStarAllowed, ?_⟩
          rw [GuestRange.mem_flat_iff]
          unfold GuestRange.containsAddr
          have hEndEq : rStar.addr + rStar.len = next := hrStarEnd
          omega
        · have haRem := ih (allowed.filter (fun r => !inRangeBool r cur)) next stop h a (by omega) hhi
          rw [mem_flatRanges_iff] at haRem ⊢
          obtain ⟨rRem, hrRemMem, haInRem⟩ := haRem
          exact ⟨rRem, (List.mem_filter.mp hrRemMem).1, haInRem⟩

@[oasis_helper] theorem intervalCoveredByFuel_complete :
    ∀ (fuel : Nat) (allowed : List GuestRange) (cur stop : Nat),
      allowed.length ≤ fuel →
      (∀ a, cur ≤ a → a < stop → a ∈ flatRanges allowed) →
      intervalCoveredByFuel fuel allowed cur stop = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro allowed cur stop hlen hcov
    have hnil : allowed = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    simp only [intervalCoveredByFuel, decide_eq_true_eq]
    refine Nat.le_of_not_lt fun hgt => ?_
    have hcur : cur ∈ flatRanges [] := hcov cur (Nat.le_refl cur) (by omega)
    simp [flatRanges] at hcur
  | succ fuel ih =>
    intro allowed cur stop hlen hcov
    unfold intervalCoveredByFuel
    split
    · rfl
    · rename_i hnotle
      have hcurIn : cur ∈ flatRanges allowed := hcov cur (Nat.le_refl cur) (by omega)
      rw [mem_flatRanges_iff] at hcurIn
      obtain ⟨r0, hr0Allowed, hr0Flat⟩ := hcurIn
      have hr0Bool : inRangeBool r0 cur = true := (inRangeBool_eq_true_iff r0 cur).mpr hr0Flat
      have hr0Cov : r0 ∈ allowed.filter (fun r => inRangeBool r cur) :=
        List.mem_filter.mpr ⟨hr0Allowed, hr0Bool⟩
      cases hfilt : allowed.filter (fun r => inRangeBool r cur) with
      | nil =>
        rw [hfilt] at hr0Cov
        cases hr0Cov
      | cons c cs =>
        let next := foldMaxEnd (c.addr + c.len) cs
        let rem := allowed.filter (fun r => !inRangeBool r cur)
        have hpart := filter_length_add_not (fun r => inRangeBool r cur) allowed
        rw [hfilt] at hpart
        simp only [List.length_cons] at hpart
        have hremLen : rem.length ≤ fuel := by dsimp only [rem]; omega
        have hcInFilt : c ∈ allowed.filter (fun r => inRangeBool r cur) := by
          rw [hfilt]; exact List.mem_cons_self
        have hcBool : inRangeBool c cur = true := (List.mem_filter.mp hcInFilt).2
        have hcFlat : cur ∈ c.flat := (inRangeBool_eq_true_iff c cur).mp hcBool
        rw [GuestRange.mem_flat_iff] at hcFlat
        unfold GuestRange.containsAddr at hcFlat
        have hcLeNext : c.addr + c.len ≤ next := le_foldMaxEnd (c.addr + c.len) cs
        apply ih rem next stop hremLen
        intro a haLo haHi
        have haAllowed : a ∈ flatRanges allowed := hcov a (by omega) haHi
        rw [mem_flatRanges_iff] at haAllowed ⊢
        obtain ⟨r, hrAllowed, haFlat⟩ := haAllowed
        refine ⟨r, List.mem_filter.mpr ⟨hrAllowed, ?_⟩, haFlat⟩
        cases hp : inRangeBool r cur with
        | false => rfl
        | true =>
          exfalso
          have hrInCov : r ∈ c :: cs := by
            rw [← hfilt]
            exact List.mem_filter.mpr ⟨hrAllowed, hp⟩
          have hrEndLe : r.addr + r.len ≤ next := by
            simp only [List.mem_cons] at hrInCov
            rcases hrInCov with rfl | hmem
            · exact hcLeNext
            · exact mem_le_foldMaxEnd (c.addr + c.len) cs hmem
          rw [GuestRange.mem_flat_iff] at haFlat
          unfold GuestRange.containsAddr at haFlat
          omega

@[oasis_helper] theorem rangeContainedInFast_iff (allowed : List GuestRange) (sub : GuestRange) :
    rangeContainedInFast allowed sub = true ↔ ∀ a ∈ sub.flat, a ∈ flatRanges allowed := by
  unfold rangeContainedInFast
  constructor
  · intro h a ha
    rw [GuestRange.mem_flat_iff] at ha
    unfold GuestRange.containsAddr at ha
    exact intervalCoveredByFuel_sound allowed.length allowed sub.addr (sub.addr + sub.len) h a ha.1 ha.2
  · intro h
    apply intervalCoveredByFuel_complete allowed.length allowed sub.addr (sub.addr + sub.len) (Nat.le_refl _)
    intro a hlo hhi
    apply h a
    rw [GuestRange.mem_flat_iff]
    exact ⟨hlo, hhi⟩

@[oasis_helper] theorem rangeContainedInFast_eq_flat_all (allowed : List GuestRange) (sub : GuestRange) :
    rangeContainedInFast allowed sub =
      sub.flat.all (fun a => (flatRanges allowed).contains a) := by
  apply Bool.eq_iff_iff.mpr
  rw [rangeContainedInFast_iff, List.all_eq_true]
  simp only [List.contains_iff_mem]

/-! ## 2. `FastConsumerMemOp` & `consumerAccessTraceCheckFast` Equivalence -/

namespace FastConsumerMemOp

@[simp, oasis_helper]
theorem ofConsumerMemOp_toConsumerMemOp (fillByte : UInt8) (op : FastConsumerMemOp) :
    ofConsumerMemOp (op.toConsumerMemOp fillByte) = op := by
  cases op <;> simp [ofConsumerMemOp, toConsumerMemOp]

end FastConsumerMemOp

/-- Exact operation-level equivalence between `consumerMemOpCheckFast` and locked `consumerMemOpCheck`
    for every `op : ConsumerMemOp`. -/
@[oasis_helper] theorem consumerMemOpCheckFast_ofConsumerMemOp_eq
    (readable writable : List GuestRange) (op : ConsumerMemOp) :
    consumerMemOpCheckFast readable writable (FastConsumerMemOp.ofConsumerMemOp op) =
      consumerMemOpCheck readable writable op := by
  cases op with
  | readRange r =>
    simp [FastConsumerMemOp.ofConsumerMemOp, consumerMemOpCheckFast, consumerMemOpCheck,
      rangeContainedInFast_eq_flat_all]
  | writeRange r payload =>
    simp [FastConsumerMemOp.ofConsumerMemOp, consumerMemOpCheckFast, consumerMemOpCheck,
      rangeContainedInFast_eq_flat_all]
  | discardRange r =>
    simp [FastConsumerMemOp.ofConsumerMemOp, consumerMemOpCheckFast, consumerMemOpCheck,
      rangeContainedInFast_eq_flat_all]

/-- Exact operation-level equivalence between `consumerMemOpCheckFast` and locked `consumerMemOpCheck`
    for every `fop : FastConsumerMemOp`. -/
@[oasis_helper] theorem consumerMemOpCheckFast_eq_consumerMemOpCheck
    (readable writable : List GuestRange) (fop : FastConsumerMemOp) (fillByte : UInt8 := 0) :
    consumerMemOpCheckFast readable writable fop =
      consumerMemOpCheck readable writable (fop.toConsumerMemOp fillByte) := by
  rw [← consumerMemOpCheckFast_ofConsumerMemOp_eq, FastConsumerMemOp.ofConsumerMemOp_toConsumerMemOp]

/-- Formal trace-level equivalence connecting `consumerAccessTraceCheckFast` on projected operations
    directly to the locked `consumerAccessTraceCheck` in `LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean`. -/
@[oasis_helper] theorem consumerAccessTraceCheckFast_ofConsumerMemOps_eq
    (readable writable : List GuestRange) (ops : List ConsumerMemOp) :
    consumerAccessTraceCheckFast readable writable (ops.map FastConsumerMemOp.ofConsumerMemOp) =
      consumerAccessTraceCheck readable writable ops := by
  induction ops with
  | nil => rfl
  | cons op rest ih =>
    unfold consumerAccessTraceCheckFast consumerAccessTraceCheck at ih ⊢
    simp only [List.map_cons, List.all_cons, consumerMemOpCheckFast_ofConsumerMemOp_eq, ih]

/-- Formal trace-level equivalence connecting `consumerAccessTraceCheckFast` on arbitrary
    `FastConsumerMemOp` traces directly to the locked `consumerAccessTraceCheck`. -/
@[oasis_helper] theorem consumerAccessTraceCheckFast_eq_consumerAccessTraceCheck
    (readable writable : List GuestRange) (fops : List FastConsumerMemOp) (fillByte : UInt8 := 0) :
    consumerAccessTraceCheckFast readable writable fops =
      consumerAccessTraceCheck readable writable (fops.map (FastConsumerMemOp.toConsumerMemOp fillByte)) := by
  induction fops with
  | nil => rfl
  | cons fop rest ih =>
    unfold consumerAccessTraceCheckFast consumerAccessTraceCheck at ih ⊢
    simp only [List.map_cons, List.all_cons,
      consumerMemOpCheckFast_eq_consumerMemOpCheck _ _ _ fillByte, ih]

/-- Bidirectional `iff` between `consumerAccessTraceCheckFast` and declarative
    `ConsumerAccessTraceValid` in `LeanVirtio/Spec/Virtqueue/Consumer/Contracts.lean`. -/
@[oasis_helper] theorem consumerAccessTraceCheckFast_iff_valid
    (readable writable : List GuestRange) (fops : List FastConsumerMemOp) (fillByte : UInt8 := 0) :
    consumerAccessTraceCheckFast readable writable fops = true ↔
      ConsumerAccessTraceValid readable writable (fops.map (FastConsumerMemOp.toConsumerMemOp fillByte)) := by
  rw [consumerAccessTraceCheckFast_eq_consumerAccessTraceCheck readable writable fops fillByte]
  unfold consumerAccessTraceCheck ConsumerAccessTraceValid
  rw [List.all_eq_true]
  constructor
  · intro h op hop
    cases op with
    | readRange r =>
      have hb := h (.readRange r) hop
      simpa [consumerMemOpCheck, ConsumerMemOpValid] using hb
    | writeRange r payload =>
      have hb := h (.writeRange r payload) hop
      simpa [consumerMemOpCheck, ConsumerMemOpValid] using hb
    | discardRange r =>
      have hb := h (.discardRange r) hop
      simpa [consumerMemOpCheck, ConsumerMemOpValid] using hb
  · intro h op hop
    cases op with
    | readRange r =>
      have hv := h (.readRange r) hop
      simpa [consumerMemOpCheck, ConsumerMemOpValid] using hv
    | writeRange r payload =>
      have hv := h (.writeRange r payload) hop
      simpa [consumerMemOpCheck, ConsumerMemOpValid] using hv
    | discardRange r =>
      have hv := h (.discardRange r) hop
      simpa [consumerMemOpCheck, ConsumerMemOpValid] using hv

/-! ## 3. Pre-Transition 3-Valued Split Notification Obligation Correspondence -/

/-- Exact correspondence between `.must` (`1`) and `splitStatefulShouldNotify = true`. -/
@[oasis_helper] theorem splitStatefulNotifyObligation_eq_must_iff
    (st : SplitDevState) (availFlags usedEvent : BitVec 16) :
    splitStatefulNotifyObligation st availFlags usedEvent = .must ↔
      splitStatefulShouldNotify st availFlags usedEvent = true := by
  unfold splitStatefulNotifyObligation splitStatefulShouldNotify
  cases st.completedSinceCheck == 0
  · cases (if st.cfg.features.eventIdx = true then
        decide (st.completedSinceCheck ≥ U16_MOD) ||
          virtqNeedEvent usedEvent st.nextUsed st.lastCheckedUsed
      else (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0) <;> simp
  · simp

/-- Boolean equality form of `splitStatefulNotifyObligation` correspondence to `splitStatefulShouldNotify`. -/
@[oasis_helper] theorem splitStatefulNotifyObligation_isMust_eq
    (st : SplitDevState) (availFlags usedEvent : BitVec 16) :
    (splitStatefulNotifyObligation st availFlags usedEvent == .must) =
      splitStatefulShouldNotify st availFlags usedEvent := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq]
  exact splitStatefulNotifyObligation_eq_must_iff st availFlags usedEvent

/-- Exact characterization of `.mustNot` (`2`): zero completions since the previous check. -/
@[oasis_helper] theorem splitStatefulNotifyObligation_eq_mustNot_iff
    (st : SplitDevState) (availFlags usedEvent : BitVec 16) :
    splitStatefulNotifyObligation st availFlags usedEvent = .mustNot ↔
      st.completedSinceCheck = 0 := by
  unfold splitStatefulNotifyObligation
  by_cases h : st.completedSinceCheck = 0
  · simp [h]
  · have hne : (st.completedSinceCheck == 0) = false := beq_false_of_ne h
    simp only [hne]
    cases splitStatefulShouldNotify st availFlags usedEvent <;> simp [h]

/-- Exact characterization of `.may` (`0`): positive completions under OASIS §2.7.7.2 `SHOULD NOT` suppression. -/
@[oasis_helper] theorem splitStatefulNotifyObligation_eq_may_iff
    (st : SplitDevState) (availFlags usedEvent : BitVec 16) :
    splitStatefulNotifyObligation st availFlags usedEvent = .may ↔
      (st.completedSinceCheck > 0 ∧ splitStatefulShouldNotify st availFlags usedEvent = false) := by
  unfold splitStatefulNotifyObligation
  by_cases h : st.completedSinceCheck = 0
  · simp [h]
  · have hpos : st.completedSinceCheck > 0 := Nat.pos_of_ne_zero h
    have hne : (st.completedSinceCheck == 0) = false := beq_false_of_ne h
    simp only [hne]
    cases splitStatefulShouldNotify st availFlags usedEvent <;> simp [hpos]

/-- Pre-state coupling to `stepSplitQueue` `.checkUsedNotify`:
    evaluating `splitStatefulNotifyObligation` on the pre-state `st` matches the `.notified sent`
    outcome of `stepSplitQueue`, whereas `stepSplitQueue` resets `st'.completedSinceCheck = 0` in the post-state. -/
@[oasis_helper] theorem splitStatefulNotifyObligation_stepSplitQueue_checkUsedNotify
    (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState) (availFlags usedEvent : BitVec 16)
    (hactive : st.needsReset = false)
    (hflags : ¬ (pol.checkDriverEventParams = true ∧ splitDevCheckAvailFlagsOk availFlags = false)) :
    stepSplitQueue pol ram st (.checkUsedNotify availFlags usedEvent) =
      ({ st with lastCheckedUsed := st.nextUsed, completedSinceCheck := 0 },
       .notified (splitStatefulNotifyObligation st availFlags usedEvent == .must)) := by
  rw [splitStatefulNotifyObligation_isMust_eq]
  unfold stepSplitQueue
  have hguard : (pol.checkDriverEventParams && !splitDevCheckAvailFlagsOk availFlags) = false := by
    cases hp : pol.checkDriverEventParams <;> cases hf : splitDevCheckAvailFlagsOk availFlags <;>
      simp_all
  simp [hactive, hguard]

/-- Single-window (`0 < completedSinceCheck < 2^16`) bridge to `splitUsedNotifyObligation` (§2.7.7.2). -/
@[oasis_helper] theorem splitStatefulNotifyObligation_single_window_correspondence
    (st : SplitDevState) (availFlags usedEvent : BitVec 16)
    (hpos : 0 < st.completedSinceCheck)
    (hlt : st.completedSinceCheck < U16_MOD) :
    (splitStatefulNotifyObligation st availFlags usedEvent = .must ↔
      splitUsedNotifyObligation st.cfg.features availFlags usedEvent st.nextUsed st.lastCheckedUsed = .mustNotify) ∧
    (splitStatefulNotifyObligation st availFlags usedEvent = .may ↔
      splitUsedNotifyObligation st.cfg.features availFlags usedEvent st.nextUsed st.lastCheckedUsed = .shouldNotNotify) := by
  have hne : (st.completedSinceCheck == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
  have hnotge : decide (st.completedSinceCheck ≥ U16_MOD) = false :=
    decide_eq_false (by omega)
  unfold splitStatefulNotifyObligation splitStatefulShouldNotify splitUsedNotifyObligation
  simp only [hne, hnotge, Bool.false_or]
  cases st.cfg.features.eventIdx with
  | true =>
    cases virtqNeedEvent usedEvent st.nextUsed st.lastCheckedUsed <;> simp
  | false =>
    cases (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0 <;> simp

/-- Multi-lap `2^16` wraparound guarantee: when `VIRTIO_F_EVENT_IDX` is negotiated and at least
    `U16_MOD` (`65536`) completions occurred since the previous check, `splitStatefulNotifyObligation`
    returns `.must` (`1`) unconditionally, even when `st.nextUsed = st.lastCheckedUsed`. -/
@[oasis_helper] theorem splitStatefulNotifyObligation_full_wrap_must
    (st : SplitDevState) (availFlags usedEvent : BitVec 16)
    (hei : st.cfg.features.eventIdx = true)
    (hwrap : st.completedSinceCheck ≥ U16_MOD) :
    splitStatefulNotifyObligation st availFlags usedEvent = .must := by
  have hpos : st.completedSinceCheck ≠ 0 := by unfold U16_MOD at hwrap; omega
  have hne : (st.completedSinceCheck == 0) = false := beq_false_of_ne hpos
  have hge : decide (st.completedSinceCheck ≥ U16_MOD) = true := decide_eq_true hwrap
  unfold splitStatefulNotifyObligation splitStatefulShouldNotify
  simp [hne, hei, hge]

/-! ## 4. Pre-Transition 3-Valued Packed Notification Obligation Correspondence (§2.8.10) -/

/-- Exact characterization of `.mayNotify` in `packedStatefulNotifyObligation`:
    positive completions under `.Reserved` (`0x3`) or unnegotiated `.Desc` (`0x2`). -/
@[oasis_helper] theorem packedStatefulNotifyObligation_eq_mayNotify_iff
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) :
    packedStatefulNotifyObligation st mode eventOff = .mayNotify ↔
      (st.completedSinceCheck > 0 ∧
        (mode = .Reserved ∨ (mode = .Desc ∧ st.cfg.features.eventIdx = false))) := by
  unfold packedStatefulNotifyObligation packedNotifyObligation
  by_cases h0 : st.completedSinceCheck = 0
  · simp [h0]
  · have hpos : st.completedSinceCheck > 0 := Nat.pos_of_ne_zero h0
    have hne : (st.completedSinceCheck == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte, hpos, true_and]
    cases mode with
    | Enable => simp
    | Disable => simp
    | Reserved => simp
    | Desc =>
      cases hei : st.cfg.features.eventIdx with
      | false => simp
      | true =>
        cases (decide (st.completedSinceCheck ≥ 2 * st.cfg.size) ||
          packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor) <;> simp

/-- Formal correspondence theorem connecting `packedStatefulNotifyObligation` on pre-state
    `PackedDevState` directly to locked `packedStatefulShouldNotify` across all determinate
    (`≠ .mayNotify`) obligations (§2.8.10). -/
@[oasis_helper] theorem packedStatefulNotifyObligation_shouldSend
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex)
    (hne : packedStatefulNotifyObligation st mode eventOff ≠ .mayNotify) :
    (packedStatefulNotifyObligation st mode eventOff).shouldSend =
      packedStatefulShouldNotify st mode eventOff := by
  unfold packedStatefulNotifyObligation packedStatefulShouldNotify packedNotifyObligation at *
  by_cases h0 : st.completedSinceCheck = 0
  · simp [h0, NotifyObligation.shouldSend]
  · have hb : (st.completedSinceCheck == 0) = false := beq_false_of_ne h0
    simp only [hb, Bool.false_eq_true, ↓reduceIte] at hne ⊢
    cases mode with
    | Enable => simp [NotifyObligation.shouldSend]
    | Disable => simp [NotifyObligation.shouldSend]
    | Reserved => exact False.elim (hne rfl)
    | Desc =>
      cases hei : st.cfg.features.eventIdx with
      | false =>
        simp [hei] at hne
      | true =>
        simp only [↓reduceIte]
        cases (decide (st.completedSinceCheck ≥ 2 * st.cfg.size) ||
          packedShouldSendNotify .Desc st.cfg.size eventOff st.lastCheckedUsed st.usedCursor) <;>
          simp [NotifyObligation.shouldSend]

/-- Unconditional boolean equality under any valid driver event mode (`packedEventModeCheck = true`). -/
@[oasis_helper] theorem packedStatefulNotifyObligation_shouldSend_of_validMode
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex)
    (hmode : packedEventModeCheck st.cfg.features mode = true) :
    (packedStatefulNotifyObligation st mode eventOff).shouldSend =
      packedStatefulShouldNotify st mode eventOff := by
  apply packedStatefulNotifyObligation_shouldSend
  intro hmay
  rw [packedStatefulNotifyObligation_eq_mayNotify_iff] at hmay
  rcases hmay with ⟨_, hres | ⟨rfl, hnoei⟩⟩
  · subst hres
    simp [packedEventModeCheck] at hmode
  · simp [packedEventModeCheck, hnoei] at hmode

/-- Zero-completion guard: `st.completedSinceCheck = 0` always yields `.shouldNotNotify`. -/
@[oasis_helper] theorem packedStatefulNotifyObligation_zero_completed
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex)
    (hz : st.completedSinceCheck = 0) :
    packedStatefulNotifyObligation st mode eventOff = .shouldNotNotify := by
  unfold packedStatefulNotifyObligation
  simp [hz]

/-- Multi-lap `2 * size` wraparound guarantee (§2.8.10): when `VIRTIO_F_EVENT_IDX` is negotiated,
    `st.cfg.size > 0`, and at least `2 * st.cfg.size` descriptor slots were marked used since the
    previous check, `packedStatefulNotifyObligation` returns `.mustNotify` unconditionally. -/
@[oasis_helper] theorem packedStatefulNotifyObligation_full_wrap_must
    (st : PackedDevState) (eventOff : PackedIndex)
    (hei : st.cfg.features.eventIdx = true)
    (hsz : st.cfg.size > 0)
    (hwrap : st.completedSinceCheck ≥ 2 * st.cfg.size) :
    packedStatefulNotifyObligation st .Desc eventOff = .mustNotify := by
  have hpos : st.completedSinceCheck ≠ 0 := by omega
  have hne : (st.completedSinceCheck == 0) = false := beq_false_of_ne hpos
  have hge : decide (st.completedSinceCheck ≥ 2 * st.cfg.size) = true := decide_eq_true hwrap
  unfold packedStatefulNotifyObligation
  simp [hne, hei, hge]

/-- Pre-state coupling to `stepPackedQueue` `.checkUsedNotify`:
    evaluating `packedStatefulNotifyObligation` on the pre-state `st` matches the `.notified sent`
    outcome of `stepPackedQueue`, while `stepPackedQueue` resets `st'.completedSinceCheck = 0` in the post-state. -/
@[oasis_helper] theorem packedStatefulNotifyObligation_stepPackedQueue_checkUsedNotify
    (pol : QueuePolicy) (ram : RamLayout) (st : PackedDevState)
    (mode : RingEventMode) (eventOff : PackedIndex)
    (hactive : st.needsReset = false)
    (hparams : packedDevCheckEventParamsOk st.cfg.features st.cfg.size mode eventOff = true) :
    stepPackedQueue pol ram st (.checkUsedNotify mode eventOff) =
      ({ st with lastCheckedUsed := st.usedCursor, completedSinceCheck := 0 },
       .notified (packedStatefulNotifyObligation st mode eventOff).shouldSend) := by
  have hmode : packedEventModeCheck st.cfg.features mode = true := by
    unfold packedDevCheckEventParamsOk at hparams
    exact (Bool.and_eq_true _ _).mp hparams |>.1
  rw [packedStatefulNotifyObligation_shouldSend_of_validMode st mode eventOff hmode]
  unfold stepPackedQueue
  simp [hactive, hparams]

/-- Exact characterization of `.mustNot` (`2`) in `packedSessionNotifyObligation3`. -/
@[oasis_helper] theorem packedSessionNotifyObligation3_eq_mustNot_iff
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) :
    packedSessionNotifyObligation3 st mode eventOff = .mustNot ↔
      st.completedSinceCheck = 0 := by
  unfold packedSessionNotifyObligation3
  by_cases h0 : st.completedSinceCheck = 0
  · simp [h0]
  · have hne : (st.completedSinceCheck == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases packedStatefulNotifyObligation st mode eventOff <;> simp [h0]

/-- Exact characterization of `.must` (`1`) in `packedSessionNotifyObligation3`. -/
@[oasis_helper] theorem packedSessionNotifyObligation3_eq_must_iff
    (st : PackedDevState) (mode : RingEventMode) (eventOff : PackedIndex) :
    packedSessionNotifyObligation3 st mode eventOff = .must ↔
      packedStatefulNotifyObligation st mode eventOff = .mustNotify := by
  unfold packedSessionNotifyObligation3
  by_cases h0 : st.completedSinceCheck = 0
  · simp [h0, packedStatefulNotifyObligation]
  · have hne : (st.completedSinceCheck == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    cases packedStatefulNotifyObligation st mode eventOff <;> simp

end LeanVirtio.Oracle
