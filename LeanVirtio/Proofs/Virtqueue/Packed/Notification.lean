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
# Packed Virtqueue Event Suppression Proofs (§2.8.10)
-/
module

public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public import LeanVirtio.Proofs.Virtqueue.Packed.Index
import all LeanVirtio.Proofs.Virtqueue.Packed.Index
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio

/-- Basic `.Enable` branch reduction for `packedShouldSendNotify` (§2.8.10; see
    `Strong.packedShouldSendNotify_desc_iff` for the wrap-counter characterization). -/
@[oasis_helper] theorem T5_packed_enable_fires
    (ringSize : Nat) (eventOff oldUsed newUsed : PackedIndex) :
    packedShouldSendNotify .Enable ringSize eventOff oldUsed newUsed = true := rfl

end LeanVirtio

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## Packed ring: descriptor-specific event suppression (§2.8.10) -/

namespace NotificationAux

open PackedIndex

@[oasis_helper] theorem advance_mk_of_lt {size i n : Nat} (w : Bool) (h : i + n < size) :
    (PackedIndex.mk i w).advance size n = ⟨i + n, w⟩ := by
  rw [advance_closed_form w (by omega), Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
  simp

@[oasis_helper] theorem advance_mk_of_ge {size i n : Nat} (w : Bool) (hi : i < size) (h1 : size ≤ i + n)
    (h2 : i + n < 2 * size) :
    (PackedIndex.mk i w).advance size n = ⟨i + n - size, !w⟩ := by
  have hs : 0 < size := by omega
  have heq : i + n = (i + n - size) + size := by omega
  have hr : i + n - size < size := by omega
  rw [advance_closed_form w hi, heq, Nat.add_mod_right, Nat.add_div_right _ hs,
    Nat.mod_eq_of_lt hr, Nat.div_eq_of_lt hr, Nat.add_sub_cancel]
  simp

/-- The descriptors used by `n ≤ size` steps from `(i, w)`: the rest of the current lap with
    counter `w`, then the start of the next lap with counter `!w`. -/
@[oasis_helper] theorem exists_advance_iff {size i e n : Nat} (w ew : Bool) (hi : i < size) (he : e < size)
    (hn : n ≤ size) :
    (∃ k, k < n ∧ (PackedIndex.mk i w).advance size k = ⟨e, ew⟩) ↔
      ((i ≤ e ∧ e < i + n ∧ ew = w) ∨ (e + size < i + n ∧ ew = !w)) := by
  constructor
  · rintro ⟨k, hk, hadv⟩
    by_cases hik : i + k < size
    · rw [advance_mk_of_lt w hik, PackedIndex.mk.injEq] at hadv
      obtain ⟨h1, h2⟩ := hadv
      exact Or.inl ⟨by omega, by omega, h2.symm⟩
    · rw [advance_mk_of_ge w hi (by omega) (by omega), PackedIndex.mk.injEq] at hadv
      obtain ⟨h1, h2⟩ := hadv
      exact Or.inr ⟨by omega, h2.symm⟩
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2⟩)
    · refine ⟨e - i, by omega, ?_⟩
      rw [advance_mk_of_lt w (by omega), PackedIndex.mk.injEq]
      exact ⟨by omega, h3.symm⟩
    · refine ⟨e + size - i, by omega, ?_⟩
      rw [advance_mk_of_ge w hi (by omega) (by omega), PackedIndex.mk.injEq]
      exact ⟨by omega, h2.symm⟩

end NotificationAux

open NotificationAux

/-- Exact equivalence between `packedEventModeCheck` and the 2-bit wire encoding
    `ringEventModeCode` (§2.8.10). -/
@[oasis_helper] theorem packedEventModeCheck_iff_ringEventModeCode
    (features : VqFeatures) (mode : RingEventMode) :
    packedEventModeCheck features mode = true ↔
      (ringEventModeCode mode = 0#2 ∨ ringEventModeCode mode = 1#2 ∨
        (ringEventModeCode mode = 2#2 ∧ features.eventIdx = true)) := by
  cases mode <;> simp [packedEventModeCheck, ringEventModeCode]

/-- With mode `Desc`, after the device uses the `n ≤ size` steps starting at cursor `old`,
    `packedShouldSendNotify` fires exactly when `eventOff` is one of those slots
    ("Event will only trigger when this descriptor is made available/used" and
    "when Ring Wrap Counter matches this value", §2.8.10). -/
@[oasis_helper] theorem packedShouldSendNotify_desc_iff (size : Nat) (eventOff old : PackedIndex) (n : Nat)
    (hold : old.WF size) (he : eventOff.index < size) (hn : n ≤ size) :
    packedShouldSendNotify .Desc size eventOff old (old.advance size n) = true ↔
      ∃ k, k < n ∧ old.advance size k = eventOff := by
  obtain ⟨i, w⟩ := old
  obtain ⟨e, ew⟩ := eventOff
  have hi : i < size := hold.1
  dsimp at he ⊢
  rw [exists_advance_iff w ew hi he hn]
  unfold packedShouldSendNotify
  have hge_false : ¬ (e ≥ size) := by omega
  rw [ite_eq_right hge_false]
  by_cases hno : i + n < size
  · rw [advance_mk_of_lt w hno]
    cases w <;> cases ew <;>
      simp [packedRingDistance] <;>
      (try split) <;>
      (try split) <;>
      omega
  · rw [advance_mk_of_ge w hi (by omega) (by omega)]
    cases w <;> cases ew <;>
      simp [packedRingDistance] <;>
      (try split) <;>
      (try split) <;>
      omega

/-- Any out-of-bounds event offset `eventOff.index ≥ size` is suppressed in `.Desc` mode. -/
@[oasis_helper] theorem packedShouldSendNotify_desc_out_of_range_suppressed
    (size : Nat) (eventOff oldUsed newUsed : PackedIndex)
    (he : eventOff.index ≥ size) :
    packedShouldSendNotify .Desc size eventOff oldUsed newUsed = false := by
  simp [packedShouldSendNotify, he]

/-- Concrete witness for `eventOff.index = 5 ≥ size = 4`: out-of-range event offsets do not fire. -/
@[oasis_helper] theorem packedShouldSendNotify_desc_out_of_range_witness :
    packedShouldSendNotify .Desc 4 ⟨5, true⟩ ⟨2, true⟩ ⟨1, false⟩ = false ∧
    (PackedIndex.mk 2 true).advance 4 3 = ⟨1, false⟩ ∧
    ∀ k, k < 3 → (PackedIndex.mk 2 true).advance 4 k ≠ ⟨5, true⟩ := by
  decide

/-- Full `2 * size`-cycle wraparound drops stateless progress tracking: advancing `2 * size`
    descriptors brings `old.advance size (2 * size)` back to `old`, so `packedShouldSendNotify`
    alone cannot distinguish zero progress from a full `2 * size` cycle. -/
@[oasis_helper] theorem packedShouldSendNotify_desc_full_cycle_wraps :
    let size := 4
    let old : PackedIndex := ⟨2, false⟩
    let n := 2 * size
    let new := old.advance size n
    (∃ k < n, old.advance size k = old) ∧
    packedShouldSendNotify .Desc size old old new = false := by
  decide

/-- Batch invariance for packed rings: splitting `n₁ + n₂ ≤ size` used descriptors into two
    batches gives the same decision, and never two notifications for one event descriptor. -/
@[oasis_helper] theorem packedShouldSendNotify_desc_split (size : Nat) (eventOff old : PackedIndex)
    (n₁ n₂ : Nat) (hold : old.WF size) (he : eventOff.index < size) (hn : n₁ + n₂ ≤ size) :
    let mid := old.advance size n₁
    let new := old.advance size (n₁ + n₂)
    packedShouldSendNotify .Desc size eventOff old new =
        (packedShouldSendNotify .Desc size eventOff old mid ||
         packedShouldSendNotify .Desc size eventOff mid new) ∧
      ¬ (packedShouldSendNotify .Desc size eventOff old mid = true ∧
         packedShouldSendNotify .Desc size eventOff mid new = true) := by
  intro mid new
  have hmid : mid.WF size := PackedIndex.advance_wf hold n₁
  have hnew : new = mid.advance size n₂ := PackedIndex.advance_add old size n₁ n₂
  have hA : packedShouldSendNotify .Desc size eventOff old new = true ↔
      ∃ k, k < n₁ + n₂ ∧ old.advance size k = eventOff :=
    packedShouldSendNotify_desc_iff size eventOff old (n₁ + n₂) hold he hn
  have hB : packedShouldSendNotify .Desc size eventOff old mid = true ↔
      ∃ k, k < n₁ ∧ old.advance size k = eventOff :=
    packedShouldSendNotify_desc_iff size eventOff old n₁ hold he (by omega)
  have hC : packedShouldSendNotify .Desc size eventOff mid new = true ↔
      ∃ k, k < n₂ ∧ mid.advance size k = eventOff := by
    rw [hnew]
    exact packedShouldSendNotify_desc_iff size eventOff mid n₂ hmid he (by omega)
  constructor
  · apply Bool.eq_iff_iff.mpr
    rw [Bool.or_eq_true, hA, hB, hC]
    constructor
    · rintro ⟨k, hk, hadv⟩
      by_cases hk1 : k < n₁
      · exact Or.inl ⟨k, hk1, hadv⟩
      · refine Or.inr ⟨k - n₁, by omega, ?_⟩
        show (old.advance size n₁).advance size (k - n₁) = _
        rw [← PackedIndex.advance_add, Nat.add_sub_of_le (by omega)]
        exact hadv
    · rintro (⟨k, hk, hadv⟩ | ⟨k, hk, hadv⟩)
      · exact ⟨k, by omega, hadv⟩
      · refine ⟨n₁ + k, by omega, ?_⟩
        rw [PackedIndex.advance_add]
        exact hadv
  · rintro ⟨h1, h2⟩
    obtain ⟨k₁, hk₁, hadv₁⟩ := hB.1 h1
    obtain ⟨k₂, hk₂, hadv₂⟩ := hC.1 h2
    have heq : old.advance size k₁ = old.advance size (n₁ + k₂) := by
      rw [hadv₁, PackedIndex.advance_add]
      exact hadv₂.symm
    have := PackedIndex.advance_injective_lt hold (by omega) (by omega) heq
    omega

/-- Linearized slot of `(idx, wrap)` relative to the lap of `oldWrap` on the `2 * size`-slot
    wrap-extended ring (§2.8.1). -/
def packedLin (size : Nat) (oldWrap : Bool) (idx : Nat) (wrap : Bool) : Nat :=
  if wrap == oldWrap then idx else idx + size

/-- Forward distance from `(oldIdx, oldWrap)` to `(idx, wrap)` on the wrap-extended ring. -/
def packedDistFrom (size oldIdx : Nat) (oldWrap : Bool) (idx : Nat) (wrap : Bool) : Nat :=
  if oldIdx ≤ packedLin size oldWrap idx wrap then packedLin size oldWrap idx wrap - oldIdx
  else packedLin size oldWrap idx wrap + 2 * size - oldIdx

@[oasis_helper] theorem packedLin_lt (size : Nat) (oldWrap : Bool) (idx : Nat) (wrap : Bool) (hi : idx < size) :
    packedLin size oldWrap idx wrap < 2 * size := by
  unfold packedLin; split <;> omega

/-- `packedDistFrom` equals the modular distance on the `2 * size`-slot ring. -/
@[oasis_helper] theorem packedDistFrom_eq_mod (size oldIdx idx : Nat) (oldWrap wrap : Bool)
    (hi : idx < size) (ho : oldIdx < size) :
    packedDistFrom size oldIdx oldWrap idx wrap =
      (packedLin size oldWrap idx wrap + 2 * size - oldIdx) % (2 * size) := by
  have hlin := packedLin_lt size oldWrap idx wrap hi
  unfold packedDistFrom
  generalize packedLin size oldWrap idx wrap = lin at *
  split
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- Linearized interval characterization of Packed `.Desc` mode (§2.8.10). -/
@[oasis_helper] theorem packedShouldSendNotify_desc_iff_dist
    (size : Nat) (eventOff oldUsed newUsed : PackedIndex)
    (he : eventOff.index < size) (ho : oldUsed.index < size) :
    packedShouldSendNotify .Desc size eventOff oldUsed newUsed = true ↔
      packedDistFrom size oldUsed.index oldUsed.wrapCounter eventOff.index eventOff.wrapCounter <
        packedDistFrom size oldUsed.index oldUsed.wrapCounter newUsed.index newUsed.wrapCounter := by
  obtain ⟨e, ew⟩ := eventOff
  obtain ⟨oi, ow⟩ := oldUsed
  obtain ⟨ni, nw⟩ := newUsed
  dsimp at he ho ⊢
  unfold packedShouldSendNotify packedRingDistance packedDistFrom packedLin
  have hge_false : ¬ (e ≥ size) := by omega
  rw [ite_eq_right hge_false]
  cases ow <;> cases nw <;> cases ew <;> simp <;>
    (try split) <;> (try split) <;> (try split) <;> omega

/-- No progress, no interrupt in `.Desc` mode. -/
@[oasis_helper] theorem packedShouldSendNotify_desc_no_progress
    (size : Nat) (eventOff cur : PackedIndex) :
    packedShouldSendNotify .Desc size eventOff cur cur = false := by
  unfold packedShouldSendNotify packedRingDistance
  simp

/-- Complete characterization of non-`.Desc` modes of `packedShouldSendNotify` (§2.8.10). -/
@[oasis_helper] theorem T5_packed_non_desc_modes
    (size : Nat) (eventOff oldUsed newUsed : PackedIndex) :
    packedShouldSendNotify .Enable size eventOff oldUsed newUsed = true ∧
    packedShouldSendNotify .Disable size eventOff oldUsed newUsed = false ∧
    packedShouldSendNotify .Reserved size eventOff oldUsed newUsed = false :=
  ⟨rfl, rfl, rfl⟩

/-- Only `.Enable` and `.Desc` modes can ever request an interrupt (§2.8.10). -/
@[oasis_helper] theorem packedShouldSendNotify_true_imp_mode
    (mode : RingEventMode) (size : Nat) (eventOff oldUsed newUsed : PackedIndex)
    (h : packedShouldSendNotify mode size eventOff oldUsed newUsed = true) :
    mode = .Enable ∨ mode = .Desc := by
  cases mode <;> simp_all [packedShouldSendNotify]

/-! ## Exact `mayNotify` Non-Determinism Characterization & Split Flag Bounds (§2.7.7.1, §2.7.10.2, §2.8.10) -/

/-- In `RING_EVENT_FLAGS_ENABLE` mode, notification is required (§2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" obligation]
theorem packed_enable_must_notify
    (features : VqFeatures) (ringSize : Nat) (eventOff oldUsed newUsed : PackedIndex) :
    packedNotifyObligation features .Enable ringSize eventOff oldUsed newUsed = .mustNotify := rfl

/-- In `RING_EVENT_FLAGS_DISABLE` mode, notification is discouraged (`.shouldNotNotify`) without
    forbidding spurious notifications (§2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" obligation]
theorem packed_disable_should_not_notify
    (features : VqFeatures) (ringSize : Nat) (eventOff oldUsed newUsed : PackedIndex) :
    packedNotifyObligation features .Disable ringSize eventOff oldUsed newUsed = .shouldNotNotify := rfl

/-- In `RING_EVENT_FLAGS_DESC` mode with `VIRTIO_F_EVENT_IDX` negotiated, notification is required
    when `eventOff` matches one of the `n ≤ size` slots stepped from `old` (§2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" obligation]
theorem packed_desc_hit_must_notify
    {features : VqFeatures} {size : Nat} {eventOff old : PackedIndex} {n : Nat}
    (h_ei : features.eventIdx = true) (hold : old.WF size)
    (he : eventOff.index < size) (hn : n ≤ size)
    (h_hit : ∃ k, k < n ∧ old.advance size k = eventOff) :
    packedNotifyObligation features .Desc size eventOff old (old.advance size n) = .mustNotify := by
  have hs := (packedShouldSendNotify_desc_iff size eventOff old n hold he hn).mpr h_hit
  simp [packedNotifyObligation, h_ei, hs]

/-- In `RING_EVENT_FLAGS_DESC` mode with `VIRTIO_F_EVENT_IDX` negotiated, notification is
    discouraged (`.shouldNotNotify`) when `eventOff` does not match any of the `n ≤ size` slots
    stepped from `old` (§2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" obligation]
theorem packed_desc_miss_should_not_notify
    {features : VqFeatures} {size : Nat} {eventOff old : PackedIndex} {n : Nat}
    (h_ei : features.eventIdx = true) (hold : old.WF size)
    (he : eventOff.index < size) (hn : n ≤ size)
    (h_miss : ¬ ∃ k, k < n ∧ old.advance size k = eventOff) :
    packedNotifyObligation features .Desc size eventOff old (old.advance size n) = .shouldNotNotify := by
  have hs : packedShouldSendNotify .Desc size eventOff old (old.advance size n) = false :=
    Bool.eq_false_iff.mpr fun h =>
      h_miss ((packedShouldSendNotify_desc_iff size eventOff old n hold he hn).mp h)
  simp [packedNotifyObligation, h_ei, hs]

/-- In `RING_EVENT_FLAGS_DESC` mode without `VIRTIO_F_EVENT_IDX` negotiated, the notification
    obligation is unconstrained (`.mayNotify`, §2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" obligation]
theorem packed_desc_unnegotiated_may_notify
    {features : VqFeatures} (h_no_ei : features.eventIdx = false)
    (ringSize : Nat) (eventOff oldUsed newUsed : PackedIndex) :
    packedNotifyObligation features .Desc ringSize eventOff oldUsed newUsed = .mayNotify := by
  simp [packedNotifyObligation, h_no_ei]

/-- For reserved event-suppression flags (`0x3`), the notification obligation is unconstrained
    (`.mayNotify`, §2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" obligation]
theorem packed_reserved_may_notify
    (features : VqFeatures) (ringSize : Nat) (eventOff oldUsed newUsed : PackedIndex) :
    packedNotifyObligation features .Reserved ringSize eventOff oldUsed newUsed = .mayNotify := rfl

/-- Exact characterization of when `packedNotifyObligation` emits `.mayNotify`:
    `.mayNotify` occurs if and only if the event suppression mode violates `PackedEventModeValid`
    (`mode = .Reserved`, or `mode = .Desc` with `features.eventIdx = false`), bounding `MAY`
    non-determinism strictly to reserved / unnegotiated inputs (§2.8.10). -/
@[oasis_helper] theorem packedNotifyObligation_eq_mayNotify_iff
    (features : VqFeatures) (mode : RingEventMode)
    (ringSize : Nat) (eventOff oldUsed newUsed : PackedIndex) :
    packedNotifyObligation features mode ringSize eventOff oldUsed newUsed = .mayNotify ↔
      ¬ PackedEventModeValid features mode := by
  cases mode with
  | Enable => simp [packedNotifyObligation, PackedEventModeValid]
  | Disable => simp [packedNotifyObligation, PackedEventModeValid]
  | Reserved => simp [packedNotifyObligation, PackedEventModeValid]
  | Desc =>
    cases h : features.eventIdx <;>
      simp [packedNotifyObligation, PackedEventModeValid, h]
    cases packedShouldSendNotify .Desc ringSize eventOff oldUsed newUsed <;> simp

end LeanVirtio.Strong
