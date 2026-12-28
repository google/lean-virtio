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
# Split Virtqueue Notification Suppression Proofs (§2.7.7, §2.7.10)
-/
module

public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Proofs.Basic
import all LeanVirtio.Proofs.Basic
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
meta import LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio

/-- Equivalence of bitwise two's-complement `virtq_need_event` and cyclic interval predicate (§2.7.7.2, §2.7.10.1). -/
@[model_check "split.notify.dev_avail_flags_event_idx",
  model_check "split.notify.dev_used_event_idx",
  model_check "split.notify.drv_used_flags_event_idx", oasis_helper]
theorem T5_virtqNeedEvent_iff_cyclic_interval (eventIdx newIdx oldIdx : BitVec 16) :
    virtqNeedEvent eventIdx newIdx oldIdx = inCyclicHalfOpen16 eventIdx newIdx oldIdx := by
  unfold virtqNeedEvent inCyclicHalfOpen16
  rw [decide_eq_decide, BitVec.lt_def]
  simp [mod16Sub, U16_MOD]
  omega

end LeanVirtio

namespace LeanVirtio.Strong

open LeanVirtio

namespace NotificationAux

/-- `virtq_need_event(event, new, old)` compares the forward distances from `old` to `event`
    and from `old` to `new`. -/
@[oasis_helper] theorem virtqNeedEvent_eq_decide_dist (e new old : BitVec 16) :
    virtqNeedEvent e new old = decide ((e - old).toNat < (new - old).toNat) := by
  rw [T5_virtqNeedEvent_iff_cyclic_interval]
  unfold inCyclicHalfOpen16
  rw [decide_eq_decide]
  simp [mod16Sub, U16_MOD]
  omega

end NotificationAux

open NotificationAux

/-! ## Split ring: `virtq_need_event` (§2.7.7.2, §2.7.10.1) -/

/-- `virtq_need_event(event, new, old)` holds exactly when one of the used-ring `idx` values
    written since `old`, i.e. `old, old + 1, …, new - 1` (mod 2^16), equals `event`. This is the
    normative rule of §2.7.7.2: "If the idx field in the used ring (which determined where that
    descriptor index was placed) was equal to used_event, the device MUST send a notification." -/
@[oasis_helper] theorem virtqNeedEvent_iff_passed (e new old : BitVec 16) :
    virtqNeedEvent e new old = true ↔ ∃ k : Nat, k < (new - old).toNat ∧ old + BitVec.ofNat 16 k = e := by
  rw [virtqNeedEvent_eq_decide_dist, decide_eq_true_eq]
  constructor
  · intro hlt
    exact ⟨(e - old).toNat, hlt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩
  · rintro ⟨k, hk, rfl⟩
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_trans hk (new - old).isLt)]
    exact hk

/-- Publishing a single used element notifies exactly when its `idx` equals `used_event`. -/
@[oasis_helper] theorem virtqNeedEvent_succ (e old : BitVec 16) : virtqNeedEvent e (old + 1) old = decide (e = old) := by
  rw [virtqNeedEvent_eq_decide_dist, decide_eq_decide, ← BitVec.toNat_inj]
  simp
  omega

/-- No progress, no notification. -/
@[oasis_helper] theorem virtqNeedEvent_self (e old : BitVec 16) : virtqNeedEvent e old old = false := by
  rw [virtqNeedEvent_eq_decide_dist]
  simp

/-- Batch invariance: checking once after `old → new`, or after `old → mid` and again after
    `mid → new`, gives the same decision (for fewer than 2^16 entries in total). -/
@[oasis_helper] theorem virtqNeedEvent_split (e old mid new : BitVec 16)
    (h : (mid - old).toNat + (new - mid).toNat < 65536) :
    virtqNeedEvent e new old = (virtqNeedEvent e mid old || virtqNeedEvent e new mid) := by
  simp only [virtqNeedEvent_eq_decide_dist]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  simp only [BitVec.toNat_sub] at h ⊢
  omega

/-- ... and the two halves never both notify for the same `used_event`. -/
@[oasis_helper] theorem virtqNeedEvent_split_disjoint (e old mid new : BitVec 16)
    (h : (mid - old).toNat + (new - mid).toNat < 65536) :
    ¬ (virtqNeedEvent e mid old = true ∧ virtqNeedEvent e new mid = true) := by
  simp only [virtqNeedEvent_eq_decide_dist, decide_eq_true_eq]
  simp only [BitVec.toNat_sub] at h ⊢
  omega

namespace NotificationAux

/-- The forward distance between the endpoints of a list of batches is at most the sum of the
    per-batch distances. -/
@[oasis_helper] theorem dist_getLast_le (a : BitVec 16) (bs : List (BitVec 16)) :
    ((a :: bs).getLast (List.cons_ne_nil _ _) - a).toNat ≤
      (List.zipWith (fun a b => (b - a).toNat) (a :: bs) bs).sum := by
  induction bs generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.getLast_cons_cons, List.zipWith_cons_cons, List.sum_cons]
    have hih := ih b
    have htri : ((b :: bs).getLast (List.cons_ne_nil _ _) - a).toNat ≤
        (b - a).toNat + ((b :: bs).getLast (List.cons_ne_nil _ _) - b).toNat := by
      generalize (b :: bs).getLast (List.cons_ne_nil _ _) = L
      simp only [BitVec.toNat_sub]
      omega
    omega

end NotificationAux

/-- Exactly-once notification: if the device publishes used elements in batches
    `old → b₀ → b₁ → … → bₘ` (fewer than 2^16 entries in total) and checks `virtq_need_event`
    after each batch, then exactly one check fires if `used_event` was passed, and none otherwise. -/
@[oasis_helper] theorem virtqNeedEvent_count_batches (e old : BitVec 16) (bs : List (BitVec 16))
    (h : (List.zipWith (fun a b => (b - a).toNat) (old :: bs) bs).sum < 65536) :
    (List.zipWith (fun a b => virtqNeedEvent e b a) (old :: bs) bs).count true =
      if virtqNeedEvent e ((old :: bs).getLast (List.cons_ne_nil _ _)) old then 1 else 0 := by
  induction bs generalizing old with
  | nil => simp [virtqNeedEvent_self]
  | cons b bs ih =>
    rw [List.zipWith_cons_cons, List.sum_cons] at h
    rw [List.zipWith_cons_cons, List.count_cons, List.getLast_cons_cons]
    have hdist := dist_getLast_le b bs
    rw [ih b (by omega)]
    generalize (b :: bs).getLast (List.cons_ne_nil _ _) = last at hdist ⊢
    have hdisj := virtqNeedEvent_split_disjoint e old b last (by omega)
    rw [virtqNeedEvent_split e old b last (by omega)]
    revert hdisj
    cases virtqNeedEvent e b old <;> cases virtqNeedEvent e last b <;> simp

/-- Boundary necessity for `virtqNeedEvent_split`:
    batch splitting holds for all `e` if and only if `(mid - old).toNat + (new - mid).toNat < 65536`.
    When the two steps wrap at least a full `2^16` window (`sum ≥ 65536`), `e = new` witnesses the
    failure of batch equivalence (`virtqNeedEvent new new old = false` while
    `virtqNeedEvent new mid old = true`). -/
@[oasis_helper] theorem virtqNeedEvent_full_window_iff (old mid new : BitVec 16) :
    (∀ e, virtqNeedEvent e new old = (virtqNeedEvent e mid old || virtqNeedEvent e new mid)) ↔
      (mid - old).toNat + (new - mid).toNat < 65536 := by
  constructor
  · intro hall
    have hspec := Bool.eq_iff_iff.mp (hall new)
    simp only [virtqNeedEvent_eq_decide_dist, Bool.or_eq_true, decide_eq_true_eq] at hspec
    revert hspec
    simp only [BitVec.toNat_sub]
    omega
  · intro hlt e
    exact virtqNeedEvent_split e old mid new hlt

/-! ## Monotonicity, Unbounded Window Faithfulness & Linearized Distance -/

/-- Forward modular distance characterization of `virtqNeedEvent` (§2.7.7.2). -/
@[oasis_helper] theorem virtqNeedEvent_iff_forward_distance (eventIdx newIdx oldIdx : BitVec 16) :
    virtqNeedEvent eventIdx newIdx oldIdx = true ↔
      (eventIdx - oldIdx).toNat < (newIdx - oldIdx).toNat := by
  rw [virtqNeedEvent_eq_decide_dist, decide_eq_true_eq]

/-- `used_event = old_idx` requests a notification on any non-zero progress (§2.7.7.2). -/
@[oasis_helper] theorem virtqNeedEvent_at_old_iff (newIdx oldIdx : BitVec 16) :
    virtqNeedEvent oldIdx newIdx oldIdx = true ↔ newIdx ≠ oldIdx := by
  rw [virtqNeedEvent_iff_forward_distance, ne_eq, ← BitVec.toNat_inj]
  simp
  omega

/-- Monotonicity of `virtqNeedEvent` in device progress within a 16-bit window. -/
@[oasis_helper] theorem virtqNeedEvent_mono (eventIdx newIdx newIdx' oldIdx : BitVec 16)
    (h : (newIdx - oldIdx).toNat ≤ (newIdx' - oldIdx).toNat) :
    virtqNeedEvent eventIdx newIdx oldIdx = true →
      virtqNeedEvent eventIdx newIdx' oldIdx = true := by
  rw [virtqNeedEvent_iff_forward_distance, virtqNeedEvent_iff_forward_distance]
  omega

/-- **16-bit faithfulness over unbounded counters (§2.7.7.2).** For unbounded counters `O ≤ N`
    with `N - O < 2^16` and an event index `E ∈ [O, O + 2^16)`, the 16-bit truncated
    `virtqNeedEvent` test agrees with the unbounded inequality `E < N`. -/
@[oasis_helper] theorem virtqNeedEvent_ofNat_iff (O N E : Nat)
    (hON : O ≤ N) (hwin : N - O < U16_MOD) (hE1 : O ≤ E) (hE2 : E < O + U16_MOD) :
    virtqNeedEvent (BitVec.ofNat 16 E) (BitVec.ofNat 16 N) (BitVec.ofNat 16 O) = true ↔ E < N := by
  rw [virtqNeedEvent_iff_forward_distance]
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  unfold U16_MOD at *
  omega

/-- Equivalence between `virtqNeedEvent` on a `k`-entry advance (`k < U16_MOD`) and crossing
    `eventIdx` at some single-entry step `i < k` (§2.7.7.2). -/
@[oasis_helper] theorem T5_virtqNeedEvent_iff_step_crossed
    (eventIdx oldIdx : BitVec 16) (k : Nat) (hk : k < U16_MOD) :
    virtqNeedEvent eventIdx (oldIdx + BitVec.ofNat 16 k) oldIdx = true ↔
      ∃ i < k, oldIdx + BitVec.ofNat 16 i = eventIdx := by
  rw [virtqNeedEvent_iff_passed, BitVec.add_comm oldIdx, BitVec.add_sub_cancel,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 16 from hk)]

/-- Split `SplitUsedNotifyObligation` and `SplitAvailNotifyObligation` never emit `.mayNotify`
    on any input (§2.7.7.2, §2.7.10.1). -/
@[oasis_helper] theorem splitNotifyObligations_never_mayNotify
    (features : VqFeatures) (flags eventIdx newIdx oldIdx : BitVec 16) :
    splitUsedNotifyObligation features flags eventIdx newIdx oldIdx ≠ .mayNotify ∧
    splitAvailNotifyObligation features flags eventIdx newIdx oldIdx ≠ .mayNotify := by
  unfold splitUsedNotifyObligation splitAvailNotifyObligation
  constructor <;> (split <;> split <;> simp)

/-- Without `VIRTIO_F_EVENT_IDX`, any `avail.flags` value outside `{0, 1}` (`1 < availFlags.toNat`)
    violates `SplitDriverAvailFlagsOk` and `splitDriverAvailFlagsCheck` (§2.7.7.1). -/
@[oasis_helper] theorem splitDriverAvailFlagsOk_no_eventIdx_iff_le_one (availFlags : BitVec 16) :
    SplitDriverAvailFlagsOk { eventIdx := false } availFlags ↔ availFlags.toNat ≤ 1 := by
  unfold SplitDriverAvailFlagsOk VIRTQ_AVAIL_F_NO_INTERRUPT
  simp only [Bool.false_eq_true, ↓reduceIte, ← BitVec.toNat_inj]
  simp
  omega

/-- Without `VIRTIO_F_EVENT_IDX`, any `used.flags` value outside `{0, 1}` (`1 < usedFlags.toNat`)
    violates `SplitDeviceUsedFlagsOk` and `splitDeviceUsedFlagsCheck` (§2.7.10.2). -/
@[oasis_helper] theorem splitDeviceUsedFlagsOk_no_eventIdx_iff_le_one (usedFlags : BitVec 16) :
    SplitDeviceUsedFlagsOk { eventIdx := false } usedFlags ↔ usedFlags.toNat ≤ 1 := by
  unfold SplitDeviceUsedFlagsOk VIRTQ_USED_F_NO_NOTIFY
  simp only [Bool.false_eq_true, ↓reduceIte, ← BitVec.toNat_inj]
  simp
  omega

/-! ## Local `NotifyObligation` MUST / SHOULD Separation (§2.7.7.2, §2.7.10.1) -/

/-- Exact equivalence between `NotifyObligation.mustCheck` and `NotifyObligation.mustHold`. -/
@[oasis_helper] theorem notifyObligation_mustCheck_iff (o : NotifyObligation) (sent : Bool) :
    o.mustCheck sent = true ↔ o.mustHold sent := by
  cases o <;> cases sent <;> simp [NotifyObligation.mustCheck, NotifyObligation.mustHold]

/-- Exact equivalence between `NotifyObligation.shouldCheck` and `NotifyObligation.shouldHold`. -/
@[oasis_helper] theorem notifyObligation_shouldCheck_iff (o : NotifyObligation) (sent : Bool) :
    o.shouldCheck sent = true ↔ o.shouldHold sent := by
  cases o <;> cases sent <;> simp [NotifyObligation.shouldCheck, NotifyObligation.shouldHold]

#guard NotifyObligation.mustCheck .shouldNotNotify true
#guard !NotifyObligation.shouldCheck .shouldNotNotify true
#guard !NotifyObligation.mustCheck .mustNotify false
#guard NotifyObligation.shouldCheck .mustNotify false

/-- All six local `(obligation, sent)` combinations separating mandatory and recommended checks. -/
example :
    (¬ NotifyObligation.mustHold .mustNotify false ∧
      NotifyObligation.shouldHold .mustNotify false) ∧
    (NotifyObligation.mustHold .mustNotify true ∧
      NotifyObligation.shouldHold .mustNotify true) ∧
    (NotifyObligation.mustHold .shouldNotNotify true ∧
      ¬ NotifyObligation.shouldHold .shouldNotNotify true) ∧
    (NotifyObligation.mustHold .shouldNotNotify false ∧
      NotifyObligation.shouldHold .shouldNotNotify false) ∧
    (NotifyObligation.mustHold .mayNotify false ∧
      NotifyObligation.shouldHold .mayNotify false) ∧
    (NotifyObligation.mustHold .mayNotify true ∧
      NotifyObligation.shouldHold .mayNotify true) := by
  simp [NotifyObligation.mustHold, NotifyObligation.shouldHold]

/-- The default `NotifyObligation.shouldSend` policy satisfies both `mustHold` and `shouldHold`. -/
@[oasis_helper] theorem notifyObligation_shouldSend_strict (o : NotifyObligation) :
    o.mustHold o.shouldSend ∧ o.shouldHold o.shouldSend := by
  cases o <;> simp [NotifyObligation.shouldSend, NotifyObligation.mustHold, NotifyObligation.shouldHold]

/-- `splitShouldSendUsedNotify` satisfies `NotifyObligation.mustHold` across all inputs. -/
@[model_check "split.notify.dev_used_event_idx",
  model_check "split.notify.dev_used_no_event_idx", oasis_helper]
theorem splitShouldSendUsedNotify_mustHold
    (features : VqFeatures) (availFlags usedEvent newIdx oldIdx : BitVec 16) :
    (splitUsedNotifyObligation features availFlags usedEvent newIdx oldIdx).mustHold
      (splitShouldSendUsedNotify features availFlags usedEvent newIdx oldIdx) :=
  (notifyObligation_shouldSend_strict _).1

/-- Under `.mayNotify`, both `sent = false` (default) and `sent = true` satisfy `mustHold` and
    `shouldHold`, so strict satisfaction does not force `NotifyObligation.shouldSend`. -/
@[oasis_helper] theorem notifyObligation_mayNotify_unconstrained :
    NotifyObligation.mayNotify.shouldSend = false ∧
    (∀ sent : Bool,
      NotifyObligation.mayNotify.mustHold sent ∧
      NotifyObligation.mayNotify.shouldHold sent) := by
  simp [NotifyObligation.shouldSend, NotifyObligation.mustHold, NotifyObligation.shouldHold]

end LeanVirtio.Strong
