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
# Shared Active-Queue Map & Dispatch Laws for Transport-Bridged Runtimes
-/

module

public import LeanVirtio.Spec.Transport.Runtime
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

open LeanVirtio

/-- `initActiveQueueRuntime` dispatches to `initSplitDevState` when `!ringPacked` and to
    `initPackedDevState` (with initial wrap counters `true`) when `ringPacked` (§2.7, §2.8.1, §2.8.13). -/
@[model_check "lifecycle.features.vq_feature_projection",
  model_check "packed.feature.ring_packed", oasis_helper]
theorem initActiveQueueRuntime_dispatch (q : QueueSlotConfig) (features : Nat) :
    (initActiveQueueRuntime q features).vqConfig = q.toVqConfig features ∧
    (initActiveQueueRuntime q features).needsReset = false ∧
    (initActiveQueueRuntime q features).isPacked = hasFeatureBit features VIRTIO_F_RING_PACKED ∧
    (hasFeatureBit features VIRTIO_F_RING_PACKED = false →
      initActiveQueueRuntime q features = .split (initSplitDevState (q.toVqConfig features))) ∧
    (hasFeatureBit features VIRTIO_F_RING_PACKED = true →
      initActiveQueueRuntime q features = .packed (initPackedDevState (q.toVqConfig features)) ∧
      (initPackedDevState (q.toVqConfig features)).availCursor = { index := 0, wrapCounter := true } ∧
      (initPackedDevState (q.toVqConfig features)).usedCursor = { index := 0, wrapCounter := true }) := by
  unfold initActiveQueueRuntime
  cases hP : hasFeatureBit features VIRTIO_F_RING_PACKED
  · simp [ActiveQueueRuntime.vqConfig, ActiveQueueRuntime.needsReset, ActiveQueueRuntime.isPacked,
      initSplitDevState]
  · simp [ActiveQueueRuntime.vqConfig, ActiveQueueRuntime.needsReset, ActiveQueueRuntime.isPacked,
      initPackedDevState]


private theorem find_filter_ne_key
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx j : Nat) (hj : j ≠ qIdx) :
    (qs.filter (fun p => p.1 != qIdx)).find? (fun p => p.1 == j) =
      qs.find? (fun p => p.1 == j) := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, List.find?_cons]
    by_cases h1 : hd.1 = qIdx
    · subst h1
      have hne : (hd.1 == j) = false := beq_eq_false_iff_ne.mpr hj.symm
      simp [hne, ih]
    · have hb : (hd.1 != qIdx) = true := bne_iff_ne.mpr h1
      simp only [hb, ↓reduceIte, List.find?_cons]
      cases (hd.1 == j)
      · exact ih
      · rfl

private theorem find_filter_self_key
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) :
    (qs.filter (fun p => p.1 != qIdx)).find? (fun p => p.1 == qIdx) = none := by
  rw [List.find?_eq_none]
  intro p hp
  rw [List.mem_filter] at hp
  have hne : p.1 ≠ qIdx := bne_iff_ne.mp hp.2
  have hbf : (p.1 == qIdx) = false := beq_eq_false_iff_ne.mpr hne
  simp [hbf]

@[oasis_helper] theorem lookupActiveQueue_mem
    {qs : List (Nat × ActiveQueueRuntime)} {qIdx : Nat} {aq : ActiveQueueRuntime}
    (h : lookupActiveQueue qs qIdx = some aq) :
    (qIdx, aq) ∈ qs := by
  unfold lookupActiveQueue at h
  cases hf : qs.find? (fun p => p.1 == qIdx) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hMem : p ∈ qs := List.mem_of_find?_eq_some hf
    have hKeyB := List.find?_some hf
    have hKey : p.1 = qIdx := beq_iff_eq.mp hKeyB
    cases p with
    | mk k v =>
      dsimp only at hKey h
      subst hKey; subst h
      exact hMem

@[oasis_helper] theorem mem_upsertActiveQueue
    {qs : List (Nat × ActiveQueueRuntime)} {qIdx : Nat} {aq : ActiveQueueRuntime}
    {p : Nat × ActiveQueueRuntime}
    (h : p ∈ upsertActiveQueue qs qIdx aq) :
    p = (qIdx, aq) ∨ (p.1 ≠ qIdx ∧ p ∈ qs) := by
  unfold upsertActiveQueue at h
  simp only [List.mem_cons, List.mem_filter, bne_iff_ne] at h
  rcases h with rfl | ⟨hMem, hNe⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hNe, hMem⟩

@[oasis_helper] theorem mem_eraseActiveQueue
    {qs : List (Nat × ActiveQueueRuntime)} {qIdx : Nat}
    {p : Nat × ActiveQueueRuntime}
    (h : p ∈ eraseActiveQueue qs qIdx) :
    p.1 ≠ qIdx ∧ p ∈ qs := by
  unfold eraseActiveQueue at h
  simp only [List.mem_filter, bne_iff_ne] at h
  exact ⟨h.2, h.1⟩

@[oasis_helper] theorem lookupActiveQueue_upsert_eq
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (aq : ActiveQueueRuntime) :
    lookupActiveQueue (upsertActiveQueue qs qIdx aq) qIdx = some aq := by
  simp [lookupActiveQueue, upsertActiveQueue]

@[oasis_helper] theorem lookupActiveQueue_upsert_ne
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx j : Nat) (aq : ActiveQueueRuntime)
    (hj : j ≠ qIdx) :
    lookupActiveQueue (upsertActiveQueue qs qIdx aq) j = lookupActiveQueue qs j := by
  have hneq : (qIdx == j) = false := beq_eq_false_iff_ne.mpr hj.symm
  unfold lookupActiveQueue upsertActiveQueue
  simp only [List.find?_cons, hneq]
  rw [find_filter_ne_key qs qIdx j hj]

@[oasis_helper] theorem lookupActiveQueue_erase_eq
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) :
    lookupActiveQueue (eraseActiveQueue qs qIdx) qIdx = none := by
  unfold lookupActiveQueue eraseActiveQueue
  rw [find_filter_self_key]
  rfl

@[oasis_helper] theorem lookupActiveQueue_erase_ne
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx j : Nat) (hj : j ≠ qIdx) :
    lookupActiveQueue (eraseActiveQueue qs qIdx) j = lookupActiveQueue qs j := by
  unfold lookupActiveQueue eraseActiveQueue
  rw [find_filter_ne_key qs qIdx j hj]

/-- Exact lookup/upsert/erase laws for `lookupActiveQueue`, `upsertActiveQueue`, and
    `eraseActiveQueue`, guaranteeing sibling-queue state isolation. -/
@[oasis_helper] theorem activeQueue_map_laws
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (aq : ActiveQueueRuntime) :
    lookupActiveQueue (upsertActiveQueue qs qIdx aq) qIdx = some aq ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue (upsertActiveQueue qs qIdx aq) j = lookupActiveQueue qs j) ∧
    lookupActiveQueue (eraseActiveQueue qs qIdx) qIdx = none ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue (eraseActiveQueue qs qIdx) j = lookupActiveQueue qs j) :=
  ⟨lookupActiveQueue_upsert_eq qs qIdx aq,
   fun j hj => lookupActiveQueue_upsert_ne qs qIdx j aq hj,
   lookupActiveQueue_erase_eq qs qIdx,
   fun j hj => lookupActiveQueue_erase_ne qs qIdx j hj⟩

/-- Phase 1a `stepSplitQueue` ALWAYS preserves `st.cfg`. -/
@[oasis_helper] theorem stepSplitQueue_preserves_cfg
    (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState) (act : SplitQueueAction) :
    (stepSplitQueue pol ram st act).1.cfg = st.cfg := by
  unfold stepSplitQueue
  split
  · rfl
  · cases act with
    | resetQueue => rfl
    | kick availIdx =>
      dsimp only
      split <;> rfl
    | popAvail availIdx availHead directDescs indDescs =>
      dsimp only
      repeat (first | rfl | split)
    | completeUsed headIdx bytesWritten =>
      dsimp only
      repeat (first | rfl | split)
    | checkUsedNotify availFlags usedEvent =>
      dsimp only
      repeat (first | rfl | split)
    | updateAvailEvent newUsedFlags newAvailEvent =>
      dsimp only
      repeat (first | rfl | split)

/-- Phase 1a `stepPackedQueue` ALWAYS preserves `st.cfg`. -/
@[oasis_helper] theorem stepPackedQueue_preserves_cfg
    (pol : QueuePolicy) (ram : RamLayout) (st : PackedDevState) (act : PackedQueueAction) :
    (stepPackedQueue pol ram st act).1.cfg = st.cfg := by
  unfold stepPackedQueue
  split
  · rfl
  · cases act with
    | resetQueue => rfl
    | kick notifOff notifWrap =>
      dsimp only
      repeat (first | rfl | split)
    | popAvail directDescs indDescs =>
      dsimp only
      repeat (first | rfl | split)
    | completeUsed bufferId bytesWritten =>
      dsimp only
      repeat (first | rfl | split)
    | checkUsedNotify mode eventOff =>
      dsimp only
      repeat (first | rfl | split)


end LeanVirtio.Transport
