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
Strong Theorems for Virtqueue Driver & Device State Machines
(§2.7 Split & §2.8 Packed):
1. Shared-ring array-to-oracle bridges (`oracleOfSplitList_indexedDescs`,
   `oracleOfPackedList_indexedDescs`), indirect-table map lemmas (`setIndTable_lookup_self`,
   `setIndTable_lookup_ne`), deferred head-flag staging equivalence
   (`packedDrvWriteTailThenHead_eq_writeIndexedEntries`), and cyclic modular-window arithmetic.
2. Architectural single-writer ring separation (`stepSplitCoupled_driver_preserves_deviceArea`,
   `stepSplitDevice_preserves_driverAndDescArea`, `stepPackedCoupled_driver_preserves_deviceEvent`,
   `stepPackedDevice_preserves_driverEvent`).
3. Algebraic out-of-order Packed wrap-counter permutation invariance (`packed_advance_foldl_perm_invariant`)
   and bidirectional notification progress / no-lost-wakeup theorems across both Split (§2.7.7,
   §2.7.10) and Packed (§2.8.10, §2.8.16) Virtqueues (`splitDrvCheckAvailNotify_armed_fires`,
   `splitDevCheckUsedNotify_armed_fires`, `packedDrvCheckAvailNotify_armed_fires`,
   `packedDevCheckUsedNotify_armed_fires`).
4. Machine-checked counterexample theorems documenting newly discovered OASIS VIRTIO 1.4
   specification defects (§2.7.14 inverted polling loop, §2.8.21.1 missing wrap-to-0 reset,
   §2.8.16 / §2.8.22 duplicate active `bufferId` out-of-order desynchronization, §2.8.10 vs.
   §2.8.6 multi-descriptor `DESC` point-check miss, and §2.7.7.2 vs. §2.7.9 `IN_ORDER` batch
   `used_event` skip).
-/

module

public import LeanVirtio.Spec.Virtqueue
import all LeanVirtio.Spec.Virtqueue
public import LeanVirtio.Proofs.Virtqueue.Split.Layout
import all LeanVirtio.Proofs.Virtqueue.Split.Layout
public import LeanVirtio.Proofs.Virtqueue.Packed.Layout
import all LeanVirtio.Proofs.Virtqueue.Packed.Layout
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Queue
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Queue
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

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## 1. Shared-Ring Indexing, Indirect-Table Map, Deferred Head Staging, & Cyclic Window Lemmas -/

@[oasis_helper] theorem find_indexedFrom_eq {α : Type} (xs : List α) (k idx : Nat) :
    ((indexedFrom k xs).find? (fun p => p.1 == idx)).map Prod.snd =
      if idx < k then none else xs[idx - k]? := by
  induction xs generalizing k with
  | nil =>
    simp [indexedFrom]
  | cons x rest ih =>
    unfold indexedFrom
    by_cases hlt : idx < k
    · have hne : (k == idx) = false := by simp; omega
      have hlt' : idx < k + 1 := by omega
      simp [List.find?, hne, ih (k + 1), hlt, hlt']
    · by_cases heq : k = idx
      · subst heq
        simp [List.find?]
      · have hne : (k == idx) = false := by simp; omega
        have hlt' : ¬ (idx < k + 1) := by omega
        have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
        simp [List.find?, hne, ih (k + 1), hlt, hlt', hsub]

/-- `oracleOfSplitList (indexedDescs tbl)` is equivalent at every step and index
    to 0-based table lookup `tbl[idx]?`. -/
@[oasis_helper] theorem oracleOfSplitList_indexedDescs (tbl : List SplitDesc) (step : StepIdx) (idx : Nat) :
    oracleOfSplitList (indexedDescs tbl) step idx = tbl[idx]? := by
  unfold oracleOfSplitList indexedDescs
  rw [find_indexedFrom_eq tbl 0 idx]
  simp

/-- `oracleOfPackedList (indexedDescs ring)` is equivalent at every step and index to 0-based
    descriptor-ring lookup `ring[idx]?`. -/
@[oasis_helper] theorem oracleOfPackedList_indexedDescs (ring : List PackedDesc) (step : StepIdx) (idx : Nat) :
    oracleOfPackedList (indexedDescs ring) step idx = ring[idx]? := by
  unfold oracleOfPackedList indexedDescs
  rw [find_indexedFrom_eq ring 0 idx]
  simp

@[simp, oasis_helper]
theorem setIndTable_lookup_self {α : Type}
    (indTables : List (Nat × List (Nat × α))) (key : Nat) (tbl : List (Nat × α)) :
    lookupIndTable (setIndTable indTables key tbl) key = tbl := by
  unfold setIndTable lookupIndTable
  simp [List.find?]

@[oasis_helper] theorem setIndTable_lookup_ne {α : Type}
    (indTables : List (Nat × List (Nat × α))) (key k : Nat)
    (tbl : List (Nat × α)) (hne : key ≠ k) :
    lookupIndTable (setIndTable indTables key tbl) k = lookupIndTable indTables k := by
  unfold setIndTable lookupIndTable
  have hne_b : (key == k) = false := beq_false_of_ne hne
  simp only [List.find?, hne_b]
  have hfilt : ∀ (xs : List (Nat × List (Nat × α))),
      (xs.filter (fun p => p.1 != key)).find? (fun p => p.1 == k) =
        xs.find? (fun p => p.1 == k) := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x rs ihr =>
      rw [List.filter_cons]
      cases hxs : (x.1 != key)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hx_eq : x.1 = key := by revert hxs; simp
        have hxk : (x.1 == k) = false := by rw [hx_eq]; exact hne_b
        simp only [List.find?, hxk]
        exact ihr
      · simp only [↓reduceIte, List.find?]
        cases x.1 == k
        · exact ihr
        · rfl
  rw [hfilt]

@[simp, oasis_helper]
theorem writeIndexedEntries_length {α : Type} (tbl : List α) (pairs : List (Nat × α)) :
    (writeIndexedEntries tbl pairs).length = tbl.length := by
  induction pairs generalizing tbl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨idx, v⟩
    unfold writeIndexedEntries
    rw [ih, List.length_set]

@[oasis_helper] theorem writeIndexedEntries_getElem?_not_mem {α : Type} (tbl : List α)
    (pairs : List (Nat × α)) (i : Nat) (hnot : i ∉ pairs.map Prod.fst) :
    (writeIndexedEntries tbl pairs)[i]? = tbl[i]? := by
  induction pairs generalizing tbl with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨idx, v⟩
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    unfold writeIndexedEntries
    rw [ih (tbl.set idx v) hnot.2, List.getElem?_set]
    have hne : idx ≠ i := Ne.symm hnot.1
    simp [hne]

@[oasis_helper] theorem writeIndexedEntries_getElem?_of_nodup {α : Type} (tbl : List α)
    (pairs : List (Nat × α)) (hnodup : (pairs.map Prod.fst).Nodup)
    (hbnd : ∀ p ∈ pairs, p.1 < tbl.length) :
    ∀ p ∈ pairs, (writeIndexedEntries tbl pairs)[p.1]? = some p.2 := by
  induction pairs generalizing tbl with
  | nil =>
    intro p hp; cases hp
  | cons hd rest ih =>
    rcases hd with ⟨idx, v⟩
    simp only [List.map_cons, List.nodup_cons] at hnodup
    intro p hp
    simp only [List.mem_cons] at hp
    unfold writeIndexedEntries
    rcases hp with rfl | hmem
    · rw [writeIndexedEntries_getElem?_not_mem (tbl.set idx v) rest idx hnodup.1]
      have hlt : idx < tbl.length := hbnd (idx, v) List.mem_cons_self
      rw [List.getElem?_set_self hlt]
    · apply ih (tbl.set idx v) hnodup.2
      · intro q hq
        rw [List.length_set]
        exact hbnd q (List.mem_cons_of_mem _ hq)
      · exact hmem

/-- **Deferred Head-Flag Publication Equivalence (§2.8.17, §2.8.21.3)**:
    Writing tail descriptors `[1 .. n-1]` into `descRing` first and writing head descriptor `0`
    last (`packedDrvWriteTailThenHead`) produces the exact same descriptor ring as sequential
    writes whenever the chain's slot indices are pairwise distinct. -/
@[oasis_helper] theorem packedDrvWriteTailThenHead_eq_writeIndexedEntries (descRing : List PackedDesc)
    (pairs : List (Nat × PackedDesc)) (hnodup : (pairs.map Prod.fst).Nodup) :
    packedDrvWriteTailThenHead descRing pairs = writeIndexedEntries descRing pairs := by
  cases pairs with
  | nil => rfl
  | cons hd tl =>
    cases tl with
    | nil => rfl
    | cons hd2 tl2 =>
      rcases hd with ⟨i0, d0⟩
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hlhs : packedDrvWriteTailThenHead descRing ((i0, d0) :: hd2 :: tl2) =
          (writeIndexedEntries descRing (hd2 :: tl2)).set i0 d0 := rfl
      have hrhs : writeIndexedEntries descRing ((i0, d0) :: hd2 :: tl2) =
          writeIndexedEntries (descRing.set i0 d0) (hd2 :: tl2) := rfl
      rw [hlhs, hrhs]
      apply List.ext_getElem?
      intro k
      by_cases hk : k = i0
      · subst hk
        rw [writeIndexedEntries_getElem?_not_mem (descRing.set k d0) (hd2 :: tl2) k hnodup.1]
        by_cases hlt : k < descRing.length
        · have hlt' : k < (writeIndexedEntries descRing (hd2 :: tl2)).length := by
            rw [writeIndexedEntries_length]; exact hlt
          rw [List.getElem?_set_self hlt', List.getElem?_set_self hlt]
        · have hge : descRing.length ≤ k := by omega
          have hge' : (writeIndexedEntries descRing (hd2 :: tl2)).length ≤ k := by
            rw [writeIndexedEntries_length]; exact hge
          rw [List.getElem?_eq_none (by rw [List.length_set]; exact hge'),
              List.getElem?_eq_none (by rw [List.length_set]; exact hge)]
      · have hne : i0 ≠ k := Ne.symm hk
        rw [List.getElem?_set_ne hne]
        have haux : ∀ (t1 t2 : List PackedDesc) (ps : List (Nat × PackedDesc)),
            t1.length = t2.length → t1[k]? = t2[k]? →
            (writeIndexedEntries t1 ps)[k]? = (writeIndexedEntries t2 ps)[k]? := by
          intro t1 t2 ps hlen hget
          induction ps generalizing t1 t2 with
          | nil => exact hget
          | cons p rest ihp =>
            rcases p with ⟨idx, v⟩
            unfold writeIndexedEntries
            apply ihp
            · simp [hlen]
            · by_cases hki : idx = k
              · subst hki
                by_cases hb : idx < t1.length
                · rw [List.getElem?_set_self hb, List.getElem?_set_self (by omega)]
                · rw [List.getElem?_eq_none (by rw [List.length_set]; omega),
                      List.getElem?_eq_none (by rw [List.length_set]; omega)]
              · rw [List.getElem?_set_ne hki, List.getElem?_set_ne hki, hget]
        exact haux descRing (descRing.set i0 d0) (hd2 :: tl2)
          (by simp) (by rw [List.getElem?_set_ne hne])

/-- Exact 16-bit modular subtraction over unbounded monotonic counters `b ≤ a` within `< 2^16`. -/
@[oasis_helper] theorem mod16Sub_ofNat_eq_sub {a b : Nat} (hle : b ≤ a) (hbound : a - b < U16_MOD) :
    (BitVec.ofNat 16 a - BitVec.ofNat 16 b).toNat = a - b := by
  unfold U16_MOD at hbound
  simp
  omega

/-- Two monotonic slot indices within `< size` of each other never collide modulo `size`. -/
@[oasis_helper] theorem mod_ne_of_lt_sub {size a b : Nat} (hab : a < b) (hdiff : b - a < size) :
    a % size ≠ b % size := by
  have hs : 0 < size := by omega
  intro heq
  have h1 := Nat.div_add_mod a size
  have h2 := Nat.div_add_mod b size
  rw [heq] at h1
  have hdiv_le : a / size ≤ b / size := Nat.div_le_div_right (by omega)
  by_cases hdeq : a / size = b / size
  · rw [hdeq] at h1; omega
  · have hdlt : a / size + 1 ≤ b / size := by omega
    have hmul : size * (a / size + 1) ≤ size * (b / size) := Nat.mul_le_mul_left size hdlt
    rw [Nat.mul_add, Nat.mul_one] at hmul
    omega

/-- `packedRingDistance` from any well-formed cursor `base` to `base.advance size d` (`d ≤ size`)
    equals `d` across both non-wrapping and wrap-toggling advances (§2.8.1, §2.8.16). -/
@[oasis_helper] theorem packedRingDistance_advance_eq {size : Nat} {base : PackedIndex} {d : Nat}
    (hwf : base.WF size) (hd : d ≤ size) :
    packedRingDistance size base (base.advance size d) = d := by
  obtain ⟨bi, bw⟩ := base
  have hbi : bi < size := hwf.1
  by_cases hlt : bi + d < size
  · rw [NotificationAux.advance_mk_of_lt bw hlt]
    unfold packedRingDistance
    simp
  · rw [NotificationAux.advance_mk_of_ge bw hbi (by omega) (by omega)]
    unfold packedRingDistance
    cases bw <;> simp <;> omega

/-- Exact membership characterization of `packedChainSlots`. -/
@[oasis_helper] theorem mem_packedChainSlots_iff {size start count s : Nat} (hs : 0 < size) :
    s ∈ packedChainSlots size start count ↔ ∃ i < count, s = (start + i) % size := by
  unfold packedChainSlots
  have hne : (size == 0) = false := by simp; omega
  simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi, rfl⟩

/-- Two integers in `[base .. base + size)` congruent modulo `size` are equal. -/
@[oasis_helper] theorem eq_of_mod_eq_in_window {size base a b : Nat}
    (ha_lo : base ≤ a) (ha_hi : a < base + size)
    (hb_lo : base ≤ b) (hb_hi : b < base + size)
    (hmod : a % size = b % size) : a = b := by
  by_cases hlt : a < b
  · exact False.elim (mod_ne_of_lt_sub hlt (by omega) hmod)
  · by_cases hgt : b < a
    · exact False.elim (mod_ne_of_lt_sub hgt (by omega) hmod.symm)
    · omega

@[oasis_helper] theorem packedChainSlots_nodup {size base count : Nat} (hs : 0 < size) (hle : count ≤ size) :
    (packedChainSlots size base count).Nodup := by
  unfold packedChainSlots
  have hne : (size == 0) = false := by simp; omega
  rw [ite_eq_right (by simp [hne])]
  have hinj : ∀ x ∈ List.range count, ∀ y ∈ List.range count,
      (base + x) % size = (base + y) % size → x = y := by
    intro x hx y hy hmod
    rw [List.mem_range] at hx hy
    have heq := eq_of_mod_eq_in_window (size := size) (base := base)
      (by omega) (by omega) (by omega) (by omega) hmod
    omega
  have hmap_nd : ∀ (xs : List Nat), xs.Nodup →
      (∀ x ∈ xs, ∀ y ∈ xs, (base + x) % size = (base + y) % size → x = y) →
      (xs.map (fun i => (base + i) % size)).Nodup := by
    intro xs hnd hinj_xs
    induction xs with
    | nil => exact List.nodup_nil
    | cons a rs ihr =>
      simp only [List.nodup_cons, List.map_cons, List.mem_map] at hnd ⊢
      refine ⟨?_, ihr hnd.2 (fun x hx y hy => hinj_xs x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))⟩
      rintro ⟨b, hb, hbm⟩
      have hab : a = b := hinj_xs a List.mem_cons_self b (List.mem_cons_of_mem _ hb) hbm.symm
      subst hab
      exact hnd.1 hb
  exact hmap_nd (List.range count) List.nodup_range hinj

@[oasis_helper] theorem packedChainSlots_length {size base count : Nat} (hs : 0 < size) :
    (packedChainSlots size base count).length = count := by
  unfold packedChainSlots
  have hne : (size == 0) = false := by simp; omega
  simp [hne]

@[oasis_helper] theorem packedChainSlots_inOrder_step {size base count k : Nat}
    (hs : 0 < size) (hk : k + 1 < (packedChainSlots size base count).length) :
    let run := packedChainSlots size base count
    run[k + 1] =
      (if run[k]'(Nat.lt_trans (Nat.lt_succ_self k) hk) + 1 = size then 0
       else run[k]'(Nat.lt_trans (Nat.lt_succ_self k) hk) + 1) := by
  intro run
  have hne : (size == 0) = false := by simp; omega
  have hget : ∀ j (hj : j < run.length), run[j]'hj = (base + j) % size := by
    intro j hj
    dsimp only [run, packedChainSlots]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, List.getElem_map, List.getElem_range]
  rw [hget (k + 1) hk, hget k (Nat.lt_trans (Nat.lt_succ_self k) hk)]
  have hmod_lt : (base + k) % size < size := Nat.mod_lt _ hs
  have hstep_mod : (base + (k + 1)) % size = ((base + k) % size + 1) % size := by
    have : base + (k + 1) = (base + k) + 1 := by omega
    rw [this, Nat.mod_add_mod]
  rw [hstep_mod]
  by_cases hlast : (base + k) % size + 1 = size
  · simp [hlast]
  · rw [ite_eq_right hlast, Nat.mod_eq_of_lt (by omega)]

/-- `packedEncodeAvailFlags` and `packedEncodeUsedFlags` coincide with `Strong.markAvailFlags`
    and `Strong.markUsedFlags`. -/
@[oasis_helper] theorem packedEncodeAvailFlags_eq_markAvailFlags (f : BitVec 16) (w : Bool) :
    packedEncodeAvailFlags f w = markAvailFlags f w := rfl

@[oasis_helper] theorem packedEncodeUsedFlags_eq_markUsedFlags (f : BitVec 16) (w : Bool) :
    packedEncodeUsedFlags f w = markUsedFlags f w := rfl

/-- **Algebraic Out-of-Order Wrap-Counter Folding Identity (§2.8.1, §2.8.12, §2.8.22)**:
    Sequentially advancing a Packed Virtqueue cursor `(index, wrapCounter)` across any list of
    request slot counts `l` equals a single advance by `l.sum`. -/
@[oasis_helper] theorem packed_advance_foldl_eq_advance_sum
    (size : Nat) (l : List Nat) (cur : PackedIndex) :
    l.foldl (fun c s => c.advance size s) cur = cur.advance size l.sum := by
  induction l generalizing cur with
  | nil => simp [PackedIndex.advance]
  | cons s rest ih =>
    simp only [List.foldl_cons, List.sum_cons]
    rw [ih, ← PackedIndex.advance_add]

/-- **Algebraic Duality of Packed Out-of-Order Completion Across Arbitrary Permutations
    (§2.8.1, §2.8.12, §2.8.22)**:
    Whenever a batch of multi-descriptor requests with slot counts `l1` is published and popped in
    order (`l1`), and the Device completes / Driver consumes those requests in **any** permutation
    `l2` (`l1.Perm l2`), both the ring index and the 1-bit wrap counter converge to the exact same
    `PackedIndex` `(index, wrapCounter)`. -/
@[oasis_helper] theorem packed_advance_foldl_perm_invariant
    (size : Nat) {l1 l2 : List Nat} (hperm : l1.Perm l2) (cur : PackedIndex) :
    l1.foldl (fun c s => c.advance size s) cur =
      l2.foldl (fun c s => c.advance size s) cur := by
  have hsum : l1.sum = l2.sum := by
    induction hperm with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap _ _ _ => simp [Nat.add_left_comm]
    | trans _ _ ih1 ih2 => exact Eq.trans ih1 ih2
  rw [packed_advance_foldl_eq_advance_sum, packed_advance_foldl_eq_advance_sum, hsum]

/-- Two-chain specialization of `packed_advance_foldl_perm_invariant`: out-of-order completion of
    two chains of arbitrary slot counts `s1` and `s2` reaches the exact same `(index, wrapCounter)`. -/
@[oasis_helper] theorem packed_out_of_order_two_chains_wrap_counter_convergence
    (cur : PackedIndex) (size s1 s2 : Nat) :
    (cur.advance size s2).advance size s1 = (cur.advance size s1).advance size s2 :=
  packed_advance_foldl_perm_invariant size (List.Perm.swap s1 s2 []) cur

/-! ## 2. Architectural Single-Writer Ring Separation Theorems (§2.7, §2.8) -/

@[oasis_helper] theorem splitDrvPublishDirectBuffer_preserves_deviceArea
    {pol : QueuePolicy} {ram : RamLayout} {ring ring' : SplitSharedRing}
    {drv drv' : SplitDriverState} {readable writable : List GuestRange}
    {req : SplitDrvActiveReq}
    (h : splitDrvPublishDirectBuffer pol ram ring drv readable writable = some (ring', drv', req)) :
    ring'.usedFlags = ring.usedFlags ∧
    ring'.usedIdx = ring.usedIdx ∧
    ring'.usedRing = ring.usedRing ∧
    ring'.availEvent = ring.availEvent := by
  unfold splitDrvPublishDirectBuffer at h
  dsimp only at h
  repeat (split at h <;> try cases h)
  exact ⟨rfl, rfl, rfl, rfl⟩

@[oasis_helper] theorem splitDrvPublishIndirect_preserves_deviceArea
    {pol : QueuePolicy} {ram : RamLayout} {ring ring' : SplitSharedRing}
    {drv drv' : SplitDriverState} {indTableAddr : Addr} {readable writable : List GuestRange}
    {req : SplitDrvActiveReq}
    (h : splitDrvPublishIndirect pol ram ring drv indTableAddr readable writable = some (ring', drv', req)) :
    ring'.usedFlags = ring.usedFlags ∧
    ring'.usedIdx = ring.usedIdx ∧
    ring'.usedRing = ring.usedRing ∧
    ring'.availEvent = ring.availEvent := by
  unfold splitDrvPublishIndirect at h
  dsimp only at h
  repeat (split at h <;> try cases h)
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Split Single-Writer Separation (Driver → Device Area, §2.7)**:
    Every Driver action in `stepSplitCoupled` (`drvPublishDirect`, `drvPublishIndirect`,
    `drvCheckAndKick`, `drvReceiveUsedNotify`, `drvConsumeUsed`, `drvSetUsedNotifyHints`)
    leaves the Device Area (`usedFlags`, `usedIdx`, `usedRing`, `availEvent`) unmodified. -/
@[oasis_helper] theorem stepSplitCoupled_driver_preserves_deviceArea
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld) (act : SplitCoupledAction)
    (hdrv : match act with
      | .drvPublishDirect _ _ | .drvPublishIndirect _ _ _ | .drvCheckAndKick _
      | .drvReceiveUsedNotify | .drvConsumeUsed | .drvSetUsedNotifyHints _ _ => True
      | _ => False) :
    let r' := (stepSplitCoupled pol ram w act).1.ring
    r'.usedFlags = w.ring.usedFlags ∧
    r'.usedIdx = w.ring.usedIdx ∧
    r'.usedRing = w.ring.usedRing ∧
    r'.availEvent = w.ring.availEvent := by
  cases act <;> try contradiction
  · dsimp only [stepSplitCoupled]
    cases h : splitDrvPublishDirectBuffer pol ram w.ring w.drv _ _ with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ => exact splitDrvPublishDirectBuffer_preserves_deviceArea h
  · dsimp only [stepSplitCoupled]
    cases h : splitDrvPublishIndirect pol ram w.ring w.drv _ _ _ with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some _ => exact splitDrvPublishIndirect_preserves_deviceArea h
  · dsimp only [stepSplitCoupled, stepSplitDevice]
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only [stepSplitCoupled]
    cases splitDrvConsumeUsed w.ring w.drv <;> exact ⟨rfl, rfl, rfl, rfl⟩
  · dsimp only [stepSplitCoupled]
    cases h : splitDrvSetUsedNotifyHints w.ring w.drv _ _ with
    | none => exact ⟨rfl, rfl, rfl, rfl⟩
    | some ring' =>
      unfold splitDrvSetUsedNotifyHints at h
      split at h
      · cases h
      · injection h with hring; subst hring; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **Split Single-Writer Separation (Device → Descriptor & Driver Areas, §2.7)**:
    Every Device step in `stepSplitDevice` leaves the Descriptor Area (`descTable`, `indTables`)
    and Driver Area (`availFlags`, `availIdx`, `availRing`, `usedEvent`) completely unmodified. -/
@[oasis_helper] theorem stepSplitDevice_preserves_driverAndDescArea
    (pol : QueuePolicy) (ram : RamLayout) (ring : SplitSharedRing)
    (dev : SplitDevState) (act : SplitDeviceAction) :
    let r' := (stepSplitDevice pol ram ring dev act).1
    r'.descTable = ring.descTable ∧
    r'.indTables = ring.indTables ∧
    r'.availFlags = ring.availFlags ∧
    r'.availIdx = ring.availIdx ∧
    r'.availRing = ring.availRing ∧
    r'.usedEvent = ring.usedEvent := by
  cases act with
  | kick => simp [stepSplitDevice, stepSplitDeviceWithCommitEvents]
  | popAvail =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    split <;> simp
  | completeUsed headIdx bytesWritten =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    cases (stepSplitQueue pol ram dev (.completeUsed headIdx bytesWritten)).2 <;>
      simp [applySplitUsedCommit_emitSplitUsedCommit_eq]
  | checkUsedNotify => simp [stepSplitDevice, stepSplitDeviceWithCommitEvents]
  | updateAvailEvent newUsedFlags newAvailEvent =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    cases (stepSplitQueue pol ram dev (.updateAvailEvent newUsedFlags newAvailEvent)).2 <;> simp

@[oasis_helper] theorem packedDrvPublishDirect_preserves_deviceEvent
    {pol : QueuePolicy} {ram : RamLayout} {ring ring' : PackedSharedRing}
    {drv drv' : PackedDriverState} {bufferId : Nat} {readable writable : List GuestRange}
    {req : PackedDrvActiveReq}
    (h : packedDrvPublishDirect pol ram ring drv bufferId readable writable = some (ring', drv', req)) :
    ring'.deviceEventMode = ring.deviceEventMode ∧
    ring'.deviceEventOff = ring.deviceEventOff := by
  unfold packedDrvPublishDirect at h
  dsimp only at h
  repeat (split at h <;> try cases h)
  exact ⟨rfl, rfl⟩

@[oasis_helper] theorem packedDrvPublishIndirect_preserves_deviceEvent
    {pol : QueuePolicy} {ram : RamLayout} {ring ring' : PackedSharedRing}
    {drv drv' : PackedDriverState} {bufferId : Nat} {indTableAddr : Addr}
    {readable writable : List GuestRange} {req : PackedDrvActiveReq}
    (h : packedDrvPublishIndirect pol ram ring drv bufferId indTableAddr readable writable =
      some (ring', drv', req)) :
    ring'.deviceEventMode = ring.deviceEventMode ∧
    ring'.deviceEventOff = ring.deviceEventOff := by
  unfold packedDrvPublishIndirect at h
  dsimp only at h
  repeat (split at h <;> try cases h)
  exact ⟨rfl, rfl⟩

/-- **Packed Single-Writer Separation (Driver → Device Event Suppression, §2.8, §2.8.10)**:
    Every Driver action in `stepPackedCoupled` (`drvPublishDirect`, `drvPublishIndirect`,
    `drvCheckAndKick`, `drvConsumeUsed`, `drvSetEventSuppression`) leaves Device Event
    Suppression (`deviceEventMode`, `deviceEventOff`) completely unmodified. -/
@[oasis_helper] theorem stepPackedCoupled_driver_preserves_deviceEvent
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld) (act : PackedCoupledAction)
    (hdrv : match act with
      | .drvPublishDirect _ _ _ | .drvPublishIndirect _ _ _ _ | .drvCheckAndKick _
      | .drvConsumeUsed | .drvSetEventSuppression _ _ => True
      | _ => False) :
    let r' := (stepPackedCoupled pol ram w act).1.ring
    r'.deviceEventMode = w.ring.deviceEventMode ∧
    r'.deviceEventOff = w.ring.deviceEventOff := by
  cases act <;> try contradiction
  · dsimp only [stepPackedCoupled]
    cases h : packedDrvPublishDirect pol ram w.ring w.drv _ _ _ with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact packedDrvPublishDirect_preserves_deviceEvent h
  · dsimp only [stepPackedCoupled]
    cases h : packedDrvPublishIndirect pol ram w.ring w.drv _ _ _ _ with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact packedDrvPublishIndirect_preserves_deviceEvent h
  · dsimp only [stepPackedCoupled]
    cases (packedDrvCheckAvailNotify w.ring w.drv).2.1 || _ <;>
      simp [stepPackedDevice]
  · dsimp only [stepPackedCoupled]
    cases packedDrvConsumeUsed w.ring w.drv <;> exact ⟨rfl, rfl⟩
  · dsimp only [stepPackedCoupled]
    cases h : packedDrvSetEventSuppression w.ring w.drv _ _ with
    | none => exact ⟨rfl, rfl⟩
    | some ring' =>
      unfold packedDrvSetEventSuppression at h
      split at h
      · cases h
      · injection h with hring; subst hring; exact ⟨rfl, rfl⟩

/-- **Packed Single-Writer Separation (Device → Indirect Tables & Driver Event Suppression, §2.8, §2.8.10)**:
    `stepPackedDevice` never modifies `indTables` or Driver Event Suppression
    (`driverEventMode`, `driverEventOff`). -/
@[oasis_helper] theorem stepPackedDevice_preserves_driverEvent
    (pol : QueuePolicy) (ram : RamLayout) (ring : PackedSharedRing)
    (dev : PackedDevState) (act : PackedDeviceAction) :
    let r' := (stepPackedDevice pol ram ring dev act).1
    r'.indTables = ring.indTables ∧
    r'.driverEventMode = ring.driverEventMode ∧
    r'.driverEventOff = ring.driverEventOff := by
  cases act with
  | kick _ _ => simp [stepPackedDevice]
  | popAvail => simp [stepPackedDevice]
  | completeUsed bid bw =>
    dsimp only [stepPackedDevice]
    cases (stepPackedQueue pol ram dev (.completeUsed bid bw)).2 <;> simp
  | checkUsedNotify => simp [stepPackedDevice]
  | updateDeviceEvent _ _ =>
    dsimp only [stepPackedDevice]
    split
    · simp
    · split <;> simp

/-! ## 3. Bidirectional Notification Progress Theorems (§2.7.7, §2.7.10, §2.8.10, §2.8.16) -/

/-- **Split Driver → Device Kick Progress (No Lost Kick, §2.7.10.1, §2.7.13.4)**:
    Whenever the Driver has exposed `k > 0` new available entries since its last notification check
    (`drv.availIdxShadow = drv.lastNotifiedAvail + BitVec.ofNat 16 k`), if the Device has armed
    available-buffer notifications at `availEvent = drv.lastNotifiedAvail` (under `EVENT_IDX`) or
    cleared `VIRTQ_USED_F_NO_NOTIFY` (`usedFlags = 0`, without `EVENT_IDX`), then
    `splitDrvCheckAvailNotify` **unconditionally returns `true`** across both sub-lap (`k < 2^16`)
    and multi-lap (`k ≥ 2^16`) batches. -/
@[oasis_helper] theorem splitDrvCheckAvailNotify_armed_fires
    (ring : SplitSharedRing) (drv : SplitDriverState)
    (hpos : drv.publishedSinceNotify > 0)
    (hadv : drv.availIdxShadow = drv.lastNotifiedAvail + BitVec.ofNat 16 drv.publishedSinceNotify)
    (harmed : if drv.cfg.features.eventIdx then
                ring.availEvent = drv.lastNotifiedAvail
              else
                ring.usedFlags = 0) :
    (splitDrvCheckAvailNotify ring drv).2 = true := by
  unfold splitDrvCheckAvailNotify splitDrvStatefulShouldNotify
  have hnz : (drv.publishedSinceNotify == 0) = false := by simp; omega
  rw [hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hei : drv.cfg.features.eventIdx
  · simp only [hei, Bool.false_eq_true, ↓reduceIte] at harmed ⊢
    simp [harmed, VIRTQ_USED_F_NO_NOTIFY]
  · simp only [hei, ↓reduceIte] at harmed ⊢
    by_cases hlap : drv.publishedSinceNotify ≥ U16_MOD
    · simp [hlap]
    · have hk_lt : drv.publishedSinceNotify < U16_MOD := by omega
      rw [harmed, hadv]
      have hfire : virtqNeedEvent drv.lastNotifiedAvail
          (drv.lastNotifiedAvail + BitVec.ofNat 16 drv.publishedSinceNotify)
          drv.lastNotifiedAvail = true := by
        rw [T5_virtqNeedEvent_iff_step_crossed _ _ _ hk_lt]
        exact ⟨0, hpos, by simp⟩
      simp [hfire]

/-- **Split Device → Driver Notification Progress (No Lost Wakeup, §2.7.7.2)**:
    Whenever a non-faulted Split Device has completed `k > 0` entries since its last notification
    check (`dev.nextUsed = dev.lastCheckedUsed + BitVec.ofNat 16 k`, `dev.completedSinceCheck = k`),
    if the Driver has armed used-buffer notifications (`usedEvent = dev.lastCheckedUsed` under
    `EVENT_IDX`, or `availFlags = 0` without `EVENT_IDX`, with valid `availFlags`), then
    `stepSplitDevice ... .checkUsedNotify` **unconditionally returns `.notified true`** across
    both sub-lap (`k < 2^16`) and multi-lap (`k ≥ 2^16`) batches. -/
@[oasis_helper] theorem splitDevCheckUsedNotify_armed_fires
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : SplitSharedRing) (dev : SplitDevState)
    (hnr : dev.needsReset = false)
    (hflags_ok : splitDevCheckAvailFlagsOk ring.availFlags = true)
    (hpos : dev.completedSinceCheck > 0)
    (hadv : dev.nextUsed = dev.lastCheckedUsed + BitVec.ofNat 16 dev.completedSinceCheck)
    (harmed : if dev.cfg.features.eventIdx then
                ring.usedEvent = dev.lastCheckedUsed
              else
                ring.availFlags = 0) :
    (stepSplitDevice pol ram ring dev .checkUsedNotify).2.2 = .notified true := by
  dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
  unfold stepSplitQueue
  have hnotReset : (SplitQueueAction.checkUsedNotify ring.availFlags ring.usedEvent != .resetQueue) = true := rfl
  simp only [hnotReset, hnr, Bool.false_eq_true, ↓reduceIte,
    hflags_ok, Bool.not_true, Bool.and_false]
  congr 1
  unfold splitStatefulShouldNotify
  have hknz : (dev.completedSinceCheck == 0) = false := by simp; omega
  rw [hknz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  cases hei : dev.cfg.features.eventIdx
  · simp only [hei, Bool.false_eq_true, ↓reduceIte] at harmed ⊢
    simp [harmed, VIRTQ_AVAIL_F_NO_INTERRUPT]
  · simp only [hei, ↓reduceIte] at harmed ⊢
    by_cases hlap : dev.completedSinceCheck ≥ U16_MOD
    · simp [hlap]
    · rw [harmed, hadv]
      have hfire : virtqNeedEvent dev.lastCheckedUsed
          (dev.lastCheckedUsed + BitVec.ofNat 16 dev.completedSinceCheck)
          dev.lastCheckedUsed = true := by
        rw [T5_virtqNeedEvent_iff_step_crossed _ _ _ (by omega)]
        exact ⟨0, hpos, by simp⟩
      simp [hfire]

/-- Shared cyclic distance helper for Packed `.Desc` event suppression armed at `base`:
    for any `0 < k < 2 * size` and `base.WF size`, advancing `k` slots from `base` crosses `base`. -/
@[oasis_helper] theorem packedDescEvent_armed_at_start_fires
    {size k : Nat} {base : PackedIndex}
    (hwf : base.WF size) (hpos : 0 < k) (hlt : k < 2 * size) :
    packedShouldSendNotify .Desc size base base (base.advance size k) = true := by
  have hbi_bnd : base.index < size := hwf.1
  unfold packedShouldSendNotify
  have hidx_lt : ¬ (base.index ≥ size) := by omega
  simp only [hidx_lt, ↓reduceIte]
  have hself : packedRingDistance size base base = 0 := by
    unfold packedRingDistance; simp
  rw [hself]
  let dst := base.advance size k
  have hdst_wf : dst.WF size := PackedIndex.advance_wf hwf k
  have hadv_ne : dst ≠ base := by
    intro heq
    have h0 : base.advance size 0 = base := rfl
    rw [← h0] at heq
    have hinj := PackedIndex.advance_injective_lt hwf hlt (by omega) heq
    omega
  have hdist_pos : packedRingDistance size base dst > 0 := by
    have hdi_bnd : dst.index < size := hdst_wf.1
    unfold packedRingDistance
    by_cases hw : base.wrapCounter == dst.wrapCounter
    · simp only [hw, ↓reduceIte]
      have hw_eq : base.wrapCounter = dst.wrapCounter := beq_iff_eq.mp hw
      have hi_ne : dst.index ≠ base.index := fun hieq =>
        hadv_ne (PackedIndex.ext hieq hw_eq.symm)
      by_cases hge : dst.index ≥ base.index
      · simp [hge]; omega
      · simp [hge]; omega
    · simp [hw]; omega
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨hdist_pos, hdist_pos⟩

/-- **Packed Driver → Device Kick Progress (No Lost Kick, §2.8.10, §2.8.21.2)**:
    Whenever the Driver has published `k > 0` descriptor slots since its last notification check
    (`drv.availCursor = drv.lastNotifiedAvail.advance drv.cfg.size k`, `drv.lastNotifiedAvail.WF drv.cfg.size`),
    if the Device has armed `DeviceEventSuppression` either in `.Enable` mode or in `.Desc` mode
    at `deviceEventOff = drv.lastNotifiedAvail`, then `packedDrvCheckAvailNotify` **unconditionally
    fires `shouldKick = true`** with valid §2.8.16 payload `(drv.availCursor.index, drv.availCursor.wrapCounter)`,
    across both single/multi-descriptor chains and multi-lap (`k ≥ 2 * size`) wraparounds! -/
@[oasis_helper] theorem packedDrvCheckAvailNotify_armed_fires
    (ring : PackedSharedRing) (drv : PackedDriverState)
    (hwf : drv.lastNotifiedAvail.WF drv.cfg.size)
    (hpos : drv.publishedSlotsSinceNotify > 0)
    (hcur : drv.availCursor = drv.lastNotifiedAvail.advance drv.cfg.size drv.publishedSlotsSinceNotify)
    (harmed : ring.deviceEventMode = .Enable ∨
              (ring.deviceEventMode = .Desc ∧ ring.deviceEventOff = drv.lastNotifiedAvail)) :
    let (_, shouldKick, notifOff, notifWrap) := packedDrvCheckAvailNotify ring drv
    shouldKick = true ∧
    packedDrvNotificationPayloadOk drv.availCursor notifOff notifWrap = true := by
  dsimp only [packedDrvCheckAvailNotify]
  refine ⟨?_, by unfold packedDrvNotificationPayloadOk; simp⟩
  unfold packedDrvStatefulShouldNotify
  have hnz : (drv.publishedSlotsSinceNotify == 0) = false := by simp; omega
  rw [hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases harmed with hEn | ⟨hDesc, hOff⟩
  · simp [hEn]
  · rw [hDesc, hOff]
    cases hei : drv.cfg.features.eventIdx
    · simp
    · simp only [↓reduceIte]
      by_cases hlap : drv.publishedSlotsSinceNotify ≥ 2 * drv.cfg.size
      · simp [hlap]
      · rw [hcur, packedDescEvent_armed_at_start_fires hwf hpos (by omega)]
        simp

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`):
    `packedDrvCheckAvailNotify` emits `(drv.availCursor.index, drv.availCursor.wrapCounter)`
    matching `drv.availCursor` (satisfying `packedDrvNotificationPayloadOk`), leaves
    `drv.availCursor` unchanged, and emits the same cursor payload on an immediate repeat call
    without publishing new descriptors. -/
@[model_check "packed.notify.drv_notification_payload_and_repeats", oasis_helper]
theorem packedDrvCheckAvailNotify_payload_and_repeat
    (ring : PackedSharedRing) (drv : PackedDriverState) :
    let (drv', _, notifOff, notifWrap) := packedDrvCheckAvailNotify ring drv
    notifOff = drv.availCursor.index ∧
    notifWrap = drv.availCursor.wrapCounter ∧
    packedDrvNotificationPayloadOk drv.availCursor notifOff notifWrap = true ∧
    drv'.availCursor = drv.availCursor ∧
    let (drv'', _, notifOff2, notifWrap2) := packedDrvCheckAvailNotify ring drv'
    notifOff2 = drv.availCursor.index ∧
    notifWrap2 = drv.availCursor.wrapCounter ∧
    drv''.availCursor = drv.availCursor := by
  simp [packedDrvCheckAvailNotify, packedDrvNotificationPayloadOk]

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`, MUST): When notifying the
    device, `packedDrvCheckAvailNotify` sets `(next_off, next_wrap)` to match the driver's next
    descriptor not yet made available (`drv.availCursor`). -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" obligation]
theorem packedDrvCheckAvailNotify_payload_matches_next_unavail
    (ring : PackedSharedRing) (drv : PackedDriverState) :
    packedDrvNotificationPayloadOk drv.availCursor
      (packedDrvCheckAvailNotify ring drv).2.2.1
      (packedDrvCheckAvailNotify ring drv).2.2.2 = true :=
  (packedDrvCheckAvailNotify_payload_and_repeat ring drv).2.2.1

/-- **Packed Device → Driver Notification Progress (No Lost Wakeup, §2.8.10)**:
    Whenever a non-faulted Packed Device has marked `k > 0` descriptor slots used since its last
    notification check (`dev.usedCursor = dev.lastCheckedUsed.advance dev.cfg.size k`,
    `dev.lastCheckedUsed.WF dev.cfg.size`), if the Driver has armed `DriverEventSuppression`
    (satisfying `packedDevCheckEventParamsOk`) either in `.Enable` mode or in `.Desc` mode at
    `driverEventOff = dev.lastCheckedUsed`, then `stepPackedDevice ... .checkUsedNotify`
    **unconditionally returns `.notified true`** across single/multi-descriptor lists and
    multi-lap (`k ≥ 2 * size`) wraparounds! -/
@[oasis_helper] theorem packedDevCheckUsedNotify_armed_fires
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : PackedSharedRing) (dev : PackedDevState)
    (hnr : dev.needsReset = false)
    (hparam : packedDevCheckEventParamsOk dev.cfg.features dev.cfg.size
                ring.driverEventMode ring.driverEventOff = true)
    (hwf : dev.lastCheckedUsed.WF dev.cfg.size)
    (hpos : dev.completedSinceCheck > 0)
    (hcur : dev.usedCursor = dev.lastCheckedUsed.advance dev.cfg.size dev.completedSinceCheck)
    (harmed : ring.driverEventMode = .Enable ∨
              (ring.driverEventMode = .Desc ∧ ring.driverEventOff = dev.lastCheckedUsed)) :
    (stepPackedDevice pol ram ring dev .checkUsedNotify).2.2 = .notified true := by
  dsimp only [stepPackedDevice]
  unfold stepPackedQueue
  have hnotReset : (PackedQueueAction.checkUsedNotify ring.driverEventMode ring.driverEventOff != .resetQueue) = true := rfl
  simp only [hnotReset, hnr, Bool.false_eq_true, ↓reduceIte,
    hparam, Bool.not_true, Bool.and_false]
  congr 1
  unfold packedStatefulShouldNotify
  have hnz : (dev.completedSinceCheck == 0) = false := by simp; omega
  rw [hnz]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases harmed with hEn | ⟨hDesc, hOff⟩
  · simp [hEn]
  · rw [hDesc, hOff]
    cases hei : dev.cfg.features.eventIdx
    · simp
    · simp only [↓reduceIte]
      by_cases hlap : dev.completedSinceCheck ≥ 2 * dev.cfg.size
      · simp [hlap]
      · rw [hcur, packedDescEvent_armed_at_start_fires hwf hpos (by omega)]
        simp

/-! ## 4. Machine-Checked Counterexamples for Newly Discovered OASIS VIRTIO 1.4 Defects -/

/-- Result of running the literal OASIS VIRTIO 1.4 §2.7.14 C polling loop (`split-ring.tex`
    lines 718–734), tracking final `last_seen_used`, notification-enable state, unexposed slot
    indices erroneously read when the ring is empty, and whether an unexposed slot was accessed. -/
structure OasisSec2714PollResult where
  lastSeenUsed         : BitVec 16
  notificationsEnabled : Bool
  consumedSlots        : List Nat
  readUnexposedSlot    : Bool
  deriving DecidableEq, Repr

/-- Literal operational transcription of the C polling loop printed in OASIS VIRTIO 1.4 §2.7.14
    (`split-ring.tex` lines 718–734), which writes `if (vq->last_seen_used != virtq->used.idx)`
    instead of `==` on both the outer check (line 721) and the post-`mb()` `break` check (line 725).
    Here `usedIdxAfterMb` models the `virtq->used.idx` value observed after `mb()`. -/
def oasisLiteralSec2714PollAux
    (queueSize : Nat) (usedIdxAfterMb : BitVec 16)
    (curUsedIdx lastSeenUsed : BitVec 16) (notifEnabled : Bool)
    (accSlots : List Nat) (readBogus : Bool) : Nat → OasisSec2714PollResult
  | 0 =>
    { lastSeenUsed         := lastSeenUsed
      notificationsEnabled := notifEnabled
      consumedSlots        := accSlots
      readUnexposedSlot    := readBogus }
  | fuel' + 1 =>
    if lastSeenUsed != curUsedIdx then
      if lastSeenUsed != usedIdxAfterMb then
        { lastSeenUsed         := lastSeenUsed
          notificationsEnabled := true
          consumedSlots        := accSlots
          readUnexposedSlot    := readBogus }
      else
        let bogusSlot := if queueSize == 0 then 0 else lastSeenUsed.toNat % queueSize
        oasisLiteralSec2714PollAux queueSize usedIdxAfterMb usedIdxAfterMb
          (lastSeenUsed + 1) false (accSlots ++ [bogusSlot]) true fuel'
    else
      let bogusSlot := if queueSize == 0 then 0 else lastSeenUsed.toNat % queueSize
      oasisLiteralSec2714PollAux queueSize usedIdxAfterMb curUsedIdx
        (lastSeenUsed + 1) notifEnabled (accSlots ++ [bogusSlot]) true fuel'

/-- Run the literal OASIS §2.7.14 C polling loop starting with used-buffer notifications disabled. -/
def oasisLiteralSec2714Poll
    (fuel queueSize : Nat) (lastSeenUsed usedIdx usedIdxAfterMb : BitVec 16) :
    OasisSec2714PollResult :=
  oasisLiteralSec2714PollAux queueSize usedIdxAfterMb usedIdx lastSeenUsed false [] false fuel

/-- Literal transcription of steps 9–10 of the OASIS §2.8.21.1 prose algorithm
    (`packed-ring.tex` lines 554–557):
    "9. If d is the last descriptor in the ring, toggle the Driver Ring Wrap Counter
     10. Otherwise, increment d to point at the next descriptor"
    (omitting `d := 0` when toggling the wrap counter at `d = size - 1`). -/
def oasisLiteralSec28211StepCursor (cur : PackedIndex) (size : Nat) : PackedIndex :=
  if cur.index + 1 == size then
    { index := cur.index, wrapCounter := !cur.wrapCounter }
  else
    { index := cur.index + 1, wrapCounter := cur.wrapCounter }

/-- **OASIS Spec Defect #12 (§2.7.14 *Receiving Used Buffers From The Device*)**:
    The C reference polling loop in OASIS VIRTIO 1.4 `split-ring.tex` (lines 718–734) writes
    `if (vq->last_seen_used != le16_to_cpu(virtq->used.idx))` (and repeats `!=` after `mb()` before
    `break;`) instead of `==`:
    1. **Non-empty Used Ring Stalls (`lastSeen ≠ usedIdx ∧ lastSeen ≠ usedIdxAfterMb`)**: Whenever
       used buffers ARE pending, the literal OASIS loop enters the re-arm block, enables
       notifications, executes `mb()`, sees `lastSeen != usedIdxAfterMb` still true, and immediately
       `break`s (`consumedSlots = []`, `lastSeenUsed = lastSeen`), consuming **zero** buffers!
    2. **Empty Used Ring Reads Unexposed Memory & Corrupts Cursor (`lastSeen = usedIdx = usedIdxAfterMb`)**:
       Whenever the used ring is empty, the outer `!=` guard is false, so the loop skips the
       re-enable block, reads the unexposed slot `lastSeen % queueSize`, increments `last_seen_used`
       to `lastSeen + 1`, and only then `break`s on the second iteration with a corrupted cursor
       (`lastSeen + 1 ≠ lastSeen`), whereas `splitDrvConsumeUsed` cleanly
       returns `none`! -/
@[oasis_helper] theorem oasis_defect_12_split_sec_2_7_14_inverted_loop
    (queueSize : Nat) (hsz : 0 < queueSize) (lastSeen usedIdx usedIdxAfterMb : BitVec 16) :
    (lastSeen ≠ usedIdx → lastSeen ≠ usedIdxAfterMb →
      oasisLiteralSec2714Poll (queueSize + 1) queueSize lastSeen usedIdx usedIdxAfterMb =
        { lastSeenUsed         := lastSeen
          notificationsEnabled := true
          consumedSlots        := []
          readUnexposedSlot    := false }) ∧
    (oasisLiteralSec2714Poll 2 queueSize lastSeen lastSeen lastSeen =
      { lastSeenUsed         := lastSeen + 1
        notificationsEnabled := true
        consumedSlots        := [lastSeen.toNat % queueSize]
        readUnexposedSlot    := true }) ∧
    (∀ (ring : SplitSharedRing) (drv : SplitDriverState),
      ring.usedIdx = drv.lastSeenUsed →
      splitDrvConsumeUsed ring drv = none) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hne1 hne2
    unfold oasisLiteralSec2714Poll oasisLiteralSec2714PollAux
    have hne1_b : (lastSeen != usedIdx) = true := bne_iff_ne.mpr hne1
    have hne2_b : (lastSeen != usedIdxAfterMb) = true := bne_iff_ne.mpr hne2
    simp [hne1_b, hne2_b]
  · unfold oasisLiteralSec2714Poll
    rw [oasisLiteralSec2714PollAux]
    have hself : (lastSeen != lastSeen) = false := by simp
    have hsz_b : (queueSize == 0) = false := by simp; omega
    simp only [hself, hsz_b, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rw [oasisLiteralSec2714PollAux]
    simp
  · intro ring drv heq
    simp [splitDrvConsumeUsed, heq]

/-- **OASIS Spec Defect #13a (§2.8.21.1 *Placing Available Buffers Into The Descriptor Ring*)**:
    Steps 9–10 of §2.8.21.1 (`packed-ring.tex` lines 554–557) state:
    - "9. If d is the last descriptor in the ring, toggle the Driver Ring Wrap Counter"
    - "10. Otherwise, increment d to point at the next descriptor"
    omitting `d := 0` in step 9! For every `size ≥ 2` and wrap counter `w`, at the last ring slot
    `cur = ⟨size - 1, w⟩`, literal §2.8.21.1 leaves `index = size - 1 ≠ 0`, diverging from the
    circular cursor `cur.stepOne size = ⟨0, !w⟩`. -/
@[oasis_helper] theorem oasis_defect_13a_packed_sec_2_8_21_1_wrap_cursor_stuck
    (size : Nat) (hsz : 2 ≤ size) (w : Bool) :
    let cur : PackedIndex := { index := size - 1, wrapCounter := w }
    oasisLiteralSec28211StepCursor cur size = { index := size - 1, wrapCounter := !w } ∧
    cur.stepOne size = { index := 0, wrapCounter := !w } ∧
    (oasisLiteralSec28211StepCursor cur size).index ≠ (cur.stepOne size).index := by
  dsimp only
  have hlast : (size - 1 + 1 == size) = true := by simp; omega
  have hsz0 : (size == 0) = false := by simp; omega
  have hge : size - 1 + 1 ≥ size := by omega
  refine ⟨?_, ?_, ?_⟩
  · unfold oasisLiteralSec28211StepCursor
    simp [hlast]
  · unfold PackedIndex.stepOne
    simp [hsz0, hge]
  · unfold oasisLiteralSec28211StepCursor PackedIndex.stepOne
    simp [hlast, hsz0, hge]
    omega

/-- **OASIS Spec Defect #13b (§2.8.16 & §2.8.22 Missing Normative Unique Active `Buffer ID` Rule)**:
    Nothing in OASIS §2.8's `\drivernormative` sections forbids a driver from reusing the same
    `Buffer ID` (`id = 7`) across two concurrently in-flight requests of different scatter-gather
    lengths (`slotCount = 1` at slot `0`, and `slotCount = 2` at slots `1, 2`). When the device
    completes the 2-slot request out-of-order first (§2.8.12), writing a single used descriptor
    with `id = 7` at `usedCursor = ⟨0, true⟩` and advancing `dev.usedCursor` by `2` to `⟨2, true⟩`
    (skipping slot `1`), the driver matching `id = 7` against its first active request (`slotCount = 1`)
    advances `drv.usedCursor` to `⟨1, true⟩`, where `ring[1]` is still an un-updated available
    tail slot (`packedDrvConsumeUsedDesc true ring[1] = none`), permanently wedging the queue! -/
@[oasis_helper] theorem oasis_defect_13b_packed_duplicate_buffer_id_ooo_desync :
    let cfg : VqConfig := {
      size := 4, features := { ringPacked := true },
      descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000 }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let pol : QueuePolicy := { QueuePolicy.oasisStrict with forbidInFlightCollision := false }
    let d0 : PackedDesc := { addr := 0x10000#64, len := 64#32, id := 7#16, flags := packedEncodeAvailFlags 0#16 true }
    let d1 : PackedDesc := { addr := 0x20000#64, len := 64#32, id := 0#16, flags := packedEncodeAvailFlags (VIRTQ_DESC_F_NEXT) true }
    let d2 : PackedDesc := { addr := 0x21000#64, len := 64#32, id := 7#16, flags := packedEncodeAvailFlags 0#16 true }
    let ring0 : PackedSharedRing := { (initPackedSharedRing cfg) with descRing := [d0, d1, d2, zeroPackedDesc] }
    let (ring1, dev1, outPopA) := stepPackedDevice pol ram ring0 (initPackedDevState cfg) .popAvail
    let (ring2, dev2, outPopB) := stepPackedDevice pol ram ring1 dev1 .popAvail
    let dev2Swapped : PackedDevState := { dev2 with inFlight := dev2.inFlight.reverse }
    let (ring3, dev3, outCompB) := stepPackedDevice pol ram ring2 dev2Swapped (.completeUsed 7 0)
    let drvBefore : PackedDriverState := {
      (initPackedDriverState cfg) with
      availCursor := ⟨3, true⟩
      usedSlotsInRing := 3
      activeReqs := [
        { bufferId := 7, slotCount := 1, readable := [⟨0x10000, 64⟩], writable := [], writableCap := 0 },
        { bufferId := 7, slotCount := 2, readable := [⟨0x20000, 64⟩, ⟨0x21000, 64⟩], writable := [], writableCap := 0 }
      ] }
    let stepConsume := packedDrvConsumeUsed ring3 drvBefore
    outPopA = .popped { wireId := 7#16, headSlot := 0, slotCount := 1, readable := [⟨0x10000, 64⟩], writable := [], writableCap := 0 } ∧
    outPopB = .popped { wireId := 7#16, headSlot := 1, slotCount := 2, readable := [⟨0x20000, 64⟩, ⟨0x21000, 64⟩], writable := [], writableCap := 0 } ∧
    outCompB = .completed 7 0 ⟨0, true⟩ ∧
    dev3.usedCursor = ⟨2, true⟩ ∧
    stepConsume.map (fun x => x.1.usedCursor) = some ⟨1, true⟩ ∧
    stepConsume.bind (fun x => packedDrvConsumeUsed ring3 x.1) = none := by
  decide

/-- **Universal Cursor Desynchronization Under Duplicate Active `Buffer ID`s (§2.8.16, §2.8.22)**:
    For **every** Packed ring size `size`, well-formed `usedCursor`, and pair of distinct slot counts
    `s1 ≠ s2` (`s1 < 2 * size`, `s2 < 2 * size`) sharing a `Buffer ID`, advancing `dev.usedCursor` by
    `s2` (out-of-order completion of the second request) while `drv.usedCursor` advances by `s1`
    (matching the first active entry with the duplicate `Buffer ID`) strictly desynchronizes
    `drv.usedCursor ≠ dev.usedCursor`. -/
@[oasis_helper] theorem oasis_defect_13b_packed_duplicate_buffer_id_ooo_desync_universal
    {size : Nat} {usedCursor : PackedIndex} {s1 s2 : Nat}
    (hwf : usedCursor.WF size)
    (hs1 : s1 < 2 * size) (hs2 : s2 < 2 * size) (hne : s1 ≠ s2) :
    usedCursor.advance size s1 ≠ usedCursor.advance size s2 := by
  intro heq
  exact hne (PackedIndex.advance_injective_lt hwf hs1 hs2 heq)

/-- **OASIS Spec Defect #15 (§2.8.10 vs. §2.8.6 Multi-Descriptor `RING_EVENT_FLAGS_DESC` Skip)**:
    §2.8.10 (`packed-ring.tex` lines 346–352) states that `RING_EVENT_FLAGS_DESC` triggers only
    "when this descriptor is made available/used respectively", while §2.8.6 (lines 224–225)
    states that for a multi-descriptor scatter-gather list (`slotCount ≥ 2`), the device "only
    writes out a single used descriptor for the whole list" at `oldUsed` and skips the remaining
    `slotCount - 1` descriptors without marking them used!
    For **every** `size ≥ 2` and well-formed `oldUsed`, if `eventOff = oldUsed.stepOne size` (the
    2nd slot of a 2-slot list), literal single-slot equality (`decide (oldUsed = eventOff)`) returns
    `false` (dropping the notification!), whereas cyclic interval crossing (`packedShouldSendNotify`)
    returns `true`. -/
@[oasis_helper] theorem oasis_defect_15_packed_desc_event_multislot_skip_loses_wakeup
    (size : Nat) (oldUsed : PackedIndex)
    (hsz : 2 ≤ size) (hwf : oldUsed.WF size) :
    let eventOff := oldUsed.stepOne size
    let newUsed  := oldUsed.advance size 2
    decide (oldUsed = eventOff) = false ∧
    packedShouldSendNotify .Desc size eventOff oldUsed newUsed = true := by
  dsimp only
  have hev_wf : (oldUsed.stepOne size).WF size := PackedIndex.stepOne_wf hwf
  refine ⟨?_, ?_⟩
  · apply decide_eq_false
    intro heq
    have heq' : oldUsed.advance size 0 = oldUsed.advance size 1 := heq
    have hinj := PackedIndex.advance_injective_lt hwf (by omega) (by omega) heq'
    omega
  · unfold packedShouldSendNotify
    have hnotge : ¬ ((oldUsed.stepOne size).index ≥ size) := by
      have hlt := hev_wf.1; omega
    simp only [hnotge, ↓reduceIte]
    have hstep1 : oldUsed.stepOne size = oldUsed.advance size 1 := rfl
    have hdist1 : packedRingDistance size oldUsed (oldUsed.stepOne size) = 1 := by
      rw [hstep1, packedRingDistance_advance_eq hwf (by omega)]
    have hdist2 : packedRingDistance size oldUsed (oldUsed.advance size 2) = 2 :=
      packedRingDistance_advance_eq hwf (by omega)
    rw [hdist1, hdist2]
    decide

/-- **OASIS Spec Defect #16 (§2.7.7.2 vs. §2.7.9 `VIRTIO_F_IN_ORDER` Batched `used.idx` Skip)**:
    §2.7.7.2 (`split-ring.tex` lines 373–376) states that under `VIRTIO_F_EVENT_IDX`, after writing
    a descriptor index into the used ring, "If the `idx` field in the used ring (which determined
    where that descriptor index was placed) was equal to `used_event`, the device MUST send a
    notification. Otherwise the device SHOULD NOT send a notification."
    Yet under `VIRTIO_F_IN_ORDER` (§2.7.9, lines 481–489), the device notifies a batch of
    `batchSize ≥ 2` buffers by writing **only one** used ring entry at `oldIdx` and incrementing
    `used.idx` directly to `oldIdx + batchSize`! When `usedEvent = oldIdx + 1`, the single entry's
    placement index `oldIdx` is never equal to `usedEvent`, so literal §2.7.7.2 suppresses the
    notification (`false`), whereas `virtqNeedEvent` (`virtq_need_event` in Appendix A) fires `true`! -/
@[oasis_helper] theorem oasis_defect_16_split_in_order_batch_skips_point_used_event
    (oldIdx : BitVec 16) (batchSize : Nat)
    (hb_ge : 2 ≤ batchSize) (hb_lt : batchSize < U16_MOD) :
    let usedEvent := oldIdx + 1
    let newIdx    := oldIdx + BitVec.ofNat 16 batchSize
    decide (oldIdx = usedEvent) = false ∧
    virtqNeedEvent usedEvent newIdx oldIdx = true := by
  dsimp only
  refine ⟨?_, ?_⟩
  · apply decide_eq_false
    intro heq
    have h1 := congrArg BitVec.toNat heq
    have hlt := oldIdx.isLt
    simp at h1
    omega
  · rw [T5_virtqNeedEvent_iff_step_crossed (oldIdx + 1) oldIdx batchSize hb_lt]
    exact ⟨1, by omega, by simp⟩

/-! ## 5. Shared Oracle-Subsumption & Keyed-List Lemmas for Closed-Loop Invariants -/

@[oasis_helper] theorem find?_pair_mem {α : Type} {entries : List (Nat × α)} {idx : Nat} {d : α}
    (h : (entries.find? (fun p => p.1 == idx)).map Prod.snd = some d) :
    (idx, d) ∈ entries := by
  induction entries with
  | nil => simp [List.find?] at h
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [List.find?] at h
    by_cases hk : k == idx
    · simp only [hk, Option.map_some, Option.some.injEq] at h
      have hkeq : k = idx := beq_iff_eq.mp hk
      subst hkeq; subst h
      exact List.mem_cons_self
    · simp only [hk] at h
      exact List.mem_cons_of_mem _ (ih h)

@[oasis_helper] theorem oracleOfSplitList_mem {entries : List (Nat × SplitDesc)} {step : StepIdx} {idx : Nat} {d : SplitDesc}
    (h : oracleOfSplitList entries step idx = some d) :
    (idx, d) ∈ entries :=
  find?_pair_mem h

@[oasis_helper] theorem oracleOfPackedList_mem {entries : List (Nat × PackedDesc)} {step : StepIdx} {idx : Nat} {d : PackedDesc}
    (h : oracleOfPackedList entries step idx = some d) :
    (idx, d) ∈ entries :=
  find?_pair_mem h

/-- Oracle subsumption for `walkSplitChainWithIndirect`: if `rd1` succeeds with `.ok vc` and `rd2`
    agrees with `rd1` on every `some` entry, `rd2` also succeeds with `.ok vc`. -/
@[oasis_helper] theorem walkSplitChainWithIndirect_mono_ok
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd1 rd2 : SplitDescOracle) (indRd : SplitIndirectOracle)
    (fuel : Nat) (step : StepIdx) (currIdx : Nat) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (vc : ValidatedChain)
    (hsub : ∀ s i d, rd1 s i = some d → rd2 s i = some d)
    (hok : walkSplitChainWithIndirect pol cfg ram rd1 indRd
      fuel step currIdx seenWrite readAcc writeAcc totalBytes = .ok vc) :
    walkSplitChainWithIndirect pol cfg ram rd2 indRd
      fuel step currIdx seenWrite readAcc writeAcc totalBytes = .ok vc := by
  induction fuel generalizing step currIdx seenWrite readAcc writeAcc totalBytes with
  | zero =>
    unfold walkSplitChainWithIndirect at hok
    cases hok
  | succ fuel' ih =>
    unfold walkSplitChainWithIndirect at hok ⊢
    by_cases hbnd : currIdx ≥ cfg.size
    · simp [hbnd] at hok
    · simp only [hbnd, ↓reduceIte] at hok ⊢
      cases hrd1 : rd1 step currIdx with
      | none => rw [hrd1] at hok; cases hok
      | some d =>
        rw [hrd1] at hok
        rw [hsub step currIdx d hrd1]
        dsimp only at hok ⊢
        by_cases hind : d.isIndirect
        · simp only [hind, ↓reduceIte] at hok ⊢
          exact hok
        · simp only [hind, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          by_cases hinOrd : cfg.features.inOrder && !splitRingInOrderNextOk cfg.size currIdx d
          · simp [hinOrd] at hok
          · simp only [hinOrd, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true
            change (if (!segOk) = true then _ else _) = _ at hok ⊢
            by_cases hseg : (!segOk) = true
            · rw [ite_eq_left hseg] at hok; cases hok
            · rw [ite_eq_right hseg] at hok ⊢
              by_cases hraw : (seenWrite && !d.isWrite &&
                  (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = true
              · rw [ite_eq_left hraw] at hok; cases hok
              · rw [ite_eq_right hraw] at hok ⊢
                by_cases htot : totalBytes + d.len.toNat > U32_MOD
                · rw [ite_eq_left htot] at hok; cases hok
                · rw [ite_eq_right htot] at hok ⊢
                  by_cases hnext : d.hasNext = true
                  · rw [ite_eq_left hnext] at hok ⊢
                    exact ih _ _ _ _ _ _ hok
                  · rw [ite_eq_right hnext] at hok ⊢
                    exact hok

@[oasis_helper] theorem chainSpecWithIndirect_mono_ok
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd1 rd2 : SplitDescOracle) (indRd : SplitIndirectOracle)
    (headIdx : Nat) (vc : ValidatedChain)
    (hsub : ∀ s i d, rd1 s i = some d → rd2 s i = some d)
    (hok : chainSpecWithIndirect pol cfg ram rd1 indRd headIdx = .ok vc) :
    chainSpecWithIndirect pol cfg ram rd2 indRd headIdx = .ok vc :=
  walkSplitChainWithIndirect_mono_ok pol cfg ram rd1 rd2 indRd
    cfg.size 0 headIdx false [] [] 0 vc hsub hok

/-- Oracle subsumption for `walkPackedDirectChainNoIndirect` on `.ok (some vc)`. -/
@[oasis_helper] theorem walkPackedDirectChainNoIndirect_mono_ok_some
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd1 rd2 : PackedDescOracle)
    (fuel : Nat) (step : StepIdx) (curr : PackedIndex) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (vc : ValidatedPackedChain)
    (hsub : ∀ s i d, rd1 s i = some d → rd2 s i = some d)
    (hok : walkPackedDirectChainNoIndirect pol cfg ram rd1
      fuel step curr seenWrite readAcc writeAcc totalBytes = .ok (some vc)) :
    walkPackedDirectChainNoIndirect pol cfg ram rd2
      fuel step curr seenWrite readAcc writeAcc totalBytes = .ok (some vc) := by
  induction fuel generalizing step curr seenWrite readAcc writeAcc totalBytes with
  | zero =>
    unfold walkPackedDirectChainNoIndirect at hok
    cases hok
  | succ fuel' ih =>
    unfold walkPackedDirectChainNoIndirect at hok ⊢
    by_cases hbnd : curr.index ≥ cfg.size
    · simp [hbnd] at hok
    · simp only [hbnd, ↓reduceIte] at hok ⊢
      cases hrd1 : rd1 step curr.index with
      | none => rw [hrd1] at hok; cases hok
      | some d =>
        rw [hrd1] at hok
        rw [hsub step curr.index d hrd1]
        dsimp only at hok ⊢
        by_cases hunav : !d.isAvailable curr.wrapCounter
        · simp only [hunav, ↓reduceIte] at hok
          split at hok <;> cases hok
        · simp only [hunav, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          by_cases hind : d.isIndirect
          · simp only [hind, ↓reduceIte] at hok
            split at hok <;> cases hok
          · simp only [hind, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true
            change (if (!segOk) = true then _ else _) = _ at hok ⊢
            by_cases hseg : (!segOk) = true
            · rw [ite_eq_left hseg] at hok; cases hok
            · rw [ite_eq_right hseg] at hok ⊢
              by_cases hraw : (seenWrite && !d.isWrite &&
                  (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = true
              · rw [ite_eq_left hraw] at hok; cases hok
              · rw [ite_eq_right hraw] at hok ⊢
                by_cases hnext : d.hasNext = true
                · rw [ite_eq_left hnext] at hok ⊢
                  exact ih _ _ _ _ _ _ hok
                · rw [ite_eq_right hnext] at hok ⊢
                  exact hok

@[oasis_helper] theorem packedChainSpecWithIndirect_mono_ok_some
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd1 rd2 : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) (vc : ValidatedPackedChain)
    (hsub : ∀ s i d, rd1 s i = some d → rd2 s i = some d)
    (hok : packedChainSpecWithIndirect pol cfg ram rd1 indRd avail = .ok (some vc)) :
    packedChainSpecWithIndirect pol cfg ram rd2 indRd avail = .ok (some vc) := by
  unfold packedChainSpecWithIndirect at hok ⊢
  by_cases hsz0 : cfg.size == 0
  · simp [hsz0] at hok
  · simp only [hsz0, Bool.false_eq_true, ↓reduceIte] at hok ⊢
    by_cases hbnd : avail.index ≥ cfg.size
    · simp [hbnd] at hok
    · simp only [hbnd, ↓reduceIte] at hok ⊢
      cases hrd1 : rd1 0 avail.index with
      | none => rw [hrd1] at hok; cases hok
      | some d =>
        rw [hrd1] at hok
        rw [hsub 0 avail.index d hrd1]
        dsimp only at hok ⊢
        by_cases hunav : !d.isAvailable avail.wrapCounter
        · simp [hunav] at hok
        · simp only [hunav, Bool.false_eq_true, ↓reduceIte] at hok ⊢
          by_cases hind : d.isIndirect
          · simp only [hind, ↓reduceIte] at hok ⊢
            exact hok
          · simp only [hind, Bool.false_eq_true, ↓reduceIte] at hok ⊢
            exact walkPackedDirectChainNoIndirect_mono_ok_some
              pol cfg ram rd1 rd2 cfg.size 0 avail false [] [] 0 vc hsub hok

/-- Key-uniqueness and `erase`/`find?` lemmas for lists with `Nodup` keys. -/
@[oasis_helper] theorem eq_of_mem_nodup_key {α : Type} (key : α → Nat) {xs : List α}
    (hnodup : (xs.map key).Nodup) {a b : α}
    (ha : a ∈ xs) (hb : b ∈ xs) (hkeq : key a = key b) :
    a = b := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha' <;> rcases hb with rfl | hb'
    · rfl
    · exfalso; exact hnodup.1 ⟨b, hb', hkeq.symm⟩
    · exfalso; exact hnodup.1 ⟨a, ha', hkeq⟩
    · exact ih hnodup.2 ha' hb'

@[oasis_helper] theorem find?_key_eq_some_of_mem {α : Type} (key : α → Nat) {xs : List α}
    (hnodup : (xs.map key).Nodup) {a : α} (ha : a ∈ xs) :
    xs.find? (fun r => key r == key a) = some a := by
  induction xs with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    simp only [List.mem_cons] at ha
    rcases ha with rfl | ha'
    · simp [List.find?]
    · have hne : (key x == key a) = false := by
        apply beq_false_of_ne
        intro hkeq
        exact hnodup.1 ⟨a, ha', hkeq.symm⟩
      simp [List.find?, hne, ih hnodup.2 ha']

@[oasis_helper] theorem oracleOfSplitList_of_nodup_mem {entries : List (Nat × SplitDesc)}
    (hnodup : (entries.map Prod.fst).Nodup) {p : Nat × SplitDesc} (hp : p ∈ entries)
    (step : StepIdx) :
    oracleOfSplitList entries step p.1 = some p.2 := by
  unfold oracleOfSplitList
  rw [find?_key_eq_some_of_mem Prod.fst hnodup hp]
  rfl

@[oasis_helper] theorem oracleOfPackedList_of_nodup_mem {entries : List (Nat × PackedDesc)}
    (hnodup : (entries.map Prod.fst).Nodup) {p : Nat × PackedDesc} (hp : p ∈ entries)
    (step : StepIdx) :
    oracleOfPackedList entries step p.1 = some p.2 := by
  unfold oracleOfPackedList
  rw [find?_key_eq_some_of_mem Prod.fst hnodup hp]
  rfl

@[oasis_helper] theorem mem_erase_iff_of_nodup_key {α : Type} [DecidableEq α] (key : α → Nat) {xs : List α}
    (hnodup : (xs.map key).Nodup) (a x : α) :
    x ∈ xs.erase a ↔ (x ∈ xs ∧ x ≠ a) := by
  induction xs with
  | nil => simp
  | cons y rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    by_cases hya : y == a
    · have hy_eq : y = a := eq_of_beq hya
      subst hy_eq
      rw [List.erase_cons_head]
      constructor
      · intro hx
        have hne : x ≠ y := by
          intro hxeq; subst hxeq
          exact hnodup.1 ⟨x, hx, rfl⟩
        exact ⟨List.mem_cons_of_mem y hx, hne⟩
      · rintro ⟨hx, hne⟩
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact absurd rfl hne
        · exact hx'
    · have hy_ne : y ≠ a := fun h => hya (beq_iff_eq.mpr h)
      rw [List.erase_cons_tail (by simp [hy_ne])]
      simp only [List.mem_cons, ih hnodup.2]
      constructor
      · rintro (rfl | ⟨hx, hne⟩)
        · exact ⟨Or.inl rfl, hy_ne⟩
        · exact ⟨Or.inr hx, hne⟩
      · rintro ⟨(rfl | hx), hne⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hx, hne⟩

@[oasis_helper] theorem nodup_key_erase {α : Type} [DecidableEq α] (key : α → Nat) {xs : List α}
    (hnodup : (xs.map key).Nodup) (a : α) :
    ((xs.erase a).map key).Nodup := by
  induction xs with
  | nil => simp
  | cons y rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    by_cases hya : y = a
    · subst hya
      rw [List.erase_cons_head]
      exact hnodup.2
    · rw [List.erase_cons_tail (by simp [hya])]
      simp only [List.map_cons, List.nodup_cons, List.mem_map]
      refine ⟨?_, ih hnodup.2⟩
      rintro ⟨z, hz, hkz⟩
      have hz' := (mem_erase_iff_of_nodup_key key hnodup.2 a z).mp hz
      exact hnodup.1 ⟨z, hz'.1, hkz⟩

@[oasis_helper] theorem sum_pos_length_le {α : Type} (f : α → Nat) (xs : List α)
    (hpos : ∀ x ∈ xs, 0 < f x) : xs.length ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rs ih =>
    have hx := hpos x List.mem_cons_self
    have hrs := ih (fun y hy => hpos y (List.mem_cons_of_mem _ hy))
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

@[oasis_helper] theorem sum_erase_of_nodup_key {α : Type} [DecidableEq α] (key : α → Nat) (val : α → Nat)
    {xs : List α} {a : α} (hnd : (xs.map key).Nodup) (ha : a ∈ xs) :
    ((xs.erase a).map val).sum + val a = (xs.map val).sum := by
  induction xs with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    by_cases heq : hd = a
    · subst heq
      rw [List.erase_cons_head]
      simp [Nat.add_comm]
    · rcases List.mem_cons.mp ha with rfl | htl
      · exact absurd rfl heq
      · rw [List.erase_cons_tail (by simp [heq])]
        simp only [List.map_cons, List.sum_cons]
        have := ih hnd.2 htl
        omega

@[oasis_helper] theorem map_snd_erase_of_nodup_pair {α β : Type} [DecidableEq α] [DecidableEq β]
    (keyA : α → Nat) (keyB : β → Nat)
    {ps : List (α × β)} {p0 : α × β}
    (hmatch : ∀ p ∈ ps, keyA p.1 = keyB p.2)
    (hnodup : (ps.map (fun p => keyA p.1)).Nodup)
    (hmem : p0 ∈ ps) :
    (ps.erase p0).map Prod.snd = (ps.map Prod.snd).erase p0.2 := by
  induction ps with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    by_cases heq : hd = p0
    · subst heq
      simp [List.erase_cons_head]
    · have hmem_tl : p0 ∈ tl := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact absurd rfl heq
        · exact hr
      have hb_ne : hd.2 ≠ p0.2 := by
        intro hbeq
        have hk1 : keyA hd.1 = keyB hd.2 := hmatch hd List.mem_cons_self
        have hk2 : keyA p0.1 = keyB p0.2 := hmatch p0 (List.mem_cons_of_mem _ hmem_tl)
        have hkb : keyB hd.2 = keyB p0.2 := congrArg keyB hbeq
        apply hnodup.1
        refine ⟨p0, hmem_tl, ?_⟩
        omega
      rw [List.erase_cons_tail (by simp [heq]), List.map_cons, List.map_cons,
          List.erase_cons_tail (by simp [hb_ne]),
          ih (fun p hp => hmatch p (List.mem_cons_of_mem _ hp)) hnodup.2 hmem_tl]

@[oasis_helper] theorem taggedSegs_props (readable writable : List GuestRange) :
    let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
    segs.length = readable.length + writable.length ∧
    (segs.filter (fun sg => !sg.2 && decide (sg.1.len > 0))).map Prod.fst =
      readable.filter (fun r => r.len > 0) ∧
    (segs.filter (fun sg => sg.2 && decide (sg.1.len > 0))).map Prod.fst =
      writable.filter (fun w => w.len > 0) ∧
    (segs.map (fun sg => sg.1.len)).sum =
      (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum ∧
    segs.Pairwise (fun a b => a.2 = true → b.2 = true) := by
  dsimp only
  refine ⟨by simp, ?_, ?_, ?_, ?_⟩
  · rw [List.filter_append, List.map_append]
    have h1 : ((readable.map (fun r => (r, false))).filter
        (fun sg => !sg.2 && decide (sg.1.len > 0))).map Prod.fst =
        readable.filter (fun r => r.len > 0) := by
      induction readable with
      | nil => rfl
      | cons r rs ihr =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hpos : r.len > 0 <;> simp [hpos, ihr]
    have h2 : ((writable.map (fun w => (w, true))).filter
        (fun sg => !sg.2 && decide (sg.1.len > 0))).map Prod.fst = [] := by
      induction writable with
      | nil => rfl
      | cons w ws ihw => simp [ihw]
    rw [h1, h2, List.append_nil]
  · rw [List.filter_append, List.map_append]
    have h1 : ((readable.map (fun r => (r, false))).filter
        (fun sg => sg.2 && decide (sg.1.len > 0))).map Prod.fst = [] := by
      induction readable with
      | nil => rfl
      | cons r rs ihr => simp [ihr]
    have h2 : ((writable.map (fun w => (w, true))).filter
        (fun sg => sg.2 && decide (sg.1.len > 0))).map Prod.fst =
        writable.filter (fun w => w.len > 0) := by
      induction writable with
      | nil => rfl
      | cons w ws ihw =>
        simp only [List.map_cons, List.filter_cons]
        by_cases hpos : w.len > 0 <;> simp [hpos, ihw]
    rw [h1, h2, List.nil_append]
  · rw [List.map_append, List.sum_append, List.map_map, List.map_map]
    rfl
  · rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · induction readable with
      | nil => exact List.Pairwise.nil
      | cons r rs ihr =>
        simp only [List.map_cons, List.pairwise_cons]
        exact ⟨fun _ _ h => False.elim (Bool.noConfusion h), ihr⟩
    · induction writable with
      | nil => exact List.Pairwise.nil
      | cons w ws ihw =>
        simp only [List.map_cons, List.pairwise_cons]
        exact ⟨fun _ hb _ => by rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; rfl, ihw⟩
    · intro a ha _ _ htrue
      rcases List.mem_map.mp ha with ⟨_, _, rfl⟩
      exact Bool.noConfusion htrue

/-! ## 7. Shared-Ring Initialization & Device Store-Ordering Refinements -/

/-- `initSplitSharedRing cfg` zero-initializes `usedFlags`. -/
@[oasis_helper] theorem initSplitSharedRing_usedFlags_valid (cfg : VqConfig) :
    (initSplitSharedRing cfg).usedFlags = 0 := rfl

/-- §2.8.1, §2.8.13 (`packed.init.wrap_counter_and_zero_ring`): `initPackedDriverState cfg`,
    `initPackedDevState cfg`, and `initPackedSharedRing cfg` initialize both driver and device wrap
    counters to `1` (`true`) and zero-initialize the descriptor ring, satisfying
    `PackedQueueInitOk`. -/
@[model_check "packed.init.wrap_counter_and_zero_ring", oasis_helper]
theorem initPacked_satisfies_initOk (cfg : VqConfig) :
    PackedQueueInitOk cfg (initPackedDriverState cfg).availCursor.wrapCounter
      (initPackedDevState cfg).availCursor.wrapCounter
      (initPackedSharedRing cfg).descRing :=
  { drv_wrap_init_one := rfl
    dev_wrap_init_one := rfl
    ring_size_eq := List.length_replicate
    ring_zero_initialized := fun _ h => List.eq_of_mem_replicate h }

/-- §2.8.1 (`packed.init.wrap_counter_and_zero_ring`): The driver ring wrap counter initializes
    to `1` (`true`). -/
@[oasis "packed.init.wrap_counter_and_zero_ring" obligation]
theorem initPackedDriver_wrap_init_one (cfg : VqConfig) :
    (initPackedDriverState cfg).availCursor.wrapCounter = true :=
  (initPacked_satisfies_initOk cfg).drv_wrap_init_one

/-- §2.8.1 (`packed.init.wrap_counter_and_zero_ring`): The device ring wrap counter initializes
    to `1` (`true`). -/
@[oasis "packed.init.wrap_counter_and_zero_ring" obligation]
theorem initPackedDev_wrap_init_one (cfg : VqConfig) :
    (initPackedDevState cfg).availCursor.wrapCounter = true :=
  (initPacked_satisfies_initOk cfg).dev_wrap_init_one

/-- §2.8.1, §2.8.13 (`packed.init.wrap_counter_and_zero_ring`): Every descriptor slot in the
    initialized Packed descriptor ring is zero-initialized. -/
@[oasis "packed.init.wrap_counter_and_zero_ring" obligation]
theorem initPackedSharedRing_zero_initialized (cfg : VqConfig) :
    ∀ d ∈ (initPackedSharedRing cfg).descRing, d = zeroPackedDesc :=
  (initPacked_satisfies_initOk cfg).ring_zero_initialized

/-- §2.7.8.2 (`split.used.len_prior_to_idx`): Whenever `stepSplitDeviceWithCommitEvents`
    (from which `stepSplitDevice` projects) completes a request (`.completeUsed` returning
    `.completed elem true` with emitted commit event trace `evs`), `dev'.nextUsed = dev.nextUsed + 1`,
    `elem = { id := headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten }`, the **exact**
    emitted trace `evs` satisfies `SplitUsedLenPriorToIdx slot elem dev'.nextUsed evs` (non-vacuously
    rejecting any reordering of `writeUsedIdx` before `writeUsedLen`), `ring' = applySplitUsedCommit ring evs`,
    and `ring'.usedRing = ring.usedRing.set slot elem` with `ring'.usedIdx = dev'.nextUsed`. -/
@[model_check "split.used.len_prior_to_idx", oasis_helper]
theorem stepSplitDevice_completeUsed_len_prior_to_idx
    {pol : QueuePolicy} {ram : RamLayout}
    {ring ring' : SplitSharedRing} {dev dev' : SplitDevState}
    {headIdx : BitVec 16} {bytesWritten : Nat} {elem : UsedElem}
    {evs : List SplitUsedCommitEvent}
    (h : stepSplitDeviceWithCommitEvents pol ram ring dev (.completeUsed headIdx bytesWritten) =
      (ring', dev', .completed elem true, evs)) :
    let slot := if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size
    stepSplitDevice pol ram ring dev (.completeUsed headIdx bytesWritten) =
      (ring', dev', .completed elem true) ∧
    dev'.nextUsed = dev.nextUsed + 1 ∧
    elem = { id := headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten } ∧
    ring'.usedRing = ring.usedRing.set slot elem ∧
    ring'.usedIdx = dev'.nextUsed ∧
    ring' = applySplitUsedCommit ring evs ∧
    SplitUsedLenPriorToIdx slot elem dev'.nextUsed evs := by
  have hProj : stepSplitDevice pol ram ring dev (.completeUsed headIdx bytesWritten) =
      (ring', dev', .completed elem true) := by
    simp [stepSplitDevice, h]
  have hnr : dev.needsReset = false := by
    unfold stepSplitDeviceWithCommitEvents stepSplitQueue at h
    cases hb : dev.needsReset <;> simp_all
  have ⟨hnu, hElem, hEvsEq, hRingEq⟩ :
      dev'.nextUsed = dev.nextUsed + 1 ∧
      elem = { id := headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten } ∧
      evs = emitSplitUsedCommit (if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size)
          elem dev'.nextUsed ∧
      ring' = applySplitUsedCommit ring evs := by
    unfold stepSplitDeviceWithCommitEvents at h
    dsimp only at h
    unfold stepSplitQueue at h
    have hnotReset : (SplitQueueAction.completeUsed headIdx bytesWritten != .resetQueue &&
        dev.needsReset) = false := by simp [hnr]
    rw [ite_eq_right (by simp [hnotReset])] at h
    dsimp only at h
    cases hfind : dev.inFlight.find? (fun r => r.headIdx == headIdx) with
    | none => rw [hfind] at h; cases h
    | some req =>
      rw [hfind] at h
      dsimp only at h
      by_cases hio : (dev.cfg.features.inOrder &&
          (dev.inFlight.head?.map SplitInFlightReq.headIdx != some headIdx)) = true
      · rw [ite_eq_left hio] at h; cases h
      · rw [ite_eq_right hio] at h
        by_cases hcap : bytesWritten > req.writableCap
        · rw [ite_eq_left hcap] at h; cases h
        · rw [ite_eq_right hcap] at h
          by_cases hu32 : bytesWritten ≥ U32_MOD
          · rw [ite_eq_left hu32] at h; cases h
          · rw [ite_eq_right hu32] at h
            dsimp only at h
            injection h with hr hp
            injection hp with hd hp2
            injection hp2 with hout hevs
            injection hout with helem _
            subst hr; subst hd; subst helem; subst hevs
            exact ⟨rfl, rfl, rfl, rfl⟩
  have hRingSet :
      ring' = { ring with
        usedRing := ring.usedRing.set
          (if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size) elem
        usedIdx := dev'.nextUsed } := by
    rw [hRingEq, hEvsEq]
    exact applySplitUsedCommit_emitSplitUsedCommit_eq ring
      (if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size) elem dev'.nextUsed
  refine ⟨hProj, hnu, hElem, by rw [hRingSet], by rw [hRingSet], hRingEq, ?_⟩
  rw [hEvsEq]
  refine ⟨[.writeUsedId (if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size) elem.id,
           .writeUsedLen (if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size) elem.len],
          [], rfl, by simp [lastSlotLenWrite], ?_, fun _ h => nomatch h⟩
  intro e he
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl <;> rfl

/-- §2.7.8.2 (`split.used.len_prior_to_idx`): Whenever `stepSplitDeviceWithCommitEvents`
    completes a request, `used.ring[slot].len` is written strictly prior to updating
    `used.idx`. -/
@[oasis "split.used.len_prior_to_idx" obligation]
theorem stepSplitDevice_completeUsed_sets_len_prior_to_idx
    {pol : QueuePolicy} {ram : RamLayout}
    {ring ring' : SplitSharedRing} {dev dev' : SplitDevState}
    {headIdx : BitVec 16} {bytesWritten : Nat} {elem : UsedElem} {flag : Bool}
    {evs : List SplitUsedCommitEvent}
    (h : stepSplitDeviceWithCommitEvents pol ram ring dev (.completeUsed headIdx bytesWritten) =
      (ring', dev', .completed elem flag, evs)) :
    let slot := if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size
    SplitUsedLenPriorToIdx slot elem dev'.nextUsed evs := by
  have hflag : flag = true := by
    unfold stepSplitDeviceWithCommitEvents at h
    dsimp only at h
    cases hq : stepSplitQueue pol ram dev (.completeUsed headIdx bytesWritten) with
    | mk d o =>
      rw [hq] at h
      dsimp only at h
      cases o with
      | completed e f =>
        injection h with _ hp1
        injection hp1 with _ hp2
        injection hp2 with ho _
        injection ho with _ hf
        subst hf
        unfold stepSplitQueue at hq
        cases hnr : dev.needsReset
        · simp only [hnr, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hq
          cases hfind : dev.inFlight.find? (fun r => r.headIdx == headIdx) with
          | none => rw [hfind] at hq; cases hq
          | some req =>
            rw [hfind] at hq
            dsimp only at hq
            split at hq
            · cases hq
            · split at hq
              · cases hq
              · split at hq
                · cases hq
                · injection hq with _ ho'
                  injection ho' with _ hf'
                  exact hf'.symm
        · simp [hnr] at hq
      | haltedNeedsReset => cases h
      | spuriousKick => cases h
      | popped _ => cases h
      | notified _ => cases h
      | eventIdxUpdated => cases h
      | resetDone => cases h
      | faultTriggered _ => cases h
  subst hflag
  exact (stepSplitDevice_completeUsed_len_prior_to_idx h).2.2.2.2.2.2

end LeanVirtio.Strong
