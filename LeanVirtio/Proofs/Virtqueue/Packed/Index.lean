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
Strong theorems: packed ring cursor arithmetic (OASIS VIRTIO 1.4 §2.8.1
"Driver and Device Ring Wrap Counters").

The existing theorems (`stepOne_wf`, `advance_wf`) only say that the cursor stays in range.
Here the cursor `(index, wrap counter)` is shown to be an exact counter modulo `2 * size`,
with a closed form that is `PackedIndex.advanceClosed` (the oracle's `PACKED_CURSOR_ADVANCE`).
-/

module

public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio.Strong

open LeanVirtio

namespace PackedIndex

/-- Position of a cursor in the cycle of `2 * size` (index, wrap counter) pairs. The wrap
    counter is initialized to 1 (§2.8.1), so wrap counter 1 is the first lap. -/
def lapPos (size : Nat) (x : PackedIndex) : Nat :=
  if x.wrapCounter then x.index else size + x.index

/-- Inverse of `lapPos`. -/
def ofLapPos (size p : Nat) : PackedIndex :=
  if p < size then ⟨p, true⟩ else ⟨p - size, false⟩

@[oasis_helper] theorem lapPos_lt {size : Nat} {x : PackedIndex} (h : x.WF size) : lapPos size x < 2 * size := by
  obtain ⟨hi, _⟩ := h
  unfold lapPos
  split <;> omega

@[oasis_helper] theorem ofLapPos_lapPos {size : Nat} {x : PackedIndex} (h : x.WF size) :
    ofLapPos size (lapPos size x) = x := by
  obtain ⟨i, w⟩ := x
  have hi : i < size := h.1
  cases w
  · simp only [lapPos, ofLapPos, Bool.false_eq_true, ite_false]
    rw [ite_eq_right (by omega)]
    simp
  · simp only [lapPos, ofLapPos, ite_true]
    rw [ite_eq_left hi]

/-- `ofLapPos` is a right inverse of `lapPos` (for every `p`, no bound needed). -/
@[oasis_helper] theorem lapPos_ofLapPos (size p : Nat) : lapPos size (ofLapPos size p) = p := by
  unfold ofLapPos
  split
  · simp [lapPos]
  · simp only [lapPos, Bool.false_eq_true, ite_false]
    omega

/-- One step advances the lap position by one, modulo `2 * size`. -/
@[oasis_helper] theorem lapPos_stepOne {size : Nat} {x : PackedIndex} (h : x.WF size) :
    lapPos size (x.stepOne size) = (lapPos size x + 1) % (2 * size) := by
  have hlt := lapPos_lt h
  obtain ⟨i, w⟩ := x
  have hi : i < size := h.1
  have hs : 0 < size := h.2
  have hne : (size == 0) = false := by simp; omega
  by_cases hlast : i + 1 ≥ size
  · have hstep : PackedIndex.stepOne ⟨i, w⟩ size = ⟨0, !w⟩ := by
      simp only [PackedIndex.stepOne, hne, Bool.false_eq_true, ite_false]
      rw [ite_eq_left hlast]
    rw [hstep]
    cases w
    · have h1 : lapPos size ⟨i, false⟩ + 1 = 2 * size := by simp [lapPos]; omega
      have h2 : lapPos size ⟨0, !false⟩ = 0 := by simp [lapPos]
      rw [h1, h2, Nat.mod_self]
    · have h1 : lapPos size ⟨i, true⟩ + 1 = size := by simp [lapPos]; omega
      have h2 : lapPos size ⟨0, !true⟩ = size := by simp [lapPos]
      rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
  · have hstep : PackedIndex.stepOne ⟨i, w⟩ size = ⟨i + 1, w⟩ := by
      simp only [PackedIndex.stepOne, hne, Bool.false_eq_true, ite_false]
      rw [ite_eq_right hlast]
    rw [hstep]
    have h1 : lapPos size ⟨i + 1, w⟩ = lapPos size ⟨i, w⟩ + 1 := by
      cases w <;> simp [lapPos] <;> omega
    have h2 : lapPos size ⟨i, w⟩ + 1 < 2 * size := by
      cases w <;> simp [lapPos] <;> omega
    rw [h1, Nat.mod_eq_of_lt h2]

/-- **Closed form.** `n` steps advance the lap position by `n`, modulo `2 * size`. -/
@[oasis_helper] theorem lapPos_advance {size : Nat} {x : PackedIndex} (h : x.WF size) (n : Nat) :
    lapPos size (x.advance size n) = (lapPos size x + n) % (2 * size) := by
  induction n with
  | zero => simp [PackedIndex.advance, Nat.mod_eq_of_lt (lapPos_lt h)]
  | succ n ih =>
    show lapPos size ((x.advance size n).stepOne size) = _
    rw [lapPos_stepOne (PackedIndex.advance_wf h n), ih, Nat.mod_add_mod, Nat.add_assoc]

@[oasis_helper] theorem advance_eq_ofLapPos {size : Nat} {x : PackedIndex} (h : x.WF size) (n : Nat) :
    x.advance size n = ofLapPos size ((lapPos size x + n) % (2 * size)) := by
  rw [← lapPos_advance h n, ofLapPos_lapPos (PackedIndex.advance_wf h n)]

end PackedIndex

namespace PackedIndexAux

open PackedIndex

/-- `ofLapPos` of a position reduced modulo `2 * size`, in terms of `p % size` and the parity
    of `p / size`. -/
@[oasis_helper] theorem ofLapPos_mod {size : Nat} (hs : 0 < size) (p : Nat) :
    ofLapPos size (p % (2 * size)) = ⟨p % size, p / size % 2 == 0⟩ := by
  have hlt : p % (2 * size) < 2 * size := Nat.mod_lt _ (by omega)
  have hdiv : p % (2 * size) / size = p / size % 2 := Nat.mod_mul_left_div_self p size 2
  have hmod : p % (2 * size) % size = p % size := Nat.mod_mul_left_mod p 2 size
  have hda := Nat.div_add_mod (p % (2 * size)) size
  have hq2 : p / size % 2 < 2 := Nat.mod_lt _ (by decide)
  have hps : p % size < size := Nat.mod_lt _ hs
  rw [hdiv, hmod] at hda
  unfold ofLapPos
  generalize p % (2 * size) = r at *
  generalize p / size % 2 = b at *
  generalize p % size = q at *
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · simp only [Nat.mul_zero, Nat.zero_add] at hda
    subst hda
    simp [hps]
  · simp only [Nat.mul_one] at hda
    subst hda
    rw [ite_eq_right (by omega)]
    simp

end PackedIndexAux

namespace PackedIndex

open PackedIndexAux

/-- The closed form computed by `PackedIndex.advanceClosed` (`PACKED_CURSOR_ADVANCE`):
    index `(c + n) % size`, wrap counter flipped iff the ring end is crossed an odd number of
    times. -/
@[oasis_helper] theorem advance_closed_form {size c : Nat} (w : Bool) (hc : c < size) (n : Nat) :
    (PackedIndex.mk c w).advance size n =
      ⟨(c + n) % size, if (c + n) / size % 2 == 1 then !w else w⟩ := by
  have hs : 0 < size := by omega
  have hwf : (PackedIndex.mk c w).WF size := ⟨hc, hs⟩
  rw [advance_eq_ofLapPos hwf, ofLapPos_mod hs]
  cases w
  · simp only [lapPos, Bool.false_eq_true, ite_false]
    rw [Nat.add_assoc, Nat.add_mod_left, Nat.add_div_left _ hs]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one ((c + n) / size) with h2 | h2
    · have : ((c + n) / size + 1) % 2 = 1 := by omega
      simp [h2, this]
    · have : ((c + n) / size + 1) % 2 = 0 := by omega
      simp [h2, this]
  · simp only [lapPos, ite_true]
    congr 1
    rcases Nat.mod_two_eq_zero_or_one ((c + n) / size) with h2 | h2
    · simp [h2]
    · simp [h2]

/-- `PackedIndex.advanceClosed` computes the exact multi-step `PackedIndex.advance` on every
    well-formed cursor without recursion depth overhead. -/
@[model_check "packed.wrap.counter_and_avail_used_bits", oasis_helper]
theorem advanceClosed_eq_advance {size : Nat} {x : PackedIndex} (h : x.WF size) (n : Nat) :
    x.advanceClosed size n = x.advance size n := by
  obtain ⟨c, w⟩ := x
  have hne : (size == 0) = false := by simp; exact Nat.ne_of_gt h.2
  rw [advance_closed_form w h.1 n]
  simp [LeanVirtio.PackedIndex.advanceClosed, hne]

/-- §2.8.1: the counter changes exactly when the last descriptor in the ring is passed. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem stepOne_wrap_flips_iff {size : Nat} {x : PackedIndex} (h : x.WF size) :
    (x.stepOne size).wrapCounter ≠ x.wrapCounter ↔ x.index = size - 1 := by
  obtain ⟨i, w⟩ := x
  have hi : i < size := h.1
  have hs : 0 < size := h.2
  have hne : (size == 0) = false := by simp; omega
  simp only [PackedIndex.stepOne, hne, Bool.false_eq_true, ite_false]
  by_cases hlast : i + 1 ≥ size
  · rw [ite_eq_left hlast]
    cases w <;> simp <;> omega
  · rw [ite_eq_right hlast]
    simp only [ne_eq, not_true_eq_false, false_iff]
    omega

@[oasis_helper] theorem stepOne_index {size : Nat} {x : PackedIndex} (h : x.WF size) :
    (x.stepOne size).index = (x.index + 1) % size := by
  obtain ⟨i, w⟩ := x
  have hi : i < size := h.1
  have hs : 0 < size := h.2
  have hne : (size == 0) = false := by simp; omega
  simp only [PackedIndex.stepOne, hne, Bool.false_eq_true, ite_false]
  by_cases hlast : i + 1 ≥ size
  · rw [ite_eq_left hlast]
    have : i + 1 = size := by omega
    simp only
    rw [this, Nat.mod_self]
  · rw [ite_eq_right hlast]
    simp only
    rw [Nat.mod_eq_of_lt (by omega)]

@[oasis_helper] theorem advance_add (x : PackedIndex) (size m n : Nat) :
    x.advance size (m + n) = (x.advance size m).advance size n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show ((x.advance size (m + n)).stepOne size) = ((x.advance size m).advance size n).stepOne size
    rw [ih]

/-- After `2 * size` steps the cursor is back where it started. -/
@[oasis_helper] theorem advance_two_mul_size {size : Nat} {x : PackedIndex} (h : x.WF size) :
    x.advance size (2 * size) = x := by
  rw [advance_eq_ofLapPos h, Nat.add_mod_right, Nat.mod_eq_of_lt (lapPos_lt h), ofLapPos_lapPos h]

/-- The cursor is a faithful counter modulo `2 * size`: two step counts give the same cursor iff
    they agree modulo `2 * size`. In particular `(index, wrap counter)` distinguishes the current
    lap from the previous one, which is what lets AVAIL/USED tell available from used. -/
@[oasis_helper] theorem advance_eq_advance_iff {size : Nat} {x : PackedIndex} (h : x.WF size) (m n : Nat) :
    x.advance size m = x.advance size n ↔ m % (2 * size) = n % (2 * size) := by
  have hL := lapPos_lt h
  constructor
  · intro heq
    have h1 := congrArg (lapPos size) heq
    rw [lapPos_advance h, lapPos_advance h] at h1
    -- Cancel `lapPos size x` modulo `2 * size`.
    have key : ∀ k, k % (2 * size) =
        ((lapPos size x + k) % (2 * size) + (2 * size - lapPos size x)) % (2 * size) := by
      intro k
      rw [Nat.mod_add_mod]
      have : lapPos size x + k + (2 * size - lapPos size x) = k + 2 * size := by omega
      rw [this, Nat.add_mod_right]
    rw [key m, key n, h1]
  · intro hmn
    rw [advance_eq_ofLapPos h, advance_eq_ofLapPos h, Nat.add_mod, hmn, ← Nat.add_mod]

/-- The positions of the first `2 * size` steps are pairwise distinct; in particular a list of at
    most Queue Size descriptors never reuses a ring slot (with the same wrap counter). -/
@[oasis_helper] theorem advance_injective_lt {size : Nat} {x : PackedIndex} (h : x.WF size) {m n : Nat}
    (hm : m < 2 * size) (hn : n < 2 * size) (heq : x.advance size m = x.advance size n) : m = n := by
  have := (advance_eq_advance_iff h m n).1 heq
  rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at this

@[ext, oasis_helper]
theorem ext {a b : PackedIndex} (hi : a.index = b.index) (hw : a.wrapCounter = b.wrapCounter) :
    a = b := by
  cases a; cases b; simp_all

attribute [oasis_helper] LeanVirtio.Strong.PackedIndex.ext_iff

/-- Exact single-step branch characterization of `PackedIndex.stepOne` (§2.8.1). -/
@[oasis_helper] theorem stepOne_spec {size : Nat} {x : PackedIndex} (h : x.WF size) :
    x.stepOne size =
      if x.index + 1 = size then ⟨0, !x.wrapCounter⟩ else ⟨x.index + 1, x.wrapCounter⟩ := by
  obtain ⟨i, w⟩ := x
  have hi : i < size := h.1
  have hs : 0 < size := h.2
  have hne : (size == 0) = false := by simp; omega
  simp only [PackedIndex.stepOne, hne, Bool.false_eq_true, ite_false]
  by_cases heq : i + 1 = size
  · simp [heq]
  · have hlt : ¬ (i + 1 ≥ size) := by omega
    simp [heq, hlt]

/-- Advancing by one full ring pass (`size` steps) returns to the same index with the wrap counter
    inverted (§2.8.1). -/
@[oasis_helper] theorem advance_size_flips_wrap {size : Nat} {x : PackedIndex} (h : x.WF size) :
    x.advance size size = ⟨x.index, !x.wrapCounter⟩ := by
  obtain ⟨c, w⟩ := x
  rw [advance_closed_form w h.1 size]
  have hmod : (c + size) % size = c := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt h.1]
  have hdiv : (c + size) / size = 1 := by
    rw [Nat.add_div_right _ h.2, Nat.div_eq_of_lt h.1]
  simp [hmod, hdiv]

end PackedIndex

/-! ## Available / used encoding (§2.8.1) -/

/-- `flags` with the AVAIL and USED bits cleared and all other bits unchanged. -/
def clearAvailUsed (flags : BitVec 16) : BitVec 16 :=
  flags &&& ~~~(VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_USED)

/-- Flags after the driver makes a descriptor available with wrap counter `w`: AVAIL = `w`,
    USED = `!w`, all other bits unchanged. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" decision]
def markAvailFlags (flags : BitVec 16) (w : Bool) : BitVec 16 :=
  clearAvailUsed flags ||| (if w then VIRTQ_DESC_F_AVAIL else VIRTQ_DESC_F_USED)

/-- Flags after the device marks a descriptor used with wrap counter `w`: AVAIL = USED = `w`. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" decision]
def markUsedFlags (flags : BitVec 16) (w : Bool) : BitVec 16 :=
  clearAvailUsed flags ||| (if w then VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_USED else 0#16)

namespace PackedIndexAux

/-- Masking a `BitVec 16` with `1#16 <<< k` (`k < 16`) tests bit `k`. -/
@[oasis_helper] theorem and_shiftLeft_ne_zero (x : BitVec 16) (k : Nat) (hk : k < 16) :
    (x &&& (1#16 <<< k) != 0#16) = x.getLsbD k := by
  have hbit : ∀ i, i < 16 → (1#16 <<< k).getLsbD i = decide (i = k) := by
    intro i hi
    simp only [BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and, BitVec.getLsbD_one]
    by_cases h : i = k
    · subst h; simp
    · by_cases hlt : i < k
      · simp [h, hlt]
      · simp [h, hlt]; omega
  cases hb : x.getLsbD k
  · have : x &&& (1#16 <<< k) = 0#16 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and, hbit i hi, BitVec.getLsbD_zero]
      by_cases hki : i = k
      · subst hki; simp [hb]
      · simp [hki]
    simp [this]
  · have htrue : (x &&& (1#16 <<< k)).getLsbD k = true := by
      rw [BitVec.getLsbD_and, hb, hbit k hk]; simp
    have hne : x &&& (1#16 <<< k) ≠ 0#16 := by
      intro h0; rw [h0, BitVec.getLsbD_zero] at htrue; exact Bool.false_ne_true htrue
    simp [hne]

@[oasis_helper] theorem availBit_eq (d : PackedDesc) : d.availBit = d.flags.getLsbD 7 :=
  and_shiftLeft_ne_zero d.flags 7 (by decide)

@[oasis_helper] theorem usedBit_eq (d : PackedDesc) : d.usedBit = d.flags.getLsbD 15 :=
  and_shiftLeft_ne_zero d.flags 15 (by decide)

private theorem getLsbD_avail (k : Nat) (hk : k < 16) :
    VIRTQ_DESC_F_AVAIL.getLsbD k = decide (k = 7) := by
  unfold VIRTQ_DESC_F_AVAIL
  simp only [BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and, BitVec.getLsbD_one]
  by_cases h : k = 7
  · subst h; simp
  · by_cases hlt : k < 7
    · simp [h, hlt]
    · simp [h, hlt]; omega

private theorem getLsbD_used (k : Nat) (hk : k < 16) :
    VIRTQ_DESC_F_USED.getLsbD k = decide (k = 15) := by
  unfold VIRTQ_DESC_F_USED
  simp only [BitVec.getLsbD_shiftLeft, hk, decide_true, Bool.true_and, BitVec.getLsbD_one]
  by_cases h : k = 15
  · subst h; simp
  · by_cases hlt : k < 15
    · simp [h, hlt]
    · simp [h, hlt]; omega

/-- `clearAvailUsed` clears AVAIL (bit 7) and USED (bit 15) and keeps every other bit. -/
@[oasis_helper] theorem testBit_clearAvailUsed (f : BitVec 16) (k : Nat) (hk : k < 16) :
    (clearAvailUsed f).getLsbD k = if k = 7 ∨ k = 15 then false else f.getLsbD k := by
  unfold clearAvailUsed
  rw [BitVec.getLsbD_and, BitVec.getLsbD_not, decide_eq_true hk, Bool.true_and, BitVec.getLsbD_or,
    getLsbD_avail k hk, getLsbD_used k hk]
  by_cases h7 : k = 7
  · subst h7; simp
  · by_cases h15 : k = 15
    · subst h15; simp
    · simp [h7, h15]

/-- `markAvailFlags f w` sets AVAIL (bit 7) to `w` and USED (bit 15) to `!w`, and keeps every
    other bit of `f`. -/
@[oasis_helper] theorem testBit_markAvailFlags (f : BitVec 16) (w : Bool) (k : Nat) (hk : k < 16) :
    (markAvailFlags f w).getLsbD k = if k = 7 then w else if k = 15 then !w else f.getLsbD k := by
  unfold markAvailFlags
  rw [BitVec.getLsbD_or, testBit_clearAvailUsed f k hk]
  cases w
  · simp only [Bool.false_eq_true, ite_false, getLsbD_used k hk]
    by_cases h7 : k = 7
    · subst h7; simp
    · by_cases h15 : k = 15
      · subst h15; simp
      · simp [h7, h15]
  · simp only [ite_true, getLsbD_avail k hk]
    by_cases h7 : k = 7
    · subst h7; simp
    · by_cases h15 : k = 15
      · subst h15; simp
      · simp [h7, h15]

/-- `markUsedFlags f w` sets AVAIL (bit 7) and USED (bit 15) to `w`, and keeps every other bit
    of `f`. -/
@[oasis_helper] theorem testBit_markUsedFlags (f : BitVec 16) (w : Bool) (k : Nat) (hk : k < 16) :
    (markUsedFlags f w).getLsbD k = if k = 7 ∨ k = 15 then w else f.getLsbD k := by
  unfold markUsedFlags
  rw [BitVec.getLsbD_or, testBit_clearAvailUsed f k hk]
  cases w
  · simp only [Bool.false_eq_true, ite_false, BitVec.getLsbD_zero]
    by_cases h7 : k = 7
    · subst h7; simp
    · by_cases h15 : k = 15
      · subst h15; simp
      · simp [h7, h15]
  · simp only [ite_true, BitVec.getLsbD_or, getLsbD_avail k hk, getLsbD_used k hk]
    by_cases h7 : k = 7
    · subst h7; simp
    · by_cases h15 : k = 15
      · subst h15; simp
      · simp [h7, h15]

end PackedIndexAux

open PackedIndexAux in
/-- To mark a descriptor as available, the driver sets `VIRTQ_DESC_F_AVAIL` to match the Driver
    Ring Wrap Counter (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem markAvailFlags_availBit (d : PackedDesc) (w : Bool) :
    ({ d with flags := markAvailFlags d.flags w } : PackedDesc).availBit = w := by
  have h7 := testBit_markAvailFlags d.flags w 7 (by decide)
  simp only [availBit_eq, h7, ↓reduceIte]

open PackedIndexAux in
/-- To mark a descriptor as available, the driver sets `VIRTQ_DESC_F_USED` to match the inverse
    of the Driver Ring Wrap Counter (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem markAvailFlags_usedBit (d : PackedDesc) (w : Bool) :
    ({ d with flags := markAvailFlags d.flags w } : PackedDesc).usedBit = !w := by
  have h15 := testBit_markAvailFlags d.flags w 15 (by decide)
  simp only [usedBit_eq]
  rw [h15]
  simp

open PackedIndexAux in
/-- To mark a descriptor as used, the device sets `VIRTQ_DESC_F_AVAIL` to match the Device Ring
    Wrap Counter (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem markUsedFlags_availBit (d : PackedDesc) (w : Bool) :
    ({ d with flags := markUsedFlags d.flags w } : PackedDesc).availBit = w := by
  have h7 := testBit_markUsedFlags d.flags w 7 (by decide)
  simp only [availBit_eq, h7, true_or, ↓reduceIte]

open PackedIndexAux in
/-- To mark a descriptor as used, the device sets `VIRTQ_DESC_F_USED` to match the Device Ring
    Wrap Counter (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem markUsedFlags_usedBit (d : PackedDesc) (w : Bool) :
    ({ d with flags := markUsedFlags d.flags w } : PackedDesc).usedBit = w := by
  have h15 := testBit_markUsedFlags d.flags w 15 (by decide)
  simp only [usedBit_eq, h15, or_true, ↓reduceIte]

open PackedIndexAux in
/-- A descriptor the driver made available with counter `w` is available for counter `w` and
    not for `!w`. -/
@[model_check "packed.wrap.counter_and_avail_used_bits", oasis_helper]
theorem isAvailable_markAvail (d : PackedDesc) (w : Bool) :
    ({ d with flags := markAvailFlags d.flags w } : PackedDesc).isAvailable w = true ∧
    ({ d with flags := markAvailFlags d.flags w } : PackedDesc).isAvailable (!w) = false := by
  have h7 := testBit_markAvailFlags d.flags w 7 (by decide)
  have h15 := testBit_markAvailFlags d.flags w 15 (by decide)
  simp only [PackedDesc.isAvailable, availBit_eq, usedBit_eq, h7, h15]
  cases w <;> simp

/-- A descriptor marked available with wrap counter `w` is available for counter `w` (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem isAvailable_markAvail_self (d : PackedDesc) (w : Bool) :
    ({ d with flags := markAvailFlags d.flags w } : PackedDesc).isAvailable w = true :=
  (isAvailable_markAvail d w).1

/-- A descriptor marked available with wrap counter `w` is not available for counter `!w` (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem isAvailable_markAvail_opposite (d : PackedDesc) (w : Bool) :
    ({ d with flags := markAvailFlags d.flags w } : PackedDesc).isAvailable (!w) = false :=
  (isAvailable_markAvail d w).2

open PackedIndexAux in
/-- A descriptor the device marked used is not available for either counter value. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation,
  oasis "packed.wrap.counter_and_avail_used_bits" refinement]
theorem isAvailable_markUsed (d : PackedDesc) (w w' : Bool) :
    ({ d with flags := markUsedFlags d.flags w } : PackedDesc).isAvailable w' = false := by
  have h7 := testBit_markUsedFlags d.flags w 7 (by decide)
  have h15 := testBit_markUsedFlags d.flags w 15 (by decide)
  simp only [PackedDesc.isAvailable, availBit_eq, usedBit_eq, h7, h15]
  cases w <;> cases w' <;> simp

/-- Exact bit-level characterization of `PackedDesc.isAvailable` (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem PackedDesc.isAvailable_iff (d : PackedDesc) (w : Bool) :
    d.isAvailable w = true ↔ (d.availBit = w ∧ d.usedBit = !w) := by
  unfold PackedDesc.isAvailable
  cases d.availBit <;> cases d.usedBit <;> cases w <;> decide

/-- Any available Packed descriptor has opposite `AVAIL` and `USED` flag bits (§2.8.1). -/
@[oasis_helper] theorem PackedDesc.isAvailable_implies_bits_differ (d : PackedDesc) (w : Bool)
    (h : d.isAvailable w = true) : d.availBit ≠ d.usedBit := by
  obtain ⟨ha, hu⟩ := (PackedDesc.isAvailable_iff d w).mp h
  rw [ha, hu]
  cases w <;> decide

/-- A descriptor with `availBit = usedBit` (e.g. a used descriptor) is unavailable under both
    wrap counter polarities (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" obligation]
theorem PackedDesc.equal_bits_unavailable_for_all (d : PackedDesc)
    (heq : d.availBit = d.usedBit) (w : Bool) :
    d.isAvailable w = false := by
  unfold PackedDesc.isAvailable
  rw [heq]
  cases d.usedBit <;> cases w <;> decide

/-- Flipping the device wrap counter automatically invalidates any previously available descriptor
    without rewriting its flags (§2.8.1). -/
@[oasis_helper] theorem PackedDesc.isAvailable_flip_wrap_false (d : PackedDesc) (w : Bool)
    (h : d.isAvailable w = true) : d.isAvailable (!w) = false := by
  obtain ⟨ha, hu⟩ := (PackedDesc.isAvailable_iff d w).mp h
  unfold PackedDesc.isAvailable
  rw [ha, hu]
  cases w <;> decide

end LeanVirtio.Strong
