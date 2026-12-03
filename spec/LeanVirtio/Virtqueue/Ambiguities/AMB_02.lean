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
OASIS VIRTIO 1.4 Specification Ambiguity AMB-02:
§2.8 / §2.8.10.1 — Non-Power-of-Two Packed Ring Sizes vs. 16-Bit Index Arithmetic.

Prose Analysis:
Packed Virtqueues allow any Queue Size up to 2^15, not only powers of two. For split rings a
free-running 16-bit counter reduced modulo the ring size always gives the right slot, because the
size divides 2^16. For a packed ring whose size does not divide 2^16 this trick silently breaks
when the 16-bit counter wraps, and the text gives no warning. (With `index < size ≤ 2^15` and
`n ≤ size`, a single step `index + n` still fits in 16 bits.)
-/

module

public import LeanVirtio.Virtqueue.Packed.Spec
import all LeanVirtio.Virtqueue.Packed.Spec
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
import all LeanVirtio.Core.Basic
import all LeanVirtio.Core.Features
import all LeanVirtio.Virtqueue.Common

@[expose] public section

namespace LeanVirtio.Ambiguities

/-- Free-running 16-bit counter model: the slot is the counter (mod 2^16) reduced by ring size. -/
def freeRunningMod16 (startIdx count size : Nat) : Nat :=
  ((startIdx + count) % U16_MOD) % size

/-- Exact slot after `count` descriptors from `startIdx`. -/
def exactPackedSlot (startIdx count size : Nat) : Nat :=
  (startIdx + count) % size

/-- Theorem AMB-02: for a non-power-of-two packed ring size `3`, after `2^16` descriptors from
    slot 0 the free-running 16-bit counter wraps to slot 0, whereas the true slot is `1`. -/
@[oasis "split.layout.queue_size_power_of_two" ambiguity]
theorem AMB_02_non_pow2_wrap_drift :
    freeRunningMod16 0 U16_MOD 3 ≠ exactPackedSlot 0 U16_MOD 3 := by
  decide

/-- Connection to `PackedIndex.advanceClosed`: our Packed cursor computes `exactPackedSlot`, avoiding
    the 16-bit wrap drift of `freeRunningMod16` on non-power-of-two rings. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" ambiguity]
theorem AMB_02_advanceClosed_matches_exactPackedSlot
    (idx : PackedIndex) (size count : Nat) (hpos : size > 0) :
    (idx.advanceClosed size count).index = exactPackedSlot idx.index count size := by
  have hne : (size == 0) = false := by cases size <;> simp_all
  simp [PackedIndex.advanceClosed, exactPackedSlot, hne]

end LeanVirtio.Ambiguities
