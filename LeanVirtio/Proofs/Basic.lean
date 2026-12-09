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
# Core Layout, Wrapping, and Little-Endian Codec Proofs

Shared helper theorems over `Core.Basic` used by both Split and Packed proofs.
-/
module

public import LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Basic
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio

/-! ## Part 5: Notification Suppression Theorems (§2.7.7.2, §2.8.10) -/

theorem uint16_sub_toNat_eq_mod16Sub (a b : UInt16) :
    (a - b).toNat = mod16Sub a.toNat b.toNat := by
  have ha : a.toNat < 65536 := a.toBitVec.isLt
  have hb : b.toNat < 65536 := b.toBitVec.isLt
  unfold mod16Sub U16_MOD
  simp only [UInt16.toNat_sub]
  omega

theorem uint16_sub_sub_one_toNat_eq_mod16Sub (newIdx eventIdx : UInt16) :
    (newIdx - eventIdx - 1).toNat = mod16Sub newIdx.toNat (eventIdx.toNat + 1) := by
  have hn : newIdx.toNat < 65536 := newIdx.toBitVec.isLt
  have he : eventIdx.toNat < 65536 := eventIdx.toBitVec.isLt
  unfold mod16Sub U16_MOD
  simp only [UInt16.toNat_sub, UInt16.toNat_one]
  omega

end LeanVirtio

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## Memory helpers -/

/-- Guest-RAM coverage is inherited by sub-ranges. -/
theorem covers_of_containsRange {ram : RamLayout} {big small : GuestRange}
    (h : ram.Covers big) (hs : GuestRange.containsRange big small) : ram.Covers small := by
  intro a ha
  apply h a
  unfold GuestRange.containsAddr at ha ⊢
  rcases hs with h0 | ⟨h₁, h₂⟩ <;> omega

/-- `disjoint` means exactly "no common address" (strengthens `disjoint_not_both_contain`). -/
theorem disjoint_iff_no_common_addr (r₁ r₂ : GuestRange) :
    GuestRange.disjoint r₁ r₂ ↔ ∀ a, ¬ (r₁.containsAddr a ∧ r₂.containsAddr a) := by
  constructor
  · intro hd a ⟨h₁, h₂⟩
    exact GuestRange.disjoint_not_both_contain hd h₁ h₂
  · intro h
    -- If both ranges are non-empty and overlap, the larger of the two addresses is in both.
    have hmax := h (max r₁.addr r₂.addr)
    unfold GuestRange.containsAddr at hmax
    unfold GuestRange.disjoint
    omega

namespace RingLayoutAux

/-- A sub-segment `[o, o + l)` of a covered segment `[base, base + len)` is covered. -/
theorem covers_sub {ram : RamLayout} {base len o l : Nat} (h : ram.Covers ⟨base, len⟩)
    (h₁ : base ≤ o) (h₂ : o + l ≤ base + len) : ram.Covers ⟨o, l⟩ :=
  covers_of_containsRange h (Or.inr ⟨h₁, h₂⟩)

/-- Powers of two pass the bit trick. -/
theorem two_pow_and_pred (k : Nat) : 2 ^ k &&& (2 ^ k - 1) = 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

/-- A positive `n` passing the bit trick is `2 ^ log2 n`: otherwise `2 ^ log2 n < n`, and bit
    `log2 n` is set in both `n` and `n - 1`. -/
theorem eq_two_pow_log2_of_and_pred {n : Nat} (hn : 0 < n) (h : n &&& (n - 1) = 0) :
    n = 2 ^ n.log2 := by
  have hle : 2 ^ n.log2 ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn)
  have hlt : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  refine Nat.le_antisymm (Nat.le_of_not_lt fun hgt => ?_) hle
  have h₁ : n.testBit n.log2 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hle hlt
  have h₂ : (n - 1).testBit n.log2 = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
  have h₃ := Nat.testBit_and n (n - 1) n.log2
  rw [h, Nat.zero_testBit, h₁, h₂] at h₃
  exact Bool.false_ne_true h₃

/-- The divisors of `2 ^ j` are exactly the powers of two up to `2 ^ j`. -/
theorem dvd_two_pow_iff (j s : Nat) : s ∣ 2 ^ j ↔ ∃ k, k ≤ j ∧ s = 2 ^ k := by
  constructor
  · induction j generalizing s with
    | zero =>
      intro h
      exact ⟨0, Nat.le_refl _, Nat.dvd_one.mp h⟩
    | succ j ih =>
      intro h
      rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
      · -- `s = 2 * t` with `t ∣ 2 ^ j`.
        obtain ⟨t, rfl⟩ : 2 ∣ s := Nat.dvd_of_mod_eq_zero h0
        rw [Nat.pow_succ'] at h
        obtain ⟨k, hk, rfl⟩ := ih t (Nat.dvd_of_mul_dvd_mul_left (by decide) h)
        exact ⟨k + 1, by omega, Nat.pow_succ'.symm⟩
      · -- `s` is odd, hence coprime to 2, hence `s ∣ 2 ^ j`.
        have hc : Nat.Coprime s 2 := by
          rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, h1]
          decide
        rw [Nat.pow_succ] at h
        obtain ⟨k, hk, rfl⟩ := ih s (Nat.Coprime.dvd_of_dvd_mul_right hc h)
        exact ⟨k, by omega, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact Nat.pow_dvd_pow 2 hk

end RingLayoutAux

/-! ## Queue size -/

/-- The bit trick `n > 0 ∧ n &&& (n - 1) = 0` decides "n is a power of two". -/
@[oasis "split.layout.queue_size_power_of_two" refinement]
theorem isPowerOfTwo_iff_exists_pow (n : Nat) : isPowerOfTwo n = true ↔ ∃ k, n = 2 ^ k := by
  rw [isPowerOfTwo_eq_true_iff]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨n.log2, RingLayoutAux.eq_two_pow_log2_of_and_pred hn h⟩
  · rintro ⟨k, rfl⟩
    exact ⟨Nat.two_pow_pos k, RingLayoutAux.two_pow_and_pred k⟩

/-- AMB-02 for all sizes: reducing a free-running 16-bit counter modulo the ring size gives the
    true slot for every counter value iff the size divides 2^16. -/
theorem mod_65536_mod_eq_iff (s : Nat) : (∀ a : Nat, a % 65536 % s = a % s) ↔ s ∣ 65536 := by
  constructor
  · intro h
    have h₀ := h 65536
    rw [Nat.mod_self, Nat.zero_mod] at h₀
    exact Nat.dvd_of_mod_eq_zero h₀.symm
  · intro h a
    exact Nat.mod_mod_of_dvd a h

/-- The divisors of 2^16 are exactly the powers of two up to 2^16. -/
theorem dvd_65536_iff (s : Nat) : s ∣ 65536 ↔ ∃ k, k ≤ 16 ∧ s = 2 ^ k :=
  RingLayoutAux.dvd_two_pow_iff 16 s

/-- AMB-02, exactly: for every Queue Size a ring may use (`s ≤ 2^15`), the free-running 16-bit
    counter reduced modulo `s` gives the true slot for every counter value iff `s` is a power of
    two; otherwise it already fails at the first wrap of the counter (`a = 65536`). -/
theorem free_running_idx_iff_isPowerOfTwo {s : Nat} (hs : s ≤ MAX_QUEUE_SIZE) :
    ((∀ a : Nat, a % 65536 % s = a % s) ↔ isPowerOfTwo s = true) ∧
    (isPowerOfTwo s = false → 65536 % 65536 % s ≠ 65536 % s) := by
  have hiff : (∀ a : Nat, a % 65536 % s = a % s) ↔ isPowerOfTwo s = true := by
    rw [mod_65536_mod_eq_iff, dvd_65536_iff, isPowerOfTwo_iff_exists_pow]
    constructor
    · rintro ⟨k, _, hk⟩
      exact ⟨k, hk⟩
    · rintro ⟨k, rfl⟩
      have hpow : 2 ^ k ≤ 2 ^ 15 := hs
      have hk := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
      exact ⟨k, by omega, rfl⟩
  refine ⟨hiff, fun hp h₀ => ?_⟩
  rw [Nat.mod_self, Nat.zero_mod] at h₀
  obtain ⟨k, _, rfl⟩ := (dvd_65536_iff s).mp (Nat.dvd_of_mod_eq_zero h₀.symm)
  have hk := (isPowerOfTwo_iff_exists_pow (2 ^ k)).mpr ⟨k, rfl⟩
  rw [hp] at hk
  exact Bool.false_ne_true hk

/-! ## `U16_MOD` Divisibility, `AMB-02` & 64-Bit No-Wrap Bounds -/

/-- For any `n ≤ U16_MOD`, `isPowerOfTwo n = true` iff `n ∣ U16_MOD`. -/
theorem isPowerOfTwo_iff_dvd_U16_MOD {n : Nat} (hle : n ≤ U16_MOD) :
    isPowerOfTwo n = true ↔ n ∣ U16_MOD := by
  unfold U16_MOD at hle ⊢
  rw [isPowerOfTwo_iff_exists_pow, dvd_65536_iff]
  constructor
  · rintro ⟨k, rfl⟩
    have hk : k ≤ 16 := by
      by_cases h : k ≤ 16
      · exact h
      · exfalso
        have : 2 ^ 17 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, _, rfl⟩
    exact ⟨k, rfl⟩

/-- Any non-empty segment covered by guest RAM is 64-bit wrap-free (`seg.WF`). -/
theorem covers_wf_of_pos {ram : RamLayout} {seg : GuestRange}
    (hcov : ram.Covers seg) (hlen : 0 < seg.len) : seg.WF := by
  have hin : seg.containsAddr (seg.addr + seg.len - 1) := by
    unfold GuestRange.containsAddr; omega
  have hlt : seg.addr + seg.len - 1 < U64_MOD := (hcov _ hin).lt_U64
  unfold GuestRange.WF
  omega

/-- Additive decomposition of guest-RAM coverage across contiguous sub-segments. -/
theorem Covers_split_iff (ram : RamLayout) (addr k m : Nat) :
    ram.Covers ⟨addr, k + m⟩ ↔ ram.Covers ⟨addr, k⟩ ∧ ram.Covers ⟨addr + k, m⟩ := by
  constructor
  · intro h
    exact ⟨RingLayoutAux.covers_sub h (by omega) (by omega),
      RingLayoutAux.covers_sub h (by omega) (by omega)⟩
  · rintro ⟨hk, hm⟩ a ha
    unfold GuestRange.containsAddr at ha
    dsimp at ha
    by_cases hlt : a < addr + k
    · exact hk a (by unfold GuestRange.containsAddr; dsimp; omega)
    · exact hm a (by unfold GuestRange.containsAddr; dsimp; omega)

/-! ## Raw 16-Byte Little-Endian Encoding & Decoding Characterizations (§2.7.5, §2.8.15) -/

@[simp]
theorem encodeU16LE_length (v : Nat) : (encodeU16LE v).length = 2 := rfl

@[simp]
theorem encodeU32LE_length (v : Nat) : (encodeU32LE v).length = 4 := rfl

@[simp]
theorem encodeU64LE_length (v : Nat) : (encodeU64LE v).length = 8 := rfl

@[simp]
theorem readBytesAt_length (mem : GuestByteMem) (base : Addr) (n : Nat) :
    (readBytesAt mem base n).length = n := by
  simp [readBytesAt]

theorem decodeU16LE_lt (b0 b1 : UInt8) : decodeU16LE b0 b1 < U16_MOD := by
  unfold decodeU16LE U16_MOD
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  omega

theorem decodeU32LE_lt (b0 b1 b2 b3 : UInt8) : decodeU32LE b0 b1 b2 b3 < U32_MOD := by
  unfold decodeU32LE U32_MOD
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  omega

theorem decodeU64LE_lt (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7 < U64_MOD := by
  unfold decodeU64LE U64_MOD
  have hlo := decodeU32LE_lt b0 b1 b2 b3
  have hhi := decodeU32LE_lt b4 b5 b6 b7
  unfold U32_MOD at hlo hhi
  omega

theorem decodeU16LE_encodeU16LE (v : Nat) (hv : v < U16_MOD) :
    match encodeU16LE v with
    | [b0, b1] => decodeU16LE b0 b1 = v
    | _ => False := by
  unfold encodeU16LE decodeU16LE U16_MOD at *
  simp
  omega

theorem decodeU32LE_encodeU32LE (v : Nat) (hv : v < U32_MOD) :
    match encodeU32LE v with
    | [b0, b1, b2, b3] => decodeU32LE b0 b1 b2 b3 = v
    | _ => False := by
  unfold encodeU32LE decodeU32LE U32_MOD at *
  simp
  omega

theorem decodeU64LE_encodeU64LE (v : Nat) (hv : v < U64_MOD) :
    match encodeU64LE v with
    | [b0, b1, b2, b3, b4, b5, b6, b7] => decodeU64LE b0 b1 b2 b3 b4 b5 b6 b7 = v
    | _ => False := by
  unfold encodeU64LE decodeU64LE U64_MOD at *
  have hlo := decodeU32LE_encodeU32LE (v % 4294967296) (by unfold U32_MOD; omega)
  have hhi := decodeU32LE_encodeU32LE (v / 4294967296) (by unfold U32_MOD; omega)
  unfold encodeU32LE at hlo hhi ⊢
  simp only [List.cons_append, List.nil_append] at *
  omega

end LeanVirtio.Strong
