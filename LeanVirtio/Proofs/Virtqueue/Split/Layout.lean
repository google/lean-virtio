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
# Split Virtqueue Ring Layout, Alignment & Used-Element Proofs (§2.7, §2.7.1, §2.7.8)
-/
module

public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Proofs.Basic
import all LeanVirtio.Proofs.Basic
public import LeanVirtio.Ambiguities.Virtqueue
import all LeanVirtio.Ambiguities.Virtqueue
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Packed

@[expose] public section

namespace LeanVirtio

/-- Split Ring alignment and confinement soundness (§2.7.1). -/
@[oasis_helper] theorem T2_split_ring_alignment_and_confinement
    (cfg : VqConfig)
    (ram : RamLayout)
    (h_wf : cfg.splitWF ram = true) :
    cfg.descTableAddr % 16 = 0 ∧
    cfg.availRingAddr % 2 = 0 ∧
    cfg.usedRingAddr % 4 = 0 ∧
    ram.Covers ⟨cfg.descTableAddr, cfg.splitDescTableBytes⟩ ∧
    ram.Covers ⟨cfg.availRingAddr, cfg.splitAvailRingBytes⟩ ∧
    ram.Covers ⟨cfg.usedRingAddr, cfg.splitUsedRingBytes⟩ := by
  simp only [VqConfig.splitWF, VqConfig.splitDescArea, VqConfig.splitAvailArea,
    VqConfig.splitUsedArea, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h_wf
  rcases h_wf with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hd_align⟩, ha_align⟩, hu_align⟩, hd_seg⟩, ha_seg⟩, hu_seg⟩, _⟩
  exact ⟨hd_align, ha_align, hu_align,
    RamLayout.validRange_sound hd_seg,
    RamLayout.validRange_sound ha_seg,
    RamLayout.validRange_sound hu_seg⟩

/-- §2.7.1: a well-formed Split Virtqueue aligns the Descriptor Table to a 16-byte boundary. -/
@[oasis "split.layout.alignment_and_contiguity" obligation]
theorem split_layout_desc_aligned
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) :
    cfg.descTableAddr % 16 = 0 :=
  (T2_split_ring_alignment_and_confinement cfg ram h_wf).1

/-- §2.7.1: a well-formed Split Virtqueue aligns the Available Ring to a 2-byte boundary. -/
@[oasis "split.layout.alignment_and_contiguity" obligation]
theorem split_layout_avail_aligned
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) :
    cfg.availRingAddr % 2 = 0 :=
  (T2_split_ring_alignment_and_confinement cfg ram h_wf).2.1

/-- §2.7.1: a well-formed Split Virtqueue aligns the Used Ring to a 4-byte boundary. -/
@[oasis "split.layout.alignment_and_contiguity" obligation]
theorem split_layout_used_aligned
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) :
    cfg.usedRingAddr % 4 = 0 :=
  (T2_split_ring_alignment_and_confinement cfg ram h_wf).2.2.1

/-- §2.7: a well-formed Split Virtqueue's Descriptor Table (`16 * size` bytes) is physically
    contiguous in guest RAM. -/
@[oasis "split.layout.alignment_and_contiguity" obligation]
theorem split_layout_desc_contiguous
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) :
    ram.Covers ⟨cfg.descTableAddr, cfg.splitDescTableBytes⟩ :=
  (T2_split_ring_alignment_and_confinement cfg ram h_wf).2.2.2.1

/-- §2.7: a well-formed Split Virtqueue's Available Ring (`6 + 2 * size` bytes) is physically
    contiguous in guest RAM. -/
@[oasis "split.layout.alignment_and_contiguity" obligation]
theorem split_layout_avail_contiguous
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) :
    ram.Covers ⟨cfg.availRingAddr, cfg.splitAvailRingBytes⟩ :=
  (T2_split_ring_alignment_and_confinement cfg ram h_wf).2.2.2.2.1

/-- §2.7: a well-formed Split Virtqueue's Used Ring (`6 + 8 * size` bytes) is physically
    contiguous in guest RAM. -/
@[oasis "split.layout.alignment_and_contiguity" obligation]
theorem split_layout_used_contiguous
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) :
    ram.Covers ⟨cfg.usedRingAddr, cfg.splitUsedRingBytes⟩ :=
  (T2_split_ring_alignment_and_confinement cfg ram h_wf).2.2.2.2.2

/-- §2.7: a well-formed Split Virtqueue's Queue Size is a power of two. -/
@[oasis "split.layout.queue_size_power_of_two" obligation]
theorem split_layout_queue_size_power_of_two
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) :
    ∃ k, cfg.size = 2 ^ k :=
  ((splitWF_iff_layoutOk cfg ram).mp h_wf).size_pow2

/-- §2.7: a well-formed Split Virtqueue's Queue Size is at most `MAX_QUEUE_SIZE` (`32768`). -/
@[oasis "split.layout.max_queue_size" obligation]
theorem split_layout_max_queue_size
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) :
    cfg.size ≤ MAX_QUEUE_SIZE :=
  ((splitWF_iff_layoutOk cfg ram).mp h_wf).size_le_max

/-! ## Part 4: Used Buffer Recording Theorems (§2.7.8.2) -/

/-- Used buffer bounds accuracy and 32-bit field exactness (§2.7.8, §2.7.8.2; see
    `mkUsedElem_sound_ValidUsedElem` and `Strong.mkUsedElem_eq_some_iff` for the full relational
    and biconditional characterizations). -/
@[oasis_helper] theorem T4_mkUsedElem_bounds_exact
    (headIdx bytesWritten writableCap : Nat)
    (elem : UsedElem)
    (h_some : mkUsedElem headIdx bytesWritten writableCap = some elem) :
    headIdx < MAX_QUEUE_SIZE ∧
    bytesWritten ≤ writableCap ∧
    bytesWritten < U32_MOD ∧
    elem.id.toNat = headIdx ∧
    elem.len.toNat = bytesWritten := by
  unfold mkUsedElem at h_some
  split at h_some
  · rename_i h
    cases h_some
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hh, hw⟩, hl⟩ := h
    exact ⟨hh, hw, hl, Nat.mod_eq_of_lt (Nat.lt_trans hh (by decide)), Nat.mod_eq_of_lt hl⟩
  · contradiction

/-- Rejection of over-capacity writes and of lengths the `le32 len` field cannot hold (§2.7.8;
    see `Strong.mkUsedElem_eq_none_iff` for the biconditional characterization). -/
@[oasis_helper] theorem T4_oversized_write_rejected
    (headIdx bytesWritten writableCap : Nat)
    (h_bad : bytesWritten > writableCap ∨ bytesWritten ≥ U32_MOD) :
    mkUsedElem headIdx bytesWritten writableCap = none := by
  simp [mkUsedElem]
  omega

end LeanVirtio

namespace LeanVirtio.Strong

open LeanVirtio

/-- Split rings (power-of-two Queue Size, §2.7) can use the free-running 16-bit `idx` modulo the
    Queue Size as the ring slot. -/
@[oasis_helper] theorem splitWF_free_running_idx {cfg : VqConfig} {ram : RamLayout}
    (h : cfg.splitWF ram = true) (a : Nat) : a % 65536 % cfg.size = a % cfg.size := by
  simp only [VqConfig.splitWF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hmax, hpow⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact (free_running_idx_iff_isPowerOfTwo hmax).1.mpr hpow a

/-! ## Ring well-formedness, exactly -/

/-- Closed-form equivalence for `VqConfig.splitWF` without `RamLayout.validRange` indirection (§2.7, §2.7.1). -/
@[model_check "split.layout.alignment_and_contiguity", oasis_helper]
theorem splitWF_iff (cfg : VqConfig) (ram : RamLayout) :
    cfg.splitWF ram = true ↔
      0 < cfg.size ∧ cfg.size ≤ MAX_QUEUE_SIZE ∧ (∃ k, cfg.size = 2 ^ k) ∧
      cfg.descTableAddr % 16 = 0 ∧ cfg.availRingAddr % 2 = 0 ∧ cfg.usedRingAddr % 4 = 0 ∧
      ram.Covers ⟨cfg.descTableAddr, 16 * cfg.size⟩ ∧
      ram.Covers ⟨cfg.availRingAddr, 6 + 2 * cfg.size⟩ ∧
      ram.Covers ⟨cfg.usedRingAddr, 6 + 8 * cfg.size⟩ ∧
      GuestRange.disjoint cfg.splitDescArea cfg.splitAvailArea ∧
      GuestRange.disjoint cfg.splitDescArea cfg.splitUsedArea ∧
      GuestRange.disjoint cfg.splitAvailArea cfg.splitUsedArea := by
  rw [splitWF_iff_layoutOk]
  constructor
  · intro h
    exact ⟨h.size_pos, h.size_le_max, h.size_pow2, h.desc_aligned, h.avail_aligned, h.used_aligned,
      h.desc_covered, h.avail_covered, h.used_covered,
      h.desc_avail_disjoint, h.desc_used_disjoint, h.avail_used_disjoint⟩
  · rintro ⟨_, hmax, hpow, hda, haa, hua, hdc, hac, huc, hda_d, hdu_d, hau_d⟩
    exact ⟨hmax, hpow, hda, haa, hua, hdc, hac, huc, hda_d, hdu_d, hau_d⟩

/-! ## Every ring field the device accesses is guest RAM and naturally aligned -/

/-- Split descriptor table entry `i` (§2.7.5): 16 bytes, 16-byte aligned. -/
@[oasis_helper] theorem splitWF_desc_entry {cfg : VqConfig} {ram : RamLayout} (h : cfg.splitWF ram = true)
    (i : Nat) (hi : i < cfg.size) :
    ram.Covers ⟨cfg.descTableAddr + 16 * i, 16⟩ ∧ (cfg.descTableAddr + 16 * i) % 16 = 0 := by
  obtain ⟨_, _, _, hd, _, _, hcd, _, _, _, _, _⟩ := (splitWF_iff cfg ram).mp h
  exact ⟨RingLayoutAux.covers_sub hcd (by omega) (by omega), by omega⟩

/-- Split available ring (§2.7.6): `flags`, `idx`, `ring[i]` and `used_event`, each 2 bytes and
    2-byte aligned. -/
@[oasis_helper] theorem splitWF_avail_fields {cfg : VqConfig} {ram : RamLayout} (h : cfg.splitWF ram = true) :
    ram.Covers ⟨cfg.availRingAddr, 2⟩ ∧ cfg.availRingAddr % 2 = 0 ∧
    ram.Covers ⟨cfg.availRingAddr + 2, 2⟩ ∧ (cfg.availRingAddr + 2) % 2 = 0 ∧
    (∀ i, i < cfg.size →
      ram.Covers ⟨cfg.availRingAddr + 4 + 2 * i, 2⟩ ∧ (cfg.availRingAddr + 4 + 2 * i) % 2 = 0) ∧
    ram.Covers ⟨cfg.availRingAddr + 4 + 2 * cfg.size, 2⟩ ∧
      (cfg.availRingAddr + 4 + 2 * cfg.size) % 2 = 0 := by
  obtain ⟨_, _, _, _, ha, _, _, hca, _, _, _, _⟩ := (splitWF_iff cfg ram).mp h
  exact ⟨RingLayoutAux.covers_sub hca (by omega) (by omega), ha,
    RingLayoutAux.covers_sub hca (by omega) (by omega), by omega,
    fun i hi => ⟨RingLayoutAux.covers_sub hca (by omega) (by omega), by omega⟩,
    RingLayoutAux.covers_sub hca (by omega) (by omega), by omega⟩

/-- Split used ring (§2.7.8): `flags`, `idx` (2 bytes, 2-aligned), `ring[i].id` and `ring[i].len`
    (4 bytes, 4-aligned) and `avail_event` (2 bytes, 2-aligned). -/
@[oasis_helper] theorem splitWF_used_fields {cfg : VqConfig} {ram : RamLayout} (h : cfg.splitWF ram = true) :
    ram.Covers ⟨cfg.usedRingAddr, 2⟩ ∧ cfg.usedRingAddr % 2 = 0 ∧
    ram.Covers ⟨cfg.usedRingAddr + 2, 2⟩ ∧ (cfg.usedRingAddr + 2) % 2 = 0 ∧
    (∀ i, i < cfg.size →
      ram.Covers ⟨cfg.usedRingAddr + 4 + 8 * i, 4⟩ ∧ (cfg.usedRingAddr + 4 + 8 * i) % 4 = 0 ∧
      ram.Covers ⟨cfg.usedRingAddr + 8 + 8 * i, 4⟩ ∧ (cfg.usedRingAddr + 8 + 8 * i) % 4 = 0) ∧
    ram.Covers ⟨cfg.usedRingAddr + 4 + 8 * cfg.size, 2⟩ ∧
      (cfg.usedRingAddr + 4 + 8 * cfg.size) % 2 = 0 := by
  obtain ⟨_, _, _, _, _, hu, _, _, hcu, _, _, _⟩ := (splitWF_iff cfg ram).mp h
  exact ⟨RingLayoutAux.covers_sub hcu (by omega) (by omega), by omega,
    RingLayoutAux.covers_sub hcu (by omega) (by omega), by omega,
    fun i hi => ⟨RingLayoutAux.covers_sub hcu (by omega) (by omega), by omega,
      RingLayoutAux.covers_sub hcu (by omega) (by omega), by omega⟩,
    RingLayoutAux.covers_sub hcu (by omega) (by omega), by omega⟩

/-! ## Used elements (§2.7.8), exactly -/

/-- Exact `iff` characterization of `mkUsedElem headIdx bytesWritten writableCap = some e` (§2.7.8). -/
@[model_check "split.used.len_and_write_bounds", oasis_helper]
theorem mkUsedElem_eq_some_iff (headIdx bytesWritten writableCap : Nat) (e : UsedElem) :
    mkUsedElem headIdx bytesWritten writableCap = some e ↔
      headIdx < MAX_QUEUE_SIZE ∧ bytesWritten ≤ writableCap ∧ bytesWritten < U32_MOD ∧
      e.id.toNat = headIdx ∧ e.len.toNat = bytesWritten := by
  constructor
  · exact T4_mkUsedElem_bounds_exact headIdx bytesWritten writableCap e
  · rintro ⟨hh, hb, hu, rfl, rfl⟩
    simp [mkUsedElem, hh, hb, hu]

@[oasis_helper] theorem mkUsedElem_eq_none_iff (headIdx bytesWritten writableCap : Nat) :
    mkUsedElem headIdx bytesWritten writableCap = none ↔
      ¬ (headIdx < MAX_QUEUE_SIZE ∧ bytesWritten ≤ writableCap ∧ bytesWritten < U32_MOD) := by
  unfold mkUsedElem
  split <;> simp_all

/-- Injectivity of `mkUsedElem` in `(headIdx, bytesWritten)`. -/
@[oasis_helper] theorem T4_mkUsedElem_injective
    {h1 b1 c1 h2 b2 c2 : Nat} {e : UsedElem}
    (he1 : mkUsedElem h1 b1 c1 = some e)
    (he2 : mkUsedElem h2 b2 c2 = some e) :
    h1 = h2 ∧ b1 = b2 := by
  obtain ⟨_, _, _, hid1, hlen1⟩ := T4_mkUsedElem_bounds_exact h1 b1 c1 e he1
  obtain ⟨_, _, _, hid2, hlen2⟩ := T4_mkUsedElem_bounds_exact h2 b2 c2 e he2
  exact ⟨hid1.symm.trans hid2, hlen1.symm.trans hlen2⟩

/-- `Ambiguities.freeRunningMod16` agrees with `Ambiguities.exactPackedSlot` for all `(idx, delta)`
    iff `size ∣ U16_MOD` (`AMB-02`). -/
@[oasis_helper] theorem AMB_02_freeRunningMod16_exact_iff_dvd (size : Nat) :
    (∀ idx delta : Nat,
      Ambiguities.freeRunningMod16 idx delta size = Ambiguities.exactPackedSlot idx delta size) ↔
    size ∣ U16_MOD := by
  unfold Ambiguities.freeRunningMod16 Ambiguities.exactPackedSlot U16_MOD
  rw [← mod_65536_mod_eq_iff]
  constructor
  · intro h a
    simpa using h a 0
  · intro h idx delta
    exact h (idx + delta)

/-- For any queue size `size ≤ MAX_QUEUE_SIZE`, `freeRunningMod16` agrees with `exactPackedSlot`
    on all inputs iff `isPowerOfTwo size = true` (`AMB-02`). -/
@[oasis "split.layout.queue_size_power_of_two" ambiguity, oasis_helper]
theorem AMB_02_freeRunningMod16_exact_iff_isPowerOfTwo {size : Nat} (hsz : size ≤ MAX_QUEUE_SIZE) :
    (∀ idx delta : Nat,
      Ambiguities.freeRunningMod16 idx delta size = Ambiguities.exactPackedSlot idx delta size) ↔
    isPowerOfTwo size = true := by
  rw [AMB_02_freeRunningMod16_exact_iff_dvd]
  unfold U16_MOD
  rw [← mod_65536_mod_eq_iff, (free_running_idx_iff_isPowerOfTwo hsz).1]

/-- Every well-formed Split queue executes `freeRunningMod16` without wrap-boundary drift. -/
@[oasis_helper] theorem splitWF_freeRunningMod16_exact
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) (idx delta : Nat) :
    Ambiguities.freeRunningMod16 idx delta cfg.size =
      Ambiguities.exactPackedSlot idx delta cfg.size := by
  unfold Ambiguities.freeRunningMod16 Ambiguities.exactPackedSlot
  exact splitWF_free_running_idx h_wf (idx + delta)

/-- Wire `BitVec 16` counter reduction modulo `cfg.size` is exact on any well-formed Split queue. -/
@[oasis_helper] theorem splitWF_ring_index_exact_uint16
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true) (counter : Nat) :
    (BitVec.ofNat 16 counter).toNat % cfg.size = counter % cfg.size := by
  rw [BitVec.toNat_ofNat]
  exact splitWF_free_running_idx h_wf counter

/-- Well-formedness of a Split queue implies 64-bit wrap-freedom of all three ring tables. -/
@[oasis_helper] theorem T2_splitWF_iff_and_no_wrap (cfg : VqConfig) (ram : RamLayout)
    (h_wf : cfg.splitWF ram = true) :
    cfg.descTableAddr + 16 * cfg.size ≤ U64_MOD ∧
    cfg.availRingAddr + (6 + 2 * cfg.size) ≤ U64_MOD ∧
    cfg.usedRingAddr + (6 + 8 * cfg.size) ≤ U64_MOD := by
  obtain ⟨hpos, _, _, _, _, _, hcd, hca, hcu, _, _, _⟩ := (splitWF_iff cfg ram).mp h_wf
  exact ⟨covers_wf_of_pos hcd (by dsimp; omega),
    covers_wf_of_pos hca (by dsimp; omega),
    covers_wf_of_pos hcu (by dsimp; omega)⟩

/-- Every individual descriptor slot, available ring entry, and used ring entry of a well-formed
    Split queue is aligned, covered by guest RAM, and 64-bit wrap-free (`< U64_MOD`). -/
@[oasis_helper] theorem T2_split_slot_confinement_and_alignment
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.splitWF ram = true)
    (i : Nat) (hi : i < cfg.size) :
    ram.Covers ⟨cfg.descTableAddr + 16 * i, 16⟩ ∧
    (cfg.descTableAddr + 16 * i) % 16 = 0 ∧
    cfg.descTableAddr + 16 * i + 16 ≤ U64_MOD ∧
    ram.Covers ⟨cfg.availRingAddr + 4 + 2 * i, 2⟩ ∧
    (cfg.availRingAddr + 4 + 2 * i) % 2 = 0 ∧
    cfg.availRingAddr + 4 + 2 * i + 2 ≤ U64_MOD ∧
    ram.Covers ⟨cfg.usedRingAddr + 4 + 8 * i, 8⟩ ∧
    (cfg.usedRingAddr + 4 + 8 * i) % 4 = 0 ∧
    cfg.usedRingAddr + 4 + 8 * i + 8 ≤ U64_MOD := by
  obtain ⟨hdesc_cov, hdesc_align⟩ := splitWF_desc_entry h_wf i hi
  obtain ⟨_, _, _, _, havail_i, _, _⟩ := splitWF_avail_fields h_wf
  obtain ⟨havail_cov, havail_align⟩ := havail_i i hi
  obtain ⟨_, _, _, _, _, hu, _, _, hcu, _, _, _⟩ := (splitWF_iff cfg ram).mp h_wf
  have hused_cov : ram.Covers ⟨cfg.usedRingAddr + 4 + 8 * i, 8⟩ :=
    RingLayoutAux.covers_sub hcu (by omega) (by omega)
  exact ⟨hdesc_cov, hdesc_align, covers_wf_of_pos hdesc_cov (by dsimp; omega),
    havail_cov, havail_align, covers_wf_of_pos havail_cov (by dsimp; omega),
    hused_cov, by omega, covers_wf_of_pos hused_cov (by dsimp; omega)⟩

/-- Byte-level pairwise disjointness of all three Split Virtqueue ring parts (`AMB-07`):
    on any well-formed Split queue, no physical byte address belongs to more than one ring part. -/
@[oasis_helper] theorem splitWF_rings_byte_disjoint {cfg : VqConfig} {ram : RamLayout}
    (h_wf : cfg.splitWF ram = true) (a : Nat) :
    ¬ (cfg.splitDescArea.containsAddr a ∧ cfg.splitAvailArea.containsAddr a) ∧
    ¬ (cfg.splitDescArea.containsAddr a ∧ cfg.splitUsedArea.containsAddr a) ∧
    ¬ (cfg.splitAvailArea.containsAddr a ∧ cfg.splitUsedArea.containsAddr a) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hda, hdu, hau⟩ := (splitWF_iff cfg ram).mp h_wf
  exact ⟨(disjoint_iff_no_common_addr _ _).mp hda a,
    (disjoint_iff_no_common_addr _ _).mp hdu a,
    (disjoint_iff_no_common_addr _ _).mp hau a⟩

end LeanVirtio.Strong
