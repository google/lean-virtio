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
# Packed Virtqueue Ring Layout & Alignment Proofs (§2.8, §2.8.10.1, §2.8.11)
-/
module

public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public import LeanVirtio.Proofs.Basic
import all LeanVirtio.Proofs.Basic
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio

/-- Packed Ring alignment and confinement soundness (§2.8.10.1, §2.8.11). -/
@[oasis_helper] theorem T2_packed_ring_alignment_and_confinement
    (cfg : VqConfig)
    (ram : RamLayout)
    (h_wf : cfg.packedWF ram = true) :
    cfg.descAddr % 16 = 0 ∧
    cfg.driverEventAddr % 4 = 0 ∧
    cfg.deviceEventAddr % 4 = 0 ∧
    ram.Covers ⟨cfg.descAddr, 16 * cfg.size⟩ ∧
    ram.Covers ⟨cfg.driverEventAddr, 4⟩ ∧
    ram.Covers ⟨cfg.deviceEventAddr, 4⟩ := by
  simp only [VqConfig.packedWF, VqConfig.packedDescArea, VqConfig.packedDriverArea,
    VqConfig.packedDeviceArea, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h_wf
  rcases h_wf with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hd_align⟩, ha_align⟩, hu_align⟩, hd_seg⟩, ha_seg⟩, hu_seg⟩, _⟩
  exact ⟨hd_align, ha_align, hu_align,
    RamLayout.validRange_sound hd_seg,
    RamLayout.validRange_sound ha_seg,
    RamLayout.validRange_sound hu_seg⟩

/-- A well-formed Packed virtqueue has positive queue size (§2.8, §2.8.10.1). -/
@[oasis "packed.layout.alignment_and_size" obligation]
theorem packed_size_pos
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true) :
    0 < cfg.size :=
  ((packedWF_iff_layoutOk cfg ram).mp h_wf).size_pos

/-- Packed virtqueues support up to `2^15` (`MAX_QUEUE_SIZE`) entries (§2.8). -/
@[oasis "packed.layout.alignment_and_size" obligation]
theorem packed_size_le_max
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true) :
    cfg.size ≤ MAX_QUEUE_SIZE :=
  ((packedWF_iff_layoutOk cfg ram).mp h_wf).size_le_max

/-- The Packed descriptor ring starts at a 16-byte-aligned physical address (§2.8.10.1, §2.8.11). -/
@[oasis "packed.layout.alignment_and_size" obligation]
theorem packed_desc_ring_aligned
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true) :
    cfg.descAddr % 16 = 0 :=
  (T2_packed_ring_alignment_and_confinement cfg ram h_wf).1

/-- The Packed Driver Event Suppression structure starts at a 4-byte-aligned physical address
    (§2.8.10.1, §2.8.11). -/
@[oasis "packed.layout.alignment_and_size" obligation]
theorem packed_driver_event_aligned
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true) :
    cfg.driverEventAddr % 4 = 0 :=
  (T2_packed_ring_alignment_and_confinement cfg ram h_wf).2.1

/-- The Packed Device Event Suppression structure starts at a 4-byte-aligned physical address
    (§2.8.10.1, §2.8.11). -/
@[oasis "packed.layout.alignment_and_size" obligation]
theorem packed_device_event_aligned
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true) :
    cfg.deviceEventAddr % 4 = 0 :=
  (T2_packed_ring_alignment_and_confinement cfg ram h_wf).2.2.1

/-- The Packed descriptor ring occupies `16 * cfg.size` contiguous bytes in guest RAM (§2.8, §2.8.10.1). -/
@[oasis "packed.layout.alignment_and_size" obligation]
theorem packed_desc_ring_in_ram
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true) :
    ram.Covers ⟨cfg.descAddr, 16 * cfg.size⟩ :=
  (T2_packed_ring_alignment_and_confinement cfg ram h_wf).2.2.2.1

/-- The Packed Driver Event Suppression structure occupies 4 contiguous bytes in guest RAM
    (§2.8, §2.8.10.1). -/
@[oasis "packed.layout.alignment_and_size" obligation]
theorem packed_driver_event_in_ram
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true) :
    ram.Covers ⟨cfg.driverEventAddr, 4⟩ :=
  (T2_packed_ring_alignment_and_confinement cfg ram h_wf).2.2.2.2.1

/-- The Packed Device Event Suppression structure occupies 4 contiguous bytes in guest RAM
    (§2.8, §2.8.10.1). -/
@[oasis "packed.layout.alignment_and_size" obligation]
theorem packed_device_event_in_ram
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true) :
    ram.Covers ⟨cfg.deviceEventAddr, 4⟩ :=
  (T2_packed_ring_alignment_and_confinement cfg ram h_wf).2.2.2.2.2

end LeanVirtio

namespace LeanVirtio.Strong

open LeanVirtio

/-- Every packed Queue Size that is not a power of two breaks this (AMB-02 is not specific to the
    example size 30000); it already fails at the first wrap of the counter. -/
@[oasis_helper] theorem packed_free_running_idx_fails {s : Nat} (hp : isPowerOfTwo s = false) :
    ∃ a, a % 65536 % s ≠ a % s := by
  refine ⟨65536, fun h₀ => ?_⟩
  rw [Nat.mod_self, Nat.zero_mod] at h₀
  obtain ⟨k, _, rfl⟩ := (dvd_65536_iff s).mp (Nat.dvd_of_mod_eq_zero h₀.symm)
  have hk := (isPowerOfTwo_iff_exists_pow (2 ^ k)).mpr ⟨k, rfl⟩
  rw [hp] at hk
  exact Bool.false_ne_true hk

/-- Closed-form equivalence for `VqConfig.packedWF` without `RamLayout.validRange` indirection (§2.8, §2.8.10.1, §2.8.11). -/
@[oasis_helper] theorem packedWF_iff (cfg : VqConfig) (ram : RamLayout) :
    cfg.packedWF ram = true ↔
      0 < cfg.size ∧ cfg.size ≤ MAX_QUEUE_SIZE ∧
      cfg.descAddr % 16 = 0 ∧ cfg.driverEventAddr % 4 = 0 ∧ cfg.deviceEventAddr % 4 = 0 ∧
      ram.Covers ⟨cfg.descAddr, 16 * cfg.size⟩ ∧
      ram.Covers ⟨cfg.driverEventAddr, 4⟩ ∧
      ram.Covers ⟨cfg.deviceEventAddr, 4⟩ ∧
      GuestRange.disjoint cfg.packedDescArea cfg.packedDriverArea ∧
      GuestRange.disjoint cfg.packedDescArea cfg.packedDeviceArea ∧
      GuestRange.disjoint cfg.packedDriverArea cfg.packedDeviceArea := by
  rw [packedWF_iff_layoutOk]
  constructor
  · intro h
    exact ⟨h.size_pos, h.size_le_max, h.desc_aligned, h.driver_event_aligned, h.device_event_aligned,
      h.desc_covered, h.driver_event_covered, h.device_event_covered,
      h.desc_driver_event_disjoint, h.desc_device_event_disjoint, h.driver_device_event_disjoint⟩
  · rintro ⟨hpos, hmax, hda, haa, hua, hdc, hac, huc, hda_d, hdu_d, hau_d⟩
    exact ⟨hpos, hmax, hda, haa, hua, hdc, hac, huc, hda_d, hdu_d, hau_d⟩

/-- Packed descriptor ring entry `i` (§2.8.13): 16 bytes, 16-byte aligned. -/
@[oasis_helper] theorem packedWF_desc_entry {cfg : VqConfig} {ram : RamLayout} (h : cfg.packedWF ram = true)
    (i : Nat) (hi : i < cfg.size) :
    ram.Covers ⟨cfg.descAddr + 16 * i, 16⟩ ∧ (cfg.descAddr + 16 * i) % 16 = 0 := by
  obtain ⟨_, _, hd, _, _, hcd, _, _, _, _, _⟩ := (packedWF_iff cfg ram).mp h
  exact ⟨RingLayoutAux.covers_sub hcd (by omega) (by omega), by omega⟩

/-- Packed event suppression structures (§2.8.10): the `desc` and `flags` halves of both
    structures, each 2 bytes and 2-byte aligned. -/
@[oasis_helper] theorem packedWF_event_fields {cfg : VqConfig} {ram : RamLayout} (h : cfg.packedWF ram = true) :
    ram.Covers ⟨cfg.driverEventAddr, 2⟩ ∧ cfg.driverEventAddr % 2 = 0 ∧
    ram.Covers ⟨cfg.driverEventAddr + 2, 2⟩ ∧ (cfg.driverEventAddr + 2) % 2 = 0 ∧
    ram.Covers ⟨cfg.deviceEventAddr, 2⟩ ∧ cfg.deviceEventAddr % 2 = 0 ∧
    ram.Covers ⟨cfg.deviceEventAddr + 2, 2⟩ ∧ (cfg.deviceEventAddr + 2) % 2 = 0 := by
  obtain ⟨_, _, _, ha, hu, _, hca, hcu, _, _, _⟩ := (packedWF_iff cfg ram).mp h
  exact ⟨RingLayoutAux.covers_sub hca (by omega) (by omega), by omega,
    RingLayoutAux.covers_sub hca (by omega) (by omega), by omega,
    RingLayoutAux.covers_sub hcu (by omega) (by omega), by omega,
    RingLayoutAux.covers_sub hcu (by omega) (by omega), by omega⟩

/-- Every individual descriptor slot and both event suppression structures of a well-formed
    Packed queue are aligned, covered by guest RAM, and 64-bit wrap-free (`< U64_MOD`). -/
@[oasis_helper] theorem T2_packed_slot_confinement_and_alignment
    (cfg : VqConfig) (ram : RamLayout) (h_wf : cfg.packedWF ram = true)
    (i : Nat) (hi : i < cfg.size) :
    ram.Covers ⟨cfg.descAddr + 16 * i, 16⟩ ∧
    (cfg.descAddr + 16 * i) % 16 = 0 ∧
    cfg.descAddr + 16 * i + 16 ≤ U64_MOD ∧
    ram.Covers ⟨cfg.driverEventAddr, 4⟩ ∧
    cfg.driverEventAddr % 4 = 0 ∧
    cfg.driverEventAddr + 4 ≤ U64_MOD ∧
    ram.Covers ⟨cfg.deviceEventAddr, 4⟩ ∧
    cfg.deviceEventAddr % 4 = 0 ∧
    cfg.deviceEventAddr + 4 ≤ U64_MOD := by
  obtain ⟨hdesc_cov, hdesc_align⟩ := packedWF_desc_entry h_wf i hi
  obtain ⟨_, _, _, ha, hu, _, hca, hcu, _, _, _⟩ := (packedWF_iff cfg ram).mp h_wf
  exact ⟨hdesc_cov, hdesc_align, covers_wf_of_pos hdesc_cov (by dsimp; omega),
    hca, ha, covers_wf_of_pos hca (by dsimp; omega),
    hcu, hu, covers_wf_of_pos hcu (by dsimp; omega)⟩

/-- Byte-level pairwise disjointness of all three Packed Virtqueue ring parts (`AMB-07`):
    on any well-formed Packed queue, no physical byte address belongs to more than one ring part. -/
@[oasis_helper] theorem packedWF_rings_byte_disjoint {cfg : VqConfig} {ram : RamLayout}
    (h_wf : cfg.packedWF ram = true) (a : Nat) :
    ¬ (cfg.packedDescArea.containsAddr a ∧ cfg.packedDriverArea.containsAddr a) ∧
    ¬ (cfg.packedDescArea.containsAddr a ∧ cfg.packedDeviceArea.containsAddr a) ∧
    ¬ (cfg.packedDriverArea.containsAddr a ∧ cfg.packedDeviceArea.containsAddr a) := by
  obtain ⟨_, _, _, _, _, _, _, _, hda, hdu, hau⟩ := (packedWF_iff cfg ram).mp h_wf
  exact ⟨(disjoint_iff_no_common_addr _ _).mp hda a,
    (disjoint_iff_no_common_addr _ _).mp hdu a,
    (disjoint_iff_no_common_addr _ _).mp hau a⟩

end LeanVirtio.Strong
