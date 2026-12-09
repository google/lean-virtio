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
# Byte-Stream Representation Independence & Spatial Confinement Proofs (§2.7.4.1, §2.7.5.1)
-/
module

public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
import all LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
public import LeanVirtio.Proofs.Virtqueue.Split.Chain
import all LeanVirtio.Proofs.Virtqueue.Split.Chain
public import LeanVirtio.Proofs.Witnesses.Virtqueue
import all LeanVirtio.Proofs.Witnesses.Virtqueue
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed

@[expose] public section

namespace LeanVirtio

/-- Spatial memory confinement to valid guest physical RAM (§2.7.5.1). -/
@[oasis "split.desc.index_bounds_and_ram" refinement]
theorem T2_spatial_confinement
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : SplitDescOracle)
    (head : Nat)
    (chain : ValidatedChain)
    (h_ok : chainSpec pol cfg ram rd head = .ok chain)
    (a : Nat)
    (h_access : a ∈ flatRanges chain.readable ∨ a ∈ flatRanges chain.writable) :
    ram.ContainsAddr a ∧ a < U64_MOD := by
  have ⟨_, h_read_valid, h_write_valid, _, _⟩ := T1_split_chainSpec_sound pol cfg ram rd head chain h_ok
  have h_seg : ∃ seg, ram.validRange seg = true ∧ a ∈ seg.flat := by
    rcases h_access with h_r | h_w
    · rw [mem_flatRanges_iff] at h_r
      rcases h_r with ⟨seg, h_seg_mem, h_a_seg⟩
      exact ⟨seg, (h_read_valid seg h_seg_mem).2, h_a_seg⟩
    · rw [mem_flatRanges_iff] at h_w
      rcases h_w with ⟨seg, h_seg_mem, h_a_seg⟩
      exact ⟨seg, (h_write_valid seg h_seg_mem).2, h_a_seg⟩
  rcases h_seg with ⟨seg, h_valid, h_a⟩
  rw [GuestRange.mem_flat_iff] at h_a
  have h_ram := RamLayout.validRange_sound h_valid a h_a
  exact ⟨h_ram, h_ram.lt_U64⟩

/-- Single-byte frame property: writing to a disjoint writable buffer preserves read-only memory
    (§2.7.5.1, §2.8.15; generalized to multi-byte streams in `Strong.writeBytes_frame` and
    `Strong.T2_writeBytes_preserves_readable_stream`). -/
@[oasis "split.desc.no_write_readable" interpretation,
  oasis "split.desc.no_write_desc_table" interpretation,
  oasis "packed.desc.no_write_readable" interpretation]
theorem T2_write_preserves_disjoint_region
    (m : ByteMem)
    (wReg roReg : GuestRange)
    (wAddr rAddr : Nat)
    (v : UInt8)
    (h_disj : GuestRange.disjoint wReg roReg)
    (h_w : wReg.containsAddr wAddr)
    (h_r : roReg.containsAddr rAddr) :
    writeByte m wAddr v rAddr = m rAddr := by
  unfold writeByte
  have h_ne : rAddr ≠ wAddr := by
    intro heq
    rw [heq] at h_r
    exact GuestRange.disjoint_not_both_contain h_disj h_w h_r
  have h_beq_false : (rAddr == wAddr) = false := beq_false_of_ne h_ne
  simp [h_beq_false]

/-! ## Part 3: Representation Independence Theorems (§2.7.4.1) -/

/-- Basic OASIS §2.7.4.1 Representation Independence: `readByteStream` depends solely on
    `flatRanges` (`FramingEquiv` / `framingEquiv`) and never on descriptor segmentation. -/
@[oasis "split.framing.representation_independence" refinement]
theorem T3_representation_independence :
    FramingIndependent (fun rs mem => readByteStream mem rs) ∧
    (∀ rs1 rs2 mem, framingEquiv rs1 rs2 = true → readByteStream mem rs1 = readByteStream mem rs2) := by
  refine ⟨fun _ _ _ h => ?_, fun rs1 rs2 mem h => ?_⟩
  · simp [readByteStream, FramingEquiv] at h ⊢
    rw [h]
  · rw [framingEquiv_iff] at h
    simp [readByteStream, FramingEquiv] at h ⊢
    rw [h]

end LeanVirtio

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## Multi-segment framing independence (§2.7.4.1) -/

/-- Prefix slicing of `readByteStream` is representation-independent (§2.7.4.1). -/
@[oasis "split.framing.representation_independence" refinement]
theorem readByteStream_take_framingIndependent (k : Nat) :
    FramingIndependent (fun rs mem => (readByteStream mem rs).take k) := by
  intro rs1 rs2 mem h
  simp only [readByteStream, FramingEquiv] at h ⊢
  rw [h]

/-- Suffix slicing of `readByteStream` is representation-independent (§2.7.4.1). -/
@[oasis "split.framing.representation_independence" refinement]
theorem readByteStream_drop_framingIndependent (k : Nat) :
    FramingIndependent (fun rs mem => (readByteStream mem rs).drop k) := by
  intro rs1 rs2 mem h
  simp only [readByteStream, FramingEquiv] at h ⊢
  rw [h]

/-- Concatenating scatter-gather range lists concatenates their read byte streams (§2.7.4.1). -/
theorem readByteStream_append (m : ByteMem) (rs1 rs2 : List GuestRange) :
    readByteStream m (rs1 ++ rs2) = readByteStream m rs1 ++ readByteStream m rs2 := by
  simp [readByteStream, flatRanges_append, List.map_append]

/-- Total byte capacity is additive across range list concatenation. -/
theorem totalRangeBytes_append (rs1 rs2 : List GuestRange) :
    totalRangeBytes (rs1 ++ rs2) = totalRangeBytes rs1 + totalRangeBytes rs2 := by
  rw [← flatRanges_length, ← flatRanges_length, ← flatRanges_length, flatRanges_append,
    List.length_append]

/-! ## Device writes through an accepted chain (§2.7.5.1, §2.8.15) -/

/-- Write `vals` to the addresses `addrs`, pairwise (extra addresses or values are ignored). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "split.desc.no_write_desc_table" decision,
  oasis "packed.desc.no_write_readable" decision]
def writeBytes (m : ByteMem) : List Nat → List UInt8 → ByteMem
  | a :: as, v :: vs => writeBytes (writeByte m a v) as vs
  | _, _ => m

/-- Frame property of multi-byte writes (generalizes `T2_write_preserves_disjoint_region`). -/
@[oasis "split.desc.no_write_desc_table" interpretation,
  oasis "split.desc.no_write_desc_table" refinement]
theorem writeBytes_frame (m : ByteMem) (addrs : List Nat) (vals : List UInt8) (a : Nat)
    (h : a ∉ addrs) : writeBytes m addrs vals a = m a := by
  induction addrs generalizing m vals with
  | nil => simp [writeBytes]
  | cons b bs ih =>
    cases vals with
    | nil => simp [writeBytes]
    | cons v vs =>
      simp only [List.mem_cons, not_or] at h
      simp only [writeBytes]
      rw [ih _ _ h.2]
      simp [writeByte, h.1]

/-- Writing bytes along `flatRanges rs` is representation-independent (§2.7.4.1). -/
@[oasis "split.framing.representation_independence" refinement]
theorem writeBytes_flatRanges_framingIndependent (vals : List UInt8) :
    FramingIndependent (fun rs mem => writeBytes mem (flatRanges rs) vals) := by
  intro rs1 rs2 mem h
  simp only [FramingEquiv] at h
  dsimp only
  rw [h]

/-- A device that writes only through the writable buffers of an accepted split chain never
    modifies memory outside guest RAM, whatever it writes. -/
@[oasis "split.desc.no_write_readable" interpretation,
  oasis "split.desc.no_write_readable" refinement]
theorem chainSpec_ok_writes_stay_in_ram {pol : ChainPolicy} {cfg : VqConfig} {ram : RamLayout}
    {rd : SplitDescOracle} {head : Nat} {chain : ValidatedChain}
    (h : chainSpec pol cfg ram rd head = .ok chain)
    (m : ByteMem) (vals : List UInt8) (a : Nat) (ha : ¬ ram.ContainsAddr a) :
    writeBytes m (flatRanges chain.writable) vals a = m a := by
  apply writeBytes_frame
  intro hmem
  exact ha (T2_spatial_confinement pol cfg ram rd head chain h a (Or.inr hmem)).1

namespace ByteStreamAux

/-- A 16-byte device-readable descriptor (with NEXT) followed by a device-writable descriptor at
    the same guest address. -/
def overlapOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }
  | 1, 1 => some { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
  | _, _ => none

/-- The chain extracted from `overlapOracle` under any OASIS reading. -/
def overlapChain : ValidatedChain :=
  { readable := [⟨0x10000, 16⟩]
    writable := [⟨0x10000, 16⟩]
    totalBytes := 32
    stepsVisited := 2 }

/-- The strict OASIS policy accepts the overlapping chain (kernel evaluation of the walker). -/
theorem overlap_strict :
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB overlapOracle 0 =
      .ok overlapChain := by
  rfl

/-- The overlapping chain lives on a well-formed split queue, is accepted with the same result
    under both `AMB-01` readings, and its writable bytes are exactly its readable bytes. -/
theorem overlap_accepted_all_policies :
    sampleSplitCfg.splitWF sampleGuestRam256MiB = true ∧
    (∀ strictAmb01 : Bool,
      chainSpec (.oasis strictAmb01) sampleSplitCfg sampleGuestRam256MiB overlapOracle 0 =
        .ok overlapChain) ∧
    flatRanges overlapChain.writable = flatRanges overlapChain.readable ∧
    flatRanges overlapChain.writable ≠ [] := by
  refine ⟨nonvacuity_T2_splitWF, ?_, rfl, by decide⟩
  intro b
  cases b <;> rfl

end ByteStreamAux

/-- `AMB-07`: The disjointness hypothesis of `T2_write_preserves_disjoint_region` is not
    guaranteed by the descriptor chain walker: OASIS (under either `AMB-01` reading) accepts a chain
    whose readable and writable buffers overlap, so a device writing its writable buffer necessarily
    writes bytes of a device-readable buffer (cf. §2.7.5.1 "A device MUST NOT write to a
    device-readable buffer"). -/
@[oasis "split.desc.no_write_readable" ambiguity,
  oasis "packed.desc.no_write_readable" ambiguity]
theorem overlapping_readable_writable_accepted :
    ∃ (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle) (chain : ValidatedChain),
      chainSpec (.oasis true) cfg ram rd 0 = .ok chain ∧
      ∃ a, a ∈ flatRanges chain.readable ∧ a ∈ flatRanges chain.writable :=
  ⟨sampleSplitCfg, sampleGuestRam256MiB, ByteStreamAux.overlapOracle, ByteStreamAux.overlapChain,
    ByteStreamAux.overlap_strict, 0x10000, by decide, by decide⟩

namespace ByteStreamAux

/-- One device-writable descriptor whose buffer is descriptor table entry 0, i.e. itself. -/
def descAliasOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x1000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
  | _, _ => none

/-- One device-readable descriptor whose buffer is the whole used ring of `sampleSplitCfg`. -/
def usedAliasOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x4000, len := 6 + 8 * 256, flags := 0, next := 0 }
  | _, _ => none

end ByteStreamAux

/-- `AMB-07`, descriptor table: on a well-formed queue, `chainSpec` accepts a chain whose
    device-writable buffer is descriptor table entry 0, so a device that writes its writable
    buffer writes a descriptor table entry (§2.7.5.1: "A device MUST NOT write to any descriptor
    table entry"). -/
@[oasis "split.desc.no_write_desc_table" ambiguity]
theorem writable_aliases_descriptor_table_accepted :
    sampleSplitCfg.splitWF sampleGuestRam256MiB = true ∧
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB ByteStreamAux.descAliasOracle 0 =
      .ok { readable := [], writable := [⟨sampleSplitCfg.descTableAddr, 16⟩], totalBytes := 16,
            stepsVisited := 1 } :=
  ⟨nonvacuity_T2_splitWF, rfl⟩

/-- `AMB-07`, used ring: on a well-formed queue, `chainSpec` accepts a chain whose
    device-readable buffer covers the used ring. To return any buffer the device must write the
    used ring's `idx` (§2.7.8), which lies inside this device-readable buffer (§2.7.5.1). -/
@[oasis "split.desc.no_write_readable" ambiguity]
theorem readable_aliases_used_ring_accepted :
    sampleSplitCfg.splitWF sampleGuestRam256MiB = true ∧
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB ByteStreamAux.usedAliasOracle 0 =
      .ok { readable := [⟨sampleSplitCfg.usedRingAddr, sampleSplitCfg.splitUsedRingBytes⟩],
            writable := [], totalBytes := 6 + 8 * 256, stepsVisited := 1 } ∧
    GuestRange.containsRange ⟨sampleSplitCfg.usedRingAddr, sampleSplitCfg.splitUsedRingBytes⟩
      ⟨sampleSplitCfg.usedRingAddr + 2, 2⟩ :=
  ⟨nonvacuity_T2_splitWF, rfl, by unfold GuestRange.containsRange; decide⟩

/-- Two range lists are pairwise `GuestRange.disjoint` iff their flattened byte-address streams
    share no common address (§2.7.5.1, §2.8.15). -/
theorem T2_pairwise_disjoint_iff_flatRanges_disjoint (ws rs : List GuestRange) :
    (∀ w ∈ ws, ∀ r ∈ rs, GuestRange.disjoint w r) ↔
    (∀ a, a ∈ flatRanges ws → a ∉ flatRanges rs) := by
  constructor
  · intro hdisj a hw hr
    rw [mem_flatRanges_iff] at hw hr
    obtain ⟨w, hw_mem, ha_w⟩ := hw
    obtain ⟨r, hr_mem, ha_r⟩ := hr
    rw [GuestRange.mem_flat_iff] at ha_w ha_r
    exact GuestRange.disjoint_not_both_contain (hdisj w hw_mem r hr_mem) ha_w ha_r
  · intro hflat w hw_mem r hr_mem
    by_cases hw0 : w.len = 0
    · exact Or.inl hw0
    · by_cases hr0 : r.len = 0
      · exact Or.inr (Or.inl hr0)
      · by_cases horder : w.addr + w.len ≤ r.addr ∨ r.addr + r.len ≤ w.addr
        · rcases horder with h1 | h2
          · exact Or.inr (Or.inr (Or.inl h1))
          · exact Or.inr (Or.inr (Or.inr h2))
        · exfalso
          let a := max w.addr r.addr
          have haw : a ∈ w.flat := by
            rw [GuestRange.mem_flat_iff]; unfold GuestRange.containsAddr; omega
          have har : a ∈ r.flat := by
            rw [GuestRange.mem_flat_iff]; unfold GuestRange.containsAddr; omega
          exact hflat a (by rw [mem_flatRanges_iff]; exact ⟨w, hw_mem, haw⟩)
            (by rw [mem_flatRanges_iff]; exact ⟨r, hr_mem, har⟩)

/-- Writing any byte sequence to addresses inside `flatRanges writable` leaves the entire
    readable byte stream `(flatRanges readable).map m` invariant whenever `readable` and
    `writable` are pairwise disjoint (§2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" interpretation,
  oasis "split.desc.no_write_readable" refinement,
  oasis "packed.desc.no_write_readable" interpretation,
  oasis "packed.desc.no_write_readable" refinement]
theorem T2_writeBytes_preserves_readable_stream
    (m : ByteMem) (readable writable : List GuestRange)
    (addrs : List Nat) (vals : List UInt8)
    (h_disj : ∀ r ∈ readable, ∀ w ∈ writable, GuestRange.disjoint r w)
    (h_addrs : ∀ a ∈ addrs, a ∈ flatRanges writable) :
    (flatRanges readable).map (writeBytes m addrs vals) = (flatRanges readable).map m := by
  apply List.map_congr_left
  intro a ha
  apply writeBytes_frame
  intro ha_in
  exact (T2_pairwise_disjoint_iff_flatRanges_disjoint readable writable).mp h_disj
    a ha (h_addrs a ha_in)

end LeanVirtio.Strong
