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
Constructive Minimal Single-Violation Negative Witnesses & Enforcement Witnesses:
1. Pairs every in-scope normative `must` / `must_not` requirement in `traceability/ledgers/*.toml`
   with constructive minimal single-violation negative witnesses (flipping one clause condition
   at a time relative to a valid baseline while keeping all other clauses satisfied).
2. Provides constructive write-confinement positive and negative frame witnesses for the three
   device write-prohibition clauses (`split.desc.no_write_readable`,
   `split.desc.no_write_desc_table`, and `packed.desc.no_write_readable`).
3. Proves machine-checked witnesses verifying enforcement of pairwise ring disjointness under
   `splitWF`/`packedWF`, notification payload reachability validation on `.kick` in `stepPackedQueue`,
   and full `avail.flags` / `used.flags` validation across both `eventIdx` modes in `stepSplitQueue`.
-/

module

public import LeanVirtio.Proofs.Witnesses.VirtqueueStateMachine
import all LeanVirtio.Proofs.Witnesses.VirtqueueStateMachine
public import LeanVirtio.Ambiguities.Virtqueue
import all LeanVirtio.Ambiguities.Virtqueue
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
public import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
meta import LeanVirtio.Spec.Virtqueue.StateMachine.Driver

@[expose] public section

namespace LeanVirtio

/-! ## 1. Split Virtqueue Layout Minimal Single-Violation Witnesses (§2.7, §2.7.1) -/

/-- Minimal single-violation witness (`split.layout.queue_size_power_of_two`):
    `size = 0` violates positivity while preserving alignment and RAM coverage. -/
theorem neg_split_layout_size_zero :
    ({ sampleSplitCfg with size := 0 } : VqConfig).splitWF sampleGuestRam256MiB = false ∧
    isPowerOfTwo 0 = false ∧
    ¬ SplitQueueLayoutOk { sampleSplitCfg with size := 0 } sampleGuestRam256MiB := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  exact Nat.lt_irrefl 0 h.size_pos

/-- Minimal single-violation witness (`split.layout.queue_size_power_of_two`):
    `size = 300` (`0 < 300 ≤ MAX_QUEUE_SIZE`) violates power-of-two while all alignments and
    guest-RAM bounds hold. -/
theorem neg_split_layout_size_non_pow2 :
    isPowerOfTwo 300 = false ∧
    ({ sampleSplitCfg with size := 300 } : VqConfig).splitWF sampleGuestRam256MiB = false ∧
    ¬ SplitQueueLayoutOk { sampleSplitCfg with size := 300 } sampleGuestRam256MiB := by
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hwf : ({ sampleSplitCfg with size := 300 } : VqConfig).splitWF sampleGuestRam256MiB = true :=
    (splitWF_iff_layoutOk _ _).mpr h
  exact Bool.false_ne_true
    ((by decide : ({ sampleSplitCfg with size := 300 } : VqConfig).splitWF sampleGuestRam256MiB = false).symm.trans hwf)

/-- Minimal single-violation witness (`split.layout.max_queue_size`):
    `size = 65536 = 2^16` is a power of two with aligned rings inside RAM, violating only
    `size ≤ MAX_QUEUE_SIZE` (`32768`). -/
theorem neg_split_layout_size_exceeds_max :
    let cfgOver : VqConfig := { sampleSplitCfg with size := 65536, driverAreaAddr := 0x200000, deviceAreaAddr := 0x300000 }
    isPowerOfTwo 65536 = true ∧
    cfgOver.splitWF sampleGuestRam256MiB = false ∧
    ¬ SplitQueueLayoutOk cfgOver sampleGuestRam256MiB := by
  dsimp only []
  refine ⟨by decide, by decide, ?_⟩
  intro h
  have hwf : ({ sampleSplitCfg with size := 65536, driverAreaAddr := 0x200000, deviceAreaAddr := 0x300000 } : VqConfig).splitWF
      sampleGuestRam256MiB = true :=
    (splitWF_iff_layoutOk _ _).mpr h
  exact Bool.false_ne_true
    ((by decide :
      ({ sampleSplitCfg with size := 65536, driverAreaAddr := 0x200000, deviceAreaAddr := 0x300000 } : VqConfig).splitWF
        sampleGuestRam256MiB = false).symm.trans hwf)

/-- Minimal single-violation witnesses (`split.layout.alignment_and_contiguity`):
    Violating each of the 6 individual alignment and guest-RAM contiguity conjuncts of `splitWF`
    one at a time (`descAddr % 16 ≠ 0`, `driverAreaAddr % 2 ≠ 0`, `deviceAreaAddr % 4 ≠ 0`,
    and each of the 3 ring segments placed outside `sampleGuestRam256MiB`). -/
theorem neg_split_layout_alignment_and_ram_conjuncts :
    ({ sampleSplitCfg with descAddr       := 0x1008 } : VqConfig).splitWF sampleGuestRam256MiB = false ∧
    ({ sampleSplitCfg with driverAreaAddr := 0x3001 } : VqConfig).splitWF sampleGuestRam256MiB = false ∧
    ({ sampleSplitCfg with deviceAreaAddr := 0x4002 } : VqConfig).splitWF sampleGuestRam256MiB = false ∧
    ({ sampleSplitCfg with descAddr       := 0x2000_0000 } : VqConfig).splitWF sampleGuestRam256MiB = false ∧
    ({ sampleSplitCfg with driverAreaAddr := 0x2000_0000 } : VqConfig).splitWF sampleGuestRam256MiB = false ∧
    ({ sampleSplitCfg with deviceAreaAddr := 0x2000_0000 } : VqConfig).splitWF sampleGuestRam256MiB = false := by
  decide

/-! ## 2. Split Framing, Descriptor Chain, & Indirect Minimal Violations (§2.7.4, §2.7.5) -/

/-- Minimal single-violation witness (`split.framing.representation_independence`):
    Two scatter-gather lists `[⟨0x5000, 8⟩]` and `[⟨0x5000, 4⟩, ⟨0x5004, 4⟩]` represent the
    exact same byte stream (`flatRanges`) and yield identical `readByteStream` results
    (`framingEquiv`), whereas inspecting the first descriptor's individual length (`8 ≠ 4`)
    violates §2.7.4.1 representation independence. -/
theorem neg_split_framing_boundary_inspection_diverges :
    let rs1 : List GuestRange := [⟨0x5000, 8⟩]
    let rs2 : List GuestRange := [⟨0x5000, 4⟩, ⟨0x5004, 4⟩]
    let m0 : ByteMem := fun a => UInt8.ofNat (a % 256)
    flatRanges rs1 = flatRanges rs2 ∧
    framingEquiv rs1 rs2 = true ∧
    readByteStream m0 rs1 = readByteStream m0 rs2 ∧
    (rs1.headD ⟨0, 0⟩).len ≠ (rs2.headD ⟨0, 0⟩).len := by
  dsimp only []
  decide

/-- Minimal single-violation witness (`split.framing.device_chain_limit`):
    A 3-descriptor Split chain fails `splitDeviceChainLimitCheck` when `maxChainDescriptors = some 2`. -/
theorem neg_split_device_chain_limit_exceeded :
    splitDeviceChainLimitCheck { QueuePolicy.oasisStrict with maxChainDescriptors := some 2 } 3 = false := by
  decide

/-- Oracle placing a 16B writable descriptor at slot 0 followed by a 16B readable descriptor at slot 1. -/
def sampleSplitWriteThenReadOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT, next := 1 }
  | 1, 1 => some { addr := 0x20000, len := 16, flags := 0, next := 0 }
  | _, _ => none

/-- Minimal single-violation witness (`split.framing.writable_after_readable`):
    Placing a readable descriptor after a writable descriptor is rejected with `WriteFollowedByRead`
    under both strict and permissive `ChainPolicy.oasis` policies while all indices and RAM bounds hold. -/
theorem neg_split_writable_followed_by_readable :
    ReadAfterWrite (ChainPolicy.oasis true)
      { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT, next := 1 }
      { addr := 0x20000, len := 16, flags := 0, next := 0 } ∧
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB sampleSplitWriteThenReadOracle 0 =
      .error (.WriteFollowedByRead 1) ∧
    chainSpec (.oasis false) sampleSplitCfg sampleGuestRam256MiB sampleSplitWriteThenReadOracle 0 =
      .error (.WriteFollowedByRead 1) := by
  refine ⟨?_, rfl, rfl⟩
  unfold ReadAfterWrite ChainPolicy.oasis SplitDesc.isWrite
  decide

/-- Positive write-confinement witness (`split.desc.no_write_readable`):
    Writing a byte into the disjoint writable descriptor range (`0x30000`) of an accepted Split chain
    preserves every byte of its readable descriptor range (`0x10000..0x10010`). -/
theorem pos_split_write_confined_preserves_readable :
    let rdDesc : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }
    let wrDesc : SplitDesc := { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let m0 : ByteMem := fun _ => 0xAA
    rdDesc.isWrite = false ∧
    wrDesc.isWrite = true ∧
    GuestRange.disjoint rdDesc.toRange wrDesc.toRange ∧
    (rdDesc.toRange.flat.map (writeByte m0 0x30000 0x55) = rdDesc.toRange.flat.map m0) := by
  dsimp only []
  refine ⟨by decide, by decide, (GuestRange.disjointBool_iff _ _).mp (by decide), by decide⟩

/-- Minimal single-violation witness (`split.desc.no_write_readable`):
    1. Writing directly to a readable descriptor address (`isWrite = false`) mutates the readable byte stream.
    2. Offering a writable descriptor that aliases a readable descriptor is rejected by `stepSplitQueue`
       under `QueuePolicy.oasisStrict` with `QueueFaultReason.bufferSelfAliasing`. -/
theorem neg_split_write_into_readable_corrupts_and_faults :
    let rdDesc : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }
    let wrAlias : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let m0 : ByteMem := fun _ => 0xAA
    rdDesc.isWrite = false ∧
    (rdDesc.toRange.flat.map (writeByte m0 0x10000 0x55) ≠ rdDesc.toRange.flat.map m0) ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB (initSplitDevState { sampleSplitCfg with size := 4 })
      (.popAvail 1 0 [(0, rdDesc), (1, wrAlias)] [])).2 =
      .faultTriggered .bufferSelfAliasing := by
  dsimp only []
  decide

/-- Positive write-confinement witness (`split.desc.no_write_desc_table`):
    Writing to the Split Used Ring (`usedRingAddr = 0x4000`) on a 4-slot queue is disjoint from and
    preserves the Split Descriptor Table (`0x1000..0x1040`). -/
theorem pos_split_used_write_preserves_desc_table :
    let cfg4 : VqConfig := { sampleSplitCfg with size := 4 }
    let m0 : ByteMem := fun _ => 0x11
    GuestRange.disjoint cfg4.splitDescArea cfg4.splitUsedArea ∧
    (cfg4.splitDescArea.flat.map (writeByte m0 cfg4.usedRingAddr 0x99) =
      cfg4.splitDescArea.flat.map m0) := by
  dsimp only []
  exact ⟨(GuestRange.disjointBool_iff _ _).mp (by decide), by decide⟩

/-- Minimal single-violation witness (`split.desc.no_write_desc_table`):
    1. Writing to `descTableAddr` (`0x1000`) mutates the Descriptor Table byte image.
    2. Offering a buffer overlapping `splitDescArea` is rejected by `stepSplitQueue`
       under `QueuePolicy.oasisStrict` with `QueueFaultReason.bufferAliasesRing`. -/
theorem neg_split_write_into_desc_table_corrupts_and_faults :
    let cfg4 : VqConfig := { sampleSplitCfg with size := 4 }
    let m0 : ByteMem := fun _ => 0x11
    let badDesc : SplitDesc := { addr := 0x1000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    (cfg4.splitDescArea.flat.map (writeByte m0 cfg4.descTableAddr 0xFF) ≠
      cfg4.splitDescArea.flat.map m0) ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB (initSplitDevState cfg4)
      (.popAvail 1 0 [(0, badDesc)] [])).2 =
      .faultTriggered .bufferAliasesRing := by
  dsimp only []
  decide

/-- Acyclic 3-descriptor Split chain summing to `2^32 + 1` bytes inside valid 6 GiB RAM. -/
def sampleOverTwoPow32SplitOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x0_1000_0000, len := 0x8000_0000, flags := VIRTQ_DESC_F_NEXT, next := 1 }
  | 1, 1 => some { addr := 0x0_9000_0000, len := 0x8000_0000, flags := VIRTQ_DESC_F_NEXT, next := 2 }
  | 2, 2 => some { addr := 0x1_1000_0000, len := 1,           flags := VIRTQ_DESC_F_WRITE, next := 0 }
  | _, _ => none

/-- Minimal single-violation witness (`split.desc.total_len_and_no_loops`):
    (a) An acyclic 3-descriptor Split chain of `U32_MOD + 1` (`2^32 + 1`) bytes is rejected with
        `TotalLenOverflow U32_MOD 1` even under `ChainPolicy.oasis`, and
    (b) a self-loop (`next = 0`) is rejected with `LoopOrTooLong`. -/
theorem neg_split_total_len_overflow_and_loop :
    let loopRd : SplitDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 0 } else none
    chainSpec (.oasis true) sampleSplitCfg sampleRam6GiB sampleOverTwoPow32SplitOracle 0 =
      .error (.TotalLenOverflow U32_MOD 1) ∧
    chainSpec (.oasis true) { sampleSplitCfg with size := 4 } sampleGuestRam256MiB loopRd 0 =
      .error (.LoopOrTooLong 4) :=
  ⟨rfl, rfl⟩

/-- Minimal single-violation witness (`split.desc.in_order_next_offsets`):
    Under `VIRTIO_F_IN_ORDER`, skipping slot `1` (`0 → 2`) fails `splitChainInOrderNextOffsetsCheck`. -/
theorem neg_split_in_order_nonsequential_next :
    let d0 : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 }
    let d2 : SplitDesc := { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let cfgInOrder : VqConfig := { sampleSplitCfg with size := 8, features := { inOrder := true } }
    splitChainInOrderNextOffsetsCheck cfgInOrder [(0, d0), (2, d2)] = false := by
  dsimp only []
  decide

/-- Minimal single-violation witness (`split.desc.indirect_negotiated`):
    Setting `VIRTQ_DESC_F_INDIRECT` when `VIRTIO_F_INDIRECT_DESC` is not negotiated causes
    `splitIndirectFlagCheck = false` and `chainSpec = .error (.UnnegotiatedFlag VIRTQ_DESC_F_INDIRECT)`. -/
theorem neg_split_indirect_unnegotiated_chain :
    let dInd : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    let rd : SplitDescOracle := fun _ idx => if idx == 0 then some dInd else none
    splitIndirectFlagCheck sampleSplitCfg dInd = false ∧
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB rd 0 =
      .error (.UnnegotiatedFlag VIRTQ_DESC_F_INDIRECT) := by
  dsimp only []
  exact ⟨by decide, rfl⟩

/-- Minimal single-violation witnesses (`split.indirect.driver_table_rules`):
    Isolates all four individual violation modes of `splitIndirectDriverRulesCheck` (§2.7.5.3.1):
    unnegotiated `F_INDIRECT`, `F_INDIRECT | F_NEXT`, nested `F_INDIRECT`, and non-sequential `next`
    under `VIRTIO_F_IN_ORDER`. -/
theorem neg_split_indirect_driver_rules_each_clause :
    let cfgInd : VqConfig := { sampleSplitCfg with features := { indirectDesc := true } }
    let cfgIndOrder : VqConfig :=
      { sampleSplitCfg with features := { indirectDesc := true, inOrder := true } }
    let ptrOk : SplitDesc := { addr := 0x50000, len := 32, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    let ptrNext : SplitDesc := { addr := 0x50000, len := 32, flags := VIRTQ_DESC_F_INDIRECT ||| VIRTQ_DESC_F_NEXT, next := 1 }
    let e0Ok : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }
    let e0Skip : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 }
    let e1Ok : SplitDesc := { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let eNested : SplitDesc := { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    splitIndirectDriverRulesCheck sampleSplitCfg ptrOk [e0Ok, e1Ok] = false ∧
    splitIndirectDriverRulesCheck cfgInd ptrNext [e0Ok, e1Ok] = false ∧
    splitIndirectDriverRulesCheck cfgInd ptrOk [e0Ok, eNested] = false ∧
    splitIndirectDriverRulesCheck cfgIndOrder ptrOk [e0Skip, e1Ok, e1Ok] = false := by
  dsimp only []
  decide

/-- Minimal single-violation witness (`split.desc.max_chain_len_queue_size`):
    A 3-descriptor chain on a `size = 2` Split queue (`0 → 1 → 0`, terminal at step 2) exceeds
    `cfg.size = 2` hops and is rejected with `LoopOrTooLong 2`. -/
theorem neg_split_chain_exceeds_queue_size :
    let cfg2 : VqConfig := { sampleSplitCfg with size := 2 }
    let rd : SplitDescOracle
      | 0, 0 => some { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }
      | 1, 1 => some { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 0 }
      | 2, 0 => some { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
      | _, _ => none
    chainSpec (.oasis true) cfg2 sampleGuestRam256MiB rd 0 = .error (.LoopOrTooLong 2) :=
  rfl

/-- Minimal single-violation witnesses (`split.desc.index_bounds_and_ram`):
    (a) Head index `idx = cfg.size` (`256`) fails with `IndexOutOfBounds 256`,
    (b) `next = cfg.size` (`256`) fails with `IndexOutOfBounds 256`, and
    (c) buffer address outside guest RAM (`0x2000_0000`) fails with `RangeInvalid`. -/
theorem neg_split_index_bounds_and_ram_violations :
    let rdNextOob : SplitDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 256 } else none
    let rdRamOob : SplitDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x2000_0000, len := 16, flags := 0, next := 0 } else none
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB sampleValidSplitOracle 256 =
      .error (.IndexOutOfBounds 256) ∧
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB rdNextOob 0 =
      .error (.IndexOutOfBounds 256) ∧
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB rdRamOob 0 =
      .error (.RangeInvalid 0x2000_0000 16) :=
  ⟨rfl, rfl, rfl⟩

/-- Minimal single-violation witnesses (`split.indirect.device_table_handling`):
    Isolates unaligned indirect table byte length (`24 % 16 ≠ 0`), zero indirect table length (`0`),
    and indirect table outside guest RAM (`0x2000_0000`) in `chainSpecWithIndirect`. -/
theorem neg_split_indirect_device_table_violations :
    let cfgInd : VqConfig := { sampleSplitCfg with features := { indirectDesc := true } }
    let indRd : SplitIndirectOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x10000, len := 16, flags := 0, next := 0 } else none
    let rdLen24 : SplitDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x50000, len := 24, flags := VIRTQ_DESC_F_INDIRECT, next := 0 } else none
    let rdLen0 : SplitDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x50000, len := 0, flags := VIRTQ_DESC_F_INDIRECT, next := 0 } else none
    let rdOob : SplitDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x2000_0000, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 } else none
    chainSpecWithIndirect (.oasis true) cfgInd sampleGuestRam256MiB rdLen24 indRd 0 =
      .error (.invalidIndirectTableLen 0 0 24) ∧
    chainSpecWithIndirect (.oasis true) cfgInd sampleGuestRam256MiB rdLen0 indRd 0 =
      .error (.invalidIndirectTableLen 0 0 0) ∧
    chainSpecWithIndirect (.oasis true) cfgInd sampleGuestRam256MiB rdOob indRd 0 =
      .error (.invalidIndirectTableRange 0 0 ⟨0x2000_0000, 16⟩) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 3. Split Available/Used Ring & Notification Minimal Violations (§2.7.6–§2.7.10) -/

/-- Minimal single-violation witness (`split.avail.monotonic_idx`):
    Decrementing `avail.idx` (`5 → 4`, wrapping to `mod16Sub 4 5 = 65535 > size`) or overflowing
    remaining queue capacity (`inFlight = 250`, `delta = 7 > 256 - 250`) fails `splitAvailMonotonicOk`. -/
theorem neg_split_avail_decrement_and_overcommit :
    splitAvailMonotonicOk 256 0 5 4 = false ∧
    splitAvailMonotonicOk 256 250 10 17 = false := by
  decide

/-- Minimal single-violation witness (`split.notify.drv_used_flags_no_event_idx`):
    Without `VIRTIO_F_EVENT_IDX`, setting `avail.flags = 2` (outside `{0, VIRTQ_AVAIL_F_NO_INTERRUPT}`)
    fails `splitDriverAvailFlagsCheck` and `SplitDriverAvailFlagsOk`. -/
theorem neg_split_drv_avail_flags_invalid_no_event_idx :
    splitDriverAvailFlagsCheck { eventIdx := false } 2 = false ∧
    ¬ SplitDriverAvailFlagsOk { eventIdx := false } 2 := by
  refine ⟨by decide, ?_⟩
  unfold SplitDriverAvailFlagsOk VIRTQ_AVAIL_F_NO_INTERRUPT
  decide

/-- Minimal single-violation witness (`split.notify.drv_used_flags_event_idx`):
    With `VIRTIO_F_EVENT_IDX` negotiated, setting `avail.flags = VIRTQ_AVAIL_F_NO_INTERRUPT` (`1 ≠ 0`)
    fails `splitDriverAvailFlagsCheck` and `SplitDriverAvailFlagsOk`. -/
theorem neg_split_drv_avail_flags_nonzero_with_event_idx :
    splitDriverAvailFlagsCheck { eventIdx := true } VIRTQ_AVAIL_F_NO_INTERRUPT = false ∧
    ¬ SplitDriverAvailFlagsOk { eventIdx := true } VIRTQ_AVAIL_F_NO_INTERRUPT := by
  refine ⟨by decide, ?_⟩
  unfold SplitDriverAvailFlagsOk VIRTQ_AVAIL_F_NO_INTERRUPT
  decide

/-- Minimal single-violation witness (`split.notify.drv_handle_spurious`):
    Claiming non-zero consumed entries (`consumed = 1`) or altering `lastConsumedUsed` upon a
    spurious device notification (`devUsedIdx = st.lastConsumedUsed`) violates `SplitDrvNotificationHandled`. -/
theorem neg_split_drv_spurious_nonzero_consumed :
    let st0 := initSplitDrvState sampleSplitCfg
    splitDrvHandleNotification st0 0 ≠ (st0, 1) ∧
    ¬ SplitDrvNotificationHandled st0 0 st0 1 := by
  dsimp only []
  refine ⟨by decide, ?_⟩
  intro h
  have ⟨_, hc⟩ := h.spurious_noop rfl
  omega

/-- Minimal single-violation witness (`split.notify.dev_used_no_event_idx`):
    Without `VIRTIO_F_EVENT_IDX` and with `avail.flags = 0`, suppressing notification (`shouldNotNotify`)
    violates `splitUsedNotifyObligation` (`mustNotify`, `splitShouldSendUsedNotify = true`). -/
theorem neg_split_dev_used_no_event_idx_suppression_forbidden :
    splitUsedNotifyObligation { eventIdx := false } 0 99 1 0 ≠ .shouldNotNotify ∧
    splitShouldSendUsedNotify { eventIdx := false } 0 99 1 0 ≠ false := by
  decide

/-- Minimal single-violation witness (`split.notify.dev_used_event_idx`):
    With `VIRTIO_F_EVENT_IDX` negotiated, crossing `usedEvent = 0` on `0 → 1` forbids suppression
    (`≠ .shouldNotNotify`), while advancing `0 → 2` before `usedEvent = 5` yields `virtqNeedEvent = false`. -/
theorem neg_split_dev_used_event_idx_window_bounds :
    splitUsedNotifyObligation { eventIdx := true } VIRTQ_AVAIL_F_NO_INTERRUPT 0 1 0 ≠ .shouldNotNotify ∧
    virtqNeedEvent 5 2 0 = false ∧
    splitShouldSendUsedNotify { eventIdx := true } 0 5 2 0 = false := by
  decide

/-- Minimal single-violation witness (`split.used.len_prior_to_idx`):
    Updating `used.idx` before writing `used.ring[slot].len` (or overwriting `len` after `used.idx`)
    is rejected by `splitUsedLenPriorToIdxCheck`. -/
theorem neg_split_used_len_written_after_idx :
    let elem : UsedElem := { id := 0, len := 64 }
    splitUsedLenPriorToIdxCheck 0 elem 1 [.writeUsedId 0 0, .writeUsedIdx 1, .writeUsedLen 0 64] = false ∧
    splitUsedLenPriorToIdxCheck 0 elem 1
      [.writeUsedId 0 0, .writeUsedLen 0 64, .writeUsedIdx 1, .writeUsedLen 0 32] = false := by
  dsimp only []
  decide

/-- Minimal single-violation witnesses (`split.used.len_and_write_bounds`):
    (a) Reporting `elem.len = 65 > bytesWritten = 64` violates `ValidUsedElem`, and
    (b) writing `bytesWritten = 129 > writableCap = 128` fails `mkUsedElem = none` and `ValidUsedElem`. -/
theorem neg_split_used_len_exceeds_written_or_capacity :
    mkUsedElem 0 129 128 = none ∧
    ¬ ValidUsedElem sampleSplitCfg 0 64 128 { id := 0, len := 65 } ∧
    ¬ ValidUsedElem sampleSplitCfg 0 129 128 { id := 0, len := 129 } := by
  refine ⟨by decide, ?_, ?_⟩ <;> (unfold ValidUsedElem sampleSplitCfg; decide)

/-- Minimal single-violation witness (`split.used.drv_ignore_beyond_len`):
    Reading trailing bytes past `elem.len` (`consumedBytes = [10, 20, 30]` for `elem.len = 2`)
    fails `splitDrvUsedSliceCheck` and `SplitDrvUsedSliceValid`. -/
theorem neg_split_drv_reads_beyond_used_len :
    splitDrvUsedSliceCheck { id := 0, len := 2 } [10, 20, 30, 40] [10, 20, 30] = false ∧
    ¬ SplitDrvUsedSliceValid { id := 0, len := 2 } [10, 20, 30, 40] [10, 20, 30] := by
  refine ⟨by decide, ?_⟩
  intro h
  have hb := h.len_bounded
  simp at hb

/-- Minimal single-violation witness (`split.notify.drv_used_ring_flags_init`):
    Initializing `used.flags = 1` (`≠ 0`) fails `splitUsedRingFlagsInitCheck` and `SplitUsedRingFlagsInitOk`. -/
theorem neg_split_used_ring_flags_init_nonzero :
    splitUsedRingFlagsInitCheck 1 = false ∧
    ¬ SplitUsedRingFlagsInitOk 1 := by
  refine ⟨by decide, ?_⟩
  unfold SplitUsedRingFlagsInitOk
  decide

/-- Minimal single-violation witness (`split.notify.drv_avail_no_event_idx`):
    Without `VIRTIO_F_EVENT_IDX` and with `used.flags = 0`, suppressing kick (`shouldNotNotify`)
    violates `splitAvailNotifyObligation`. -/
theorem neg_split_drv_avail_no_event_idx_suppression_forbidden :
    splitAvailNotifyObligation { eventIdx := false } 0 42 1 0 ≠ .shouldNotNotify ∧
    splitShouldSendAvailNotify { eventIdx := false } 0 42 1 0 ≠ false := by
  decide

/-- Minimal single-violation witness (`split.notify.drv_avail_event_idx`):
    With `VIRTIO_F_EVENT_IDX` negotiated, crossing `availEvent = 0` on `0 → 1` requires `.mustNotify`
    (`≠ .shouldNotNotify`), while advancing `0 → 2` before `availEvent = 5` yields `false`. -/
theorem neg_split_drv_avail_event_idx_window_bounds :
    splitAvailNotifyObligation { eventIdx := true } VIRTQ_USED_F_NO_NOTIFY 0 1 0 ≠ .shouldNotNotify ∧
    splitShouldSendAvailNotify { eventIdx := true } 0 5 2 0 = false := by
  decide

/-- Minimal single-violation witness (`split.notify.dev_avail_flags_no_event_idx`):
    Without `VIRTIO_F_EVENT_IDX`, setting `used.flags = 2` (outside `{0, VIRTQ_USED_F_NO_NOTIFY}`)
    fails `splitDeviceUsedFlagsCheck` and `SplitDeviceUsedFlagsOk`. -/
theorem neg_split_dev_used_flags_invalid_no_event_idx :
    splitDeviceUsedFlagsCheck { eventIdx := false } 2 = false ∧
    ¬ SplitDeviceUsedFlagsOk { eventIdx := false } 2 := by
  refine ⟨by decide, ?_⟩
  unfold SplitDeviceUsedFlagsOk VIRTQ_USED_F_NO_NOTIFY
  decide

/-- Minimal single-violation witness (`split.notify.dev_avail_flags_event_idx`):
    With `VIRTIO_F_EVENT_IDX` negotiated, setting `used.flags = VIRTQ_USED_F_NO_NOTIFY` (`1 ≠ 0`)
    fails `splitDeviceUsedFlagsCheck` and triggers `usedFlagsNonZeroWithEventIdx` in `stepSplitQueue`. -/
theorem neg_split_dev_used_flags_nonzero_with_event_idx :
    splitDeviceUsedFlagsCheck { eventIdx := true } VIRTQ_USED_F_NO_NOTIFY = false ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB (initSplitDevState sampleSplitCfg)
      (.updateAvailEvent VIRTQ_USED_F_NO_NOTIFY 0)).2 =
      .faultTriggered (.usedFlagsNonZeroWithEventIdx VIRTQ_USED_F_NO_NOTIFY) := by
  decide

/-- Minimal single-violation witness (`split.notify.dev_handle_spurious`):
    Advancing `nextAvail` on a spurious kick (`availIdx = st.nextAvail`) or ignoring an `avail.idx`
    jump exceeding `cfg.size` is rejected by `splitDevKickStepCheck`. -/
theorem neg_split_dev_spurious_kick_bad_transition :
    let st0 := initSplitDevState sampleSplitCfg
    splitDevKickStepCheck QueuePolicy.oasisStrict sampleGuestRam256MiB st0 0
      { st0 with nextAvail := 1 } .spuriousKick = false ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st0 (.kick 257)).2 =
      .faultTriggered (.availJumpBeyondQueueSize 257 0 256) := by
  dsimp only []
  decide

/-! ## 4. Packed Virtqueue Layout, Chaining, Ownership, & Notification Minimal Violations (§2.8) -/

/-- Minimal single-violation witnesses (`packed.layout.alignment_and_size`):
    Violating each of the 8 individual size, alignment, and guest-RAM coverage conjuncts of `packedWF`
    one at a time (`size = 0`, `size = MAX_QUEUE_SIZE + 1`, `descAddr % 16 ≠ 0`,
    `driverAreaAddr % 4 ≠ 0`, `deviceAreaAddr % 4 ≠ 0`, and each of the 3 areas outside RAM). -/
theorem neg_packed_layout_all_eight_conjuncts :
    ({ samplePackedCfg with size := 0 } : VqConfig).packedWF sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with size := MAX_QUEUE_SIZE + 1 } : VqConfig).packedWF sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with descAddr       := 0x1008 } : VqConfig).packedWF sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with driverAreaAddr := 0x3002 } : VqConfig).packedWF sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with deviceAreaAddr := 0x3012 } : VqConfig).packedWF sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with descAddr       := 0x2000_0000 } : VqConfig).packedWF sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with driverAreaAddr := 0x2000_0000 } : VqConfig).packedWF sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with deviceAreaAddr := 0x2000_0000 } : VqConfig).packedWF sampleGuestRam256MiB = false := by
  decide

/-- Minimal single-violation witness (`packed.init.wrap_counter_and_zero_ring`):
    Initializing driver wrap to `false`, device wrap to `false`, wrong ring length, or non-zero
    descriptor flags fails `packedQueueInitCheck`. -/
theorem neg_packed_init_single_violations :
    let cfg2 : VqConfig := { samplePackedCfg with size := 2 }
    packedQueueInitCheck cfg2 false true [zeroPackedDesc, zeroPackedDesc] = false ∧
    packedQueueInitCheck cfg2 true false [zeroPackedDesc, zeroPackedDesc] = false ∧
    packedQueueInitCheck cfg2 true true [zeroPackedDesc] = false ∧
    packedQueueInitCheck cfg2 true true [zeroPackedDesc, { zeroPackedDesc with flags := VIRTQ_DESC_F_AVAIL }] = false := by
  dsimp only []
  decide

/-- Minimal single-violation witness (`packed.chaining.flags_and_buffer_id`):
    (a) In a 2-descriptor `F_NEXT` Packed chain (`id = 0` at head, `id = 42` at tail), the extracted
        `bufferId` comes solely from the final descriptor (`42 ≠ 0`), and
    (b) a Packed descriptor whose buffer lies outside RAM (`0x2000_0000`) is rejected with `RangeInvalid`. -/
theorem neg_packed_chaining_head_id_and_oob_buffer :
    let rdOob : PackedDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x2000_0000#64, len := 32#32, id := 7#16, flags := VIRTQ_DESC_F_AVAIL } else none
    ((packedChainSpec (.oasis true) samplePackedCfg sampleGuestRam256MiB sampleValidPackedOracle ⟨0, true⟩).toOption.bind
      (fun o => o.map (fun vc => vc.bufferId)) == some 0) = false ∧
    packedChainSpec (.oasis true) samplePackedCfg sampleGuestRam256MiB rdOob ⟨0, true⟩ =
      .error (.RangeInvalid 0x2000_0000 32) := by
  dsimp only []
  exact ⟨by decide, rfl⟩

/-- Minimal single-violation witness (`packed.chaining.used_next_ignored`):
    A descriptor with `AVAIL ≠ usedWrap` is not consumed (`packedDrvConsumeUsedDesc = none`), while
    setting the reserved `VIRTQ_DESC_F_NEXT` bit on a used descriptor produces the exact same result
    as clearing it. -/
theorem neg_packed_used_next_ignored_and_not_used :
    let dUsed : PackedDesc := { addr := 0x10000#64, len := 64#32, id := 9#16,
                                flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_USED ||| VIRTQ_DESC_F_WRITE }
    let dUsedWithNext : PackedDesc := { dUsed with flags := dUsed.flags ||| VIRTQ_DESC_F_NEXT }
    let dNotUsed : PackedDesc := { dUsed with flags := VIRTQ_DESC_F_AVAIL }
    packedDrvConsumeUsedDesc true dUsedWithNext = packedDrvConsumeUsedDesc true dUsed ∧
    packedDrvConsumeUsedDesc true dNotUsed = none := by
  dsimp only []
  decide

/-- Minimal single-violation witness (`packed.notify.event_suppression_protocol`):
    `RingEventMode.Reserved` (`0x3`) and `.Desc` (`0x2`) without `VIRTIO_F_EVENT_IDX` fail
    `packedEventModeCheck = false` and yield `NotifyObligation.mayNotify` (never `.mustNotify`). -/
theorem neg_packed_event_mode_reserved_and_unnegotiated_desc :
    packedEventModeCheck { eventIdx := true } .Reserved = false ∧
    packedEventModeCheck { eventIdx := false } .Desc = false ∧
    packedNotifyObligation { eventIdx := true } .Reserved 256 ⟨0, true⟩ ⟨0, true⟩ ⟨1, true⟩ = .mayNotify ∧
    packedNotifyObligation { eventIdx := false } .Desc 256 ⟨0, true⟩ ⟨0, true⟩ ⟨1, true⟩ = .mayNotify ∧
    packedShouldSendNotify .Disable 256 ⟨0, true⟩ ⟨0, true⟩ ⟨1, true⟩ = false := by
  decide

/-- Positive write-confinement witness (`packed.desc.no_write_readable`):
    Writing to the disjoint writable Packed descriptor buffer (`0x20000`) preserves every byte of
    the readable Packed descriptor buffer (`0x10000..0x10020`). -/
theorem pos_packed_write_confined_preserves_readable :
    let rdDesc : PackedDesc := { addr := 0x10000#64, len := 32#32, id := 0#16,
                                 flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
    let wrDesc : PackedDesc := { addr := 0x20000#64, len := 64#32, id := 42#16,
                                 flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_WRITE }
    let m0 : ByteMem := fun _ => 0xCC
    rdDesc.isWrite = false ∧
    wrDesc.isWrite = true ∧
    GuestRange.disjoint rdDesc.toRange wrDesc.toRange ∧
    (rdDesc.toRange.flat.map (writeByte m0 0x20000 0x77) = rdDesc.toRange.flat.map m0) := by
  dsimp only []
  refine ⟨by decide, by decide, (GuestRange.disjointBool_iff _ _).mp (by decide), by decide⟩

/-- Minimal single-violation witness (`packed.desc.no_write_readable`):
    1. Writing directly to a readable Packed buffer address (`0x10000`) mutates the readable stream.
    2. Offering overlapping readable and writable Packed descriptors is rejected by `stepPackedQueue`
       under `QueuePolicy.oasisStrict` with `QueueFaultReason.bufferSelfAliasing`. -/
theorem neg_packed_write_into_readable_corrupts_and_faults :
    let cfg4 : VqConfig := { samplePackedCfg with size := 4 }
    let rdDesc : PackedDesc := { addr := 0x10000#64, len := 32#32, id := 0#16,
                                 flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
    let wrAlias : PackedDesc := { addr := 0x10000#64, len := 32#32, id := 42#16,
                                  flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_WRITE }
    let m0 : ByteMem := fun _ => 0xCC
    rdDesc.isWrite = false ∧
    (rdDesc.toRange.flat.map (writeByte m0 0x10000 0x77) ≠ rdDesc.toRange.flat.map m0) ∧
    (stepPackedQueue QueuePolicy.oasisStrict sampleGuestRam256MiB (initPackedDevState cfg4)
      (.popAvail [(0, rdDesc), (1, wrAlias)] [])).2 =
      .faultTriggered .bufferSelfAliasing := by
  dsimp only []
  decide

/-- Minimal single-violation witness (`packed.desc.use_only_available`):
    Descriptors with `AVAIL == USED` (`flags = 0` or `flags = AVAIL | USED`) satisfy
    `isAvailable = false` and return `.ok none` (not popped) in `packedChainSpec`. -/
theorem neg_packed_unavailable_head_not_popped :
    let dBoth : PackedDesc := { addr := 0x10000#64, len := 64#32, id := 1#16,
                                flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_USED }
    let rdBoth : PackedDescOracle := fun _ idx => if idx == 0 then some dBoth else none
    dBoth.isAvailable true = false ∧
    dBoth.isAvailable false = false ∧
    packedChainSpec (.oasis true) samplePackedCfg sampleGuestRam256MiB rdBoth ⟨0, true⟩ = .ok none := by
  dsimp only []
  exact ⟨by decide, by decide, rfl⟩

/-- Minimal single-violation witness (`packed.desc.ownership_transitions`):
    On a 3-slot Packed ring under `QueuePolicy.oasisStrict`, after popping slots `0` (`id = 1`)
    and `1` (`id = 2`) and completing `id = 2` out of order (releasing slot `0` while keeping
    slot `1` device-owned), attempting to pop a wraparound 3-slot chain overlapping slot `1`
    faults with `QueueFaultReason.slotAlreadyDeviceOwned 1`. -/
theorem neg_packed_slot_ownership_collision :
    let cfg : VqConfig := {
      size := 3, features := { ringPacked := true },
      descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000 }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let pol : QueuePolicy := QueuePolicy.oasisStrict
    let d0 : PackedDesc := { addr := 0x4000#64, len := 64#32, id := 1#16, flags := VIRTQ_DESC_F_AVAIL }
    let d1 : PackedDesc := { addr := 0x5000#64, len := 64#32, id := 2#16, flags := VIRTQ_DESC_F_AVAIL }
    let c0 : PackedDesc := { addr := 0x6000#64, len := 64#32, id := 0#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
    let c1 : PackedDesc := { addr := 0x7000#64, len := 64#32, id := 0#16, flags := VIRTQ_DESC_F_USED ||| VIRTQ_DESC_F_NEXT }
    let c2 : PackedDesc := { addr := 0x8000#64, len := 64#32, id := 3#16, flags := VIRTQ_DESC_F_USED }
    let (st1, _) := stepPackedQueue pol ram (initPackedDevState cfg) (.popAvail [(0, d0)] [])
    let (st2, _) := stepPackedQueue pol ram st1 (.popAvail [(1, d1)] [])
    let (st3, _) := stepPackedQueue pol ram st2 (.completeUsed 2 0)
    st3.deviceOwnedSlots = [1] ∧
    (stepPackedQueue pol ram st3 (.popAvail [(2, c0), (0, c1), (1, c2)] [])).2 =
      .faultTriggered (.slotAlreadyDeviceOwned 1) := by
  decide

/-- Minimal single-violation witnesses (`packed.notify.drv_notification_payload_and_repeats`):
    Sending a driver notification with a mismatched descriptor offset OR a mismatched 1-bit wrap
    counter fails `packedDrvNotificationPayloadOk`. -/
theorem neg_packed_drv_notify_bad_offset_or_wrap :
    packedDrvNotificationPayloadOk ⟨2, true⟩ 1 true = false ∧
    packedDrvNotificationPayloadOk ⟨2, true⟩ 2 false = false := by
  decide

/-- Minimal single-violation witness (`packed.sg.device_list_limit`):
    Exceeding `pol.maxChainDescriptors = some 4` on either a direct Packed list (`5 > 4`) or an
    indirect chain (`5 > 4`), or exceeding `cfg.size`, fails `packedSgDeviceListLimitCheck`. -/
theorem neg_packed_sg_exceeds_device_list_limit :
    let pol4 : QueuePolicy := { QueuePolicy.oasisStrict with maxChainDescriptors := some 4 }
    packedSgDeviceListLimitCheck samplePackedCfg pol4 5 2 = false ∧
    packedSgDeviceListLimitCheck samplePackedCfg pol4 2 5 = false ∧
    packedSgDeviceListLimitCheck { samplePackedCfg with size := 4 } QueuePolicy.oasisStrict 5 1 = false := by
  dsimp only []
  decide

/-- Minimal single-violation witness (`packed.sg.max_list_len_queue_size`):
    A 3-descriptor `F_NEXT` Packed scatter-gather list on a `size = 2` ring wraps at step 2 and is
    rejected with `LoopOrTooLong 2`. -/
theorem neg_packed_sg_exceeds_queue_size :
    let cfg2 : VqConfig := { samplePackedCfg with size := 2 }
    let rd : PackedDescOracle
      | 0, 0 => some { addr := 0x10000#64, len := 16#32, id := 0#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
      | 1, 1 => some { addr := 0x20000#64, len := 16#32, id := 0#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
      | 2, 0 => some { addr := 0x30000#64, len := 16#32, id := 9#16, flags := VIRTQ_DESC_F_USED ||| VIRTQ_DESC_F_WRITE }
      | _, _ => none
    packedChainSpec (.oasis true) cfg2 sampleGuestRam256MiB rd ⟨0, true⟩ = .error (.LoopOrTooLong 2) :=
  rfl

/-- Minimal single-violation witness (`packed.sg.writable_after_readable`):
    Placing a readable Packed descriptor (`flags = AVAIL`) after a writable Packed descriptor
    (`flags = AVAIL | WRITE | NEXT`) fails with `WriteFollowedByRead 1`. -/
theorem neg_packed_writable_followed_by_readable :
    let rd : PackedDescOracle
      | 0, 0 => some { addr := 0x10000#64, len := 32#32, id := 0#16,
                       flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT }
      | 1, 1 => some { addr := 0x20000#64, len := 32#32, id := 7#16,
                       flags := VIRTQ_DESC_F_AVAIL }
      | _, _ => none
    PackedReadAfterWrite (.oasis true)
      { addr := 0x10000#64, len := 32#32, id := 0#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT }
      { addr := 0x20000#64, len := 32#32, id := 7#16, flags := VIRTQ_DESC_F_AVAIL } ∧
    packedChainSpec (.oasis true) samplePackedCfg sampleGuestRam256MiB rd ⟨0, true⟩ =
      .error (.WriteFollowedByRead 1) := by
  refine ⟨?_, rfl⟩
  unfold PackedReadAfterWrite ChainPolicy.oasis PackedDesc.isWrite
  decide

/-- Minimal single-violation witnesses (`packed.sg.ring_space_before_publish`):
    (a) Requesting a 5-slot list when only 3 of 8 ring slots are free (`usedSlots = 5`),
    (b) requesting an empty 0-slot list, and
    (c) calling `packedDrvPublishDirect` with a 5-slot list on a 4-slot ring
    each fail upfront ring-space validation. -/
theorem neg_packed_ring_space_single_violations :
    let cfg4 : VqConfig := { samplePackedCfg with size := 4 }
    packedDrvSpaceBeforePublishOk 8 5 5 = false ∧
    packedDrvSpaceBeforePublishOk 8 0 0 = false ∧
    packedDrvPublishDirect QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initPackedSharedRing cfg4) (initPackedDriverState cfg4) 1
      [⟨0x10000, 16⟩, ⟨0x11000, 16⟩, ⟨0x12000, 16⟩]
      [⟨0x20000, 16⟩, ⟨0x21000, 16⟩] = none := by
  decide

/-- Positive acceptance witness (`packed.sg.mid_chain_unavailability`):
    At step `0`, an unavailable Packed head descriptor cleanly indicates an empty ring (`.ok none`). -/
theorem pos_packed_head_unavail_clean_none :
    let rdEmpty : PackedDescOracle := fun _ _ => some zeroPackedDesc
    Ambiguities.strictUnavailableChain 0 false = .ok none ∧
    walkPackedChain (.oasis true) samplePackedCfg sampleGuestRam256MiB rdEmpty 256 0 ⟨0, true⟩ false [] [] 0 =
      .ok none :=
  ⟨rfl, rfl⟩

/-- Minimal single-violation witness (`packed.sg.mid_chain_unavailability`):
    At step `1` (after `VIRTQ_DESC_F_NEXT` on slot `0`), an unavailable Packed descriptor is
    rejected with `.error (.MidChainUnavailable 1)` rather than masked as `.ok none`. -/
theorem neg_packed_mid_chain_unavailable_rejected :
    let rdMid : PackedDescOracle
      | 0, 0 => some { addr := 0x10000#64, len := 32#32, id := 0#16,
                       flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
      | 1, 1 => some zeroPackedDesc
      | _, _ => none
    Ambiguities.strictUnavailableChain 1 false = .error (.MidChainUnavailable 0) ∧
    walkPackedChain (.oasis true) samplePackedCfg sampleGuestRam256MiB rdMid 256 0 ⟨0, true⟩ false [] [] 0 =
      .error (.MidChainUnavailable 1) :=
  ⟨rfl, rfl⟩

/-- Minimal single-violation witness (`packed.sg.use_in_chained_order`):
    Across a ring wrap (`⟨3, true⟩ → ⟨0, false⟩` on `size = 4`), publishing slot `0` with the
    unflipped wrap counter (`AVAIL = 1, USED = 0`, matching `true` instead of `false`) fails at
    step 1 with `MidChainUnavailable 0`. -/
theorem neg_packed_chained_order_wrap_mismatch :
    let cfg4 : VqConfig := { samplePackedCfg with size := 4 }
    let rdWrongWrap : PackedDescOracle
      | 0, 3 => some { addr := 0x10000#64, len := 32#32, id := 0#16,
                       flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
      | 1, 0 => some { addr := 0x20000#64, len := 16#32, id := 55#16,
                       flags := VIRTQ_DESC_F_AVAIL }
      | _, _ => none
    packedChainSpec (.oasis true) cfg4 sampleGuestRam256MiB rdWrongWrap ⟨3, true⟩ =
      .error (.MidChainUnavailable 0) :=
  rfl

/-- Minimal single-violation witness (`packed.indirect.negotiated`):
    Setting `VIRTQ_DESC_F_INDIRECT` on a Packed descriptor when `VIRTIO_F_INDIRECT_DESC` is not
    negotiated fails `packedIndirectFlagCheck` and returns `UnnegotiatedFlag` in `packedChainSpec`. -/
theorem neg_packed_indirect_unnegotiated_chain :
    let dInd : PackedDesc := { addr := 0x10000#64, len := 16#32, id := 1#16,
                               flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT }
    let rd : PackedDescOracle := fun _ idx => if idx == 0 then some dInd else none
    packedIndirectFlagCheck samplePackedCfg dInd = false ∧
    packedChainSpec (.oasis true) samplePackedCfg sampleGuestRam256MiB rd ⟨0, true⟩ =
      .error (.UnnegotiatedFlag (VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT)) := by
  dsimp only []
  exact ⟨by decide, rfl⟩

/-- Minimal single-violation witnesses (`packed.indirect.table_and_chaining_rules`):
    Isolates `F_INDIRECT | F_NEXT` on a direct Packed descriptor, forbidden non-`WRITE` flags on an
    indirect entry (`packedIndirectEntryFlagsOk = false`), and unaligned indirect table length (`24`). -/
theorem neg_packed_indirect_table_and_chaining_violations :
    let cfgInd : VqConfig := { samplePackedCfg with features := { indirectDesc := true, ringPacked := true } }
    let eOk : PackedDesc := { addr := 0x10000#64, len := 16#32, id := 0#16, flags := VIRTQ_DESC_F_WRITE }
    let eBadFlags : PackedDesc := { addr := 0x10000#64, len := 16#32, id := 0#16, flags := VIRTQ_DESC_F_NEXT }
    let indOk : PackedIndirectOracle := fun _ idx => if idx == 0 then some eOk else none
    let indBad : PackedIndirectOracle := fun _ idx => if idx == 0 then some eBadFlags else none
    let rdWithNext : PackedDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x50000#64, len := 16#32, id := 9#16,
                              flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT ||| VIRTQ_DESC_F_NEXT }
      else none
    let rdBadLen : PackedDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x50000#64, len := 24#32, id := 9#16,
                              flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT }
      else none
    let rdPtrOk : PackedDescOracle := fun _ idx =>
      if idx == 0 then some { addr := 0x50000#64, len := 16#32, id := 9#16,
                              flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT }
      else none
    packedIndirectEntryFlagsOk eBadFlags = false ∧
    packedChainSpecWithIndirect (.oasis true) cfgInd sampleGuestRam256MiB rdWithNext indOk ⟨0, true⟩ =
      .error (.indirectInChainedList 0 0) ∧
    packedChainSpecWithIndirect (.oasis true) cfgInd sampleGuestRam256MiB rdBadLen indOk ⟨0, true⟩ =
      .error (.invalidIndirectTableLen 0 0 24) ∧
    packedChainSpecWithIndirect (.oasis true) cfgInd sampleGuestRam256MiB rdPtrOk indBad ⟨0, true⟩ =
      .error (.invalidIndirectEntryFlags 1 0 VIRTQ_DESC_F_NEXT) := by
  dsimp only []
  exact ⟨by decide, rfl, rfl, rfl⟩

/-! ## 5. Machine-Checked Negative Witnesses for Ring Disjointness and Notification Payloads -/

/-- Negative Witness (`split.layout.alignment_and_contiguity`):
    `VqConfig.splitWF` and `SplitQueueLayoutOk` strictly reject pairwise overlapping Split ring
    parts (`descAddr = driverAreaAddr`, `descAddr = deviceAreaAddr`, or
    `driverAreaAddr = deviceAreaAddr`), even when every individual ring satisfies size, alignment,
    and guest-RAM coverage. -/
@[oasis "split.layout.alignment_and_contiguity" witness]
theorem neg_split_layout_overlapping_rings :
    ({ sampleSplitCfg with driverAreaAddr := sampleSplitCfg.descAddr } : VqConfig).splitWF
      sampleGuestRam256MiB = false ∧
    ({ sampleSplitCfg with deviceAreaAddr := sampleSplitCfg.descAddr } : VqConfig).splitWF
      sampleGuestRam256MiB = false ∧
    ({ sampleSplitCfg with deviceAreaAddr := sampleSplitCfg.driverAreaAddr } : VqConfig).splitWF
      sampleGuestRam256MiB = false ∧
    ¬ SplitQueueLayoutOk { sampleSplitCfg with driverAreaAddr := sampleSplitCfg.descAddr }
        sampleGuestRam256MiB := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  have hwf := (splitWF_iff_layoutOk _ _).mpr h
  exact Bool.false_ne_true
    ((by decide :
      ({ sampleSplitCfg with driverAreaAddr := sampleSplitCfg.descAddr } : VqConfig).splitWF
        sampleGuestRam256MiB = false).symm.trans hwf)

/-- Negative Witness (`packed.layout.alignment_and_size`):
    `VqConfig.packedWF` and `PackedQueueLayoutOk` strictly reject pairwise overlapping Packed ring
    structures (Descriptor Ring vs. Driver Event Suppression vs. Device Event Suppression). -/
@[oasis "packed.layout.alignment_and_size" witness]
theorem neg_packed_layout_overlapping_rings :
    ({ samplePackedCfg with driverAreaAddr := samplePackedCfg.descAddr } : VqConfig).packedWF
      sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with deviceAreaAddr := samplePackedCfg.descAddr } : VqConfig).packedWF
      sampleGuestRam256MiB = false ∧
    ({ samplePackedCfg with deviceAreaAddr := samplePackedCfg.driverAreaAddr } : VqConfig).packedWF
      sampleGuestRam256MiB = false ∧
    ¬ PackedQueueLayoutOk { samplePackedCfg with deviceAreaAddr := samplePackedCfg.driverAreaAddr }
        sampleGuestRam256MiB := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro h
  have hwf := (packedWF_iff_layoutOk _ _).mpr h
  exact Bool.false_ne_true
    ((by decide :
      ({ samplePackedCfg with deviceAreaAddr := samplePackedCfg.driverAreaAddr } : VqConfig).packedWF
        sampleGuestRam256MiB = false).symm.trans hwf)

/-- Negative Witness (`packed.notify.drv_notification_payload_and_repeats` / `stepPackedQueue`):
    Under `QueuePolicy.oasisStrict` (`checkPackedNotifyPayload = true`), `stepPackedQueue` rejects an
    unreachable notification wrap counter (`notifOff = 1, notifWrap = false` from
    `usedCursor = ⟨0, true⟩` on `size = 4`, which would require advancing `5 > 4` slots) with
    `QueueFaultReason.invalidNotificationWrap`. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" witness]
theorem neg_packed_step_kick_unreachable_wrap_rejected :
    let cfg4 : VqConfig := { samplePackedCfg with size := 4 }
    let st0 := initPackedDevState cfg4
    packedKickPayloadReachable 4 st0.usedCursor 1 false = false ∧
    (stepPackedQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st0 (.kick 1 false)).2 =
      .faultTriggered (.invalidNotificationWrap 1 false ⟨0, true⟩) := by
  dsimp only []
  decide

/-- Negative Witness (`split.notify.dev_avail_flags_no_event_idx` &
    `split.notify.drv_used_flags_no_event_idx` / `stepSplitQueue`):
    Under `QueuePolicy.oasisStrict`, `stepSplitQueue` rejects invalid `used.flags = 2` on
    `.updateAvailEvent` when `eventIdx = false` (`.invalidUsedFlags 2`), rejects invalid
    `avail.flags = 2` on `.checkUsedNotify` whether `eventIdx` is `false` or `true`
    (`.invalidAvailFlags 2`), and `splitDriverAvailFlagsCheck` rejects non-zero
    `avail.flags = 1` as a driver violation (§2.7.7.1) when `eventIdx = true`. -/
@[oasis "split.notify.dev_avail_flags_no_event_idx" witness,
  oasis "split.notify.drv_used_flags_no_event_idx" witness,
  oasis "split.notify.drv_used_flags_event_idx" witness]
theorem neg_split_step_enforces_used_and_avail_flags :
    let cfgNoEi : VqConfig := { sampleSplitCfg with features := { eventIdx := false } }
    let stNoEi := initSplitDevState cfgNoEi
    let stEi := initSplitDevState sampleSplitCfg
    splitDriverAvailFlagsCheck sampleSplitCfg.features VIRTQ_AVAIL_F_NO_INTERRUPT = false ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB stNoEi (.updateAvailEvent 2 0)).2 =
      .faultTriggered (.invalidUsedFlags 2) ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB stNoEi (.checkUsedNotify 2 0)).2 =
      .faultTriggered (.invalidAvailFlags 2) ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB stEi (.checkUsedNotify 2 0)).2 =
      .faultTriggered (.invalidAvailFlags 2) := by
  dsimp only []
  decide

/-! ## 6. Pure Positive Acceptance Witnesses (`pos_*`) for Polarity-Separated Traceability (`R3b`) -/

/-- Pure positive witness (`packed.feature.ring_packed`):
    `samplePackedCfg` negotiates `VIRTIO_F_RING_PACKED` (`packedRingFeatureCheck = true`). -/
@[oasis "packed.feature.ring_packed" witness]
theorem pos_packed_ring_feature :
    packedRingFeatureCheck samplePackedCfg = true ∧
    PackedRingFeatureNegotiated samplePackedCfg :=
  ⟨by decide, rfl⟩

/-- Pure negative witness (`packed.feature.ring_packed`):
    `sampleSplitCfg` does not negotiate `VIRTIO_F_RING_PACKED` (`packedRingFeatureCheck = false`). -/
@[oasis "packed.feature.ring_packed" witness]
theorem neg_packed_ring_feature_unnegotiated :
    packedRingFeatureCheck sampleSplitCfg = false ∧
    ¬ PackedRingFeatureNegotiated sampleSplitCfg := by
  refine ⟨by decide, ?_⟩
  unfold PackedRingFeatureNegotiated sampleSplitCfg
  decide

/-- Pure positive witness (`split.framing.device_chain_limit`):
    A 2-descriptor Split chain passes `splitDeviceChainLimitCheck` and `SplitDeviceChainLimitOk`
    when `maxChainDescriptors = some 2`. -/
@[oasis "split.framing.device_chain_limit" witness]
theorem pos_split_device_chain_limit :
    let polLim : QueuePolicy := { QueuePolicy.oasisStrict with maxChainDescriptors := some 2 }
    splitDeviceChainLimitCheck polLim 2 = true ∧
    SplitDeviceChainLimitOk polLim 2 := by
  dsimp only []
  refine ⟨by decide, fun lim h => ?_⟩
  injection h with hEq
  omega

/-- Pure positive witness (`split.desc.total_len_and_no_loops`):
    An acyclic 2-descriptor Split chain summing to exact `2^32 = U32_MOD` bytes is accepted by
    `chainSpec (.oasis true)`. -/
@[oasis "split.desc.total_len_and_no_loops" witness]
theorem pos_split_exact_2_32_chain_accepts :
    chainSpec (.oasis true) sampleSplitCfg sampleRam6GiB sampleTwoGiBOracle 0 =
      .ok {
        readable := [⟨0x1_0000_0000, 0x8000_0000⟩]
        writable := [⟨0x1_8000_0000, 0x8000_0000⟩]
        totalBytes := U32_MOD
        stepsVisited := 2
      } :=
  rfl

/-- Pure positive witness (`split.desc.in_order_next_offsets`):
    Sequential wraparound `next` offsets `3 -> 0 -> 1` on a 4-entry Split table pass
    `splitChainInOrderNextOffsetsCheck` under `VIRTIO_F_IN_ORDER`. -/
@[oasis "split.desc.in_order_next_offsets" witness]
theorem pos_split_in_order_next_offsets :
    let cfgInOrder : VqConfig := { sampleSplitCfg with size := 4, features := { inOrder := true } }
    let validWrapChain : List (Nat × SplitDesc) := [
      (3, { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 0 }),
      (0, { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 }),
      (1, { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 })
    ]
    splitChainInOrderNextOffsetsCheck cfgInOrder validWrapChain = true := by
  dsimp only []
  decide

/-- Pure positive witness (`split.desc.indirect_negotiated`):
    When `VIRTIO_F_INDIRECT_DESC` is negotiated, `VIRTQ_DESC_F_INDIRECT` satisfies
    `splitIndirectFlagCheck = true` and `SplitIndirectFlagValid`. -/
@[oasis "split.desc.indirect_negotiated" witness]
theorem pos_split_indirect_flag_accepted :
    let cfgInd : VqConfig := { sampleSplitCfg with features := { indirectDesc := true } }
    let dInd : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    splitIndirectFlagCheck cfgInd dInd = true ∧
    SplitIndirectFlagValid cfgInd dInd := by
  dsimp only []
  exact ⟨by decide, fun _ => rfl⟩

/-- Pure positive witness (`split.indirect.driver_table_rules`):
    A 3-entry Split indirect table with sequential `next = 1`, `next = 2` under `VIRTIO_F_IN_ORDER`
    passes `splitIndirectDriverRulesCheck`. -/
@[oasis "split.indirect.driver_table_rules" witness]
theorem pos_split_indirect_driver_rules_accepted :
    let cfgInOrder : VqConfig :=
      { sampleSplitIndirectCfg with features := { eventIdx := true, indirectDesc := true, inOrder := true } }
    let ptr : SplitDesc := { addr := 0x50000, len := 48, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    let indSeq : List SplitDesc := [
      { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 1 },
      { addr := 0x20000, len := 16, flags := VIRTQ_DESC_F_NEXT, next := 2 },
      { addr := 0x30000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    ]
    splitIndirectDriverRulesCheck cfgInOrder ptr indSeq = true := by
  dsimp only []
  decide

/-- Pure positive witness (`split.avail.monotonic_idx`):
    Forward 16-bit wraparound progression `65535 -> 1` within queue capacity passes
    `splitAvailMonotonicOk` and `SplitAvailMonotonicStep`. -/
@[oasis "split.avail.monotonic_idx" witness]
theorem pos_split_avail_monotonic_idx :
    splitAvailMonotonicOk 256 4 65535 1 = true ∧
    SplitAvailMonotonicStep 256 4 65535 1 := by
  refine ⟨by decide, ?_⟩
  unfold SplitAvailMonotonicStep
  decide

/-- Pure positive witness (`split.notify.drv_used_flags_no_event_idx` & `split.notify.drv_used_flags_event_idx`):
    Valid driver `avail.flags` values pass `splitDriverAvailFlagsCheck` in both feature modes. -/
@[oasis "split.notify.drv_used_flags_no_event_idx" witness,
  oasis "split.notify.drv_used_flags_event_idx" witness]
theorem pos_split_driver_avail_flags :
    splitDriverAvailFlagsCheck { eventIdx := false } 0 = true ∧
    splitDriverAvailFlagsCheck { eventIdx := false } VIRTQ_AVAIL_F_NO_INTERRUPT = true ∧
    splitDriverAvailFlagsCheck { eventIdx := true } 0 = true := by
  decide

/-- Pure positive witness (`split.used.len_prior_to_idx`):
    `emitSplitUsedCommit` satisfies `splitUsedLenPriorToIdxCheck = true`. -/
@[oasis "split.used.len_prior_to_idx" witness]
theorem pos_split_used_len_prior_to_idx :
    let elem : UsedElem := { id := 7, len := 128 }
    splitUsedLenPriorToIdxCheck 3 elem 4 (emitSplitUsedCommit 3 elem 4) = true := by
  dsimp only []
  decide

/-- Pure positive witness (`split.used.len_and_write_bounds`):
    Writing `bytesWritten = 64` while reporting `len = 32` inside `writableCap = 128` satisfies
    `ValidUsedElem sampleSplitCfg`. -/
@[oasis "split.used.len_and_write_bounds" witness]
theorem pos_ValidUsedElem_strict_slack :
    ValidUsedElem sampleSplitCfg 0 64 128 { id := 0, len := 32 } := by
  unfold ValidUsedElem sampleSplitCfg
  decide

/-- Pure positive witness (`split.used.drv_ignore_beyond_len`):
    Slicing the first `elem.len = 3` bytes passes `splitDrvUsedSliceCheck = true` and ignores
    trailing buffer contents. -/
@[oasis "split.used.drv_ignore_beyond_len" witness]
theorem pos_split_drv_ignore_beyond_len :
    let elem : UsedElem := { id := 0, len := 3 }
    splitDrvUsedSliceCheck elem [10, 20, 30, 99, 88] [10, 20, 30] = true ∧
    splitDrvConsumeUsedBytes elem [10, 20, 30, 99, 88] =
      splitDrvConsumeUsedBytes elem [10, 20, 30, 0, 1] := by
  dsimp only []
  decide

/-- Pure positive witness (`split.notify.drv_used_ring_flags_init`):
    Initializing `used.flags = 0` passes `splitUsedRingFlagsInitCheck = true` and `SplitUsedRingFlagsInitOk`. -/
@[oasis "split.notify.drv_used_ring_flags_init" witness]
theorem pos_split_used_ring_flags_init :
    splitUsedRingFlagsInitCheck 0 = true ∧
    SplitUsedRingFlagsInitOk 0 :=
  ⟨by decide, rfl⟩

/-- Pure positive witness (`split.notify.dev_avail_flags_no_event_idx` & `split.notify.dev_avail_flags_event_idx`):
    Valid device `used.flags` values pass `splitDeviceUsedFlagsCheck` in both feature modes. -/
@[oasis "split.notify.dev_avail_flags_no_event_idx" witness,
  oasis "split.notify.dev_avail_flags_event_idx" witness]
theorem pos_split_device_used_flags :
    splitDeviceUsedFlagsCheck { eventIdx := false } 0 = true ∧
    splitDeviceUsedFlagsCheck { eventIdx := false } VIRTQ_USED_F_NO_NOTIFY = true ∧
    splitDeviceUsedFlagsCheck { eventIdx := true } 0 = true := by
  decide

/-- Pure positive witness (`packed.wrap.counter_and_avail_used_bits` & `packed.desc.use_only_available`):
    A Packed descriptor with `AVAIL = 1, USED = 0` satisfies `isAvailable true = true`. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" witness,
  oasis "packed.desc.use_only_available" witness]
theorem pos_packed_avail_desc_available :
    ({ addr := 0x10000#64, len := 64#32, id := 7#16, flags := VIRTQ_DESC_F_AVAIL } : PackedDesc).isAvailable true = true := by
  decide

/-- Pure positive witness (`packed.init.wrap_counter_and_zero_ring`):
    Initializing driver wrap to `true`, device wrap to `true`, and all descriptors to `zeroPackedDesc`
    passes `packedQueueInitCheck = true`. -/
@[oasis "packed.init.wrap_counter_and_zero_ring" witness]
theorem pos_packed_init_wrap_and_zero_ring :
    packedQueueInitCheck { samplePackedCfg with size := 4 } true true (List.replicate 4 zeroPackedDesc) = true := by
  decide

/-- Pure positive witness (`packed.notify.event_suppression_protocol`):
    Valid `.Desc` event mode under `VIRTIO_F_EVENT_IDX` passes `packedEventModeCheck = true` and
    triggers `.mustNotify` across a wrap-crossing interval. -/
@[oasis "packed.notify.event_suppression_protocol" witness]
theorem pos_packed_event_suppression :
    packedEventModeCheck { eventIdx := true } .Desc = true ∧
    packedNotifyObligation { eventIdx := true } .Desc 256 ⟨254, true⟩ ⟨250, true⟩ ⟨4, false⟩ = .mustNotify ∧
    packedNotifyObligation { eventIdx := true } .Disable 256 ⟨254, true⟩ ⟨250, true⟩ ⟨4, false⟩ = .shouldNotNotify := by
  decide

/-- Pure positive witness (`packed.layout.alignment_and_size`):
    A Packed Virtqueue with non-power-of-two `size = 300` satisfies `packedWF = true`. -/
@[oasis "packed.layout.alignment_and_size" witness]
theorem pos_packed_size_300_wf :
    ({ samplePackedCfg with size := 300 } : VqConfig).packedWF sampleGuestRam256MiB = true := by
  decide

/-- Pure positive witness (`packed.desc.ownership_transitions`):
    On a 3-slot Packed ring under `QueuePolicy.oasisStrict`, popping slots `0` and `1` tracks
    `deviceOwnedSlots = [0, 1]`, out-of-order completion releases slot `0` before slot `1`,
    and completing both frees slot `0` for a subsequent wraparound 2-slot `.popAvail` across
    slots `2` and `0`. -/
@[oasis "packed.desc.ownership_transitions" witness]
theorem pos_packed_slot_ownership_release :
    let cfg : VqConfig := {
      size := 3, features := { ringPacked := true },
      descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000 }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let pol : QueuePolicy := QueuePolicy.oasisStrict
    let d0 : PackedDesc := { addr := 0x4000#64, len := 64#32, id := 0#16, flags := VIRTQ_DESC_F_AVAIL }
    let d1 : PackedDesc := { addr := 0x5000#64, len := 64#32, id := 1#16, flags := VIRTQ_DESC_F_AVAIL }
    let d2a : PackedDesc := { addr := 0x6000#64, len := 64#32, id := 0#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
    let d2b : PackedDesc := { addr := 0x7000#64, len := 64#32, id := 2#16, flags := VIRTQ_DESC_F_USED }
    let (st1, _) := stepPackedQueue pol ram (initPackedDevState cfg) (.popAvail [(0, d0)] [])
    let (st2, _) := stepPackedQueue pol ram st1 (.popAvail [(1, d1)] [])
    let (st3, out3) := stepPackedQueue pol ram st2 (.completeUsed 1 0)
    let (st4, out4) := stepPackedQueue pol ram st3 (.completeUsed 0 0)
    let (st5, out5) := stepPackedQueue pol ram st4 (.popAvail [(2, d2a), (0, d2b)] [])
    st1.deviceOwnedSlots = [0] ∧
    st2.deviceOwnedSlots = [0, 1] ∧
    out3 = .completed 1 0 { index := 0, wrapCounter := true } ∧
    st3.deviceOwnedSlots = [1] ∧
    out4 = .completed 0 0 { index := 1, wrapCounter := true } ∧
    st4.deviceOwnedSlots = [] ∧
    out5 = .popped {
      wireId := 2#16, headSlot := 2, slotCount := 2,
      readable := [⟨0x6000, 64⟩, ⟨0x7000, 64⟩], writable := [], writableCap := 0 } ∧
    st5.deviceOwnedSlots = [2, 0] := by
  decide

/-- Pure positive witness (`packed.notify.drv_notification_payload_and_repeats`):
    Publishing 3 descriptors via `packedDrvPublishDirect` and checking notifications twice via
    `packedDrvCheckAvailNotify` emits the matching `(3, true)` payload on both calls without
    advancing `availCursor`. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" witness]
theorem pos_packed_drv_notification_payload_and_repeats :
    let cfg4 : VqConfig := { samplePackedCfg with size := 4 }
    let ring0 := initPackedSharedRing cfg4
    let drv0 := initPackedDriverState cfg4
    ∃ ring1 drv1 req,
      packedDrvPublishDirect QueuePolicy.oasisStrict sampleGuestRam256MiB ring0 drv0 1
        [⟨0x10000, 32⟩, ⟨0x20000, 16⟩] [⟨0x30000, 64⟩] = some (ring1, drv1, req) ∧
      let (drv2, kick1, off1, wrap1) := packedDrvCheckAvailNotify ring1 drv1
      let (drv3, _, off2, wrap2) := packedDrvCheckAvailNotify ring1 drv2
      kick1 = true ∧
      off1 = 3 ∧ wrap1 = true ∧
      packedDrvNotificationPayloadOk drv1.availCursor off1 wrap1 = true ∧
      off2 = 3 ∧ wrap2 = true ∧
      packedDrvNotificationPayloadOk drv2.availCursor off2 wrap2 = true ∧
      drv2.availCursor = drv1.availCursor ∧
      drv3.availCursor = drv1.availCursor := by
  refine ⟨_, _, _, rfl, ?_⟩
  decide

/-- Pure positive witness (`packed.sg.device_list_limit`):
    Direct and indirect Packed chains of length `2 ≤ maxChainDescriptors` pass
    `packedSgDeviceListLimitCheck = true`. -/
@[oasis "packed.sg.device_list_limit" witness]
theorem pos_packed_sg_device_list_limit :
    packedSgDeviceListLimitCheck samplePackedCfg
      { QueuePolicy.oasisStrict with maxChainDescriptors := some 2 } 2 2 = true := by
  decide

/-- Pure positive witness (`packed.sg.ring_space_before_publish`):
    On a 4-slot ring with 1 published slot in flight, `packedDrvSpaceBeforePublishOk 4 1 3 = true`
    and `packedDrvPublishDirect` publishes a 3-slot scatter-gather list in a single driver step
    (`usedSlotsInRing` reaches `4`) with no intervening device completion. -/
@[oasis "packed.sg.ring_space_before_publish" witness]
theorem pos_packed_sg_ring_space_before_publish :
    let cfg4 : VqConfig := { samplePackedCfg with size := 4 }
    packedDrvSpaceBeforePublishOk 4 1 3 = true ∧
    (Id.run do
      let some (ring1, drv1, _) := packedDrvPublishDirect QueuePolicy.oasisStrict
        sampleGuestRam256MiB (initPackedSharedRing cfg4) (initPackedDriverState cfg4) 1
        [⟨0x10000, 16⟩] [] | return false
      let some (_, drv2, req2) := packedDrvPublishDirect QueuePolicy.oasisStrict
        sampleGuestRam256MiB ring1 drv1 2
        [⟨0x11000, 16⟩, ⟨0x12000, 16⟩] [⟨0x20000, 16⟩] | return false
      return drv1.usedSlotsInRing == 1 && req2.slotCount == 3 &&
        drv2.usedSlotsInRing == 4) = true := by
  decide

/-- Pure positive witness (`packed.indirect.negotiated`):
    When `VIRTIO_F_INDIRECT_DESC` is negotiated on a Packed queue, `VIRTQ_DESC_F_INDIRECT` passes
    `packedIndirectFlagCheck = true` and `PackedIndirectFlagValid`. -/
@[oasis "packed.indirect.negotiated" witness]
theorem pos_packed_indirect_flag_accepted :
    let cfgInd : VqConfig := { samplePackedCfg with features := { indirectDesc := true, ringPacked := true } }
    let dInd : PackedDesc := { addr := 0x10000#64, len := 16#32, id := 1#16,
                               flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT }
    packedIndirectFlagCheck cfgInd dInd = true ∧
    PackedIndirectFlagValid cfgInd dInd := by
  dsimp only []
  exact ⟨by decide, fun _ => rfl⟩

/-- Pure positive witness (`packed.indirect.table_and_chaining_rules`):
    A 1-level Packed `VIRTIO_F_INDIRECT_DESC` chain with a 2-entry sequential indirect table
    (1 readable + 1 writable) is accepted by `packedChainSpecWithIndirect`. -/
@[oasis "packed.indirect.table_and_chaining_rules" witness]
theorem pos_packed_indirect_accepts :
    let directPtr : List (Nat × PackedDesc) := [
      (0, { addr := 0x50000#64, len := 32#32, id := 99#16, flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT })
    ]
    let indValid : List (Nat × PackedDesc) := [
      (0, { addr := 0x20000#64, len := 256#32, id := 0#16, flags := 0#16 }),
      (1, { addr := 0x30000#64, len := 64#32,  id := 0#16, flags := VIRTQ_DESC_F_WRITE })
    ]
    packedChainSpecWithIndirect (ChainPolicy.oasis true) samplePackedIndirectCfg sampleGuestRam256MiB
      (oracleOfPackedList directPtr) (oracleOfPackedList indValid) { index := 0, wrapCounter := true } =
      .ok (some {
        wireId              := 99#16
        readable            := [⟨0x20000, 256⟩]
        writable            := [⟨0x30000, 64⟩]
        totalBytes          := 320
        nextAvail           := { index := 1, wrapCounter := true }
        stepsVisited        := 2
        indirectTableRange  := some ⟨0x50000, 32⟩
      }) :=
  rfl

end LeanVirtio
