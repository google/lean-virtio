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
Constructive Non-Vacuity Witnesses:
Provides concrete mathematical witnesses proving that specification predicates and preconditions
(`SplitQueueLayoutOk`, `PackedQueueLayoutOk`, `chainSpec`, `packedChainSpec`, `ValidUsedElem`,
notification obligations, and representation independence) are non-vacuously satisfiable.
-/

module

public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
import all LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio

/-- Realistic 256 MiB guest RAM layout (`0x0000_0000 .. 0x1000_0000`). -/
def sampleGuestRam256MiB : RamLayout :=
  { ranges := [⟨0x0, 0x1000_0000⟩] }

/-- Realistic Split Virtqueue configuration (`size = 256`, aligned ring structures). -/
def sampleSplitCfg : VqConfig :=
  { size := 256
    descAddr := 0x1000
    driverAreaAddr := 0x3000
    deviceAreaAddr := 0x4000
    features := { eventIdx := true } }

/-- Realistic Packed Virtqueue configuration (`size = 256`, aligned ring structures). -/
def samplePackedCfg : VqConfig :=
  { size := 256
    descAddr := 0x1000
    driverAreaAddr := 0x3000
    deviceAreaAddr := 0x3010
    features := { eventIdx := true, ringPacked := true } }

/-- Non-vacuity witness: `VqConfig.splitWF` is satisfiable. -/
@[oasis "split.layout.queue_size_power_of_two" witness,
  oasis "split.layout.max_queue_size" witness,
  oasis "split.layout.alignment_and_contiguity" witness,
  oasis "split.desc.no_write_desc_table" witness]
theorem nonvacuity_T2_splitWF : sampleSplitCfg.splitWF sampleGuestRam256MiB = true := by decide

/-- Non-vacuity witness: `VqConfig.packedWF` is satisfiable. -/
@[oasis "packed.layout.alignment_and_size" witness]
theorem nonvacuity_T2_packedWF : samplePackedCfg.packedWF sampleGuestRam256MiB = true := by decide

/-- Non-vacuity witness (§2.8.10.1): Packed Virtqueues accept non-power-of-two Queue Sizes (e.g. `300`). -/
@[oasis "packed.layout.alignment_and_size" witness]
theorem nonvacuity_packed_non_pow2_size_300 :
    isPowerOfTwo 300 = false ∧
    ({ samplePackedCfg with size := 300 } : VqConfig).packedWF sampleGuestRam256MiB = true := by
  decide

/-- Non-vacuity witness (§2.8): `PackedRingFeatureNegotiated` holds on `samplePackedCfg`. -/
@[oasis "packed.feature.ring_packed" witness]
theorem nonvacuity_packed_ring_feature :
    packedRingFeatureCheck samplePackedCfg = true ∧
    packedRingFeatureCheck sampleSplitCfg = false := by
  decide

/-- Concrete 3-descriptor scatter-gather chain (16B readable -> 512B readable -> 1B writable). -/
def sampleValidSplitOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x10000, len := 16,  flags := VIRTQ_DESC_F_NEXT, next := 1 }
  | 1, 1 => some { addr := 0x20000, len := 512, flags := VIRTQ_DESC_F_NEXT, next := 2 }
  | 2, 2 => some { addr := 0x30000, len := 1,   flags := VIRTQ_DESC_F_WRITE, next := 0 }
  | _, _ => none

/-- Non-vacuity witness: the OASIS walker (strict AMB-01 reading) accepts a valid
    3-descriptor scatter-gather request. -/
@[oasis "split.framing.writable_after_readable" witness,
  oasis "split.desc.no_write_readable" witness,
  oasis "split.desc.max_chain_len_queue_size" witness,
  oasis "split.desc.index_bounds_and_ram" witness]
theorem nonvacuity_T1_chainSpec_accepts :
    chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB sampleValidSplitOracle 0 =
      .ok {
        readable := [⟨0x10000, 16⟩, ⟨0x20000, 512⟩]
        writable := [⟨0x30000, 1⟩]
        totalBytes := 529
        stepsVisited := 3
      } := by rfl

/-- Non-vacuity witness (§2.7.5.3.1): `VIRTQ_DESC_F_INDIRECT` is accepted iff `VIRTIO_F_INDIRECT_DESC` is negotiated. -/
@[oasis "split.desc.indirect_negotiated" witness]
theorem nonvacuity_split_indirect_flag :
    let dInd : SplitDesc := { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    splitIndirectFlagCheck { sampleSplitCfg with features := { indirectDesc := true } } dInd = true ∧
    splitIndirectFlagCheck { sampleSplitCfg with features := { indirectDesc := false } } dInd = false := by
  decide

/-- Non-vacuity witness: Representation Independence partitions identical byte address streams. -/
@[oasis "split.framing.representation_independence" witness]
theorem nonvacuity_T3_same_flat_bytes :
    flatRanges [⟨0x5000, 8⟩] = flatRanges [⟨0x5000, 4⟩, ⟨0x5004, 4⟩] := by decide

/-- Non-vacuity witness: `mkUsedElem` accepts valid write within writable capacity. -/
@[oasis "split.used.len_and_write_bounds" witness]
theorem nonvacuity_T4_valid_used :
    mkUsedElem 0 512 512 = some { id := 0, len := 512 } := by decide

/-- Strict-slack and queue-bound witness (§2.7.8.2): OASIS permits a device to write more than `len`
    bytes (e.g. `bytesWritten = 64` while reporting `len = 32` inside `writableCap = 128`), which
    satisfies `ValidUsedElem sampleSplitCfg` even though `mkUsedElem 0 64 128 ≠ some { id := 0, len := 32 }`,
    whereas an out-of-range descriptor index (`headIdx = 300 ≥ sampleSplitCfg.size = 256`, even though
    `300 < MAX_QUEUE_SIZE`) is rejected by `ValidUsedElem sampleSplitCfg`. -/
@[oasis "split.used.len_and_write_bounds" witness]
theorem nonvacuity_ValidUsedElem_strict_slack :
    ValidUsedElem sampleSplitCfg 0 64 128 { id := 0, len := 32 } ∧
    mkUsedElem 0 64 128 ≠ some { id := 0, len := 32 } ∧
    ¬ ValidUsedElem sampleSplitCfg 300 64 128 { id := 300, len := 64 } := by
  refine ⟨?_, by decide, ?_⟩
  · unfold ValidUsedElem sampleSplitCfg
    decide
  · unfold ValidUsedElem sampleSplitCfg
    decide

/-- Non-vacuity witness for `Covers`: a ring part spanning two back-to-back ranges is valid
    guest memory (OASIS only requires it to be physically contiguous). -/
@[oasis "split.layout.alignment_and_contiguity" witness]
theorem nonvacuity_T2_span_back_to_back_regions :
    ({ ranges := [⟨0x0, 0x1000⟩, ⟨0x1000, 0x1000⟩] } : RamLayout).validRange ⟨0xF00, 0x200⟩ = true := by
  decide

/-- Concrete 2-descriptor chain summing to exact `2^32 = U32_MOD` bytes (§2.7.5.2). -/
def sampleTwoGiBOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x1_0000_0000, len := 0x8000_0000, flags := VIRTQ_DESC_F_NEXT, next := 1 }
  | 1, 1 => some { addr := 0x1_8000_0000, len := 0x8000_0000, flags := VIRTQ_DESC_F_WRITE, next := 0 }
  | _, _ => none

def sampleRam6GiB : RamLayout := { ranges := [⟨0x0, 0x1_8000_0000⟩, ⟨0x1_8000_0000, 0x8000_0000⟩] }

/-- Non-vacuity witness (§2.7.5.2): a chain summing to exact `2^32 = U32_MOD` bytes is accepted
    under `ChainPolicy.oasis`. -/
@[oasis "split.desc.total_len_and_no_loops" witness]
theorem nonvacuity_T1_exact_2_32_chain :
    chainSpec (.oasis true) sampleSplitCfg sampleRam6GiB sampleTwoGiBOracle 0 =
      .ok {
        readable := [⟨0x1_0000_0000, 0x8000_0000⟩]
        writable := [⟨0x1_8000_0000, 0x8000_0000⟩]
        totalBytes := U32_MOD
        stepsVisited := 2
      } :=
  rfl

/-- Non-vacuity witness (§2.7.7.1): driver `avail.flags` validation with and without `VIRTIO_F_EVENT_IDX`. -/
@[oasis "split.notify.drv_used_flags_no_event_idx" witness,
  oasis "split.notify.drv_used_flags_event_idx" witness]
theorem nonvacuity_split_driver_avail_flags :
    splitDriverAvailFlagsCheck { eventIdx := false } VIRTQ_AVAIL_F_NO_INTERRUPT = true ∧
    splitDriverAvailFlagsCheck { eventIdx := true } 0 = true ∧
    splitDriverAvailFlagsCheck { eventIdx := true } VIRTQ_AVAIL_F_NO_INTERRUPT = false := by
  decide

/-- Non-vacuity witness (§2.7.7.2): device used-buffer notification obligations in both modes. -/
@[oasis "split.notify.dev_used_no_event_idx" witness,
  oasis "split.notify.dev_used_event_idx" witness]
theorem nonvacuity_split_used_notify_modes :
    splitUsedNotifyObligation { eventIdx := false } 0 99 1 0 = .mustNotify ∧
    splitUsedNotifyObligation { eventIdx := false } VIRTQ_AVAIL_F_NO_INTERRUPT 0 1 0 = .shouldNotNotify ∧
    splitUsedNotifyObligation { eventIdx := true } VIRTQ_AVAIL_F_NO_INTERRUPT 0 1 0 = .mustNotify ∧
    splitUsedNotifyObligation { eventIdx := true } 0 5 2 0 = .shouldNotNotify := by
  decide

/-- Non-vacuity witness (§2.7.10.1): driver initializes `used.flags = 0`. -/
@[oasis "split.notify.drv_used_ring_flags_init" witness]
theorem nonvacuity_split_used_ring_flags_init :
    splitUsedRingFlagsInitCheck 0 = true ∧
    splitUsedRingFlagsInitCheck 1 = false := by
  decide

/-- Non-vacuity witness (§2.7.10.1): driver available-buffer notification obligations in both modes. -/
@[oasis "split.notify.drv_avail_no_event_idx" witness,
  oasis "split.notify.drv_avail_event_idx" witness]
theorem nonvacuity_split_avail_notify_modes :
    splitAvailNotifyObligation { eventIdx := false } 0 42 1 0 = .mustNotify ∧
    splitAvailNotifyObligation { eventIdx := false } VIRTQ_USED_F_NO_NOTIFY 0 1 0 = .shouldNotNotify ∧
    splitAvailNotifyObligation { eventIdx := true } VIRTQ_USED_F_NO_NOTIFY 0 1 0 = .mustNotify ∧
    splitAvailNotifyObligation { eventIdx := true } 0 5 2 0 = .shouldNotNotify := by
  decide

/-- Non-vacuity witness (§2.7.10.2): device `used.flags` validation with and without `VIRTIO_F_EVENT_IDX`. -/
@[oasis "split.notify.dev_avail_flags_no_event_idx" witness,
  oasis "split.notify.dev_avail_flags_event_idx" witness]
theorem nonvacuity_split_device_used_flags :
    splitDeviceUsedFlagsCheck { eventIdx := false } VIRTQ_USED_F_NO_NOTIFY = true ∧
    splitDeviceUsedFlagsCheck { eventIdx := true } 0 = true ∧
    splitDeviceUsedFlagsCheck { eventIdx := true } VIRTQ_USED_F_NO_NOTIFY = false := by
  decide

/-- Non-vacuity witness (§2.8.1, §2.8.13, §2.8.15): a zero-initialized Packed descriptor (`flags = 0`)
    is unavailable under initial wrap counter `true` (`1`), while setting `AVAIL = 1, USED = 0`
    makes it available. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" witness,
  oasis "packed.desc.use_only_available" witness]
theorem nonvacuity_packed_zero_init_unavailable :
    let zeroDesc : PackedDesc := { addr := 0#64, len := 0#32, id := 0#16, flags := 0#16 }
    let availDesc : PackedDesc := { addr := 0x10000#64, len := 64#32, id := 7#16, flags := VIRTQ_DESC_F_AVAIL }
    zeroDesc.isAvailable true = false ∧
    availDesc.isAvailable true = true := by
  decide

/-- Concrete 2-descriptor Packed scatter-gather list (`wrapCounter = true`, terminal `bufferId = 42`). -/
def sampleValidPackedOracle : PackedDescOracle
  | 0, 0 => some { addr := 0x10000#64, len := 32#32, id := 0#16,
                   flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
  | 1, 1 => some { addr := 0x20000#64, len := 64#32, id := 42#16,
                   flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_WRITE }
  | _, _ => none

/-- Non-vacuity witness (§2.8.6, §2.8.15, §2.8.17, §2.8.18): `packedChainSpec` accepts a valid
    2-descriptor Packed scatter-gather list, extracts `bufferId = 42` from the last descriptor,
    and advances `nextAvail` to `⟨2, true⟩`. -/
@[oasis "packed.chaining.flags_and_buffer_id" witness,
  oasis "packed.desc.no_write_readable" witness,
  oasis "packed.desc.use_only_available" witness,
  oasis "packed.sg.max_list_len_queue_size" witness,
  oasis "packed.sg.writable_after_readable" witness,
  oasis "packed.sg.use_in_chained_order" witness]
theorem nonvacuity_packed_chain_accepts :
    packedChainSpec (.oasis true) samplePackedCfg sampleGuestRam256MiB sampleValidPackedOracle ⟨0, true⟩ =
      .ok (some {
        wireId := 42#16
        readable := [⟨0x10000, 32⟩]
        writable := [⟨0x20000, 64⟩]
        totalBytes := 96
        nextAvail := ⟨2, true⟩
        stepsVisited := 2
      }) := by rfl

/-- Non-vacuity witness (§2.8.19): Packed `VIRTQ_DESC_F_INDIRECT` requires `VIRTIO_F_INDIRECT_DESC`. -/
@[oasis "packed.indirect.negotiated" witness]
theorem nonvacuity_packed_indirect_flag :
    let dInd : PackedDesc := { addr := 0x10000#64, len := 16#32, id := 1#16,
                               flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_INDIRECT }
    packedIndirectFlagCheck { samplePackedCfg with features := { indirectDesc := true, ringPacked := true } } dInd = true ∧
    packedIndirectFlagCheck { samplePackedCfg with features := { indirectDesc := false, ringPacked := true } } dInd = false := by
  decide

/-- Non-vacuity witness (§2.8.10): Packed event suppression modes and wrap-crossing `.Desc` obligation. -/
@[oasis "packed.notify.event_suppression_protocol" witness]
theorem nonvacuity_packed_event_suppression :
    packedEventModeCheck { eventIdx := true } .Desc = true ∧
    packedEventModeCheck { eventIdx := false } .Desc = false ∧
    packedNotifyObligation { eventIdx := true } .Desc 256 ⟨254, true⟩ ⟨250, true⟩ ⟨4, false⟩ = .mustNotify ∧
    packedNotifyObligation { eventIdx := true } .Disable 256 ⟨254, true⟩ ⟨250, true⟩ ⟨4, false⟩ = .shouldNotNotify := by
  decide

end LeanVirtio
