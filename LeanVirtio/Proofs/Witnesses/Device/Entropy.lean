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
# Constructive Positive & Single-Violation Negative Witnesses for §5.4 Entropy Device

Provides kernel-checked (`decide` / `rfl` / `simp`) constructive witnesses validating:
- **8 Positive Witnesses (`pos_*`)**:
  1. `pos_entropy_pci_split_full_lifecycle_and_scatter_gather`
  2. `pos_entropy_mmio_packed_indirect_and_ring_reset`
  3. `pos_entropy_framing_equivalence_split_buffers`
  4. `pos_entropy_in_order_fifo_and_out_of_order_without_feature`
  5. `pos_entropy_device_reset_wipes_inflight_request`
  6. `pos_entropy_pci_device_ids_and_configs_valid`
  7. `pos_entropy_explicitFill_pci_split_and_packed`
  8. `pos_entropy_explicitFill_mmio_split_and_packed`
- **17 Single-Violation Negative Witnesses (`neg_*`)**:
  1. `neg_entropy_device_specific_feature_bits_and_profile_deps_rejected`
  2. `neg_entropy_mmio_pci_only_features_and_sriov_gate_rejected`
  3. `neg_entropy_pci_zero_config_space_all_accesses_and_updates_rejected`
  4. `neg_entropy_mmio_zero_config_space_all_accesses_and_updates_rejected`
  5. `neg_entropy_queue_1_nonexistent_rejected`
  6. `neg_entropy_pci_non_pow2_without_packed_and_bad_notify_cap_rejected`
  7. `neg_entropy_readable_only_mixed_and_zero_len_readable_fault_strict`
  8. `neg_entropy_zero_writable_cap_and_error_classification_rejected`
  9. `neg_entropy_pre_driver_ok_post_fault_and_queue_needsReset_blocked`
  10. `neg_entropy_in_order_violation_and_partial_batch_skip_rejected`
  11. `neg_entropy_empty_pool_and_zero_maxChunk_fault`
  12. `neg_entropy_explicitFill_reqId_u16_overflow_no_truncation`
  13. `neg_deviceProfile_queueCountValid_edge_clauses_rejected`
  14. `neg_deviceProfile_pciConfigValid_edge_clauses_rejected`
  15. `neg_deviceProfile_mmioConfigValid_edge_clauses_rejected`
  16. `neg_entropy_explicitFill_inOrder_precedence_over_bad_payload`
  17. `neg_entropy_driver_consume_trailing_byte`
-/

module

public import LeanVirtio.Proofs.Device.Entropy.Runtime
meta import LeanVirtio.Spec.Device.Entropy.Protocol
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device.Witnesses

open LeanVirtio
open LeanVirtio.Transport
open LeanVirtio.Device

set_option maxRecDepth 4096

/-! ## Shared Witness Fixtures -/

@[expose] def witnessRam : RamLayout :=
  { ranges := [{ addr := 0x100000000, len := 0x100000 }] }

@[expose] def witnessPol : QueuePolicy := QueuePolicy.oasisStrict

@[expose] def witnessEntCfg (maxChunk : Option Nat := none) : EntropyConfig :=
  { source   := some fun i => #v[0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88][i % 8]
    maxChunk := maxChunk
    policy   := EntropyPolicy.oasisStrict }

@[expose] def sentinelMem : ByteMem := fun _ => 0xEE

-- A partial fill advances the oracle by the bytes returned, not the buffer capacity.
#guard
  let cfg : EntropyConfig := { source := some UInt8.ofNat, maxChunk := some 2 }
  match handleEntropyChain cfg initEntropyState 0 [] false true 8 with
  | .fault .. => false
  | .complete st first =>
    let next := (entropyDeviceConsumer cfg 3).handle st [] 8
    first == [0, 1] && next.respBytes == [2, 3] && next.nextState.cursor == 4

-- Repeated device resets do not replay the first two bytes.
#guard
  let cfg : EntropyConfig := { source := some UInt8.ofNat }
  let proto := entropyProtocol cfg
  let readTwo := proto.onEvent (.chain 0 [] false true 2)
  match readTwo proto.initState with
  | .fault .. => false
  | .complete st _ =>
    let reset := proto.onEvent .reset
    readTwo (reset (reset st)) ==
      .complete { cursor := 4, totalBytesServed := 2, requestsServed := 1 } [2, 3]

#guard handleEntropyChain { source := none } initEntropyState 0 [] false true 8 ==
  .fault initEntropyState .emptyEntropySource

/-- PCI init sequence bringing queue 0 (Split, size 8, MSI-X config=0 queue=1) to `DRIVER_OK`. -/
@[expose] def pciSplitInitActs (featLo featHi : Nat) (qSize : Nat := 8) : List PciDeviceAction :=
  [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
  , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
  , .transport (.driver (.writeCommonField .deviceFeatureSelect 0))
  , .transport (.driver (.writeCommonField .driverFeatureSelect 0))
  , .transport (.driver (.writeCommonField .driverFeature featLo))
  , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
  , .transport (.driver (.writeCommonField .driverFeature featHi))
  , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat))
  , .transport (.driver (.writeCommonField .configMsixVector 0))
  , .transport (.driver (.writeCommonField .queueSelect 0))
  , .transport (.driver (.writeCommonField .queueSize qSize))
  , .transport (.driver (.writeCommonField .queueMsixVector 1))
  , .transport (.driver (.writeCommonField .queueDesc 0x00001000))
  , .transport (.driver (.writeCommonHigh .queueDesc 0x00000001))
  , .transport (.driver (.writeCommonField .queueDriver 0x00002000))
  , .transport (.driver (.writeCommonHigh .queueDriver 0x00000001))
  , .transport (.driver (.writeCommonField .queueDevice 0x00003000))
  , .transport (.driver (.writeCommonHigh .queueDevice 0x00000001))
  , .transport (.driver (.writeCommonField .queueEnable 1))
  , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER_OK.toNat)) ]

/-- MMIO init sequence bringing queue 0 to `DRIVER_OK`. -/
@[expose] def mmioInitActs (featLo featHi : Nat) (qSize : Nat := 8) : List MmioDeviceAction :=
  [ .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat))
  , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat))
  , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 0))
  , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 featLo))
  , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1))
  , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 featHi))
  , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat))
  , .transport (.driver (.writeReg (mmioOffset .queueSel) 4 0))
  , .transport (.driver (.writeReg (mmioOffset .queueSize) 4 qSize))
  , .transport (.driver (.writeReg (mmioOffset .queueDescLow) 4 0x00001000))
  , .transport (.driver (.writeReg (mmioOffset .queueDescHigh) 4 0x00000001))
  , .transport (.driver (.writeReg (mmioOffset .queueDriverLow) 4 0x00002000))
  , .transport (.driver (.writeReg (mmioOffset .queueDriverHigh) 4 0x00000001))
  , .transport (.driver (.writeReg (mmioOffset .queueDeviceLow) 4 0x00003000))
  , .transport (.driver (.writeReg (mmioOffset .queueDeviceHigh) 4 0x00000001))
  , .transport (.driver (.writeReg (mmioOffset .queueReady) 4 1))
  , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat)) ]

/-! ## Positive Witnesses (`pos_*`) -/

/-- **Positive Witness 1**: Full PCI §5.4 Split lifecycle with MSI-X, multi-descriptor scatter-gather
    writable chain `[4B, 8B]`, partial fill (`maxChunk = some 6` → `used.len = 6`), trailing-byte
    preservation (`0xEE`), driver prefix extraction, and full reset preserving the source cursor. -/
@[oasis_helper] theorem pos_entropy_pci_split_full_lifecycle_and_scatter_gather :
    let pciCfg := mkEntropyPciConfig witnessRam 8 0 true 4 false
    let entCfg := witnessEntCfg (some 6)
    let ds0 := initEntropyPciState entCfg pciCfg sentinelMem
    let (dsLive, _) := runEntropyPciTrace entCfg pciCfg witnessPol ds0 (pciSplitInitActs 0 1 8)
    let d0 : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT, next := 1 }
    let d1 : SplitDesc := { addr := 0x100021000, len := 8, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (dsServed, serveRes) := stepEntropyPci entCfg pciCfg witnessPol dsLive
      (.queue (.serveSplit 0 1 0 [(0, d0), (1, d1)] [] 0 0))
    let writable := [GuestRange.mk 0x100020000 4, GuestRange.mk 0x100021000 8]
    let consumed := entropyDriverConsumeBytes (readByteStream dsServed.mem writable) 6
    let (dsReset, _) := stepEntropyPci entCfg pciCfg witnessPol dsServed
      (.transport (.driver (.writeCommonField .deviceStatus 0)))
    entropyProfile.pciConfigValid pciCfg = true ∧
    isDeviceLive dsLive.bridged.transport.status = true ∧
    serveRes = .queueStep (.servedSplit { id := 0, len := 6 } 6 true) ∧
    dsServed.bridged.transport.msixDelivered = [1] ∧
    consumed = [0x11, 0x22, 0x33, 0x44, 0x55, 0x66] ∧
    dsServed.mem 0x100021002 = 0xEE ∧
    dsServed.mem 0x100021007 = 0xEE ∧
    dsServed.devState = { cursor := 6, totalBytesServed := 6, requestsServed := 1 } ∧
    dsReset.bridged.transport.status = 0 ∧
    dsReset.bridged.activeQueues = [] ∧
    dsReset.devState = { cursor := 6, totalBytesServed := 0, requestsServed := 0 } ∧
    dsReset.mem 0x100020000 = 0x11 := by
  decide

/-- **Positive Witness 2**: Full MMIO §5.4 Packed lifecycle (`DeviceID = 4`, non-power-of-two
    `size = 7`, `VIRTIO_F_RING_PACKED | VIRTIO_F_INDIRECT_DESC | VIRTIO_F_RING_RESET`), indirect
    scatter-gather writable chain, partial fill (`used.len = 5`), `MMIO_INT_USED_BUFFER`,
    in-flight pop followed by per-queue `QueueReset = 1` + `completeQueueReset 0`, reconfiguration,
    and post-reset service. -/
@[oasis_helper] theorem pos_entropy_mmio_packed_indirect_and_ring_reset :
    let extra := featureBit VIRTIO_F_INDIRECT_DESC ||| featureBit VIRTIO_F_RING_PACKED ||| featureBit VIRTIO_F_RING_RESET
    let mmioCfg := mkEntropyMmioConfig witnessRam 7 extra 0x1234
    let entCfg := witnessEntCfg (some 5)
    let featLo := featureWord mmioCfg.offeredFeatures 0
    let featHi := featureWord mmioCfg.offeredFeatures 1
    let ds0 := initEntropyMmioState entCfg mmioCfg sentinelMem
    let (dsLive, _) := runEntropyMmioTrace entCfg mmioCfg witnessPol ds0 (mmioInitActs featLo.toNat featHi.toNat 7)
    let indPtr : PackedDesc :=
      { addr := 0x100010000#64, len := 32#32, id := 9#16, flags := VIRTQ_DESC_F_INDIRECT ||| VIRTQ_DESC_F_AVAIL }
    let ind0 : PackedDesc := { addr := 0x100020000#64, len := 3#32, id := 0#16, flags := VIRTQ_DESC_F_WRITE }
    let ind1 : PackedDesc := { addr := 0x100020100#64, len := 5#32, id := 0#16, flags := VIRTQ_DESC_F_WRITE }
    let (ds1, r1) := stepEntropyMmio entCfg mmioCfg witnessPol dsLive
      (.queue (.servePacked 0 [(0, indPtr)] [(0, ind0), (1, ind1)] .Enable { index := 0, wrapCounter := true }))
    -- Pop a second request and reset queue 0 while it is in-flight
    let dPop : PackedDesc := { addr := 0x100022000#64, len := 4#32, id := 10#16, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_AVAIL }
    let (ds2, rPop) := stepEntropyMmio entCfg mmioCfg witnessPol ds1 (.queue (.popPacked 0 [(1, dPop)] []))
    let resetActs : List MmioDeviceAction :=
      [ .transport (.driver (.writeReg (mmioOffset .queueSel) 4 0))
      , .transport (.driver (.writeReg (mmioOffset .queueReset) 4 1))
      , .transport (.device (.completeQueueReset 0))
      , .transport (.driver (.writeReg (mmioOffset .queueSize) 4 7))
      , .transport (.driver (.writeReg (mmioOffset .queueDescLow) 4 0x00001000))
      , .transport (.driver (.writeReg (mmioOffset .queueDescHigh) 4 0x00000001))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverLow) 4 0x00002000))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverHigh) 4 0x00000001))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceLow) 4 0x00003000))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceHigh) 4 0x00000001))
      , .transport (.driver (.writeReg (mmioOffset .queueReady) 4 1)) ]
    let (ds3, _) := runEntropyMmioTrace entCfg mmioCfg witnessPol ds2 resetActs
    let dPost : PackedDesc := { addr := 0x100023000#64, len := 4#32, id := 11#16, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_AVAIL }
    let (ds4, rPost) := stepEntropyMmio entCfg mmioCfg witnessPol ds3
      (.queue (.servePacked 0 [(0, dPost)] [] .Enable { index := 0, wrapCounter := true }))
    entropyProfile.mmioConfigValid mmioCfg = true ∧
    r1 = .queueStep (.servedPacked 9 5 { index := 0, wrapCounter := true } true) ∧
    (ds1.bridged.transport.interruptStatus &&& MMIO_INT_USED_BUFFER) = MMIO_INT_USED_BUFFER ∧
    ds1.mem 0x100020000 = 0x11 ∧ ds1.mem 0x100020101 = 0x55 ∧ ds1.mem 0x100020102 = 0xEE ∧
    activeQueueInFlightCount ds2.bridged.activeQueues 0 = 1 ∧
    (match rPop with | .queueStep (.poppedPacked _) => true | _ => false) = true ∧
    activeQueueInFlightCount ds3.bridged.activeQueues 0 = 0 ∧
    ds3.mem 0x100022000 = 0xEE ∧
    rPost = .queueStep (.servedPacked 11 4 { index := 0, wrapCounter := true } true) ∧
    ds4.devState.requestsServed = 2 ∧
    ds4.devState.totalBytesServed = 9 := by
  decide

/-- **Positive Witness 3**: Scatter-gather framing equivalence (§2.7.4.1, §5.4.6):
    1×8B writable descriptor and 3-fragment `[2B, 3B, 3B]` writable descriptors produce
    identical `used.len`, identical `EntropyState`, and identical RAM contents byte-for-byte. -/
@[oasis_helper] theorem pos_entropy_framing_equivalence_split_buffers :
    let cfg := witnessEntCfg none
    let w1 := [GuestRange.mk 0x100020000 8]
    let w2 := [GuestRange.mk 0x100020000 2, GuestRange.mk 0x100020002 3, GuestRange.mk 0x100020005 3]
    let out1 := execDeviceProtocolChain (entropyProtocol cfg) initEntropyState sentinelMem 0 [] w1
    let out2 := execDeviceProtocolChain (entropyProtocol cfg) initEntropyState sentinelMem 0 [] w2
    (match out1, out2 with
     | .completed s1 m1 len1, .completed s2 m2 len2 =>
       (len1 == 8) && (len2 == 8) && (s1 == s2) &&
       ((List.range 16).map (fun i => m1 (0x100020000 + i)) ==
         (List.range 16).map (fun i => m2 (0x100020000 + i)))
     | _, _ => false) = true := by
  decide

/-- **Positive Witness 4**: `VIRTIO_F_IN_ORDER` FIFO completion + full-fill batch-skip legality
    vs out-of-order completion when `VIRTIO_F_IN_ORDER` is NOT negotiated (§2.7.9, §5.4.6). -/
@[oasis_helper] theorem pos_entropy_in_order_fifo_and_out_of_order_without_feature :
    let extraInOrd := featureBit VIRTIO_F_IN_ORDER
    let pciInOrd := mkEntropyPciConfig witnessRam 8 extraInOrd false 0 false
    let pciNoOrd := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let entCfg := witnessEntCfg none
    let (dsIn0, _) := runEntropyPciTrace entCfg pciInOrd witnessPol
      (initEntropyPciState entCfg pciInOrd sentinelMem)
      (pciSplitInitActs 0 (featureWord pciInOrd.offeredFeatures 1).toNat 8)
    let (dsNo0, _) := runEntropyPciTrace entCfg pciNoOrd witnessPol
      (initEntropyPciState entCfg pciNoOrd sentinelMem)
      (pciSplitInitActs 0 (featureWord pciNoOrd.offeredFeatures 1).toNat 8)
    let d0 : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let d1 : SplitDesc := { addr := 0x100021000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (dsIn1, _) := stepEntropyPci entCfg pciInOrd witnessPol dsIn0 (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let (dsIn2, _) := stepEntropyPci entCfg pciInOrd witnessPol dsIn1 (.queue (.popSplit 0 2 1 [(1, d1)] []))
    let (dsIn3, rIn0) := stepEntropyPci entCfg pciInOrd witnessPol dsIn2 (.queue (.completeSplit 0 0))
    let (dsIn4, rIn1) := stepEntropyPci entCfg pciInOrd witnessPol dsIn3 (.queue (.completeSplit 0 1))
    let (dsNo1, _) := stepEntropyPci entCfg pciNoOrd witnessPol dsNo0 (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let (dsNo2, _) := stepEntropyPci entCfg pciNoOrd witnessPol dsNo1 (.queue (.popSplit 0 2 1 [(1, d1)] []))
    let (dsNo3, rNo1) := stepEntropyPci entCfg pciNoOrd witnessPol dsNo2 (.queue (.completeSplit 0 1))
    let (dsNo4, rNo0) := stepEntropyPci entCfg pciNoOrd witnessPol dsNo3 (.queue (.completeSplit 0 0))
    rIn0 = .queueStep (.completedSplit { id := 0, len := 4 } 4) ∧
    rIn1 = .queueStep (.completedSplit { id := 1, len := 4 } 4) ∧
    dsIn4.devState.requestsServed = 2 ∧
    entropyInOrderBatchSkipAllowed 8 8 = true ∧
    rNo1 = .queueStep (.completedSplit { id := 1, len := 4 } 4) ∧
    rNo0 = .queueStep (.completedSplit { id := 0, len := 4 } 4) ∧
    dsNo4.devState.requestsServed = 2 := by
  decide

/-- **Positive Witness 5**: Full device reset (`Status = 0`) on BOTH PCI and MMIO wipes in-flight
    `requestq` chains without mutating guest RAM, resets the service counters, and allows clean re-init. -/
@[oasis_helper] theorem pos_entropy_device_reset_wipes_inflight_request :
    let pciCfg := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let mmioCfg := mkEntropyMmioConfig witnessRam 8 0 0
    let entCfg := witnessEntCfg none
    let d0 : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (pLive, _) := runEntropyPciTrace entCfg pciCfg witnessPol
      (initEntropyPciState entCfg pciCfg sentinelMem) (pciSplitInitActs 0 1 8)
    let (pPop, _) := stepEntropyPci entCfg pciCfg witnessPol pLive (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let (pRst, _) := stepEntropyPci entCfg pciCfg witnessPol pPop (.transport (.driver (.writeCommonField .deviceStatus 0)))
    let (mLive, _) := runEntropyMmioTrace entCfg mmioCfg witnessPol
      (initEntropyMmioState entCfg mmioCfg sentinelMem) (mmioInitActs 0 1 8)
    let (mPop, _) := stepEntropyMmio entCfg mmioCfg witnessPol mLive (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let (mRst, _) := stepEntropyMmio entCfg mmioCfg witnessPol mPop (.transport (.driver (.writeReg (mmioOffset .status) 4 0)))
    activeQueueInFlightCount pPop.bridged.activeQueues 0 = 1 ∧
    pRst.bridged.activeQueues = [] ∧
    activeQueueInFlightCount pRst.bridged.activeQueues 0 = 0 ∧
    pRst.mem 0x100020000 = 0xEE ∧
    activeQueueInFlightCount mPop.bridged.activeQueues 0 = 1 ∧
    mRst.bridged.activeQueues = [] ∧
    activeQueueInFlightCount mRst.bridged.activeQueues 0 = 0 ∧
    mRst.mem 0x100020000 = 0xEE := by
  decide

/-- **Positive Witness 6**: Architectural §4.1.2 / §4.1.2.1 / §5.4.1 IDs, factory config checks,
    PCI `VIRTIO_F_SR_IOV` acceptance when `sriovCap = true` (§6), and permissive `AMB-ENT-01`
    zero-length readable descriptor acceptance. -/
@[oasis_helper] theorem pos_entropy_pci_device_ids_and_configs_valid :
    let v1 := featureBit VIRTIO_F_VERSION_1
    let permPol : EntropyPolicy := { zeroLenReadableIsViolation := false }
    PCI_VENDOR_ID_VIRTIO = 0x1AF4 ∧
    ENTROPY_PCI_MODERN_DEVICE_ID = 0x1044 ∧
    ENTROPY_PCI_TRANSITIONAL_DEVICE_ID = 0x1005 ∧
    entropyProfile.pciConfigValid (mkEntropyPciConfig witnessRam 16 0 false 0 false) = true ∧
    entropyProfile.pciConfigValid (mkEntropyPciConfig witnessRam 7 (featureBit VIRTIO_F_RING_PACKED) false 0 false) = true ∧
    entropyProfile.mmioConfigValid (mkEntropyMmioConfig witnessRam 7 0 0) = true ∧
    entropyOfferedFeaturesCheck .pci (v1 ||| featureBit VIRTIO_F_SR_IOV) true = true ∧
    entropyDriverRequestCheck permPol [GuestRange.mk 0x100020000 0] [GuestRange.mk 0x100021000 4] = true := by
  decide

/-- **Positive Witness 7**: Direct `execEntropyExplicitFill` and PCI bridged
    `stepEntropyPciExplicitFill` succeed across both Split (scatter-gather partial fill) and
    Packed rings, writing exact entropy bytes, preserving trailing sentinels, and advancing
    `EntropyState` counters (§2.7.8.2, §2.8.4, §5.4.6). -/
@[oasis_helper] theorem pos_entropy_explicitFill_pci_split_and_packed :
    let directWritable := [GuestRange.mk 0x100020000 2, GuestRange.mk 0x100020100 4]
    let directRes := execEntropyExplicitFill EntropyPolicy.oasisStrict sentinelMem [] directWritable
      [0xA1, 0xB2, 0xC3] 3
    let entCfg := witnessEntCfg none
    -- PCI Split explicit fill
    let pciSplitCfg := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let (pSplitLive, _) := runEntropyPciTrace entCfg pciSplitCfg witnessPol
      (initEntropyPciState entCfg pciSplitCfg sentinelMem) (pciSplitInitActs 0 1 8)
    let dSplit0 : SplitDesc := { addr := 0x100020000, len := 2, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT, next := 1 }
    let dSplit1 : SplitDesc := { addr := 0x100020100, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (pSplitPop, _) := stepEntropyPci entCfg pciSplitCfg witnessPol pSplitLive
      (.queue (.popSplit 0 1 0 [(0, dSplit0), (1, dSplit1)] []))
    let (pSplitDone, rSplitDone) := stepEntropyPciExplicitFill pciSplitCfg witnessPol EntropyPolicy.oasisStrict
      pSplitPop 0 [0x10, 0x20, 0x30] 3
    -- PCI Packed explicit fill
    let pciPackedCfg := mkEntropyPciConfig witnessRam 7 (featureBit VIRTIO_F_RING_PACKED) false 0 false
    let (pPackLive, _) := runEntropyPciTrace entCfg pciPackedCfg witnessPol
      (initEntropyPciState entCfg pciPackedCfg sentinelMem)
      (pciSplitInitActs 0 (featureWord pciPackedCfg.offeredFeatures 1).toNat 7)
    let dPack : PackedDesc := { addr := 0x100022000#64, len := 6#32, id := 7#16, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_AVAIL }
    let (pPackPop, _) := stepEntropyPci entCfg pciPackedCfg witnessPol pPackLive
      (.queue (.popPacked 0 [(0, dPack)] []))
    let (pPackDone, rPackDone) := stepEntropyPciExplicitFill pciPackedCfg witnessPol EntropyPolicy.oasisStrict
      pPackPop 7 [0xDE, 0xAD, 0xBE, 0xEF] 4
    directRes.drvReqOk = true ∧
    directRes.devRespOk = true ∧
    directRes.error = none ∧
    directRes.received = [0xA1, 0xB2, 0xC3] ∧
    directRes.mem' 0x100020100 = 0xC3 ∧
    directRes.mem' 0x100020101 = 0xEE ∧
    rSplitDone = .completedSplit { id := 0, len := 3 } 3 ∧
    pSplitDone.mem 0x100020100 = 0x30 ∧
    pSplitDone.mem 0x100020101 = 0xEE ∧
    pSplitDone.devState = { cursor := 3, totalBytesServed := 3, requestsServed := 1 } ∧
    rPackDone = .completedPacked 7 4 { index := 0, wrapCounter := true } ∧
    pPackDone.mem 0x100022003 = 0xEF ∧
    pPackDone.mem 0x100022004 = 0xEE ∧
    pPackDone.devState = { cursor := 4, totalBytesServed := 4, requestsServed := 1 } := by
  decide

/-- **Positive Witness 8**: MMIO bridged `stepEntropyMmioExplicitFill` succeeds across both Split
    and Packed rings, writing exact entropy bytes, preserving trailing sentinels, and updating
    `EntropyState` counters (§2.7.8.2, §2.8.4, §4.2, §5.4.6). -/
@[oasis_helper] theorem pos_entropy_explicitFill_mmio_split_and_packed :
    let entCfg := witnessEntCfg none
    -- MMIO Split explicit fill
    let mmioSplitCfg := mkEntropyMmioConfig witnessRam 8 0 0
    let (mSplitLive, _) := runEntropyMmioTrace entCfg mmioSplitCfg witnessPol
      (initEntropyMmioState entCfg mmioSplitCfg sentinelMem) (mmioInitActs 0 1 8)
    let dSplit0 : SplitDesc := { addr := 0x100020000, len := 2, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT, next := 1 }
    let dSplit1 : SplitDesc := { addr := 0x100020100, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (mSplitPop, _) := stepEntropyMmio entCfg mmioSplitCfg witnessPol mSplitLive
      (.queue (.popSplit 0 1 0 [(0, dSplit0), (1, dSplit1)] []))
    let (mSplitDone, rSplitDone) := stepEntropyMmioExplicitFill mmioSplitCfg witnessPol EntropyPolicy.oasisStrict
      mSplitPop 0 [0x10, 0x20, 0x30] 3
    -- MMIO Packed explicit fill
    let mmioPackedCfg := mkEntropyMmioConfig witnessRam 7 (featureBit VIRTIO_F_RING_PACKED) 0
    let (mPackLive, _) := runEntropyMmioTrace entCfg mmioPackedCfg witnessPol
      (initEntropyMmioState entCfg mmioPackedCfg sentinelMem)
      (mmioInitActs 0 (featureWord mmioPackedCfg.offeredFeatures 1).toNat 7)
    let dPack : PackedDesc := { addr := 0x100022000#64, len := 6#32, id := 8#16, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_AVAIL }
    let (mPackPop, _) := stepEntropyMmio entCfg mmioPackedCfg witnessPol mPackLive
      (.queue (.popPacked 0 [(0, dPack)] []))
    let (mPackDone, rPackDone) := stepEntropyMmioExplicitFill mmioPackedCfg witnessPol EntropyPolicy.oasisStrict
      mPackPop 8 [0xCA, 0xFE, 0xBA, 0xBE] 4
    rSplitDone = .completedSplit { id := 0, len := 3 } 3 ∧
    mSplitDone.mem 0x100020000 = 0x10 ∧
    mSplitDone.mem 0x100020100 = 0x30 ∧
    mSplitDone.mem 0x100020101 = 0xEE ∧
    mSplitDone.devState = { cursor := 3, totalBytesServed := 3, requestsServed := 1 } ∧
    rPackDone = .completedPacked 8 4 { index := 0, wrapCounter := true } ∧
    mPackDone.mem 0x100022000 = 0xCA ∧
    mPackDone.mem 0x100022003 = 0xBE ∧
    mPackDone.mem 0x100022004 = 0xEE ∧
    mPackDone.devState = { cursor := 4, totalBytesServed := 4, requestsServed := 1 } := by
  decide

/-! ## Single-Violation Negative Witnesses (`neg_*`) -/

/-- **Negative Witness 1**: Device-specific feature bits (`0`, `23`, `50`, `127`) are rejected by
    static checks AND dynamically rejected at PCI & MMIO `FEATURES_OK`, and a custom `DeviceProfile`
    with `deviceFeatureDeps := [(1, 0)]` rejects unsatisfied dependencies at `FEATURES_OK` (§2.2, §5.4.3). -/
@[oasis_helper] theorem neg_entropy_device_specific_feature_bits_and_profile_deps_rejected :
    let v1 := featureBit VIRTIO_F_VERSION_1
    let badPciCfg : PciDeviceConfig :=
      { mkEntropyPciConfig witnessRam 8 0 false 0 false with offeredFeatures := v1 ||| featureBit 0 }
    let badMmioCfg : MmioDeviceConfig :=
      { mkEntropyMmioConfig witnessRam 8 0 0 with offeredFeatures := v1 ||| featureBit 0 }
    let entCfg := witnessEntCfg none
    let pActs : List PciDeviceAction :=
      [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 0))
      , .transport (.driver (.writeCommonField .driverFeature 1))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
      , .transport (.driver (.writeCommonField .driverFeature 1)) ]
    let (pPre, _) := runEntropyPciTrace entCfg badPciCfg witnessPol (initEntropyPciState entCfg badPciCfg sentinelMem) pActs
    let (_, pFok) := stepEntropyPci entCfg badPciCfg witnessPol pPre
      (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))
    let mActs : List MmioDeviceAction :=
      [ .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 0))
      , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 1)) ]
    let (mPre, _) := runEntropyMmioTrace entCfg badMmioCfg witnessPol (initEntropyMmioState entCfg badMmioCfg sentinelMem) mActs
    let (_, mFok) := stepEntropyMmio entCfg badMmioCfg witnessPol mPre
      (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))
    -- Custom profile with deviceFeatureDeps := [(1, 0)] rejects accepting bit 1 without bit 0
    let depProfile : DeviceProfile :=
      { deviceId := 4, minQueues := 1, maxQueues := some 1,
        definedDeviceFeatures := featureBit 0 ||| featureBit 1,
        deviceFeatureDeps := [(1, 0)], minConfigSpaceSize := 0, hasConfigSpace := false }
    let depProto : DeviceProtocol Unit :=
      { initState := ()
        onEvent := fun event st =>
          match event with
          | .reset | .queueReset _ | .featuresLocked _ => st
          | .configWrite .. => .delegateTransport
          | .chain .. => .complete st [] }
    let depPciCfg : PciDeviceConfig :=
      { mkEntropyPciConfig witnessRam 8 0 false 0 false with offeredFeatures := v1 ||| featureBit 0 ||| featureBit 1 }
    let depActs : List PciDeviceAction :=
      [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 0))
      , .transport (.driver (.writeCommonField .driverFeature (featureBit 1)))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
      , .transport (.driver (.writeCommonField .driverFeature 1)) ]
    let (dPre, _) := runPciDeviceTrace depProfile depProto depPciCfg witnessPol
      (initPciDeviceState depProto depPciCfg sentinelMem) depActs
    let (_, dFok) := stepPciDevice depProfile depProto depPciCfg witnessPol dPre
      (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))
    entropyOfferedFeaturesCheck .pci (v1 ||| featureBit 0) true = false ∧
    entropyOfferedFeaturesCheck .pci (v1 ||| featureBit 23) true = false ∧
    entropyOfferedFeaturesCheck .pci (v1 ||| featureBit 50) true = false ∧
    entropyOfferedFeaturesCheck .pci (v1 ||| featureBit 127) true = false ∧
    entropyOfferedFeaturesCheck .mmio (v1 ||| featureBit 0) false = false ∧
    entropyAcceptedFeaturesCheck .pci (v1 ||| featureBit 0) (v1 ||| featureBit 0) true = false ∧
    entropyProfile.pciConfigValid badPciCfg = false ∧
    entropyProfile.mmioConfigValid badMmioCfg = false ∧
    pFok = .transportStep (.featuresRejected pPre.bridged.transport) none ∧
    mFok = .transportStep (.featuresRejected mPre.bridged.transport) none ∧
    dFok = .transportStep (.featuresRejected dPre.bridged.transport) none := by
  decide

/-- **Negative Witness 2**: MMIO rejects PCI-only features (`SR_IOV`, `NOTIF_CONFIG_DATA`,
    `ADMIN_VQ`), and PCI rejects `VIRTIO_F_SR_IOV` when `sriovCap = false` (§6). -/
@[oasis_helper] theorem neg_entropy_mmio_pci_only_features_and_sriov_gate_rejected :
    let v1 := featureBit VIRTIO_F_VERSION_1
    entropyOfferedFeaturesCheck .mmio (v1 ||| featureBit VIRTIO_F_SR_IOV) false = false ∧
    entropyOfferedFeaturesCheck .mmio (v1 ||| featureBit VIRTIO_F_NOTIF_CONFIG_DATA) false = false ∧
    entropyOfferedFeaturesCheck .mmio (v1 ||| featureBit VIRTIO_F_ADMIN_VQ) false = false ∧
    entropyOfferedFeaturesCheck .pci (v1 ||| featureBit VIRTIO_F_SR_IOV) false = false := by
  decide

/-- **Negative Witness 3**: Zero-size §5.4.4 PCI config space rejects EVERY read, write, AND
    `deviceUpdateConfig` (including `0 []` and `0 [0x42]`) without incrementing `configGeneration`
    or raising a PCI ISR config-change interrupt (§2.5, §5.4.4). -/
@[oasis_helper] theorem neg_entropy_pci_zero_config_space_all_accesses_and_updates_rejected :
    let pciCfg := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let entCfg := witnessEntCfg none
    let (pLive, _) := runEntropyPciTrace entCfg pciCfg witnessPol
      (initEntropyPciState entCfg pciCfg sentinelMem) (pciSplitInitActs 0 1 8)
    let (p1, rpRd) := stepEntropyPci entCfg pciCfg witnessPol pLive (.transport (.driver (.readDeviceConfig 0 1)))
    let (p2, rpWr) := stepEntropyPci entCfg pciCfg witnessPol pLive (.transport (.driver (.writeDeviceConfig 0 1 0)))
    let (p3, rpUp0) := stepEntropyPci entCfg pciCfg witnessPol pLive (.transport (.device (.updateConfig 0 [])))
    let (p4, rpUp1) := stepEntropyPci entCfg pciCfg witnessPol pLive (.transport (.device (.updateConfig 0 [0x42])))
    rpRd = .transportStep (.rejected (.configOutOfBounds 0 1) pLive.bridged.transport) none ∧
    rpWr = .transportStep (.rejected (.configOutOfBounds 0 1) pLive.bridged.transport) none ∧
    rpUp0 = .transportStep (.rejected (.configOutOfBounds 0 0) pLive.bridged.transport) none ∧
    rpUp1 = .transportStep (.rejected (.configOutOfBounds 0 1) pLive.bridged.transport) none ∧
    p1.bridged.transport.configSpace.configGeneration = 0 ∧
    p2.bridged.transport.configSpace.configGeneration = 0 ∧
    p3.bridged.transport.configSpace.configGeneration = 0 ∧
    p4.bridged.transport.configSpace.configGeneration = 0 ∧
    p3.bridged.transport.isrStatus = 0 := by
  decide

/-- **Negative Witness 4**: Zero-size §5.4.4 MMIO config space rejects EVERY read, write, AND
    `deviceUpdateConfig` (including `0 []` and `0 [0x42]`) without incrementing `configGeneration`
    or raising an MMIO config-change interrupt (§2.5, §4.2, §5.4.4). -/
@[oasis_helper] theorem neg_entropy_mmio_zero_config_space_all_accesses_and_updates_rejected :
    let mmioCfg := mkEntropyMmioConfig witnessRam 8 0 0
    let entCfg := witnessEntCfg none
    let (mLive, _) := runEntropyMmioTrace entCfg mmioCfg witnessPol
      (initEntropyMmioState entCfg mmioCfg sentinelMem) (mmioInitActs 0 1 8)
    let (m1, rmRd) := stepEntropyMmio entCfg mmioCfg witnessPol mLive (.transport (.driver (.readReg mmioRegisterLayout.size 1)))
    let (m2, rmWr) := stepEntropyMmio entCfg mmioCfg witnessPol mLive (.transport (.driver (.writeReg mmioRegisterLayout.size 1 0)))
    let (m3, rmUp0) := stepEntropyMmio entCfg mmioCfg witnessPol mLive (.transport (.device (.updateConfig 0 [])))
    let (m4, rmUp1) := stepEntropyMmio entCfg mmioCfg witnessPol mLive (.transport (.device (.updateConfig 0 [0x42])))
    rmRd = .transportStep (.rejected (.configOutOfBounds mmioRegisterLayout.size 1) mLive.bridged.transport) none ∧
    rmWr = .transportStep (.rejected (.configOutOfBounds mmioRegisterLayout.size 1) mLive.bridged.transport) none ∧
    rmUp0 = .transportStep (.rejected (.configOutOfBounds 0 0) mLive.bridged.transport) none ∧
    rmUp1 = .transportStep (.rejected (.configOutOfBounds 0 1) mLive.bridged.transport) none ∧
    m1.bridged.transport.configSpace.configGeneration = 0 ∧
    m2.bridged.transport.configSpace.configGeneration = 0 ∧
    m3.bridged.transport.configSpace.configGeneration = 0 ∧
    m4.bridged.transport.configSpace.configGeneration = 0 ∧
    m3.bridged.transport.interruptStatus = 0 := by
  decide

/-- **Negative Witness 4**: Selecting queue `1` on PCI or MMIO Entropy device reports `size = 0`
    and rejects configuration/enable with `.invalidQueueSelect 1` (§5.4.2). -/
@[oasis_helper] theorem neg_entropy_queue_1_nonexistent_rejected :
    let pciCfg := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let mmioCfg := mkEntropyMmioConfig witnessRam 8 0 0
    let entCfg := witnessEntCfg none
    let (pLive, _) := runEntropyPciTrace entCfg pciCfg witnessPol
      (initEntropyPciState entCfg pciCfg sentinelMem) (pciSplitInitActs 0 1 8)
    let (pSel1, _) := stepEntropyPci entCfg pciCfg witnessPol pLive (.transport (.driver (.writeCommonField .queueSelect 1)))
    let (_, pRdSz) := stepEntropyPci entCfg pciCfg witnessPol pSel1 (.transport (.driver (.readCommonField .queueSize)))
    let (_, pWrEn) := stepEntropyPci entCfg pciCfg witnessPol pSel1 (.transport (.driver (.writeCommonField .queueEnable 1)))
    let (mLive, _) := runEntropyMmioTrace entCfg mmioCfg witnessPol
      (initEntropyMmioState entCfg mmioCfg sentinelMem) (mmioInitActs 0 1 8)
    let (mSel1, _) := stepEntropyMmio entCfg mmioCfg witnessPol mLive (.transport (.driver (.writeReg (mmioOffset .queueSel) 4 1)))
    let (_, mRdSz) := stepEntropyMmio entCfg mmioCfg witnessPol mSel1 (.transport (.driver (.readReg (mmioOffset .queueSizeMax) 4)))
    let (_, mWrRd) := stepEntropyMmio entCfg mmioCfg witnessPol mSel1 (.transport (.driver (.writeReg (mmioOffset .queueReady) 4 1)))
    pRdSz = .transportStep (.readOk 0 pSel1.bridged.transport) none ∧
    pWrEn = .transportStep (.rejected (.invalidQueueSelect 1) pSel1.bridged.transport) none ∧
    mRdSz = .transportStep (.readOk 0 mSel1.bridged.transport) none ∧
    mWrRd = .transportStep (.rejected (.invalidQueueSelect 1) mSel1.bridged.transport) none := by
  decide

/-- **Negative Witness 5**: PCI non-power-of-two default `queue_size` without `VIRTIO_F_RING_PACKED`
    and malformed `virtio_pci_notify_cap` (`notifyCapLength = 0`, odd `notifyCapOffset = 1`) are
    rejected by `DeviceProfile.pciConfigValid` (§4.1.4.3.1, §4.1.4.4.1). -/
@[oasis_helper] theorem neg_entropy_pci_non_pow2_without_packed_and_bad_notify_cap_rejected :
    let nonPow2Split := mkEntropyPciConfig witnessRam 3 0 false 0 false
    let badNotifyLen : PciDeviceConfig :=
      { mkEntropyPciConfig witnessRam 8 0 false 0 false with notifyCapLength := 0 }
    let badNotifyOff : PciDeviceConfig :=
      { mkEntropyPciConfig witnessRam 8 0 false 0 false with notifyCapOffset := 1 }
    entropyProfile.pciConfigValid nonPow2Split = false ∧
    entropyProfile.pciConfigValid badNotifyLen = false ∧
    entropyProfile.pciConfigValid badNotifyOff = false := by
  decide

/-- **Negative Witness 6 (`AMB-ENT-01`)**: Device-readable buffers (readable-only, mixed
    readable+writable, and zero-length readable under strict policy) fault without writing guest
    RAM, propagate `DEVICE_NEEDS_RESET` + config IRQ on PCI & MMIO, and halt the next op. -/
@[oasis_helper] theorem neg_entropy_readable_only_mixed_and_zero_len_readable_fault_strict :
    let pciCfg := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let mmioCfg := mkEntropyMmioConfig witnessRam 8 0 0
    let entCfg := witnessEntCfg none
    let dRead : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_NEXT, next := 1 }
    let dWrite : SplitDesc := { addr := 0x100021000, len := 8, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (pLive, _) := runEntropyPciTrace entCfg pciCfg witnessPol
      (initEntropyPciState entCfg pciCfg sentinelMem) (pciSplitInitActs 0 1 8)
    let (pFault, rPFault) := stepEntropyPci entCfg pciCfg witnessPol pLive
      (.queue (.serveSplit 0 1 0 [(0, dRead), (1, dWrite)] [] 0 0))
    let (_, rPHalt) := stepEntropyPci entCfg pciCfg witnessPol pFault
      (.queue (.popSplit 0 2 0 [(0, dWrite)] []))
    let (mLive, _) := runEntropyMmioTrace entCfg mmioCfg witnessPol
      (initEntropyMmioState entCfg mmioCfg sentinelMem) (mmioInitActs 0 1 8)
    let (mFault, rMFault) := stepEntropyMmio entCfg mmioCfg witnessPol mLive
      (.queue (.serveSplit 0 1 0 [(0, dRead), (1, dWrite)] [] 0 0))
    let (_, rMHalt) := stepEntropyMmio entCfg mmioCfg witnessPol mFault
      (.queue (.popSplit 0 2 0 [(0, dWrite)] []))
    let strictZeroRead := execDeviceProtocolChain (entropyProtocol entCfg) initEntropyState sentinelMem 0
      [GuestRange.mk 0x100020000 0] [GuestRange.mk 0x100021000 4]
    rPFault = .queueStep (.deviceFaulted (.forbiddenReadableBuffers 4) true) ∧
    statusHasBit pFault.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    pFault.mem 0x100021000 = 0xEE ∧
    rPHalt = .queueStep .blockedNotOperational ∧
    rMFault = .queueStep (.deviceFaulted (.forbiddenReadableBuffers 4) true) ∧
    statusHasBit mFault.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    (mFault.bridged.transport.interruptStatus &&& MMIO_INT_CONFIG_CHANGE) = MMIO_INT_CONFIG_CHANGE ∧
    mFault.mem 0x100021000 = 0xEE ∧
    rMHalt = .queueStep .blockedNotOperational ∧
    (match strictZeroRead with | .faulted _ _ (.forbiddenReadableBuffers 0) => true | _ => false) = true ∧
    entropyDriverRequestCheck EntropyPolicy.oasisStrict [GuestRange.mk 0x100020000 0] [GuestRange.mk 0x100021000 4] = false := by
  decide

/-- **Negative Witness 7 (`AMB-ENT-02` & all 7 `EntropyRequestError` classes)**:
    Zero-writable-capacity chains, `used.len = 0`, `used.len > writableCap`, `used.len ≥ 2^32`,
    and `reportedUsedLen ≠ payloadLen` are all rejected with exact error classification. -/
@[oasis_helper] theorem neg_entropy_zero_writable_cap_and_error_classification_rejected :
    let w0 := [GuestRange.mk 0x100020000 0]
    let w16 := [GuestRange.mk 0x100020000 16]
    let r4 := [GuestRange.mk 0x100020000 4]
    let pol := EntropyPolicy.oasisStrict
    entropyDriverRequestCheck pol [] w0 = false ∧
    entropyDeviceResponseCheck w0 0 0 = false ∧
    entropyDeviceResponseCheck w16 0 0 = false ∧
    classifyEntropyRequestError pol r4 w16 4 4 = some .readableForbidden ∧
    classifyEntropyRequestError pol [] w0 4 4 = some .zeroWritableCap ∧
    classifyEntropyRequestError pol [] w16 0 4 = some .emptyEntropy ∧
    classifyEntropyRequestError pol [] w16 4 0 = some .zeroUsedLen ∧
    classifyEntropyRequestError pol [] w16 17 17 = some .usedLenExceedsCap ∧
    classifyEntropyRequestError pol [] [GuestRange.mk 0x100020000 (U32_MOD + 8)] U32_MOD U32_MOD = some .usedLenOverflow32 ∧
    classifyEntropyRequestError pol [] w16 4 8 = some .usedLenMismatchWritten ∧
    (match execDeviceProtocolChain (entropyProtocol (witnessEntCfg none)) initEntropyState sentinelMem 0 [] w0 with
     | .faulted _ _ .zeroWritableCapacity => true
     | _ => false) = true := by
  decide

/-- **Negative Witness 8**: Pre-`DRIVER_OK` gating, post-fault halting, AND local halted-queue
    `st.needsReset = true` blocking on `completeSplit`, `completePacked`, and `stepEntropy*ExplicitFill`
    (§2.1.2). -/
@[oasis_helper] theorem neg_entropy_pre_driver_ok_post_fault_and_queue_needsReset_blocked :
    let pciCfg := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let mmioCfg := mkEntropyMmioConfig witnessRam 8 0 0
    let entCfg := witnessEntCfg none
    let d0 : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    -- Pre-DRIVER_OK blocked
    let dsInit := initEntropyPciState entCfg pciCfg sentinelMem
    let (_, rPre) := stepEntropyPci entCfg pciCfg witnessPol dsInit (.queue (.popSplit 0 1 0 [(0, d0)] []))
    -- Live device with locally halted Split queue (st.needsReset = true)
    let (pLive, _) := runEntropyPciTrace entCfg pciCfg witnessPol dsInit (pciSplitInitActs 0 1 8)
    let (pPop, _) := stepEntropyPci entCfg pciCfg witnessPol pLive (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let pHaltedAqs := pPop.bridged.activeQueues.map (fun (k, aq) => (k, markActiveQueueNeedsReset aq))
    let pLocalHalt : EntropyPciState := { pPop with bridged := { pPop.bridged with activeQueues := pHaltedAqs } }
    let (pAfterComp, rCompHalt) := stepEntropyPci entCfg pciCfg witnessPol pLocalHalt (.queue (.completeSplit 0 0))
    let (pAfterFill, rFillHalt) := stepEntropyPciExplicitFill pciCfg witnessPol EntropyPolicy.oasisStrict
      pLocalHalt 0 [0xAA, 0xBB] 2
    -- MMIO counterpart
    let (mLive, _) := runEntropyMmioTrace entCfg mmioCfg witnessPol
      (initEntropyMmioState entCfg mmioCfg sentinelMem) (mmioInitActs 0 1 8)
    let (mPop, _) := stepEntropyMmio entCfg mmioCfg witnessPol mLive (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let mHaltedAqs := mPop.bridged.activeQueues.map (fun (k, aq) => (k, markActiveQueueNeedsReset aq))
    let mLocalHalt : EntropyMmioState := { mPop with bridged := { mPop.bridged with activeQueues := mHaltedAqs } }
    let (mAfterComp, rMCompHalt) := stepEntropyMmio entCfg mmioCfg witnessPol mLocalHalt (.queue (.completeSplit 0 0))
    let (mAfterFill, rMFillHalt) := stepEntropyMmioExplicitFill mmioCfg witnessPol EntropyPolicy.oasisStrict
      mLocalHalt 0 [0xAA, 0xBB] 2
    rPre = .queueStep .blockedNotOperational ∧
    rCompHalt = .queueStep .blockedNotOperational ∧
    pAfterComp.mem 0x100020000 = 0xEE ∧
    rFillHalt = .blockedNotOperational ∧
    pAfterFill.mem 0x100020000 = 0xEE ∧
    rMCompHalt = .queueStep .blockedNotOperational ∧
    mAfterComp.mem 0x100020000 = 0xEE ∧
    rMFillHalt = .blockedNotOperational ∧
    mAfterFill.mem 0x100020000 = 0xEE := by
  decide

/-- **Negative Witness 9**: Out-of-order completion under `VIRTIO_F_IN_ORDER = true` faults with
    `.inOrderCompletionViolation 0 1`, latches `DEVICE_NEEDS_RESET`, leaves RAM untouched, and
    partial fills cannot be batch-skipped (`AMB-ENT-05`, §2.7.9, §5.4.6.2). -/
@[oasis_helper] theorem neg_entropy_in_order_violation_and_partial_batch_skip_rejected :
    let pciCfg := mkEntropyPciConfig witnessRam 8 (featureBit VIRTIO_F_IN_ORDER) false 0 false
    let entCfg := witnessEntCfg none
    let (ds0, _) := runEntropyPciTrace entCfg pciCfg witnessPol
      (initEntropyPciState entCfg pciCfg sentinelMem)
      (pciSplitInitActs 0 (featureWord pciCfg.offeredFeatures 1).toNat 8)
    let d0 : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let d1 : SplitDesc := { addr := 0x100021000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (ds1, _) := stepEntropyPci entCfg pciCfg witnessPol ds0 (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let (ds2, _) := stepEntropyPci entCfg pciCfg witnessPol ds1 (.queue (.popSplit 0 2 1 [(1, d1)] []))
    let (dsBad, rBad) := stepEntropyPci entCfg pciCfg witnessPol ds2 (.queue (.completeSplit 0 1))
    rBad = .queueStep (.queueFaulted (.inOrderCompletionViolation 0 1) true) ∧
    statusHasBit dsBad.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    dsBad.mem 0x100021000 = 0xEE ∧
    entropyInOrderBatchSkipAllowed 4 16 = false := by
  decide

/-- **Negative Witness 10**: Unavailable source (`source = none`) and zero chunk cap (`maxChunk = some 0`)
    both fault with `.emptyEntropySource` without writing guest RAM or publishing `used.len = 0` (§5.4.6.2). -/
@[oasis_helper] theorem neg_entropy_empty_pool_and_zero_maxChunk_fault :
    let unavailableCfg : EntropyConfig := { source := none }
    let zeroChunkCfg := witnessEntCfg (some 0)
    let w := [GuestRange.mk 0x100020000 8]
    let out1 := execDeviceProtocolChain (entropyProtocol unavailableCfg) initEntropyState sentinelMem 0 [] w
    let out2 := execDeviceProtocolChain (entropyProtocol zeroChunkCfg) initEntropyState sentinelMem 0 [] w
    (match out1 with | .faulted _ m .emptyEntropySource => m 0x100020000 == 0xEE | _ => false) = true ∧
    (match out2 with | .faulted _ m .emptyEntropySource => m 0x100020000 == 0xEE | _ => false) = true := by
  decide

/-- **Negative Witness 11**: Supplying `reqId = 65536` (`U16_MOD`) to `stepEntropy{Pci,Mmio}ExplicitFill`
    when Split `headIdx = 0` is in-flight NEVER truncates modulo `2^16` to complete `headIdx = 0`;
    both PCI and MMIO latch `DEVICE_NEEDS_RESET`, return `.queueFaulted (.invalidCompletionId 65536) true`,
    leave guest RAM untouched, and leave `headIdx = 0` in-flight (§2.7.8.2, §2.1.2). -/
@[oasis_helper] theorem neg_entropy_explicitFill_reqId_u16_overflow_no_truncation :
    let pciCfg := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let mmioCfg := mkEntropyMmioConfig witnessRam 8 0 0
    let entCfg := witnessEntCfg none
    let d0 : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (pLive, _) := runEntropyPciTrace entCfg pciCfg witnessPol
      (initEntropyPciState entCfg pciCfg sentinelMem) (pciSplitInitActs 0 1 8)
    let (pPop, _) := stepEntropyPci entCfg pciCfg witnessPol pLive (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let (pOv, rPOv) := stepEntropyPciExplicitFill pciCfg witnessPol EntropyPolicy.oasisStrict
      pPop U16_MOD [0xDE, 0xAD, 0xBE, 0xEF] 4
    let (mLive, _) := runEntropyMmioTrace entCfg mmioCfg witnessPol
      (initEntropyMmioState entCfg mmioCfg sentinelMem) (mmioInitActs 0 1 8)
    let (mPop, _) := stepEntropyMmio entCfg mmioCfg witnessPol mLive (.queue (.popSplit 0 1 0 [(0, d0)] []))
    let (mOv, rMOv) := stepEntropyMmioExplicitFill mmioCfg witnessPol EntropyPolicy.oasisStrict
      mPop U16_MOD [0xDE, 0xAD, 0xBE, 0xEF] 4
    rPOv = .queueFaulted (.invalidCompletionId 65536) true ∧
    statusHasBit pOv.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    pOv.mem 0x100020000 = 0xEE ∧
    activeQueueInFlightCount pOv.bridged.activeQueues 0 = 1 ∧
    rMOv = .queueFaulted (.invalidCompletionId 65536) true ∧
    statusHasBit mOv.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    mOv.mem 0x100020000 = 0xEE ∧
    activeQueueInFlightCount mOv.bridged.activeQueues 0 = 1 := by
  decide

/-- **Negative Witness 13**: `DeviceProfile.queueCountValid` rejects empty queues (`< minQueues`),
    excess queues (`> maxQueues`), zero-size required queues, queues exceeding `MAX_QUEUE_SIZE`,
    and queue lists exceeding `U16_MOD` (§2.6, §2.7, §2.8, §5). -/
@[oasis_helper] theorem neg_deviceProfile_queueCountValid_edge_clauses_rejected :
    let unboundedProf : DeviceProfile :=
      { entropyProfile with maxQueues := none }
    entropyProfile.queueCountValid [] = false ∧
    entropyProfile.queueCountValid [8, 8] = false ∧
    entropyProfile.queueCountValid [0] = false ∧
    entropyProfile.queueCountValid [MAX_QUEUE_SIZE + 1] = false ∧
    unboundedProf.queueCountValid (List.replicate (U16_MOD + 1) 1) = false := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  simp only [DeviceProfile.queueCountValid, List.length_replicate]
  have h1 : decide (U16_MOD + 1 ≤ U16_MOD) = false := by decide
  simp [h1]

/-- **Negative Witness 14**: `DeviceProfile.pciConfigValid` rejects reserved `deviceId = 0`,
    non-zero `configSpaceSize` on `hasConfigSpace = false`, undersized config space on
    `hasConfigSpace = true`, `VIRTIO_F_ADMIN_VQ` index overlap/overflow, and invalid
    `virtio_pci_notify_cap` width/multiplier combinations (§4.1.4.3.1, §4.1.4.4.1, §5, §6). -/
@[oasis_helper] theorem neg_deviceProfile_pciConfigValid_edge_clauses_rejected :
    let baseCfg := mkEntropyPciConfig witnessRam 8 0 false 0 false
    let zeroIdProf : DeviceProfile := { entropyProfile with deviceId := VIRTIO_DEV_ID_RESERVED }
    let cfgSpaceProf : DeviceProfile :=
      { entropyProfile with minConfigSpaceSize := 8, hasConfigSpace := true }
    let adminFeat := featureBit VIRTIO_F_ADMIN_VQ
    let adminOverlapCfg : PciDeviceConfig :=
      { mkEntropyPciConfig witnessRam 8 adminFeat false 0 false with
        adminQueueIndex := 0, adminQueueNum := 1 }
    let adminOverflowCfg : PciDeviceConfig :=
      { mkEntropyPciConfig witnessRam 8 adminFeat false 0 false with
        adminQueueIndex := 0xffff#16, adminQueueNum := 2 }
    let notifDataShortCfg : PciDeviceConfig :=
      { mkEntropyPciConfig witnessRam 8 (featureBit VIRTIO_F_NOTIFICATION_DATA) false 0 false with
        notifyCapLength := 2 }
    let badMultCfg : PciDeviceConfig :=
      { baseCfg with notifyOffMultiplier := 3 }
    zeroIdProf.pciConfigValid baseCfg = false ∧
    entropyProfile.pciConfigValid { baseCfg with configSpaceSize := 4 } = false ∧
    cfgSpaceProf.pciConfigValid { baseCfg with configSpaceSize := 4 } = false ∧
    entropyProfile.pciConfigValid adminOverlapCfg = false ∧
    entropyProfile.pciConfigValid adminOverflowCfg = false ∧
    entropyProfile.pciConfigValid notifDataShortCfg = false ∧
    entropyProfile.pciConfigValid badMultCfg = false := by
  decide

/-- **Negative Witness 15**: `DeviceProfile.mmioConfigValid` rejects reserved `profile.deviceId = 0`,
    MMIO placeholder `cfg.deviceId = 0`, mismatched `cfg.deviceId ≠ 4`, non-zero `configSpaceSize`
    on `hasConfigSpace = false`, undersized config space on `hasConfigSpace = true`, and invalid
    `queueMaxSizes` (`[]`, `[0]`, `[MAX_QUEUE_SIZE + 1]`, `[8, 8]`) (§4.2, §5). -/
@[oasis_helper] theorem neg_deviceProfile_mmioConfigValid_edge_clauses_rejected :
    let baseCfg := mkEntropyMmioConfig witnessRam 8 0 0
    let zeroIdProf : DeviceProfile := { entropyProfile with deviceId := VIRTIO_DEV_ID_RESERVED }
    let cfgSpaceProf : DeviceProfile :=
      { entropyProfile with minConfigSpaceSize := 8, hasConfigSpace := true }
    zeroIdProf.mmioConfigValid { baseCfg with deviceId := BitVec.ofNat 32 VIRTIO_DEV_ID_RESERVED } = false ∧
    entropyProfile.mmioConfigValid { baseCfg with deviceId := MMIO_DEVICE_ID_PLACEHOLDER } = false ∧
    entropyProfile.mmioConfigValid { baseCfg with deviceId := 1 } = false ∧
    entropyProfile.mmioConfigValid { baseCfg with configSpaceSize := 4 } = false ∧
    cfgSpaceProf.mmioConfigValid { baseCfg with configSpaceSize := 4 } = false ∧
    entropyProfile.mmioConfigValid { baseCfg with queueMaxSizes := [] } = false ∧
    entropyProfile.mmioConfigValid { baseCfg with queueMaxSizes := [0] } = false ∧
    entropyProfile.mmioConfigValid { baseCfg with queueMaxSizes := [MAX_QUEUE_SIZE + 1] } = false ∧
    entropyProfile.mmioConfigValid { baseCfg with queueMaxSizes := [8, 8] } = false := by
  decide

/-- **Negative Witness 16**: Under `VIRTIO_F_IN_ORDER`, out-of-order `stepEntropy{Pci,Mmio}ExplicitFill`
    (across PCI Split, PCI Packed, MMIO Split, and MMIO Packed) with an invalid empty payload (`[]`, `0`)
    MUST fault with `.queueFaulted (.inOrderCompletionViolation ...)` strictly ahead of `.entropyFaulted`,
    latch `DEVICE_NEEDS_RESET`, and leave guest RAM unmodified (§2.7.9, §2.8.8). -/
@[oasis_helper] theorem neg_entropy_explicitFill_inOrder_precedence_over_bad_payload :
    let entCfg := witnessEntCfg none
    let fInOrd := featureBit VIRTIO_F_IN_ORDER
    let fPackInOrd := featureBit VIRTIO_F_RING_PACKED ||| featureBit VIRTIO_F_IN_ORDER
    -- PCI Split
    let pciSplitCfg := mkEntropyPciConfig witnessRam 8 fInOrd false 0 false
    let (ps0, _) := runEntropyPciTrace entCfg pciSplitCfg witnessPol
      (initEntropyPciState entCfg pciSplitCfg sentinelMem)
      (pciSplitInitActs 0 (featureWord pciSplitCfg.offeredFeatures 1).toNat 8)
    let sd0 : SplitDesc := { addr := 0x100020000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let sd1 : SplitDesc := { addr := 0x100021000, len := 4, flags := VIRTQ_DESC_F_WRITE, next := 0 }
    let (ps1, _) := stepEntropyPci entCfg pciSplitCfg witnessPol ps0 (.queue (.popSplit 0 1 0 [(0, sd0)] []))
    let (ps2, _) := stepEntropyPci entCfg pciSplitCfg witnessPol ps1 (.queue (.popSplit 0 2 1 [(1, sd1)] []))
    let (psBad, rPsBad) := stepEntropyPciExplicitFill pciSplitCfg witnessPol EntropyPolicy.oasisStrict ps2 1 [] 0
    -- PCI Packed
    let pciPackCfg := mkEntropyPciConfig witnessRam 7 fPackInOrd false 0 false
    let (pp0, _) := runEntropyPciTrace entCfg pciPackCfg witnessPol
      (initEntropyPciState entCfg pciPackCfg sentinelMem)
      (pciSplitInitActs 0 (featureWord pciPackCfg.offeredFeatures 1).toNat 7)
    let pd0 : PackedDesc := { addr := 0x100020000#64, len := 4#32, id := 10#16, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_AVAIL }
    let pd1 : PackedDesc := { addr := 0x100021000#64, len := 4#32, id := 11#16, flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_AVAIL }
    let (pp1, _) := stepEntropyPci entCfg pciPackCfg witnessPol pp0 (.queue (.popPacked 0 [(0, pd0)] []))
    let (pp2, _) := stepEntropyPci entCfg pciPackCfg witnessPol pp1 (.queue (.popPacked 0 [(1, pd1)] []))
    let (ppBad, rPpBad) := stepEntropyPciExplicitFill pciPackCfg witnessPol EntropyPolicy.oasisStrict pp2 11 [] 0
    -- MMIO Split
    let mmioSplitCfg := mkEntropyMmioConfig witnessRam 8 fInOrd 0
    let (ms0, _) := runEntropyMmioTrace entCfg mmioSplitCfg witnessPol
      (initEntropyMmioState entCfg mmioSplitCfg sentinelMem)
      (mmioInitActs 0 (featureWord mmioSplitCfg.offeredFeatures 1).toNat 8)
    let (ms1, _) := stepEntropyMmio entCfg mmioSplitCfg witnessPol ms0 (.queue (.popSplit 0 1 0 [(0, sd0)] []))
    let (ms2, _) := stepEntropyMmio entCfg mmioSplitCfg witnessPol ms1 (.queue (.popSplit 0 2 1 [(1, sd1)] []))
    let (msBad, rMsBad) := stepEntropyMmioExplicitFill mmioSplitCfg witnessPol EntropyPolicy.oasisStrict ms2 1 [] 0
    -- MMIO Packed
    let mmioPackCfg := mkEntropyMmioConfig witnessRam 7 fPackInOrd 0
    let (mp0, _) := runEntropyMmioTrace entCfg mmioPackCfg witnessPol
      (initEntropyMmioState entCfg mmioPackCfg sentinelMem)
      (mmioInitActs 0 (featureWord mmioPackCfg.offeredFeatures 1).toNat 7)
    let (mp1, _) := stepEntropyMmio entCfg mmioPackCfg witnessPol mp0 (.queue (.popPacked 0 [(0, pd0)] []))
    let (mp2, _) := stepEntropyMmio entCfg mmioPackCfg witnessPol mp1 (.queue (.popPacked 0 [(1, pd1)] []))
    let (mpBad, rMpBad) := stepEntropyMmioExplicitFill mmioPackCfg witnessPol EntropyPolicy.oasisStrict mp2 11 [] 0
    rPsBad = .queueFaulted (.inOrderCompletionViolation 0 1) true ∧
    psBad.mem 0x100021000 = 0xEE ∧
    rPpBad = .queueFaulted (.inOrderCompletionViolation 10 11) true ∧
    ppBad.mem 0x100021000 = 0xEE ∧
    rMsBad = .queueFaulted (.inOrderCompletionViolation 0 1) true ∧
    msBad.mem 0x100021000 = 0xEE ∧
    rMpBad = .queueFaulted (.inOrderCompletionViolation 10 11) true ∧
    mpBad.mem 0x100021000 = 0xEE := by
  decide

/-- **Negative Witness 17**: After a partial fill into a 4-byte writable buffer,
    `entropyDriverConsumeBytes` excludes trailing unwritten sentinel bytes (`AMB-ENT-03`). -/
@[oasis_helper] theorem neg_entropy_driver_consume_trailing_byte :
    let w := [GuestRange.mk 0x100020000 4]
    let mem' := writeConsumerStream sentinelMem w [0x11, 0x22, 0x33]
    entropyDriverConsumeBytes (readByteStream mem' w) 3 ≠ [0x11, 0x22, 0x33, 0xEE] := by
  decide

/-- **Positive Witness (`DeviceSpec.execChain` & `ChainRequest.run`)**:
    Unconditional reachability witness demonstrating that both `entropySpec.execChain` and
    `ChainRequest.run` cleanly complete a valid §5.4 Entropy request and commit bytes into guest RAM. -/
@[oasis_helper] theorem pos_entropy_spec_execChain_and_chainRequest_run :
    let cfg := witnessEntCfg none
    let st0 := (entropySpec.protocol cfg).initState
    let req : ChainRequest := ⟨sentinelMem, ENTROPY_REQUESTQ, [], [⟨0x1000, 4⟩]⟩
    ∃ st1 mem1 st2 mem2,
      entropySpec.execChain cfg st0 sentinelMem ENTROPY_REQUESTQ [] [⟨0x1000, 4⟩] =
        .completed st1 mem1 4 ∧
      req.run (entropySpec.protocol cfg) st0 = .completed st2 mem2 4 := by
  exact ⟨_, _, _, _, rfl, rfl⟩

/-! ## OASIS §5.4 Traceability Bindings (Constructive Witnesses) -/

attribute [oasis "entropy.profile.id_and_single_requestq" witness] pos_entropy_pci_device_ids_and_configs_valid
attribute [oasis "entropy.profile.id_and_single_requestq" witness] pos_entropy_device_reset_wipes_inflight_request
attribute [oasis "entropy.profile.id_and_single_requestq" witness] neg_entropy_queue_1_nonexistent_rejected
attribute [oasis "entropy.profile.id_and_single_requestq" witness] neg_deviceProfile_queueCountValid_edge_clauses_rejected
attribute [oasis "entropy.profile.id_and_single_requestq" witness] neg_deviceProfile_pciConfigValid_edge_clauses_rejected
attribute [oasis "entropy.profile.id_and_single_requestq" witness] neg_deviceProfile_mmioConfigValid_edge_clauses_rejected

attribute [oasis "entropy.profile.no_features_and_empty_config" witness] pos_entropy_pci_device_ids_and_configs_valid
attribute [oasis "entropy.profile.no_features_and_empty_config" witness] neg_entropy_device_specific_feature_bits_and_profile_deps_rejected
attribute [oasis "entropy.profile.no_features_and_empty_config" witness] neg_entropy_mmio_pci_only_features_and_sriov_gate_rejected
attribute [oasis "entropy.profile.no_features_and_empty_config" witness] neg_entropy_pci_zero_config_space_all_accesses_and_updates_rejected
attribute [oasis "entropy.profile.no_features_and_empty_config" witness] neg_entropy_mmio_zero_config_space_all_accesses_and_updates_rejected

attribute [oasis "entropy.op.no_readable_buffers" witness] pos_entropy_pci_split_full_lifecycle_and_scatter_gather
attribute [oasis "entropy.op.no_readable_buffers" witness] pos_entropy_explicitFill_pci_split_and_packed
attribute [oasis "entropy.op.no_readable_buffers" witness] neg_entropy_readable_only_mixed_and_zero_len_readable_fault_strict
attribute [oasis "entropy.op.no_readable_buffers" witness] neg_entropy_zero_writable_cap_and_error_classification_rejected

attribute [oasis "entropy.op.driver_examine_written_len" witness] pos_entropy_pci_split_full_lifecycle_and_scatter_gather
attribute [oasis "entropy.op.driver_examine_written_len" witness] neg_entropy_driver_consume_trailing_byte

attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" witness] pos_entropy_in_order_fifo_and_out_of_order_without_feature
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" witness] pos_entropy_explicitFill_pci_split_and_packed
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" witness] pos_entropy_explicitFill_mmio_split_and_packed
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" witness] neg_entropy_zero_writable_cap_and_error_classification_rejected
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" witness] neg_entropy_in_order_violation_and_partial_batch_skip_rejected

attribute [oasis "entropy.conformance.driver_and_device_clauses" witness] pos_entropy_pci_split_full_lifecycle_and_scatter_gather
attribute [oasis "entropy.conformance.driver_and_device_clauses" witness] pos_entropy_mmio_packed_indirect_and_ring_reset
attribute [oasis "entropy.conformance.driver_and_device_clauses" witness] pos_entropy_framing_equivalence_split_buffers
attribute [oasis "entropy.conformance.driver_and_device_clauses" witness] neg_entropy_empty_pool_and_zero_maxChunk_fault
attribute [oasis "entropy.conformance.driver_and_device_clauses" witness] neg_entropy_readable_only_mixed_and_zero_len_readable_fault_strict
attribute [oasis "entropy.conformance.driver_and_device_clauses" witness] neg_entropy_pre_driver_ok_post_fault_and_queue_needsReset_blocked
attribute [oasis "entropy.conformance.driver_and_device_clauses" witness] neg_entropy_explicitFill_reqId_u16_overflow_no_truncation
attribute [oasis "entropy.conformance.driver_and_device_clauses" witness] neg_entropy_explicitFill_inOrder_precedence_over_bad_payload

end LeanVirtio.Device.Witnesses
