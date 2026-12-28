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
# Phase 2 Transport State Machine Constructive Positive & Negative Witnesses

Kernel-checked (`0 sorry`, `0 native_decide`) paired acceptance and single-violation
rejection witnesses exercising all Phase 2 defect classes:
- Full PCI Split & Packed init-to-`DRIVER_OK` + `DEVICE_NEEDS_RESET` + full reset recovery
- Full MMIO Split & Packed init-to-`DRIVER_OK` + `QueueReady = 0` stop + `VIRTIO_F_RING_RESET`
- Corrupted 64-bit addresses from partial 32-bit split writes
- MMIO 32-bit truncation attacks (`QueueSize = 0x10010`, `QueueSel = 0x10000`, `Status = 0x100`)
- Active-queue resize and address-mutation rejection, PCI `queue_enable = 0` prohibition
- Feature mutation after `FEATURES_OK`, status bit-clearing, and PCI-only features on MMIO
-/

module

public import LeanVirtio.Proofs.Transport.Pci
public import LeanVirtio.Proofs.Transport.Mmio
meta import LeanVirtio.Spec.Lifecycle.ConfigSpace
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

@[expose] def witnessRam : RamLayout :=
  { ranges := [⟨0x100000000, 0x100000⟩] }  -- 1 MiB above 4 GiB to exercise high 32-bit halves

@[expose] def witnessSplitFeatures : Nat :=
  featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_EVENT_IDX

@[expose] def witnessPackedResetFeatures : Nat :=
  featureBit VIRTIO_F_VERSION_1 |||
  featureBit VIRTIO_F_RING_PACKED |||
  featureBit VIRTIO_F_RING_RESET

@[expose] def witnessPciCfg : PciDeviceConfig :=
  { offeredFeatures := witnessSplitFeatures ||| featureBit VIRTIO_F_RING_PACKED ||| featureBit VIRTIO_F_RING_RESET
    queueMaxSizes   := [256, 300]
    ram             := witnessRam
    msixEnabled     := true
    msixTableSize   := 4 }

@[expose] def witnessMmioCfg : MmioDeviceConfig :=
  { deviceId        := 2
    vendorId        := 0x554D4551
    offeredFeatures := witnessSplitFeatures ||| featureBit VIRTIO_F_RING_PACKED ||| featureBit VIRTIO_F_RING_RESET
    queueMaxSizes   := [256, 300]
    ram             := witnessRam }

set_option maxRecDepth 4096 in
/-- Positive witness: PCI Split queue full lifecycle above 4 GiB (high/low 32-bit split writes),
    MSI-X delivery, `DEVICE_NEEDS_RESET` config IRQ, and clean reset recovery. -/
theorem pos_pci_split_full_lifecycle_and_reset_recovery :
    let acts : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 0)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord witnessSplitFeatures 0).toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord witnessSplitFeatures 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .configMsixVector) 2 0)
      , .driver (.writeCommon (pciCommonOffset .queueSelect) 2 0)
      , .driver (.writeCommon (pciCommonOffset .queueSize) 2 16)
      , .driver (.writeCommon (pciCommonOffset .queueMsixVector) 2 1)
      , .driver (.writeCommon (pciHighOffset .queueDesc) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDesc) 4 0x1000)
      , .driver (.writeCommon (pciCommonOffset .queueDriver) 4 0x2000)
      , .driver (.writeCommon (pciHighOffset .queueDriver) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDevice) 4 0x3000)
      , .driver (.writeCommon (pciHighOffset .queueDevice) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueEnable) 2 1)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.notifyQueue 2 0)
      , .device (.signalUsed 0)
      , .device .signalNeedsReset ]
    let res := runPciTrace witnessPciCfg (initPciState witnessPciCfg) acts
    let afterReset := stepPci witnessPciCfg res.1 (.driver (.writeCommon (pciCommonOffset .deviceStatus) 1 0))
    res.1.status = (STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    res.1.msixDelivered = [1, 0] ∧
    (res.1.queues[0]?.map QueueSlotConfig.enabled = some true) ∧
    (res.1.queues[0]?.map QueueSlotConfig.descAddr = some 0x100001000) ∧
    afterReset.state.status = 0 ∧
    afterReset.state.configMsixVector = VIRTIO_MSI_NO_VECTOR ∧
    (afterReset.state.queues[0]?.map QueueSlotConfig.enabled = some false) := by
  decide

set_option maxRecDepth 4096 in
/-- Positive witness: PCI Packed queue with non-power-of-two size `300`, `VIRTIO_F_RING_RESET`
    single-queue reset, reconfiguration to size `100`, and re-enable. -/
theorem pos_pci_packed_non_pow2_and_ring_reset :
    let acts : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord witnessPackedResetFeatures 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .queueSelect) 2 1)
      , .driver (.writeCommon (pciCommonOffset .queueSize) 2 300)
      , .driver (.writeCommon (pciCommonOffset .queueDesc) 4 0x1000)
      , .driver (.writeCommon (pciHighOffset .queueDesc) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDriver) 4 0x4000)
      , .driver (.writeCommon (pciHighOffset .queueDriver) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDevice) 4 0x5000)
      , .driver (.writeCommon (pciHighOffset .queueDevice) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueEnable) 2 1)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .queueReset) 2 1)
      , .device (.completeQueueReset 1)
      , .driver (.writeCommon (pciCommonOffset .queueSize) 2 100)
      , .driver (.writeCommon (pciCommonOffset .queueDesc) 4 0x8000)
      , .driver (.writeCommon (pciHighOffset .queueDesc) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDriver) 4 0xA000)
      , .driver (.writeCommon (pciHighOffset .queueDriver) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDevice) 4 0xB000)
      , .driver (.writeCommon (pciHighOffset .queueDevice) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueEnable) 2 1) ]
    let res := runPciTrace witnessPciCfg (initPciState witnessPciCfg) acts
    res.1.status = STATUS_INIT_DRIVER_OK ∧
    (res.1.queues[1]?.map QueueSlotConfig.enabled = some true) ∧
    (res.1.queues[1]?.map QueueSlotConfig.size = some 100) := by
  decide

set_option maxRecDepth 4096 in
/-- Positive witness: MMIO Split queue full lifecycle above 4 GiB + `InterruptACK` + full reset. -/
theorem pos_mmio_split_full_lifecycle_and_reset :
    let acts : List MmioAction :=
      [ .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeReg (mmioOffset .driverFeaturesSel) 4 0)
      , .driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord witnessSplitFeatures 0).toNat)
      , .driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1)
      , .driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord witnessSplitFeatures 1).toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeReg (mmioOffset .queueSel) 4 0)
      , .driver (.writeReg (mmioOffset .queueSize) 4 16)
      , .driver (.writeReg (mmioOffset .queueDescLow) 4 0x1000)
      , .driver (.writeReg (mmioOffset .queueDescHigh) 4 1)
      , .driver (.writeReg (mmioOffset .queueDriverLow) 4 0x2000)
      , .driver (.writeReg (mmioOffset .queueDriverHigh) 4 1)
      , .driver (.writeReg (mmioOffset .queueDeviceLow) 4 0x3000)
      , .driver (.writeReg (mmioOffset .queueDeviceHigh) 4 1)
      , .driver (.writeReg (mmioOffset .queueReady) 4 1)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeReg (mmioOffset .queueNotify) 4 0)
      , .device (.signalUsed 0)
      , .driver (.writeReg (mmioOffset .interruptAck) 4 MMIO_INT_USED_BUFFER.toNat) ]
    let res := runMmioTrace witnessMmioCfg (initMmioState witnessMmioCfg) acts
    res.1.status = STATUS_INIT_DRIVER_OK ∧
    res.1.interruptStatus = 0 ∧
    (res.1.queues[0]?.map QueueSlotConfig.enabled = some true) ∧
    (res.1.queues[0]?.map QueueSlotConfig.descAddr = some 0x100001000) := by
  decide

/-- Negative witness 1: Partial 32-bit split write (missing `descHi = 1`, leaving `0x1000`
    outside `witnessRam`) is rejected on `queue_enable = 1`. -/
theorem neg_pci_partial_split_write_rejected_on_enable :
    let setup : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord witnessSplitFeatures 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .queueSelect) 2 0)
      , .driver (.writeCommon (pciCommonOffset .queueSize) 2 16)
      , .driver (.writeCommon (pciCommonOffset .queueDesc) 4 0x1000)
      , .driver (.writeCommon (pciCommonOffset .queueDriver) 4 0x2000)
      , .driver (.writeCommon (pciHighOffset .queueDriver) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDevice) 4 0x3000)
      , .driver (.writeCommon (pciHighOffset .queueDevice) 4 1) ]
    let st := (runPciTrace witnessPciCfg (initPciState witnessPciCfg) setup).1
    stepPci witnessPciCfg st (.driver (.writeCommon (pciCommonOffset .queueEnable) 2 1)) =
      .rejected (.queueLayoutInvalid 0) st := by
  decide

/-- Negative witness 2: MMIO 32-bit truncation attacks (`QueueSize = 0x10010`, `Status = 0x100`)
    are strictly rejected instead of silently truncating to `16` or `0`. -/
theorem neg_mmio_32bit_truncation_attacks_rejected :
    let setup : List MmioAction :=
      [ .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1)
      , .driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord witnessSplitFeatures 1).toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeReg (mmioOffset .queueSel) 4 0) ]
    let st := (runMmioTrace witnessMmioCfg (initMmioState witnessMmioCfg) setup).1
    stepMmio witnessMmioCfg st (.driver (.writeReg (mmioOffset .queueSize) 4 0x10010)) =
      .rejected (.invalidQueueSize 0 0x10010) st ∧
    stepMmio witnessMmioCfg st (.driver (.writeReg (mmioOffset .status) 4 0x100)) =
      .rejected (.statusError (.undefinedBits 0x100)) st := by
  decide

/-- Negative witness 3: Post-enable resize, address mutation, and PCI `queue_enable = 0`
    are all rejected on an enabled queue. -/
theorem neg_pci_active_queue_mutation_and_disable_rejected :
    let setup : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord witnessSplitFeatures 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .queueSelect) 2 0)
      , .driver (.writeCommon (pciCommonOffset .queueSize) 2 16)
      , .driver (.writeCommon (pciCommonOffset .queueDesc) 4 0x1000)
      , .driver (.writeCommon (pciHighOffset .queueDesc) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDriver) 4 0x2000)
      , .driver (.writeCommon (pciHighOffset .queueDriver) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDevice) 4 0x3000)
      , .driver (.writeCommon (pciHighOffset .queueDevice) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueEnable) 2 1) ]
    let st := (runPciTrace witnessPciCfg (initPciState witnessPciCfg) setup).1
    stepPci witnessPciCfg st (.driver (.writeCommon (pciCommonOffset .queueSize) 2 8)) =
      .rejected (.queueAlreadyEnabled 0) st ∧
    stepPci witnessPciCfg st (.driver (.writeCommon (pciCommonOffset .queueDesc) 4 0x4000)) =
      .rejected (.queueAlreadyEnabled 0) st ∧
    stepPci witnessPciCfg st (.driver (.writeCommon (pciCommonOffset .queueEnable) 2 0)) =
      .rejected (.queueEnableZeroForbidden 0) st := by
  decide

/-- Negative witness 4: Feature writes after `FEATURES_OK`, status bit-clearing, and
    negotiating PCI-only `VIRTIO_F_SR_IOV` on MMIO are all rejected. -/
theorem neg_lifecycle_feature_lock_and_mmio_sriov_rejected :
    let setup : List MmioAction :=
      [ .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1)
      , .driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord witnessSplitFeatures 1).toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat) ]
    let st := (runMmioTrace witnessMmioCfg (initMmioState witnessMmioCfg) setup).1
    let badMmioCfg : MmioDeviceConfig :=
      { witnessMmioCfg with offeredFeatures := witnessSplitFeatures ||| featureBit VIRTIO_F_SR_IOV }
    stepMmio witnessMmioCfg st (.driver (.writeReg (mmioOffset .driverFeatures) 4 0)) =
      .rejected (.featureWriteNotAllowed STATUS_INIT_FEATURES_OK) st ∧
    stepMmio witnessMmioCfg st (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat)) =
      .rejected (.statusError (.clearedBit STATUS_INIT_FEATURES_OK STATUS_INIT_DRIVER)) st ∧
    deviceOfferedFeaturesValid .mmio badMmioCfg.offeredFeatures [] = false := by
  decide

/-- Negative witness 5: Non-power-of-two `queue_size` rejected for Split, and
    driver notification before `DRIVER_OK` rejected on both PCI and MMIO. -/
theorem neg_split_non_pow2_and_early_notify_rejected :
    let setup : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord witnessSplitFeatures 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .queueSelect) 2 1) ]
    let st := (runPciTrace witnessPciCfg (initPciState witnessPciCfg) setup).1
    stepPci witnessPciCfg st (.driver (.writeCommon (pciCommonOffset .queueSize) 2 300)) =
      .rejected (.invalidQueueSize 1 300) st ∧
    stepPci witnessPciCfg st (.driver (.notifyQueue 2 0)) =
      .rejected (.notifyBeforeDriverOk STATUS_INIT_FEATURES_OK) st := by
  decide

/-! ## Additional Phase 2 Corner-Case & 12-Feature Polarity Witnesses -/

/-- Bitmask containing all 12 OASIS §6 device-independent reserved feature bits (`28..29, 32..41`). -/
@[expose] def witnessAll12ReservedFeatures : Nat :=
  featureBit VIRTIO_F_INDIRECT_DESC |||
  featureBit VIRTIO_F_EVENT_IDX |||
  featureBit VIRTIO_F_VERSION_1 |||
  featureBit VIRTIO_F_ACCESS_PLATFORM |||
  featureBit VIRTIO_F_RING_PACKED |||
  featureBit VIRTIO_F_IN_ORDER |||
  featureBit VIRTIO_F_ORDER_PLATFORM |||
  featureBit VIRTIO_F_SR_IOV |||
  featureBit VIRTIO_F_NOTIFICATION_DATA |||
  featureBit VIRTIO_F_NOTIF_CONFIG_DATA |||
  featureBit VIRTIO_F_RING_RESET |||
  featureBit VIRTIO_F_ADMIN_VQ

/-- Positive witness: `runLifecycleTrace` full handshake + reset AND all 12 §6 reserved feature
    bits exercised in BOTH `true` and `false` polarities (§2.1–§2.4, §6). -/
theorem pos_lifecycle_runTrace_and_all_12_features_both_polarities :
    let cfg : LifecycleConfig :=
      { kind := .pci, offeredFeatures := witnessAll12ReservedFeatures, sriovCap := true }
    let acts : List LifecycleAction :=
      [ .writeStatus STATUS_INIT_ACK.toNat
      , .writeStatus STATUS_INIT_DRIVER.toNat
      , .writeDriverFeatureWord 0 (featureWord witnessAll12ReservedFeatures 0).toNat
      , .writeDriverFeatureWord 1 (featureWord witnessAll12ReservedFeatures 1).toNat
      , .writeStatus STATUS_INIT_FEATURES_OK.toNat
      , .writeStatus STATUS_INIT_DRIVER_OK.toNat
      , .deviceSignalNeedsReset
      , .ackConfigChange ]
    let res := runLifecycleTrace cfg initLifecycleState acts
    let onlyV1 := featureBit VIRTIO_F_VERSION_1
    res.1.status = (STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    res.1.featuresLocked = true ∧
    res.1.configChangePending = false ∧
    (stepLifecycle cfg res.1 (.writeStatus 0)).state = initLifecycleState ∧
    -- All 12 §6 features in `true` polarity (accepted on PCI with sriovCap = true)
    driverAcceptedFeaturesValid .pci witnessAll12ReservedFeatures witnessAll12ReservedFeatures [] true = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_INDIRECT_DESC = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_EVENT_IDX = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_VERSION_1 = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_ACCESS_PLATFORM = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_RING_PACKED = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_IN_ORDER = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_ORDER_PLATFORM = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_SR_IOV = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_NOTIFICATION_DATA = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_NOTIF_CONFIG_DATA = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_RING_RESET = true ∧
    hasFeatureBit witnessAll12ReservedFeatures VIRTIO_F_ADMIN_VQ = true ∧
    -- All 12 §6 features in `false` polarity (11 optional bits false under `onlyV1`, `VERSION_1` false under `0`)
    driverAcceptedFeaturesValid .pci witnessAll12ReservedFeatures onlyV1 [] true = true ∧
    hasFeatureBit onlyV1 VIRTIO_F_INDIRECT_DESC = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_EVENT_IDX = false ∧
    hasFeatureBit 0 VIRTIO_F_VERSION_1 = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_ACCESS_PLATFORM = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_RING_PACKED = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_IN_ORDER = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_ORDER_PLATFORM = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_SR_IOV = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_NOTIFICATION_DATA = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_NOTIF_CONFIG_DATA = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_RING_RESET = false ∧
    hasFeatureBit onlyV1 VIRTIO_F_ADMIN_VQ = false := by
  decide

/-- Positive witness: PCI `VIRTIO_F_ADMIN_VQ` (`0x3C`/`0x3E`), `notifyOffMultiplier == 0` shared
    BAR doorbell disambiguation (both with and without `NOTIF_CONFIG_DATA`), `pciNotifyCapWF`,
    and all 4 `(NOTIFICATION_DATA, NOTIF_CONFIG_DATA)` Split/Packed notification decodes. -/
theorem pos_pci_admin_vq_shared_doorbell_and_notify_combos :
    let feats :=
      featureBit VIRTIO_F_VERSION_1 |||
      featureBit VIRTIO_F_ADMIN_VQ |||
      featureBit VIRTIO_F_NOTIFICATION_DATA |||
      featureBit VIRTIO_F_NOTIF_CONFIG_DATA |||
      featureBit VIRTIO_F_RING_PACKED
    let cfg : PciDeviceConfig :=
      { offeredFeatures     := feats
        queueMaxSizes       := [16, 32]
        ram                 := witnessRam
        notifyCapOffset     := 0x100
        notifyCapLength     := 64
        notifyOffMultiplier := 0
        sriovCap            := true
        adminQueueIndex     := 2
        adminQueueNum       := 1 }
    let setup : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord feats 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat) ]
    let st := (runPciTrace cfg (initPciState cfg) setup).1
    let stAdmEnabled := (runPciTrace cfg st
      [ .driver (.writeCommon (pciCommonOffset .queueSelect) 2 2)
      , .driver (.writeCommon (pciCommonOffset .queueSize) 2 8)
      , .driver (.writeCommon (pciCommonOffset .queueDesc) 4 0x1000)
      , .driver (.writeCommon (pciHighOffset .queueDesc) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDriver) 4 0x2000)
      , .driver (.writeCommon (pciHighOffset .queueDriver) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDevice) 4 0x3000)
      , .driver (.writeCommon (pciHighOffset .queueDevice) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueEnable) 2 1)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER_OK.toNat) ]).1
    let stNoCfg := { st with driverFeatures := featureBit VIRTIO_F_VERSION_1 }
    let stCfgDistinct :=
      { st with
        queues :=
          [ { QueueSlotConfig.initFor .pci 0 16 with notifyOff := 0, notifConfigData := 0x1111 }
          , { QueueSlotConfig.initFor .pci 1 32 with notifyOff := 7, notifConfigData := 0x2222 } ] }
    pciAdminVqConfigValid true cfg.queueMaxSizes.length cfg.adminQueueIndex.toNat cfg.adminQueueNum.toNat = true ∧
    pciNotifyCapWF true cfg.notifyCapOffset.toNat cfg.notifyCapLength.toNat cfg.notifyOffMultiplier.toNat [0, 7] = true ∧
    stepPci cfg st (.driver (.readCommon (pciCommonOffset .adminQueueIndex) 2)) = .readOk 2 st ∧
    stepPci cfg st (.driver (.readCommon (pciCommonOffset .adminQueueNum) 2)) = .readOk 1 st ∧
    stepPci cfg stAdmEnabled (.driver (.readCommon (pciCommonOffset .queueEnable) 2)) = .readOk 1 stAdmEnabled ∧
    (stepPci cfg stAdmEnabled (.driver (.notifyQueue 4 (encodePackedNotify32 2 0 true).toNat)) = .ok stAdmEnabled) ∧
    (resolvePciNotifyTargetQueue cfg stNoCfg 0x100 2 0).map Prod.fst = some 0 ∧
    (resolvePciNotifyTargetQueue cfg stNoCfg 0x100 2 1).map Prod.fst = some 1 ∧
    (resolvePciNotifyTargetQueue cfg stCfgDistinct 0x100 4 0x1111).map Prod.fst = some 0 ∧
    (resolvePciNotifyTargetQueue cfg stCfgDistinct 0x100 4 0x2222).map Prod.fst = some 1 ∧
    decodeDriverNotify .pci false false false 1 0x55 2 1 = .ok (.vqOnly 1) ∧
    decodeDriverNotify .pci false true false 1 0x55 2 0x55 = .ok (.vqOnly 0x55) ∧
    decodeDriverNotify .pci true false false 1 0x55 4 (encodeSplitNotify32 1 0xBEEF) =
      .ok (.splitWithData 1 0xBEEF) ∧
    decodeDriverNotify .pci true true true 1 0x55 4
      (encodePackedNotify32 0x55 77 true) =
      .ok (.packedWithData 0x55 77 true) := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, rfl, rfl, rfl, rfl⟩

/-- Positive witness: MMIO discovery probe, `SHM*` 64-bit base/len + `0xFFFFFFFF` sentinel,
    selector-before-access (`DeviceFeaturesSel`/`DriverFeaturesSel`), and selective W1C `InterruptACK`. -/
theorem pos_mmio_probe_shm_selector_and_selective_w1c :
    let shmBase : BitVec 64 := 0x200001000
    let shmLen : BitVec 64 := 0x100004000
    let cfg : MmioDeviceConfig :=
      { witnessMmioCfg with shmRegions := [(shmBase, shmLen)] }
    let st0 := initMmioState cfg
    let st1 := (stepMmio cfg st0 (.driver (.writeReg (mmioOffset .deviceFeaturesSel) 4 1))).state
    let st2 := (stepMmio cfg st1 (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1))).state
    let stShm0 := (stepMmio cfg st2 (.driver (.writeReg (mmioOffset .shmSel) 4 0))).state
    let stShmMiss := (stepMmio cfg st2 (.driver (.writeReg (mmioOffset .shmSel) 4 5))).state
    let stBothIrq := { st2 with interruptStatus := MMIO_INT_USED_BUFFER ||| MMIO_INT_CONFIG_CHANGE }
    mmioProbeDevice MMIO_MAGIC_VALUE_CONST MMIO_VERSION_MODERN cfg.deviceId = .validDevice 2 ∧
    mmioDriverAccessCheck cfg st1 false (mmioOffset .deviceFeatures) 4 = true ∧
    mmioDriverAccessCheck cfg st2 true (mmioOffset .driverFeatures) 4 = true ∧
    stepMmio cfg stShm0 (.driver (.readReg (mmioOffset .shmBaseLow) 4)) = .readOk (shmBase.toNat % U32_MOD) stShm0 ∧
    stepMmio cfg stShm0 (.driver (.readReg (mmioOffset .shmBaseHigh) 4)) = .readOk (shmBase.toNat / U32_MOD) stShm0 ∧
    stepMmio cfg stShm0 (.driver (.readReg (mmioOffset .shmLenLow) 4)) = .readOk (shmLen.toNat % U32_MOD) stShm0 ∧
    stepMmio cfg stShm0 (.driver (.readReg (mmioOffset .shmLenHigh) 4)) = .readOk (shmLen.toNat / U32_MOD) stShm0 ∧
    stepMmio cfg stShmMiss (.driver (.readReg (mmioOffset .shmLenLow) 4)) = .readOk MMIO_SHM_UNIMPLEMENTED_WORD.toNat stShmMiss ∧
    stepMmio cfg stShmMiss (.driver (.readReg (mmioOffset .shmBaseHigh) 4)) = .readOk MMIO_SHM_UNIMPLEMENTED_WORD.toNat stShmMiss ∧
    (stepMmio cfg stBothIrq (.driver (.writeReg (mmioOffset .interruptAck) 4 MMIO_INT_USED_BUFFER.toNat))).state.interruptStatus =
      MMIO_INT_CONFIG_CHANGE := by
  decide

@[expose] def witnessTornConfigTrace {kind : TransportKind} (t : StepIdx) : ConfigSpaceState kind :=
  let initial : ConfigSpaceState kind := { deviceConfig := encodeLE64 (BitVec.ofNat 64 (0x11111111 + 0x22222222 * U32_MOD)) }
  let bytes := encodeLE64 (BitVec.ofNat 64 (0x33333333 + 0x44444444 * U32_MOD))
  if t ≤ 1 then initial else ((initial.deviceUpdate? 0 bytes).getD initial).afterRead

#guard (do
  let initial : ConfigSpaceState .pci := { deviceConfig := [0], configGeneration := 255 }
  let first ← initial.deviceUpdate? 0 [1]
  let second ← first.deviceUpdate? 0 [2]
  return (second.exposedGeneration, second.afterRead.exposedGeneration,
    second.afterRead.afterRead.exposedGeneration)) == some (255, 0, 0)
#guard readConfigU64Snapshot .pci witnessTornConfigTrace 0 1 0 == none

/-- Positive witness: `readConfigU64Snapshot` retries across a torn mid-read generation bump
    and recovers the exact post-mutation 64-bit value on both PCI and MMIO (§2.5.1). -/
theorem pos_config_u64_snapshot_retry_recovery :
    readConfigU64Snapshot .pci witnessTornConfigTrace 0 2 0 = some (0x33333333 + 0x44444444 * U32_MOD, 4, 7) ∧
    readConfigU64Snapshot .mmio witnessTornConfigTrace 0 2 0 = some (0x33333333 + 0x44444444 * U32_MOD, 4, 7) := by
  decide

/-! ## Configuration-Generation MUST/SHOULD Split & Fidelity Witnesses (§2.5.1, §4.1.4.3.1, §4.2.2.1) -/

@[expose] def alwaysChangingConfigTrace {kind : TransportKind} (t : StepIdx) : ConfigSpaceState kind :=
  { deviceConfig := encodeLE64 (BitVec.ofNat 64 t), configGeneration := BitVec.ofNat kind.generationWidth t }

@[expose] def abaConfigTrace {kind : TransportKind} (t : StepIdx) : ConfigSpaceState kind :=
  let v := if t = 0 ∨ t = 1 ∨ t = 3 then 0 else 1
  { deviceConfig := encodeLE32 (BitVec.ofNat 32 v) ++ encodeLE32 (BitVec.ofNat 32 v)
    configGeneration := BitVec.ofNat kind.generationWidth (if t ≤ 1 then 0 else t - 1) }

/-- Unchecked reader that takes individual data reads with no generation check. -/
@[expose] def uncheckedConfigReader : ConfigReader.Reader :=
  fun reqs _fuel => ConfigReader.readConfigSeqProg reqs [] ConfigReader.ConfigReaderProg.done

/-- Reader emitting §2.5.1 brackets but ignoring a generation mismatch. -/
@[expose] def badBracketConfigReader : ConfigReader.Reader :=
  fun reqs _fuel =>
    .readGen fun _ =>
      ConfigReader.readConfigSeqProg reqs [] fun
        | none => .done none
        | some vals => .readGen fun _ => .done (some vals)

/-- Double-data-read reader without generation checks: accepts when two consecutive reads match. -/
@[expose] def doubleDataConfigReader : ConfigReader.Reader :=
  fun reqs _fuel =>
    ConfigReader.readConfigSeqProg reqs [] fun
      | none => .done none
      | some vals1 =>
        ConfigReader.readConfigSeqProg reqs [] fun
          | none => .done none
          | some vals2 =>
            if vals1 == vals2 then .done (some vals1) else .done none

private theorem twoStepTrace_mono {kind : TransportKind} (snapOld snapNew : ConfigSpaceState kind)
    (hOld : snapOld.configGeneration = 0) (hNew : snapNew.configGeneration = 1) :
    MonotonicConfigTrace (fun t : StepIdx => if t ≤ 1 then snapOld else snapNew)
      (fun t : StepIdx => if t ≤ 1 then 0 else 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t; split
    · simpa using hOld
    · simpa using hNew
  · intro t1 t2 hle; dsimp only [StepIdx] at *; split <;> split <;> omega
  · intro t1 t2 hle hne
    dsimp only [StepIdx] at hne hle ⊢
    by_cases h1 : t1 ≤ 1 <;> by_cases h2 : t2 ≤ 1
    · simp [h1, h2] at hne
    · simp [h1, h2]
    · exact absurd (Nat.le_trans hle h2) h1
    · simp [h1, h2] at hne

/-- Positive witness: `readConfigSnapshotLoopRun` satisfies `StrictConformance` on both PCI and
    MMIO, retries after a torn attempt to accept the clean snapshot, and stops with `none` on an
    exhausted bounded trace instead of accepting mismatched data (§2.5.1). -/
theorem pos_config_reader_retry_and_bounded_stop :
    ConfigReader.StrictConformance .pci ConfigReader.readConfigSnapshotLoopRun ∧
    ConfigReader.StrictConformance .mmio ConfigReader.readConfigSnapshotLoopRun ∧
    (ConfigReader.runReader (@witnessTornConfigTrace .pci) 0 0
      (ConfigReader.readConfigSnapshotLoopRun [(0, 4), (4, 4)] 2)).2 =
        some ([0x33333333, 0x44444444], 4, 7) ∧
    (ConfigReader.runReader (@alwaysChangingConfigTrace .pci) 0 0
      (ConfigReader.readConfigSnapshotLoopRun [(0, 4), (4, 4)] 2)).2 = none := by
  refine ⟨ConfigReader.readConfigSnapshotLoopRun_strict_conformance .pci,
    ConfigReader.readConfigSnapshotLoopRun_strict_conformance .mmio, ?_, ?_⟩
  · decide
  · decide

/-- Positive mandatory-only witness: `extraGenCheckReader` satisfies `MustConformance`
    over all admissible histories and retries to return `some` on `witnessTornConfigTrace`. -/
theorem pos_extra_gen_reader_mandatory (kind : TransportKind) :
    ConfigReader.MustConformance kind extraGenCheckReader ∧
    (ConfigReader.runReader (@witnessTornConfigTrace .pci) 0 0
      (extraGenCheckReader [(0, 4), (4, 4)] 2)).2 =
        some ([0x33333333, 0x44444444], 5, 9) :=
  ⟨extraGenCheckReader_mandatory kind, by decide⟩

/-- Negative recommendation witness: `extraGenCheckReader` fails `ShouldConformance` because
    it reads generation twice before data reads instead of following the §2.5.1 bracket sequence. -/
theorem neg_extra_gen_reader_not_recommended (kind : TransportKind) :
    ¬ ConfigReader.ShouldConformance kind extraGenCheckReader := by
  intro hRec
  have hBr := hRec (@witnessTornConfigTrace kind) [(0, 4), (4, 4)] 1 0
  have hRun : ConfigReader.runReader (@witnessTornConfigTrace kind) 0 0
      (extraGenCheckReader [(0, 4), (4, 4)] 1) =
      ([.readGen 0 0, .readGen 1 0, .readData 2 0 4 0x33333333,
        .readData 3 4 4 0x44444444, .readGen 4 1],
       none) := by
    cases kind <;> decide
  rw [hRun] at hBr
  dsimp only at hBr
  generalize hOps : ([ConfigReader.ConfigReadOp.readGen 0 0, .readGen 1 0,
    .readData 2 0 4 0x33333333, .readData 3 4 4 0x44444444, .readGen 4 1]) = ops at hBr
  generalize hResEq : (none : Option (List Nat × StepIdx × StepIdx)) = res at hBr
  cases hBr with
  | empty => cases hOps
  | readError _ _ goodPrefix _ _ _ dataOps vals _ hData _ =>
    cases goodPrefix with
    | nil => cases dataOps <;> simp [ConfigReader.dataOpsMatchAt] at hData hOps
    | cons _ _ =>
      cases dataOps with
      | nil => simp [ConfigReader.dataOpsMatchAt] at hData
      | cons d _ => cases d <;> simp [ConfigReader.dataOpsMatchAt] at hData hOps
  | accept => cases hResEq
  | retry _ _ _ dataOps vals _ _ hData _ _ =>
    cases dataOps with
    | nil => simp [ConfigReader.dataOpsMatchAt] at hData
    | cons d _ => cases d <;> simp [ConfigReader.dataOpsMatchAt] at hData hOps

/-- Negative witness: an unchecked reader that takes separate reads without checking generation
    fails both `MustConformance` and `ShouldConformance` on a torn monotonic history. -/
theorem neg_unchecked_reader_fails_mandatory (kind : TransportKind) :
    ¬ ConfigReader.MustConformance kind uncheckedConfigReader ∧
    ¬ ConfigReader.ShouldConformance kind uncheckedConfigReader := by
  let snapOld : ConfigSpaceState kind :=
    { deviceConfig := encodeLE64 (BitVec.ofNat 64 (2 + 1 * U32_MOD)), configGeneration := 0 }
  let snapNew : ConfigSpaceState kind :=
    { deviceConfig := encodeLE64 (BitVec.ofNat 64 (4 + 3 * U32_MOD)), configGeneration := 1 }
  let trace : StepIdx → ConfigSpaceState kind := fun t => if t ≤ 1 then snapOld else snapNew
  let ticks : StepIdx → Nat := fun t => if t ≤ 1 then 0 else 1
  have hMono : MonotonicConfigTrace trace ticks := twoStepTrace_mono snapOld snapNew rfl rfl
  constructor
  · intro hMand
    have hRes := (hMand trace ticks [(0, 4), (4, 4)] 1 1 hMono [2, 3] 1 2
      (by cases kind <;> decide)).2.2 (by cases kind <;> simp [ticks, TransportKind.generationWidth])
    rcases hRes with ⟨tSnap, _, _, hSnap⟩
    dsimp only [trace] at hSnap
    split at hSnap <;> cases kind
    all_goals
      simp [snapOld, snapNew, readConfigSeqAt, ConfigSpaceState.readLE?,
        ConfigSpaceState.accessValid, encodeLE64, encodeLE32, encodeLE16, decodeLE32] at hSnap
      exact absurd hSnap (by decide)
  · intro hRec
    have hBr := hRec trace [(0, 4), (4, 4)] 1 1
    have hOps : ConfigReader.runReader trace 1 1 (uncheckedConfigReader [(0, 4), (4, 4)] 1) =
        ([.readData 1 0 4 2, .readData 2 4 4 3], some ([2, 3], 1, 2)) := by
      cases kind <;> decide
    rw [hOps] at hBr
    cases hBr

/-- Negative witness: a reader emitting §2.5.1 brackets that ignores a generation mismatch fails
    both `MustConformance` and `ShouldConformance`. -/
theorem neg_bad_bracket_reader_fails_both (kind : TransportKind) :
    ¬ ConfigReader.MustConformance kind badBracketConfigReader ∧
    ¬ ConfigReader.ShouldConformance kind badBracketConfigReader := by
  let snapOld : ConfigSpaceState kind :=
    { deviceConfig := encodeLE64 (BitVec.ofNat 64 (2 + 1 * U32_MOD)), configGeneration := 0 }
  let snapNew : ConfigSpaceState kind :=
    { deviceConfig := encodeLE64 (BitVec.ofNat 64 (4 + 3 * U32_MOD)), configGeneration := 1 }
  let trace : StepIdx → ConfigSpaceState kind := fun t => if t ≤ 1 then snapOld else snapNew
  let ticks : StepIdx → Nat := fun t => if t ≤ 1 then 0 else 1
  have hMono : MonotonicConfigTrace trace ticks := twoStepTrace_mono snapOld snapNew rfl rfl
  constructor
  · intro hMand
    have hRes := (hMand trace ticks [(0, 4), (4, 4)] 1 0 hMono [2, 3] 0 3
      (by cases kind <;> decide)).2.2 (by cases kind <;> simp [ticks, TransportKind.generationWidth])
    rcases hRes with ⟨tSnap, _, _, hSnap⟩
    dsimp only [trace] at hSnap
    split at hSnap <;> cases kind
    all_goals
      simp [snapOld, snapNew, readConfigSeqAt, ConfigSpaceState.readLE?,
        ConfigSpaceState.accessValid, encodeLE64, encodeLE32, encodeLE16, decodeLE32] at hSnap
      exact absurd hSnap (by decide)
  · intro hRec
    have hBr := hRec trace [(0, 4), (4, 4)] 1 0
    have hRun : ConfigReader.runReader trace 0 0 (badBracketConfigReader [(0, 4), (4, 4)] 1) =
        ([.readGen 0 0, .readData 1 0 4 2, .readData 2 4 4 3, .readGen 3 1],
         some ([2, 3], 0, 3)) := by
      cases kind <;> decide
    rw [hRun] at hBr
    dsimp only at hBr
    generalize hOps : ([ConfigReader.ConfigReadOp.readGen 0 0, .readData 1 0 4 2,
      .readData 2 4 4 3, .readGen 3 1]) = ops at hBr
    generalize hResEq : (some ([2, 3], 0, 3) : Option (List Nat × StepIdx × StepIdx)) = res at hBr
    cases hBr with
    | empty => cases hOps
    | readError => cases hResEq
    | accept _ gB gA dataOps _ hData hMatch =>
      have hLen : dataOps.length = 2 := by
        have hEqLen := congrArg List.length hOps
        simp at hEqLen
        omega
      rcases dataOps with _ | ⟨_, _ | ⟨_, _ | _⟩⟩ <;> simp at hLen
      simp at hOps
      obtain ⟨rfl, _, _, rfl⟩ := hOps
      unfold ConfigSnapshotConsistent at hMatch
      omega
    | retry _ _ _ dataOps vals rest _ hData _ hRest =>
      rcases dataOps with _ | ⟨d1, _ | ⟨d2, _ | _⟩⟩
      · simp [ConfigReader.dataOpsMatchAt] at hData
      · cases d1 with
        | readGen _ _ =>
          cases vals <;> simp [ConfigReader.dataOpsMatchAt] at hData
        | readData _ _ _ _ =>
          rcases vals with _ | ⟨_, _ | _⟩ <;> simp [ConfigReader.dataOpsMatchAt] at hData
      · simp at hOps
        obtain ⟨_, _, _, _, rfl⟩ := hOps
        cases hRest
        cases hResEq
      · simp at hOps

/-- Negative witness: double-reading data without `config_generation` is defeated by an ABA
    monotonic history (`ticks`: 0 → 1 → 2 → 3) and thus fails `MustConformance`. -/
theorem neg_double_data_reader_fails_mandatory (kind : TransportKind) :
    ¬ ConfigReader.MustConformance kind doubleDataConfigReader := by
  let ticks : StepIdx → Nat := fun t => if t ≤ 1 then 0 else t - 1
  have hMono : MonotonicConfigTrace (@abaConfigTrace kind) ticks := by
    refine ⟨?_, ?_, ?_⟩
    · intro t; rfl
    · intro t1 t2 hle; dsimp [ticks, StepIdx] at *; split <;> split <;> omega
    · intro t1 t2 hle hne
      dsimp [abaConfigTrace, ticks, StepIdx] at hne hle ⊢
      split at hne <;> split at hne <;> first | exact absurd rfl hne | (split <;> split <;> omega)
  intro hMand
  have hRes := (hMand (@abaConfigTrace kind) ticks [(0, 4), (4, 4)] 1 1 hMono [0, 1] 1 4
    (by cases kind <;> decide)).2.2 (by cases kind <;> simp [ticks, TransportKind.generationWidth])
  rcases hRes with ⟨tSnap, _, _, hSnap⟩
  dsimp only [abaConfigTrace] at hSnap
  split at hSnap <;> cases kind
  all_goals
    simp [readConfigSeqAt, ConfigSpaceState.readLE?,
      ConfigSpaceState.accessValid, encodeLE32, encodeLE16, decodeLE32] at hSnap
    exact absurd hSnap (by decide)

/-- Negative witness 6: PCI device with `sriovCap = false` rejects `VIRTIO_F_SR_IOV`, and
    single-violation feature checks reject missing `VIRTIO_F_VERSION_1`, unoffered bits, and
    unsatisfied feature dependencies (§2.2, §6). -/
theorem neg_pci_no_sriov_cap_and_feature_violations :
    let withSriov := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SR_IOV
    let cfgNoSriov : PciDeviceConfig :=
      { witnessPciCfg with offeredFeatures := withSriov, sriovCap := false }
    let setup : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord withSriov 1).toNat) ]
    let st := (runPciTrace cfgNoSriov (initPciState cfgNoSriov) setup).1
    deviceOfferedFeaturesValid .pci withSriov [] false = false ∧
    driverAcceptedFeaturesValid .pci withSriov withSriov [] false = false ∧
    stepPci cfgNoSriov st (.driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)) =
      .featuresRejected st ∧
    deviceOfferedFeaturesValid .pci 0 [] true = false ∧
    driverAcceptedFeaturesValid .pci (featureBit VIRTIO_F_VERSION_1)
      (featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_RING_PACKED) [] true = false ∧
    driverAcceptedFeaturesValid .pci (featureBit VIRTIO_F_VERSION_1 ||| featureBit 0)
      (featureBit VIRTIO_F_VERSION_1 ||| featureBit 0) [(0, 1)] true = false := by
  decide

/-- Negative witness 7: `VIRTIO_F_ADMIN_VQ` overlapping/overflowing bounds, unnegotiated reads,
    read-only register writes, and shared-doorbell OOB / ambiguous `notifConfigData` (§4.1.4.3, §4.1.5.2). -/
theorem neg_pci_admin_vq_and_shared_doorbell_rejected :
    let cfg : PciDeviceConfig :=
      { witnessPciCfg with notifyCapOffset := 0x100, notifyCapLength := 16, notifyOffMultiplier := 0 }
    let st0 := initPciState cfg
    let stAmb :=
      { st0 with
        driverFeatures := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_NOTIF_CONFIG_DATA
        queues :=
          [ { QueueSlotConfig.initFor .pci 0 16 with notifConfigData := 7 }
          , { QueueSlotConfig.initFor .pci 1 16 with notifConfigData := 7 } ] }
    pciAdminVqConfigValid true 2 1 1 = false ∧
    pciAdminVqConfigValid true 2 0xFFFF 2 = false ∧
    stepPci cfg st0 (.driver (.readCommon (pciCommonOffset .adminQueueIndex) 2)) = .rejected (.invalidAccess (pciCommonOffset .adminQueueIndex) 2) st0 ∧
    stepPci cfg st0 (.driver (.readCommon (pciCommonOffset .adminQueueNum) 2)) = .rejected (.invalidAccess (pciCommonOffset .adminQueueNum) 2) st0 ∧
    stepPci cfg st0 (.driver (.writeCommon (pciCommonOffset .adminQueueIndex) 2 2)) = .rejected (.readOnlyRegister (pciCommonOffset .adminQueueIndex)) st0 ∧
    stepPci cfg st0 (.driver (.writeCommon (pciCommonOffset .adminQueueNum) 2 1)) = .rejected (.readOnlyRegister (pciCommonOffset .adminQueueNum)) st0 ∧
    resolvePciNotifyTargetQueue cfg st0 0x110 2 0 = none ∧
    resolvePciNotifyTargetQueue cfg stAmb 0x100 4 7 = none := by
  decide

/-- Negative witness 8: MMIO `DeviceID == 0` placeholder device aborts initialization, permitting
    only `{0x000, 0x004, 0x008}` reads and rejecting all other reads and all writes (§4.2.3.1). -/
theorem neg_mmio_placeholder_device_id_zero_aborts :
    let phCfg : MmioDeviceConfig := { witnessMmioCfg with deviceId := 0 }
    let st := initMmioState phCfg
    mmioProbeDevice MMIO_MAGIC_VALUE_CONST MMIO_VERSION_MODERN 0 = .placeholderAbortNoError ∧
    stepMmio phCfg st (.driver (.readReg (mmioOffset .magicValue) 4)) = .readOk MMIO_MAGIC_VALUE_CONST.toNat st ∧
    stepMmio phCfg st (.driver (.readReg (mmioOffset .version) 4)) = .readOk MMIO_VERSION_MODERN.toNat st ∧
    stepMmio phCfg st (.driver (.readReg (mmioOffset .deviceId) 4)) = .readOk 0 st ∧
    stepMmio phCfg st (.driver (.readReg (mmioOffset .vendorId) 4)) = .rejected .placeholderDevice st ∧
    stepMmio phCfg st (.driver (.readReg (mmioOffset .status) 4)) = .rejected .placeholderDevice st ∧
    stepMmio phCfg st (.driver (.readReg mmioRegisterLayout.size 1)) = .rejected .placeholderDevice st ∧
    stepMmio phCfg st (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat)) = .rejected .placeholderDevice st ∧
    stepMmio phCfg st (.driver (.writeReg mmioRegisterLayout.size 4 0)) = .rejected .placeholderDevice st := by
  decide

/-- Negative witness 9: MMIO selector-before-access omission, `SHM*` direction violations,
    torn single-pass `config_generation` snapshot rejection, and MMIO `NOTIF_CONFIG_DATA` ban. -/
theorem neg_mmio_selector_shm_torn_config_and_notify_rejected :
    let st0 := initMmioState witnessMmioCfg
    mmioDriverAccessCheck witnessMmioCfg st0 false (mmioOffset .deviceFeatures) 4 = false ∧
    mmioDriverAccessCheck witnessMmioCfg st0 true (mmioOffset .driverFeatures) 4 = false ∧
    stepMmio witnessMmioCfg st0 (.driver (.readReg (mmioOffset .shmSel) 4)) =
      .rejected (.readFromWriteOnlyRegister (mmioOffset .shmSel)) st0 ∧
    stepMmio witnessMmioCfg st0 (.driver (.writeReg (mmioOffset .shmLenLow) 4 0)) =
      .rejected (.writeToReadOnlyRegister (mmioOffset .shmLenLow)) st0 ∧
    stepMmio witnessMmioCfg st0 (.driver (.writeReg (mmioOffset .shmBaseLow) 4 0)) =
      .rejected (.writeToReadOnlyRegister (mmioOffset .shmBaseLow)) st0 ∧
    readConfigU64Snapshot .pci witnessTornConfigTrace 0 1 0 = none ∧
    readConfigU64Snapshot .mmio witnessTornConfigTrace 0 1 0 = none ∧
    decodeDriverNotify .mmio false true false 0 0 4 0 = .error .notifConfigDataUnsupportedOnMmio := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩

/-! ## OASIS VIRTIO 1.4 Device Suspend & `VIRTIO_F_SUSPEND` Polarity Witnesses (§2.1, §3.4, §6) -/

/-- Bitmask containing all 13 OASIS VIRTIO 1.4 §6 device-independent reserved feature bits
    (`28..29, 32..41, 43`). -/
@[expose] def witnessAll13ReservedFeatures : Nat :=
  witnessAll12ReservedFeatures ||| featureBit VIRTIO_F_SUSPEND

set_option maxRecDepth 4096 in
/-- Pure positive witness (VIRTIO 1.4 §3.4, §6): Full Device Suspend/Resume round-trip with
    deferred config-change notification delivery on resume across Lifecycle, PCI (INT#x), and MMIO
    (both during `STATUS_SUSPENDED` AND during `STATUS_SUSPENDING`), used-buffer drain signaling
    during `STATUS_SUSPENDING`, plus `VIRTIO_F_SUSPEND` (bit 43) in `true` polarity on PCI & MMIO. -/
theorem pos_suspend_lifecycle_pci_mmio_and_deferred_cfg_irq :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND
    let lcfg : LifecycleConfig := { kind := .pci, offeredFeatures := feats }
    let lActs : List LifecycleAction :=
      [ .writeStatus STATUS_INIT_ACK.toNat
      , .writeStatus STATUS_INIT_DRIVER.toNat
      , .writeDriverFeatureWord 1 (featureWord feats 1).toNat
      , .writeStatus STATUS_INIT_FEATURES_OK.toNat
      , .writeStatus STATUS_INIT_DRIVER_OK.toNat
      , .writeStatus STATUS_SUSPENDING.toNat
      , .deviceCompleteSuspend true
      , .deviceConfigChange
      , .writeStatus STATUS_SUSPENDING.toNat
      , .deviceCompleteResume true ]
    let lRes := runLifecycleTrace lcfg initLifecycleState lActs
    let lSuspendingActs : List LifecycleAction :=
      [ .writeStatus STATUS_INIT_ACK.toNat
      , .writeStatus STATUS_INIT_DRIVER.toNat
      , .writeDriverFeatureWord 1 (featureWord feats 1).toNat
      , .writeStatus STATUS_INIT_FEATURES_OK.toNat
      , .writeStatus STATUS_INIT_DRIVER_OK.toNat
      , .writeStatus STATUS_SUSPENDING.toNat
      , .deviceConfigChange
      , .deviceCompleteSuspend true
      , .writeStatus STATUS_SUSPENDING.toNat
      , .deviceCompleteResume true ]
    let lSuspendingRes := runLifecycleTrace lcfg initLifecycleState lSuspendingActs
    let pcfg : PciDeviceConfig :=
      { witnessPciCfg with offeredFeatures := feats, msixEnabled := false, msixTableSize := 0 }
    let pActs : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord feats 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .queueSelect) 2 0)
      , .driver (.writeCommon (pciCommonOffset .queueSize) 2 8)
      , .driver (.writeCommon (pciCommonOffset .queueDesc) 4 0x1000)
      , .driver (.writeCommon (pciHighOffset .queueDesc) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDriver) 4 0x2000)
      , .driver (.writeCommon (pciHighOffset .queueDriver) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueDevice) 4 0x3000)
      , .driver (.writeCommon (pciHighOffset .queueDevice) 4 1)
      , .driver (.writeCommon (pciCommonOffset .queueEnable) 2 1)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.signalUsed 0)
      , .device (.completeSuspend true)
      , .device (.updateConfig 0 [0x42])
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.completeResume true) ]
    let pRes := runPciTrace pcfg (initPciState pcfg) pActs
    let pSuspendingRes := runPciTrace pcfg (initPciState pcfg)
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord feats 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.updateConfig 0 [0x43])
      , .device (.completeSuspend true)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.completeResume true) ]
    let mcfg : MmioDeviceConfig := { witnessMmioCfg with offeredFeatures := feats }
    let mActs : List MmioAction :=
      [ .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1)
      , .driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord feats 1).toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeReg (mmioOffset .queueSel) 4 0)
      , .driver (.writeReg (mmioOffset .queueSize) 4 8)
      , .driver (.writeReg (mmioOffset .queueDescLow) 4 0x1000)
      , .driver (.writeReg (mmioOffset .queueDescHigh) 4 1)
      , .driver (.writeReg (mmioOffset .queueDriverLow) 4 0x2000)
      , .driver (.writeReg (mmioOffset .queueDriverHigh) 4 1)
      , .driver (.writeReg (mmioOffset .queueDeviceLow) 4 0x3000)
      , .driver (.writeReg (mmioOffset .queueDeviceHigh) 4 1)
      , .driver (.writeReg (mmioOffset .queueReady) 4 1)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_SUSPENDING.toNat)
      , .device (.signalUsed 0)
      , .device (.completeSuspend true)
      , .device (.updateConfig 0 [0x42])
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_SUSPENDING.toNat)
      , .device (.completeResume true) ]
    let mRes := runMmioTrace mcfg (initMmioState mcfg) mActs
    let mSuspendingRes := runMmioTrace mcfg (initMmioState mcfg)
      [ .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1)
      , .driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord feats 1).toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_SUSPENDING.toNat)
      , .device (.updateConfig 0 [0x43])
      , .device (.completeSuspend true)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_SUSPENDING.toNat)
      , .device (.completeResume true) ]
    driverAcceptedFeaturesValid .pci witnessAll13ReservedFeatures witnessAll13ReservedFeatures [] true = true ∧
    driverAcceptedFeaturesValid .mmio feats feats [] false = true ∧
    hasFeatureBit witnessAll13ReservedFeatures VIRTIO_F_SUSPEND = true ∧
    lRes.1.status = STATUS_INIT_DRIVER_OK ∧
    lRes.1.configChangePending = true ∧
    lSuspendingRes.1.status = STATUS_INIT_DRIVER_OK ∧
    lSuspendingRes.1.configChangePending = true ∧
    pRes.1.status = STATUS_INIT_DRIVER_OK ∧
    pRes.1.isrStatus = (PCI_ISR_QUEUE ||| PCI_ISR_CONFIG) ∧
    pSuspendingRes.1.status = STATUS_INIT_DRIVER_OK ∧
    pSuspendingRes.1.isrStatus = PCI_ISR_CONFIG ∧
    mRes.1.status = STATUS_INIT_DRIVER_OK ∧
    mRes.1.interruptStatus = (MMIO_INT_USED_BUFFER ||| MMIO_INT_CONFIG_CHANGE) ∧
    mSuspendingRes.1.status = STATUS_INIT_DRIVER_OK ∧
    mSuspendingRes.1.interruptStatus = MMIO_INT_CONFIG_CHANGE := by
  decide

set_option maxRecDepth 4096 in
/-- Negative witness (VIRTIO 1.4 §3.4.1 / §3.4.2): Rejects setting `SUSPEND` when
    `VIRTIO_F_SUSPEND` is unnegotiated or before `DRIVER_OK` is set, and witnesses
    `VIRTIO_F_SUSPEND` `false` polarity. -/
theorem neg_suspend_unnegotiated_and_preinit_rejected :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND
    let onlyV1 := featureBit VIRTIO_F_VERSION_1
    let lcfg : LifecycleConfig := { kind := .pci, offeredFeatures := feats }
    let stNoSusp := (runLifecycleTrace { kind := .pci, offeredFeatures := onlyV1 } initLifecycleState
      [ .writeStatus STATUS_INIT_ACK.toNat
      , .writeStatus STATUS_INIT_DRIVER.toNat
      , .writeDriverFeatureWord 1 (featureWord onlyV1 1).toNat
      , .writeStatus STATUS_INIT_FEATURES_OK.toNat
      , .writeStatus STATUS_INIT_DRIVER_OK.toNat ]).1
    let stPreInit := (runLifecycleTrace lcfg initLifecycleState
      [ .writeStatus STATUS_INIT_ACK.toNat
      , .writeStatus STATUS_INIT_DRIVER.toNat
      , .writeDriverFeatureWord 1 (featureWord feats 1).toNat
      , .writeStatus STATUS_INIT_FEATURES_OK.toNat ]).1
    hasFeatureBit onlyV1 VIRTIO_F_SUSPEND = false ∧
    stepLifecycle { kind := .pci, offeredFeatures := onlyV1 } stNoSusp (.writeStatus STATUS_SUSPENDING.toNat) =
      .rejected (.statusError (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING)) stNoSusp ∧
    stepLifecycle lcfg stPreInit (.writeStatus (STATUS_INIT_FEATURES_OK ||| VIRTIO_STATUS_SUSPEND).toNat) =
      .rejected (.statusError (.invalidSequence STATUS_INIT_FEATURES_OK STATUS_SUSPENDED)) stPreInit := by
  decide

set_option maxRecDepth 4096 in
/-- Negative witness (VIRTIO 1.4 §3.4.1 / §3.4.2): While suspended (`STATUS_SUSPENDED`),
    driver config-space writes, driver queue notifications, and device used-buffer notifications
    are rejected, and asynchronous device config changes suppress immediate IRQ delivery. -/
theorem neg_suspend_driver_and_device_quiescence :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND
    let pcfg : PciDeviceConfig :=
      { witnessPciCfg with offeredFeatures := feats, msixEnabled := false, msixTableSize := 0 }
    let stPciSusp := (runPciTrace pcfg (initPciState pcfg)
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord feats 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.completeSuspend true) ]).1
    let stPciCfgWhileSusp := (stepPci pcfg stPciSusp (.device (.updateConfig 0 [0x99]))).state
    stepPci pcfg stPciSusp (.driver (.writeDeviceConfig 0 1 0x55)) =
      .rejected (.configAccessNotAllowed STATUS_SUSPENDED) stPciSusp ∧
    stepPci pcfg stPciSusp (.driver (.notifyQueue 2 0)) =
      .rejected (.notifyBeforeDriverOk STATUS_SUSPENDED) stPciSusp ∧
    stepPci pcfg stPciSusp (.device (.signalUsed 0)) =
      .rejected (.notifyBeforeDriverOk STATUS_SUSPENDED) stPciSusp ∧
    stPciCfgWhileSusp.isrStatus = 0 ∧
    stPciCfgWhileSusp.deferredConfigChange = true := by
  decide

set_option maxRecDepth 4096 in
/-- Negative witness (VIRTIO 1.4 §3.4.2): Rejects premature `.deviceCompleteSuspend` and
    `.deviceCompleteResume` when no corresponding transition is pending (`.suspendTransitionNotPending`),
    and verifies suspend/resume failure latches `DEVICE_NEEDS_RESET` while clearing
    `deferredConfigChange`. -/
theorem neg_suspend_completion_not_pending_and_failure_needs_reset :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND
    let lcfg : LifecycleConfig := { kind := .pci, offeredFeatures := feats }
    let pcfg : PciDeviceConfig :=
      { witnessPciCfg with offeredFeatures := feats, msixEnabled := false, msixTableSize := 0 }
    let stLifeLive := (runLifecycleTrace lcfg initLifecycleState
      [ .writeStatus STATUS_INIT_ACK.toNat
      , .writeStatus STATUS_INIT_DRIVER.toNat
      , .writeDriverFeatureWord 1 (featureWord feats 1).toNat
      , .writeStatus STATUS_INIT_FEATURES_OK.toNat
      , .writeStatus STATUS_INIT_DRIVER_OK.toNat ]).1
    let stPciLive := (runPciTrace pcfg (initPciState pcfg)
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord feats 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER_OK.toNat) ]).1
    let stPciSusp := (runPciTrace pcfg stPciLive
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.completeSuspend true) ]).1
    let stPciSuspFail := (runPciTrace pcfg stPciLive
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.updateConfig 0 [0x77])
      , .device (.completeSuspend false) ]).1
    let stPciResFail := (runPciTrace pcfg stPciSusp
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.completeResume false) ]).1
    stepLifecycle lcfg stLifeLive (.deviceCompleteSuspend true) =
      .rejected (.suspendTransitionNotPending STATUS_INIT_DRIVER_OK) stLifeLive ∧
    stepPci pcfg stPciLive (.device (.completeSuspend true)) =
      .rejected (.suspendTransitionNotPending STATUS_INIT_DRIVER_OK) stPciLive ∧
    stepPci pcfg stPciSusp (.device (.completeResume true)) =
      .rejected (.suspendTransitionNotPending STATUS_SUSPENDED) stPciSusp ∧
    statusHasBit stPciSuspFail.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    stPciSuspFail.deferredConfigChange = false ∧
    statusHasBit stPciResFail.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
  decide

set_option maxRecDepth 4096 in
/-- Negative witness (VIRTIO 1.4 §3.4.1/§3.4.2): While `SUSPEND` is set, non-status control/selector,
    MSI-X vector, `queue_reset = 1`, and `.completeQueueReset` operations are rejected on both PCI
    and MMIO. -/
theorem neg_suspend_blocks_selectors_msix_and_queue_reset :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND ||| featureBit VIRTIO_F_RING_RESET
    let pcfg : PciDeviceConfig :=
      { witnessPciCfg with offeredFeatures := feats, msixEnabled := false, msixTableSize := 0 }
    let mcfg : MmioDeviceConfig :=
      { witnessMmioCfg with offeredFeatures := feats }
    let stPciSusp := (runPciTrace pcfg (initPciState pcfg)
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord feats 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_SUSPENDING.toNat)
      , .device (.completeSuspend true) ]).1
    let stMmioSusp := (runMmioTrace mcfg (initMmioState mcfg)
      [ .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1)
      , .driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord feats 1).toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat)
      , .driver (.writeReg (mmioOffset .status) 4 STATUS_SUSPENDING.toNat)
      , .device (.completeSuspend true) ]).1
    stepPci pcfg stPciSusp (.driver (.writeCommon (pciCommonOffset .queueSelect) 2 0)) =
      .rejected (.configAccessNotAllowed STATUS_SUSPENDED) stPciSusp ∧
    stepPci pcfg stPciSusp (.driver (.writeCommon (pciCommonOffset .configMsixVector) 2 0)) =
      .rejected (.configAccessNotAllowed STATUS_SUSPENDED) stPciSusp ∧
    stepPci pcfg stPciSusp (.driver (.writeCommon (pciCommonOffset .queueReset) 2 1)) =
      .rejected (.queueConfigNotAllowed 0 STATUS_SUSPENDED) stPciSusp ∧
    stepPci pcfg stPciSusp (.device (.completeQueueReset 0)) =
      .rejected (.queueConfigNotAllowed 0 STATUS_SUSPENDED) stPciSusp ∧
    stepMmio mcfg stMmioSusp (.driver (.writeReg (mmioOffset .queueSel) 4 0)) =
      .rejected (.configAccessNotAllowed STATUS_SUSPENDED) stMmioSusp ∧
    stepMmio mcfg stMmioSusp (.driver (.writeReg (mmioOffset .shmSel) 4 0)) =
      .rejected (.configAccessNotAllowed STATUS_SUSPENDED) stMmioSusp ∧
    stepMmio mcfg stMmioSusp (.driver (.writeReg (mmioOffset .queueReset) 4 1)) =
      .rejected (.queueConfigNotAllowed 0 STATUS_SUSPENDED) stMmioSusp ∧
    stepMmio mcfg stMmioSusp (.device (.completeQueueReset 0)) =
      .rejected (.queueConfigNotAllowed 0 STATUS_SUSPENDED) stMmioSusp := by
  decide


/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.status.monotonic_init" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" witness] pos_suspend_lifecycle_pci_mmio_and_deferred_cfg_irq
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" witness] neg_suspend_unnegotiated_and_preinit_rejected
attribute [oasis "lifecycle.suspend.driver_quiescence" witness] pos_suspend_lifecycle_pci_mmio_and_deferred_cfg_irq
attribute [oasis "lifecycle.suspend.driver_quiescence" witness] neg_suspend_driver_and_device_quiescence
attribute [oasis "lifecycle.suspend.driver_quiescence" witness] neg_suspend_blocks_selectors_msix_and_queue_reset
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" witness] pos_suspend_lifecycle_pci_mmio_and_deferred_cfg_irq
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" witness] neg_suspend_unnegotiated_and_preinit_rejected
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" witness] pos_suspend_lifecycle_pci_mmio_and_deferred_cfg_irq
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" witness] neg_suspend_driver_and_device_quiescence
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" witness] neg_suspend_blocks_selectors_msix_and_queue_reset
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" witness] pos_suspend_lifecycle_pci_mmio_and_deferred_cfg_irq
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" witness] neg_suspend_completion_not_pending_and_failure_needs_reset
attribute [oasis "lifecycle.status.monotonic_init" witness] neg_lifecycle_feature_lock_and_mmio_sriov_rejected
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" witness] neg_mmio_32bit_truncation_attacks_rejected
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "lifecycle.notify.no_before_driver_ok" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "lifecycle.notify.no_before_driver_ok" witness] neg_split_non_pow2_and_early_notify_rejected
attribute [oasis "lifecycle.features.driver_subset_and_deps" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.features.driver_subset_and_deps" witness] neg_pci_no_sriov_cap_and_feature_violations
attribute [oasis "lifecycle.features.device_offered_and_features_ok" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.features.device_offered_and_features_ok" witness] neg_pci_no_sriov_cap_and_feature_violations
attribute [oasis "lifecycle.features.immutable_after_features_ok" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.features.immutable_after_features_ok" witness] neg_lifecycle_feature_lock_and_mmio_sriov_rejected
attribute [oasis "lifecycle.features.version_1_required" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.features.version_1_required" witness] neg_pci_no_sriov_cap_and_feature_violations
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" witness] neg_pci_no_sriov_cap_and_feature_violations
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" witness] pos_pci_admin_vq_shared_doorbell_and_notify_combos
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" witness] neg_mmio_selector_shm_torn_config_and_notify_rejected
attribute [oasis "lifecycle.features.vq_feature_projection" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" witness] pos_lifecycle_runTrace_and_all_12_features_both_polarities
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" witness] neg_lifecycle_feature_lock_and_mmio_sriov_rejected
attribute [oasis "config.generation.atomic_snapshot_retry" witness] pos_config_reader_retry_and_bounded_stop
attribute [oasis "config.generation.atomic_snapshot_retry" witness] pos_extra_gen_reader_mandatory
attribute [oasis "config.generation.atomic_snapshot_retry" witness] neg_unchecked_reader_fails_mandatory
attribute [oasis "config.generation.atomic_snapshot_retry" witness] neg_bad_bracket_reader_fails_both
attribute [oasis "config.generation.atomic_snapshot_retry" witness] neg_double_data_reader_fails_mandatory
attribute [oasis "config.generation.bracket_and_retry" witness] pos_config_u64_snapshot_retry_recovery
attribute [oasis "config.generation.bracket_and_retry" witness] pos_config_reader_retry_and_bounded_stop
attribute [oasis "config.generation.bracket_and_retry" witness] neg_mmio_selector_shm_torn_config_and_notify_rejected
attribute [oasis "config.generation.bracket_and_retry" witness] neg_extra_gen_reader_not_recommended
attribute [oasis "config.generation.bracket_and_retry" witness] neg_bad_bracket_reader_fails_both
attribute [oasis "config.generation.device_bump_on_change" witness] pos_config_u64_snapshot_retry_recovery
attribute [oasis "config.generation.device_bump_on_change" witness] neg_mmio_selector_shm_torn_config_and_notify_rejected
attribute [oasis "config.access.width_alignment_and_bounds" witness] pos_config_u64_snapshot_retry_recovery
attribute [oasis "config.access.pre_features_ok_read_only" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "config.access.pre_features_ok_read_only" witness] neg_mmio_placeholder_device_id_zero_aborts
attribute [oasis "bridge.addr64.split_32bit_reassembly" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "bridge.addr64.split_32bit_reassembly" witness] pos_mmio_split_full_lifecycle_and_reset
attribute [oasis "bridge.addr64.split_32bit_reassembly" witness] neg_pci_partial_split_write_rejected_on_enable
attribute [oasis "bridge.queue.reenable_new_config" witness] pos_pci_packed_non_pow2_and_ring_reset
attribute [oasis "pci.common.feature_selectors" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "pci.common.feature_selectors" witness] neg_pci_no_sriov_cap_and_feature_violations
attribute [oasis "pci.common.device_reset_and_sync" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "pci.common.device_reset_and_sync" witness] neg_pci_active_queue_mutation_and_disable_rejected
attribute [oasis "pci.common.queue_reset" witness] pos_pci_packed_non_pow2_and_ring_reset
attribute [oasis "pci.common.queue_size_and_enable" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "pci.common.queue_size_and_enable" witness] pos_pci_packed_non_pow2_and_ring_reset
attribute [oasis "pci.common.queue_size_and_enable" witness] neg_pci_partial_split_write_rejected_on_enable
attribute [oasis "pci.common.queue_size_and_enable" witness] neg_split_non_pow2_and_early_notify_rejected
attribute [oasis "pci.common.post_enable_immutability_and_max_size" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "pci.common.post_enable_immutability_and_max_size" witness] neg_pci_active_queue_mutation_and_disable_rejected
attribute [oasis "pci.common.readonly_fields" witness] pos_pci_admin_vq_shared_doorbell_and_notify_combos
attribute [oasis "pci.common.readonly_fields" witness] neg_pci_admin_vq_and_shared_doorbell_rejected
attribute [oasis "pci.common.admin_vq_bounds" witness] pos_pci_admin_vq_shared_doorbell_and_notify_combos
attribute [oasis "pci.common.admin_vq_bounds" witness] neg_pci_admin_vq_and_shared_doorbell_rejected
attribute [oasis "pci.notify.cap_layout" witness] pos_pci_admin_vq_shared_doorbell_and_notify_combos
attribute [oasis "pci.notify.cap_layout" witness] neg_pci_admin_vq_and_shared_doorbell_rejected
attribute [oasis "pci.notify.width_and_payload_data" witness] pos_pci_admin_vq_shared_doorbell_and_notify_combos
attribute [oasis "pci.notify.notif_config_data_token" witness] pos_pci_admin_vq_shared_doorbell_and_notify_combos
attribute [oasis "pci.notify.notif_config_data_token" witness] neg_pci_admin_vq_and_shared_doorbell_rejected
attribute [oasis "pci.msix.vector_mapping_and_delivery" witness] pos_pci_split_full_lifecycle_and_reset_recovery
attribute [oasis "mmio.probe.magic_version_and_placeholder" witness] pos_mmio_probe_shm_selector_and_selective_w1c
attribute [oasis "mmio.probe.magic_version_and_placeholder" witness] neg_mmio_placeholder_device_id_zero_aborts
attribute [oasis "mmio.regs.width_align_direction_and_selectors" witness] pos_mmio_probe_shm_selector_and_selective_w1c
attribute [oasis "mmio.regs.width_align_direction_and_selectors" witness] neg_mmio_selector_shm_torn_config_and_notify_rejected
attribute [oasis "mmio.regs.full_32bit_no_truncation" witness] pos_mmio_split_full_lifecycle_and_reset
attribute [oasis "mmio.regs.full_32bit_no_truncation" witness] neg_mmio_32bit_truncation_attacks_rejected
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" witness] pos_mmio_split_full_lifecycle_and_reset
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" witness] neg_mmio_32bit_truncation_attacks_rejected
attribute [oasis "mmio.irq.status_ack_and_reset_clear" witness] pos_mmio_split_full_lifecycle_and_reset
attribute [oasis "mmio.irq.status_ack_and_reset_clear" witness] pos_mmio_probe_shm_selector_and_selective_w1c
attribute [oasis "mmio.irq.status_ack_and_reset_clear" witness] neg_mmio_32bit_truncation_attacks_rejected

end LeanVirtio.Transport
