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
# Transport-Bridged §5.4 Entropy Device Proofs (PCI & MMIO)

Proves:
1. Compliant PCI & MMIO factory soundness (`T_entropy_pci_config_valid_mk`,
   `T_entropy_mmio_config_valid_mk`).
2. Zero-size device configuration space invariance & total rejection across reads, writes,
   and `deviceUpdateConfig` including 0-byte updates (`T_entropy_pci_zero_config_space_invariant`,
   `T_entropy_mmio_zero_config_space_invariant`, `T_entropy_pci_zero_config_space_rejected`,
   `T_entropy_mmio_zero_config_space_rejected`, §5.4.4, §2.5).
3. Single-queue (`requestq = 0`) existence enforcement (`T_entropy_pci_only_queue_0_exists`,
   `T_entropy_mmio_only_queue_0_exists`, §5.4.2).
4. End-to-end Split & Packed `requestq` completion soundness (`T_entropy_pci_complete_split_sound`,
   `T_entropy_pci_complete_packed_sound`, `T_entropy_mmio_complete_split_sound`,
   `T_entropy_mmio_complete_packed_sound`, §5.4.6, §2.7.8.2, §2.8.4).
5. Strict readable-buffer fault propagation into `DEVICE_NEEDS_RESET` + halt (`AMB-ENT-01`,
   `T_entropy_pci_readable_fault_triggers_needs_reset`,
   `T_entropy_mmio_readable_fault_triggers_needs_reset`).
6. Explicit-payload completion invariant preservation, RAM confinement, 16-bit Split `reqId`
   overflow non-truncation, and local halted-queue blocking
   (`stepEntropyPciExplicitFill_preserves_inv`, `stepEntropyMmioExplicitFill_preserves_inv`,
    `T_entropy_pci_explicitFill_writes_confined_to_ram`,
    `T_entropy_mmio_explicitFill_writes_confined_to_ram`,
    `T_entropy_pci_explicitFill_reqId_overflow_no_truncation`,
    `T_entropy_mmio_explicitFill_reqId_overflow_no_truncation`,
    `T_entropy_pci_explicitFill_needsReset_blocked`,
    `T_entropy_mmio_explicitFill_needsReset_blocked`).
-/

module

public import LeanVirtio.Spec.Device.Entropy.Runtime
public import LeanVirtio.Proofs.Device.Entropy.Protocol
public import LeanVirtio.Proofs.Device.Runtime
import all LeanVirtio.Proofs.Transport.Pci
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Proofs.Transport.Mmio

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Compliant §5.4 PCI & MMIO Factory Soundness (§5.4.1–§5.4.4, §4.1, §4.2) -/

private theorem hasFeatureBit_or_true_right {a b idx : Nat}
    (h : hasFeatureBit b idx = true) :
    hasFeatureBit (a ||| b) idx = true := by
  rw [hasFeatureBit_iff_testBit] at h ⊢
  rw [Nat.testBit_or, h, Bool.or_true]

/-- **§5.4 PCI Factory Soundness**: `mkEntropyPciConfig` satisfies `entropyProfile.pciConfigValid`
    and `DeviceProfilePciConfigProp` whenever `0 < qMax ≤ MAX_QUEUE_SIZE`, `extraFeatures` contains
    only valid PCI §6 bits, and either `qMax` is a power of two or `VIRTIO_F_RING_PACKED` is offered
    (§4.1.4.3.1, §4.1.4.4.1, §5.4). -/
theorem T_entropy_pci_config_valid_mk
    (ram : RamLayout) (qMax : Nat) (extraFeatures : Nat := 0)
    (msixEnabled : Bool := false) (msixTableSize : Nat := 0) (sriovCap : Bool := false)
    (hPos : 0 < qMax) (hBound : qMax ≤ MAX_QUEUE_SIZE)
    (hPow2OrPacked : hasFeatureBit extraFeatures VIRTIO_F_RING_PACKED = true ∨ isPowerOfTwo qMax = true)
    (hFeat : entropyOfferedFeaturesCheck .pci (featureBit VIRTIO_F_VERSION_1 ||| extraFeatures) sriovCap = true) :
    let cfg := mkEntropyPciConfig ram qMax extraFeatures msixEnabled msixTableSize sriovCap
    entropyProfile.pciConfigValid cfg = true ∧
    DeviceProfilePciConfigProp entropyProfile cfg := by
  have hProp : DeviceProfilePciConfigProp entropyProfile
      (mkEntropyPciConfig ram qMax extraFeatures msixEnabled msixTableSize sriovCap) := by
    refine ⟨by decide, ?_, ?_, by simp [mkEntropyPciConfig, U16_MOD], ?_, Nat.zero_le 0, Or.inr rfl, ?_, ?_⟩
    · exact (DeviceProfile.offeredFeaturesValid_iff entropyProfile .pci _ [] sriovCap).mp hFeat
    · refine ⟨by simp [entropyProfile, ENTROPY_NUM_QUEUES, mkEntropyPciConfig],
              by simp [mkEntropyPciConfig, U16_MOD], ?_, ?_, ?_⟩
      · intro maxQ hMax
        simp only [entropyProfile, ENTROPY_NUM_QUEUES, Option.some.injEq] at hMax
        subst hMax
        simp [mkEntropyPciConfig]
      · intro i hi sz hget
        have hi0 : i = 0 := by simp [entropyProfile, ENTROPY_NUM_QUEUES] at hi; omega
        subst hi0
        simp only [mkEntropyPciConfig, List.getElem?_cons_zero, Option.some.injEq] at hget
        omega
      · intro sz hMem
        simp only [mkEntropyPciConfig, List.mem_singleton] at hMem
        subst hMem
        exact hBound
    · intro sz hMem
      simp only [mkEntropyPciConfig, List.mem_singleton] at hMem
      subst hMem
      rcases hPow2OrPacked with hPack | hPow2
      · exact Or.inr (Or.inl (hasFeatureBit_or_true_right hPack))
      · exact Or.inr (Or.inr hPow2)
    · have hNotif : pciNotifyCapWF
          (hasFeatureBit (featureBit VIRTIO_F_VERSION_1 ||| extraFeatures) VIRTIO_F_NOTIFICATION_DATA)
          0 4096 4 (List.range 1) = true := by
        cases hasFeatureBit (featureBit VIRTIO_F_VERSION_1 ||| extraFeatures) VIRTIO_F_NOTIFICATION_DATA <;>
          decide
      exact (pciNotifyCapWF_iff _ 0 4096 4 (List.range 1)).mp hNotif
    · intro _
      simp [mkEntropyPciConfig, U16_MOD]
  exact ⟨(DeviceProfile.pciConfigValid_iff entropyProfile _).mpr hProp, hProp⟩

/-- **§5.4 MMIO Factory Soundness**: `mkEntropyMmioConfig` satisfies `entropyProfile.mmioConfigValid`
    and `DeviceProfileMmioConfigProp` whenever `0 < qMax ≤ MAX_QUEUE_SIZE` and `extraFeatures`
    contains only valid MMIO §6 bits (§4.2, §5.4). -/
theorem T_entropy_mmio_config_valid_mk
    (ram : RamLayout) (qMax : Nat) (extraFeatures : Nat := 0) (vendorId : BitVec 32 := 0)
    (hPos : 0 < qMax) (hBound : qMax ≤ MAX_QUEUE_SIZE)
    (hFeat : entropyOfferedFeaturesCheck .mmio (featureBit VIRTIO_F_VERSION_1 ||| extraFeatures) false = true) :
    let cfg := mkEntropyMmioConfig ram qMax extraFeatures vendorId
    entropyProfile.mmioConfigValid cfg = true ∧
    DeviceProfileMmioConfigProp entropyProfile cfg := by
  have hProp : DeviceProfileMmioConfigProp entropyProfile
      (mkEntropyMmioConfig ram qMax extraFeatures vendorId) := by
    refine ⟨by decide, rfl, ?_, ?_, Nat.zero_le 0, Or.inr rfl⟩
    · exact (DeviceProfile.offeredFeaturesValid_iff entropyProfile .mmio _ [] false).mp hFeat
    · refine ⟨by simp [entropyProfile, ENTROPY_NUM_QUEUES, mkEntropyMmioConfig],
              by simp [mkEntropyMmioConfig, U16_MOD], ?_, ?_, ?_⟩
      · intro maxQ hMax
        simp only [entropyProfile, ENTROPY_NUM_QUEUES, Option.some.injEq] at hMax
        subst hMax
        simp [mkEntropyMmioConfig]
      · intro i hi sz hget
        have hi0 : i = 0 := by simp [entropyProfile, ENTROPY_NUM_QUEUES] at hi; omega
        subst hi0
        simp only [mkEntropyMmioConfig, List.getElem?_cons_zero, Option.some.injEq] at hget
        omega
      · intro sz hMem
        simp only [mkEntropyMmioConfig, List.mem_singleton] at hMem
        subst hMem
        exact hBound
  exact ⟨(DeviceProfile.mmioConfigValid_iff entropyProfile _).mpr hProp, hProp⟩

/-! ## 2. Zero-Size Configuration Space Invariance & Total Rejection (§5.4.4, §2.5) -/

private theorem ConfigSpaceState.accessValid_empty {kind : TransportKind}
    {cs : ConfigSpaceState kind} (h : cs.deviceConfig = []) (offset width : Nat) :
    cs.accessValid offset width = false := by
  simp [ConfigSpaceState.accessValid, h]
  omega

private theorem ConfigSpaceState.readLE?_empty {kind : TransportKind}
    {cs : ConfigSpaceState kind} (h : cs.deviceConfig = []) (offset width : Nat) :
    cs.readLE? offset width = none := by
  simp [ConfigSpaceState.readLE?, ConfigSpaceState.accessValid_empty h]

private theorem ConfigSpaceState.writeLE?_empty {kind : TransportKind}
    {cs : ConfigSpaceState kind} (h : cs.deviceConfig = []) (offset width val : Nat) :
    cs.writeLE? offset width val = none := by
  simp [ConfigSpaceState.writeLE?, ConfigSpaceState.accessValid_empty h]

private theorem deliverPciQueueIrq_configSpace (cfg : PciDeviceConfig) (st : PciState) (qIdx : Nat) :
    (deliverPciQueueIrq cfg st qIdx).configSpace = st.configSpace := by
  unfold deliverPciQueueIrq
  repeat (first | rfl | split)

private theorem deliverPciConfigIrq_configSpace (cfg : PciDeviceConfig) (st : PciState) :
    (deliverPciConfigIrq cfg st).configSpace = st.configSpace := by
  unfold deliverPciConfigIrq
  repeat (first | rfl | split)

private theorem stepPci_deviceSignalNeedsReset_configSpace (cfg : PciDeviceConfig) (st : PciState) :
    (stepPci cfg st (.device .signalNeedsReset)).state.configSpace = st.configSpace := by
  unfold stepPci
  dsimp only [PciStepOutcome.state]
  cases hDrv : statusHasBit st.status VIRTIO_STATUS_DRIVER_OK with
  | true =>
    simp only [↓reduceIte]
    exact deliverPciConfigIrq_configSpace cfg _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]

private theorem stepPciBridgedQueueOp_configSpace
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (qIdx : Nat) (op : BridgedQueueOp) :
    (stepPciBridgedQueueOp cfg pol bs qIdx op).1.transport.configSpace = bs.transport.configSpace := by
  unfold stepPciBridgedQueueOp
  cases lookupPciQueue? cfg bs.transport qIdx with
  | none => dsimp only; repeat (first | rfl | split)
  | some q =>
    dsimp only
    split
    · repeat (first | rfl | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => rfl
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => rfl
          | split act =>
            dsimp only
            cases (stepSplitQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> simp [stepPci_deviceSignalNeedsReset_configSpace, deliverPciQueueIrq_configSpace])
            | _ =>
              dsimp only; split <;> simp [stepPci_deviceSignalNeedsReset_configSpace]
        | packed st =>
          cases op with
          | split _ => rfl
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> simp [stepPci_deviceSignalNeedsReset_configSpace, deliverPciQueueIrq_configSpace])
            | _ =>
              dsimp only; split <;> simp [stepPci_deviceSignalNeedsReset_configSpace]

private theorem latchPciDeviceFault_configSpace (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) :
    (latchPciDeviceFault cfg bs qIdx).1.transport.configSpace = bs.transport.configSpace := by
  unfold latchPciDeviceFault
  dsimp only
  split
  · exact stepPci_deviceSignalNeedsReset_configSpace cfg bs.transport
  · rfl

private theorem stepPciReadCommon_state (cfg : PciDeviceConfig) (st : PciState) (offset width : Nat) :
    (stepPciReadCommon cfg st offset width).state = st := by
  unfold stepPciReadCommon
  repeat (first | rfl | split)

private theorem updatePciQueue_configSpace (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) :
    (updatePciQueue cfg st qIdx upd).configSpace = st.configSpace := by
  unfold updatePciQueue
  split
  · rfl
  · split <;> rfl

private theorem writePciQueueAddrHalf_configSpace (cfg : PciDeviceConfig) (st : PciState)
    (upd : QueueSlotConfig → QueueSlotConfig) :
    (writePciQueueAddrHalf cfg st upd).state.configSpace = st.configSpace := by
  unfold writePciQueueAddrHalf
  dsimp only
  repeat (first | rfl | exact updatePciQueue_configSpace cfg st _ _ | split)

private theorem stepPciWriteCommon_configSpace (cfg : PciDeviceConfig) (st : PciState) (offset width val : Nat) :
    (stepPciWriteCommon cfg st offset width val).state.configSpace = st.configSpace := by
  unfold stepPciWriteCommon
  dsimp only
  repeat (first
    | rfl
    | exact writePciQueueAddrHalf_configSpace cfg st _
    | exact updatePciQueue_configSpace cfg st _ _
    | (dsimp only; cases validateStatusWrite st.status val _ _ <;> rfl)
    | split)

/-- **§5.4.4 PCI Zero-Config-Space Total Invariance**:
    If a PCI Entropy device starts with an empty config space (`deviceConfig = []`), EVERY
    `PciDeviceAction` preserves the exact `ConfigSpaceState` (both `deviceConfig = []` and unchanged
    `configGeneration`). -/
theorem T_entropy_pci_zero_config_space_invariant
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyPciState) (act : PciDeviceAction)
    (hEmpty : ds.bridged.transport.configSpace.deviceConfig = [])
    (hNoPending : ds.bridged.transport.pendingConfigSpace = none) :
    (stepEntropyPci entCfg pciCfg pol ds act).1.bridged.transport.configSpace =
      ds.bridged.transport.configSpace := by
  unfold stepEntropyPci stepPciDevice
  cases act with
  | transport tAct memAvailIdx =>
    have hStepPci : ∀ a : PciAction,
        (match a with
          | .device (.updateConfig _ _) => True
          | _ => (stepPci pciCfg ds.bridged.transport a).state.configSpace = ds.bridged.transport.configSpace) := by
      intro a
      rcases a with op | op <;> cases op
      case device.updateConfig _ _ => trivial
      case driver.readCommon offset width =>
        exact congrArg PciState.configSpace (stepPciReadCommon_state pciCfg ds.bridged.transport offset width)
      case driver.writeCommon offset width val =>
        exact stepPciWriteCommon_configSpace pciCfg ds.bridged.transport offset width val
      case driver.readIsr =>
        unfold stepPci; rfl
      case driver.notifyQueue width rawVal =>
        unfold stepPci; dsimp only
        repeat (first | rfl | split)
      case driver.readDeviceConfig offset width =>
        unfold stepPci; dsimp only; split
        · rfl
        · rw [ConfigSpaceState.readLE?_empty hEmpty]; rfl
      case driver.writeDeviceConfig offset width val =>
        have hW : ds.bridged.transport.configSpace.writeLE? offset width val = none := by
          exact ConfigSpaceState.writeLE?_empty hEmpty offset width val
        unfold stepPci; dsimp only; split
        · rfl
        · rw [hW]; rfl
      case device.signalUsed qIdx =>
        unfold stepPci; dsimp only
        split
        · rfl
        · cases lookupPciQueue? pciCfg ds.bridged.transport qIdx with
          | none => rfl
          | some q =>
            dsimp only
            split
            · exact deliverPciQueueIrq_configSpace pciCfg ds.bridged.transport qIdx
            · rfl
      case device.signalNeedsReset =>
        exact stepPci_deviceSignalNeedsReset_configSpace pciCfg ds.bridged.transport
      case device.completeQueueReset qIdx =>
        unfold stepPci; dsimp only; split
        · rfl
        · cases lookupPciQueue? pciCfg ds.bridged.transport qIdx with
          | none => rfl
          | some _ =>
            dsimp only; split
            · exact updatePciQueue_configSpace pciCfg ds.bridged.transport qIdx _
            · rfl
      case device.completeSuspend succeeded =>
        unfold stepPci; dsimp only
        split
        · cases succeeded
          · simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
            exact deliverPciConfigIrq_configSpace pciCfg _
          · simp only [↓reduceIte, PciStepOutcome.state]
        · rfl
      case device.completeResume succeeded =>
        unfold stepPci; dsimp only
        split
        · cases succeeded
          · simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
            exact deliverPciConfigIrq_configSpace pciCfg _
          · simp only [↓reduceIte, hNoPending, Option.getD_none]
            split
            · exact deliverPciConfigIrq_configSpace pciCfg _
            · rfl
        · rfl
    rcases tAct with op | op <;> cases op
    case device.updateConfig offset newBytes =>
      simp [entropyProtocol, entropyProfile]
    case driver.writeCommon offset width val =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · rfl
      · have hEq : (stepPci pciCfg ds.bridged.transport (.driver (.writeCommon offset width val))).state.configSpace =
            ds.bridged.transport.configSpace := hStepPci (.driver (.writeCommon offset width val))
        have hBrCs : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.transport.configSpace =
            ds.bridged.transport.configSpace := by
          unfold stepPciBridged
          cases hOut : stepPci pciCfg ds.bridged.transport (.driver (.writeCommon offset width val)) with
          | ok t' =>
            rw [hOut] at hEq; dsimp only [PciStepOutcome.state] at hEq
            dsimp only
            split
            · exact hEq
            · split
              · cases lookupPciQueue? pciCfg t' ds.bridged.transport.queueSelect.toNat <;> exact hEq
              · exact hEq
          | readOk _ t' | featuresRejected t' | rejected _ t' =>
            rw [hOut] at hEq; exact hEq
        cases hOut : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).2.1 with
        | ok t' =>
          dsimp only
          split
          · split
            · exact hBrCs
            · simp only [entropyProtocol]
              cases hCs : ds.bridged.transport.configSpace with
              | mk bs gen dirty =>
                simp only [hCs] at hEmpty hBrCs
                subst hEmpty
                have hGen : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.transport.configSpace.configGeneration = gen := by
                  rw [hBrCs]
                have hDirty : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.transport.configSpace.dirty = dirty := by
                  rw [hBrCs]
                simp [hGen, hDirty]
          · split
            · split <;> exact hBrCs
            · exact hBrCs
        | readOk _ _ | featuresRejected _ | rejected _ _ => exact hBrCs
    case driver.notifyQueue width rawVal =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.driver (.notifyQueue width rawVal))).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.driver (.notifyQueue width rawVal))
      cases hOut : stepPci pciCfg ds.bridged.transport (.driver (.notifyQueue width rawVal)) with
      | ok t' =>
        rw [hOut] at hEq; dsimp only [PciStepOutcome.state] at hEq
        dsimp only
        cases resolvePciNotifyQueueIdx pciCfg t' rawVal with
        | none => exact hEq
        | some qIdx =>
          dsimp only
          cases lookupActiveQueue ds.bridged.activeQueues qIdx with
          | none => exact hEq
          | some aq =>
            cases aq <;> exact (stepPciBridgedQueueOp_configSpace pciCfg pol _ qIdx _).trans hEq
      | readOk _ t' | featuresRejected t' | rejected _ t' =>
        rw [hOut] at hEq; exact hEq
    case driver.readCommon offset width =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.driver (.readCommon offset width))).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.driver (.readCommon offset width))
      cases hOut : stepPci pciCfg ds.bridged.transport (.driver (.readCommon offset width)) <;> (rw [hOut] at hEq; exact hEq)
    case driver.readIsr =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.driver .readIsr)).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.driver .readIsr)
      cases hOut : stepPci pciCfg ds.bridged.transport (.driver .readIsr) <;> (rw [hOut] at hEq; exact hEq)
    case driver.readDeviceConfig offset width =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.driver (.readDeviceConfig offset width))).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.driver (.readDeviceConfig offset width))
      cases hOut : stepPci pciCfg ds.bridged.transport (.driver (.readDeviceConfig offset width)) <;> (rw [hOut] at hEq; exact hEq)
    case driver.writeDeviceConfig offset width val =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.driver (.writeDeviceConfig offset width val))).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.driver (.writeDeviceConfig offset width val))
      cases hOut : stepPci pciCfg ds.bridged.transport (.driver (.writeDeviceConfig offset width val)) <;> (rw [hOut] at hEq; exact hEq)
    case device.signalUsed qIdx =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.device (.signalUsed qIdx))).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.device (.signalUsed qIdx))
      cases hOut : stepPci pciCfg ds.bridged.transport (.device (.signalUsed qIdx)) <;> (rw [hOut] at hEq; exact hEq)
    case device.signalNeedsReset =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq := stepPci_deviceSignalNeedsReset_configSpace pciCfg ds.bridged.transport
      cases hOut : stepPci pciCfg ds.bridged.transport (.device .signalNeedsReset) <;> (rw [hOut] at hEq; exact hEq)
    case device.completeQueueReset qIdx =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.device (.completeQueueReset qIdx))).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.device (.completeQueueReset qIdx))
      cases hOut : stepPci pciCfg ds.bridged.transport (.device (.completeQueueReset qIdx)) <;> (rw [hOut] at hEq; exact hEq)
    case device.completeSuspend succeeded =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.device (.completeSuspend succeeded))).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.device (.completeSuspend succeeded))
      cases hOut : stepPci pciCfg ds.bridged.transport (.device (.completeSuspend succeeded)) with
      | ok t' =>
        rw [hOut] at hEq; dsimp only [PciStepOutcome.state] at hEq
        dsimp only; split
        · rfl
        · exact hEq
      | readOk _ t' | featuresRejected t' | rejected _ t' => rw [hOut] at hEq; exact hEq
    case device.completeResume succeeded =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepPciBridged
      have hEq : (stepPci pciCfg ds.bridged.transport (.device (.completeResume succeeded))).state.configSpace =
          ds.bridged.transport.configSpace := hStepPci (.device (.completeResume succeeded))
      cases hOut : stepPci pciCfg ds.bridged.transport (.device (.completeResume succeeded)) <;> (rw [hOut] at hEq; exact hEq)
  | queue qAct =>
    have hCompSplit : ∀ (s : EntropyPciState) (qIdx : Nat) (headIdx : BitVec 16),
        (stepPciDeviceCompleteSplit (entropyProtocol entCfg) pciCfg pol s qIdx headIdx).1.bridged.transport.configSpace =
          s.bridged.transport.configSpace := by
      intro s qIdx headIdx
      unfold stepPciDeviceCompleteSplit
      cases s.bridged.transport.queues[qIdx]? with
      | none => dsimp only; split <;> rfl
      | some q =>
        dsimp only; split
        · split <;> rfl
        · cases lookupActiveQueue s.bridged.activeQueues qIdx with
          | none => rfl
          | some aq =>
            cases aq with
            | packed _ => rfl
            | split st =>
              dsimp only; split
              · rfl
              · cases lookupSplitInFlight s.bridged.activeQueues qIdx headIdx with
                | none =>
                  dsimp only; split <;> exact stepPciBridgedQueueOp_configSpace pciCfg pol s.bridged qIdx _
                | some req =>
                  dsimp only; split
                  · split <;> exact stepPciBridgedQueueOp_configSpace pciCfg pol s.bridged qIdx _
                  · cases execDeviceProtocolChain (entropyProtocol entCfg) s.devState s.mem qIdx req.readable req.writable with
                    | deferred _ _ => rfl
                    | faulted _ _ _ => exact latchPciDeviceFault_configSpace pciCfg s.bridged qIdx
                    | completed _ _ _ =>
                      dsimp only; split <;> exact stepPciBridgedQueueOp_configSpace pciCfg pol s.bridged qIdx _
    have hCompPacked : ∀ (s : EntropyPciState) (qIdx : Nat) (bufId : Nat),
        (stepPciDeviceCompletePacked (entropyProtocol entCfg) pciCfg pol s qIdx bufId).1.bridged.transport.configSpace =
          s.bridged.transport.configSpace := by
      intro s qIdx bufId
      unfold stepPciDeviceCompletePacked
      cases s.bridged.transport.queues[qIdx]? with
      | none => dsimp only; split <;> rfl
      | some q =>
        dsimp only; split
        · split <;> rfl
        · cases lookupActiveQueue s.bridged.activeQueues qIdx with
          | none => rfl
          | some aq =>
            cases aq with
            | split _ => rfl
            | packed st =>
              dsimp only; split
              · rfl
              · cases lookupPackedInFlight s.bridged.activeQueues qIdx bufId with
                | none =>
                  dsimp only; split <;> exact stepPciBridgedQueueOp_configSpace pciCfg pol s.bridged qIdx _
                | some req =>
                  dsimp only; split
                  · split <;> exact stepPciBridgedQueueOp_configSpace pciCfg pol s.bridged qIdx _
                  · cases execDeviceProtocolChain (entropyProtocol entCfg) s.devState s.mem qIdx req.readable req.writable with
                    | deferred _ _ => rfl
                    | faulted _ _ _ => exact latchPciDeviceFault_configSpace pciCfg s.bridged qIdx
                    | completed _ _ _ =>
                      dsimp only; split <;> exact stepPciBridgedQueueOp_configSpace pciCfg pol s.bridged qIdx _
    cases qAct with
    | popSplit qIdx _ _ _ _ =>
      simp only [stepPciDeviceQueue, entropyProtocol, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact stepPciBridgedQueueOp_configSpace pciCfg pol ds.bridged qIdx _
    | completeSplit qIdx headIdx => exact hCompSplit ds qIdx headIdx
    | checkSplitNotify qIdx _ _ => exact stepPciBridgedQueueOp_configSpace pciCfg pol ds.bridged qIdx _
    | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
      simp only [stepPciDeviceQueue, entropyProtocol, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dDescs iDescs).1.bridged.transport.configSpace =
          ds.bridged.transport.configSpace := stepPciBridgedQueueOp_configSpace pciCfg pol ds.bridged qIdx _
      exact serveSplit_step_prop (P := fun s => s.bridged.transport.configSpace = ds.bridged.transport.configSpace)
        (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dDescs iDescs)
        (fun req => stepPciDeviceCompleteSplit (entropyProtocol entCfg) pciCfg pol
          (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
        (fun s => stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aFlags uEv)
        h1
        (fun req _ => (hCompSplit _ qIdx req.headIdx).trans h1)
        (fun req _ _ _ _ =>
          (stepPciBridgedQueueOp_configSpace pciCfg pol _ qIdx _).trans ((hCompSplit _ qIdx req.headIdx).trans h1))
    | popPacked qIdx _ _ =>
      simp only [stepPciDeviceQueue, entropyProtocol, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact stepPciBridgedQueueOp_configSpace pciCfg pol ds.bridged qIdx _
    | completePacked qIdx bufId => exact hCompPacked ds qIdx bufId
    | checkPackedNotify qIdx _ _ => exact stepPciBridgedQueueOp_configSpace pciCfg pol ds.bridged qIdx _
    | servePacked qIdx dDescs iDescs mode evOff =>
      simp only [stepPciDeviceQueue, entropyProtocol, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : (stepPciDevicePopPacked pciCfg pol ds qIdx dDescs iDescs).1.bridged.transport.configSpace =
          ds.bridged.transport.configSpace := stepPciBridgedQueueOp_configSpace pciCfg pol ds.bridged qIdx _
      exact servePacked_step_prop (P := fun s => s.bridged.transport.configSpace = ds.bridged.transport.configSpace)
        (stepPciDevicePopPacked pciCfg pol ds qIdx dDescs iDescs)
        (fun req => stepPciDeviceCompletePacked (entropyProtocol entCfg) pciCfg pol
          (stepPciDevicePopPacked pciCfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
        (fun s => stepPciDeviceCheckPackedNotify pciCfg pol s qIdx mode evOff)
        h1
        (fun req _ => (hCompPacked _ qIdx req.bufferId).trans h1)
        (fun req _ _ _ _ _ =>
          (stepPciBridgedQueueOp_configSpace pciCfg pol _ qIdx _).trans ((hCompPacked _ qIdx req.bufferId).trans h1))

private theorem stepMmio_deviceSignalNeedsReset_configSpace (cfg : MmioDeviceConfig) (st : MmioState) :
    (stepMmio cfg st (.device .signalNeedsReset)).state.configSpace = st.configSpace := by
  unfold stepMmio
  rfl

private theorem stepMmioBridgedQueueOp_configSpace
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (qIdx : Nat) (op : BridgedQueueOp) :
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).1.transport.configSpace = bs.transport.configSpace := by
  unfold stepMmioBridgedQueueOp
  cases bs.transport.queues[qIdx]? with
  | none => dsimp only; repeat (first | rfl | split)
  | some q =>
    dsimp only
    split
    · repeat (first | rfl | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => rfl
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => rfl
          | split act =>
            dsimp only
            cases (stepSplitQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_configSpace])
            | _ =>
              dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_configSpace]
        | packed st =>
          cases op with
          | split _ => rfl
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_configSpace])
            | _ =>
              dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_configSpace]

private theorem latchMmioDeviceFault_configSpace (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) :
    (latchMmioDeviceFault cfg bs qIdx).1.transport.configSpace = bs.transport.configSpace := by
  unfold latchMmioDeviceFault
  dsimp only
  split
  · exact stepMmio_deviceSignalNeedsReset_configSpace cfg bs.transport
  · rfl

private theorem stepMmioRead_state (cfg : MmioDeviceConfig) (st : MmioState) (offset width : Nat)
    (hEmpty : st.configSpace.deviceConfig = []) :
    (stepMmioRead cfg st offset width).state = st := by
  unfold stepMmioRead
  rw [ConfigSpaceState.readLE?_empty hEmpty]
  repeat (first | rfl | split | (cases st.queues[st.queueSelect.toNat]? <;> rfl) | (cases st.shmRegions[st.shmSel]? <;> rfl))

private theorem writeMmioQueueAddrHalf_configSpace (st : MmioState) (upd : QueueSlotConfig → QueueSlotConfig) :
    (writeMmioQueueAddrHalf st upd).state.configSpace = st.configSpace := by
  unfold writeMmioQueueAddrHalf
  dsimp only
  repeat (first | rfl | split)

private theorem stepMmioWrite_configSpace
    (cfg : MmioDeviceConfig) (st : MmioState) (offset width val : Nat)
    (hEmpty : st.configSpace.deviceConfig = []) :
    (stepMmioWrite cfg st offset width val).state.configSpace = st.configSpace := by
  unfold stepMmioWrite
  split
  · rfl
  · split
    · split
      · rfl
      · have hW : st.configSpace.writeLE? (offset - mmioRegisterLayout.size) width val = none := by
          exact ConfigSpaceState.writeLE?_empty hEmpty (offset - mmioRegisterLayout.size) width val
        rw [hW]; rfl
    · split
      · rfl
      · dsimp only
        split <;>
          first
          | rfl
          | exact writeMmioQueueAddrHalf_configSpace st _
          | (cases validateStatusWrite st.status (BitVec.ofNat 32 val).toNat _ _ <;> rfl)
          | (split <;> rfl)
          | (cases st.queues[st.queueSelect.toNat]? with | none => rfl | some _ => dsimp only; repeat (first | rfl | split))
          | (split; · rfl; · cases st.queues[if hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA then (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD]? with | none => rfl | some _ => dsimp only; split <;> rfl)
          | (repeat (first | rfl | split | (cases st.queues[st.queueSelect.toNat]? <;> rfl)))

/-- **§5.4.4 MMIO Zero-Config-Space Total Invariance**:
    If an MMIO Entropy device starts with an empty config space (`deviceConfig = []`), EVERY
    `MmioDeviceAction` preserves the exact `ConfigSpaceState` (both `deviceConfig = []` and unchanged
    `configGeneration`). -/
theorem T_entropy_mmio_zero_config_space_invariant
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyMmioState) (act : MmioDeviceAction)
    (hEmpty : ds.bridged.transport.configSpace.deviceConfig = [])
    (hNoPending : ds.bridged.transport.pendingConfigSpace = none) :
    (stepEntropyMmio entCfg mmioCfg pol ds act).1.bridged.transport.configSpace =
      ds.bridged.transport.configSpace := by
  unfold stepEntropyMmio stepMmioDevice
  cases act with
  | transport tAct memAvailIdx =>
    have hStepMmio : ∀ a : MmioAction,
        (match a with
          | .device (.updateConfig _ _) => True
          | _ => (stepMmio mmioCfg ds.bridged.transport a).state.configSpace = ds.bridged.transport.configSpace) := by
      intro a
      rcases a with op | op <;> cases op
      case device.updateConfig _ _ => trivial
      case driver.readReg offset width =>
        exact congrArg MmioState.configSpace (stepMmioRead_state mmioCfg ds.bridged.transport offset width hEmpty)
      case driver.writeReg offset width val =>
        exact stepMmioWrite_configSpace mmioCfg ds.bridged.transport offset width val hEmpty
      case device.signalUsed qIdx =>
        unfold stepMmio; dsimp only; split
        · rfl
        · cases ds.bridged.transport.queues[qIdx]? with
          | none => rfl
          | some _ => dsimp only; split <;> rfl
      case device.signalNeedsReset =>
        exact stepMmio_deviceSignalNeedsReset_configSpace mmioCfg ds.bridged.transport
      case device.completeQueueReset qIdx =>
        unfold stepMmio; dsimp only; split
        · rfl
        · cases ds.bridged.transport.queues[qIdx]? with
          | none => rfl
          | some _ => dsimp only; split <;> rfl
      case device.completeSuspend succeeded =>
        unfold stepMmio; dsimp only; split
        · cases succeeded <;> rfl
        · rfl
      case device.completeResume succeeded =>
        unfold stepMmio; dsimp only; split
        · cases succeeded
          · rfl
          · simp [MmioStepOutcome.state, hNoPending]
        · rfl
    rcases tAct with op | op <;> cases op
    case device.updateConfig offset newBytes =>
      simp [entropyProtocol, entropyProfile]
    case driver.writeReg offset width val =>
      have hBrCs : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.configSpace =
          ds.bridged.transport.configSpace := by
        have hEq : (stepMmio mmioCfg ds.bridged.transport (.driver (.writeReg offset width val))).state.configSpace =
            ds.bridged.transport.configSpace := hStepMmio (.driver (.writeReg offset width val))
        unfold stepMmioBridged
        cases hOut : stepMmio mmioCfg ds.bridged.transport (.driver (.writeReg offset width val)) with
        | ok t' =>
          rw [hOut] at hEq; dsimp only [MmioStepOutcome.state] at hEq
          dsimp only
          split
          · exact hEq
          · split
            · cases t'.queues[ds.bridged.transport.queueSelect.toNat]? <;> exact hEq
            · split
              · exact hEq
              · split
                · exact hEq
                · split
                  · let qIdx := if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                        (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD
                    cases lookupActiveQueue ds.bridged.activeQueues qIdx with
                    | none => exact hEq
                    | some aq =>
                      cases aq <;> exact (stepMmioBridgedQueueOp_configSpace mmioCfg pol _ qIdx _).trans hEq
                  · exact hEq
        | readOk _ t' | featuresRejected t' | rejected _ t' =>
          rw [hOut] at hEq; exact hEq
      have hOnCW : ∀ cfgOff,
          (entropyProtocol entCfg).onConfigWrite mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig ds.devState cfgOff width val =
          .delegateTransport := fun _ => rfl
      dsimp only
      by_cases hC : mmioRegisterLayout.size ≤ offset
      · simp only [hC, hOnCW, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · cases hOut : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).2.1 with
          | ok t' =>
            dsimp only
            split
            · split
              · exact hBrCs
              · simp only [entropyProtocol]
                cases hCs : ds.bridged.transport.configSpace with
                | mk bs gen dirty =>
                  simp only [hCs] at hEmpty hBrCs
                  subst hEmpty
                  have hGen : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.configSpace.configGeneration = gen := by
                    rw [hBrCs]
                  have hDirty : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.configSpace.dirty = dirty := by
                    rw [hBrCs]
                  simp [hGen, hDirty]
            · split
              · split <;> exact hBrCs
              · exact hBrCs
          | readOk _ _ | featuresRejected _ | rejected _ _ => exact hBrCs
      · simp only [hC, Bool.false_eq_true, ↓reduceIte]
        split
        · rfl
        · cases hOut : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).2.1 with
          | ok t' =>
            dsimp only
            split
            · split
              · exact hBrCs
              · simp only [entropyProtocol]
                cases hCs : ds.bridged.transport.configSpace with
                | mk bs gen dirty =>
                  simp only [hCs] at hEmpty hBrCs
                  subst hEmpty
                  have hGen : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.configSpace.configGeneration = gen := by
                    rw [hBrCs]
                  have hDirty : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.configSpace.dirty = dirty := by
                    rw [hBrCs]
                  simp [hGen, hDirty]
            · split
              · split <;> exact hBrCs
              · exact hBrCs
          | readOk _ _ | featuresRejected _ | rejected _ _ => exact hBrCs
    case driver.readReg offset width =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepMmioBridged
      have hEq : (stepMmio mmioCfg ds.bridged.transport (.driver (.readReg offset width))).state.configSpace =
          ds.bridged.transport.configSpace := hStepMmio (.driver (.readReg offset width))
      cases hOut : stepMmio mmioCfg ds.bridged.transport (.driver (.readReg offset width)) <;> (rw [hOut] at hEq; exact hEq)
    case device.signalUsed qIdx =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepMmioBridged
      have hEq : (stepMmio mmioCfg ds.bridged.transport (.device (.signalUsed qIdx))).state.configSpace =
          ds.bridged.transport.configSpace := hStepMmio (.device (.signalUsed qIdx))
      cases hOut : stepMmio mmioCfg ds.bridged.transport (.device (.signalUsed qIdx)) <;> (rw [hOut] at hEq; exact hEq)
    case device.signalNeedsReset =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepMmioBridged
      have hEq := stepMmio_deviceSignalNeedsReset_configSpace mmioCfg ds.bridged.transport
      cases hOut : stepMmio mmioCfg ds.bridged.transport (.device .signalNeedsReset) <;> (rw [hOut] at hEq; exact hEq)
    case device.completeQueueReset qIdx =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepMmioBridged
      have hEq : (stepMmio mmioCfg ds.bridged.transport (.device (.completeQueueReset qIdx))).state.configSpace =
          ds.bridged.transport.configSpace := hStepMmio (.device (.completeQueueReset qIdx))
      cases hOut : stepMmio mmioCfg ds.bridged.transport (.device (.completeQueueReset qIdx)) <;> (rw [hOut] at hEq; exact hEq)
    case device.completeSuspend succeeded =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepMmioBridged
      have hEq : (stepMmio mmioCfg ds.bridged.transport (.device (.completeSuspend succeeded))).state.configSpace =
          ds.bridged.transport.configSpace := hStepMmio (.device (.completeSuspend succeeded))
      cases hOut : stepMmio mmioCfg ds.bridged.transport (.device (.completeSuspend succeeded)) with
      | ok t' =>
        rw [hOut] at hEq; dsimp only [MmioStepOutcome.state] at hEq
        dsimp only; split
        · rfl
        · exact hEq
      | readOk _ t' | featuresRejected t' | rejected _ t' => rw [hOut] at hEq; exact hEq
    case device.completeResume succeeded =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold stepMmioBridged
      have hEq : (stepMmio mmioCfg ds.bridged.transport (.device (.completeResume succeeded))).state.configSpace =
          ds.bridged.transport.configSpace := hStepMmio (.device (.completeResume succeeded))
      cases hOut : stepMmio mmioCfg ds.bridged.transport (.device (.completeResume succeeded)) <;> (rw [hOut] at hEq; exact hEq)
  | queue qAct =>
    have hCompSplit : ∀ (s : EntropyMmioState) (qIdx : Nat) (headIdx : BitVec 16),
        (stepMmioDeviceCompleteSplit (entropyProtocol entCfg) mmioCfg pol s qIdx headIdx).1.bridged.transport.configSpace =
          s.bridged.transport.configSpace := by
      intro s qIdx headIdx
      unfold stepMmioDeviceCompleteSplit
      cases s.bridged.transport.queues[qIdx]? with
      | none => dsimp only; split <;> rfl
      | some q =>
        dsimp only; split
        · split <;> rfl
        · cases lookupActiveQueue s.bridged.activeQueues qIdx with
          | none => rfl
          | some aq =>
            cases aq with
            | packed _ => rfl
            | split st =>
              dsimp only; split
              · rfl
              · cases lookupSplitInFlight s.bridged.activeQueues qIdx headIdx with
                | none =>
                  dsimp only; split <;> exact stepMmioBridgedQueueOp_configSpace mmioCfg pol s.bridged qIdx _
                | some req =>
                  dsimp only; split
                  · split <;> exact stepMmioBridgedQueueOp_configSpace mmioCfg pol s.bridged qIdx _
                  · cases execDeviceProtocolChain (entropyProtocol entCfg) s.devState s.mem qIdx req.readable req.writable with
                    | deferred _ _ => rfl
                    | faulted _ _ _ => exact latchMmioDeviceFault_configSpace mmioCfg s.bridged qIdx
                    | completed _ _ _ =>
                      dsimp only; split <;> exact stepMmioBridgedQueueOp_configSpace mmioCfg pol s.bridged qIdx _
    have hCompPacked : ∀ (s : EntropyMmioState) (qIdx : Nat) (bufId : Nat),
        (stepMmioDeviceCompletePacked (entropyProtocol entCfg) mmioCfg pol s qIdx bufId).1.bridged.transport.configSpace =
          s.bridged.transport.configSpace := by
      intro s qIdx bufId
      unfold stepMmioDeviceCompletePacked
      cases s.bridged.transport.queues[qIdx]? with
      | none => dsimp only; split <;> rfl
      | some q =>
        dsimp only; split
        · split <;> rfl
        · cases lookupActiveQueue s.bridged.activeQueues qIdx with
          | none => rfl
          | some aq =>
            cases aq with
            | split _ => rfl
            | packed st =>
              dsimp only; split
              · rfl
              · cases lookupPackedInFlight s.bridged.activeQueues qIdx bufId with
                | none =>
                  dsimp only; split <;> exact stepMmioBridgedQueueOp_configSpace mmioCfg pol s.bridged qIdx _
                | some req =>
                  dsimp only; split
                  · split <;> exact stepMmioBridgedQueueOp_configSpace mmioCfg pol s.bridged qIdx _
                  · cases execDeviceProtocolChain (entropyProtocol entCfg) s.devState s.mem qIdx req.readable req.writable with
                    | deferred _ _ => rfl
                    | faulted _ _ _ => exact latchMmioDeviceFault_configSpace mmioCfg s.bridged qIdx
                    | completed _ _ _ =>
                      dsimp only; split <;> exact stepMmioBridgedQueueOp_configSpace mmioCfg pol s.bridged qIdx _
    cases qAct with
    | popSplit qIdx _ _ _ _ =>
      simp only [stepMmioDeviceQueue, entropyProtocol, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact stepMmioBridgedQueueOp_configSpace mmioCfg pol ds.bridged qIdx _
    | completeSplit qIdx headIdx => exact hCompSplit ds qIdx headIdx
    | checkSplitNotify qIdx _ _ => exact stepMmioBridgedQueueOp_configSpace mmioCfg pol ds.bridged qIdx _
    | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
      simp only [stepMmioDeviceQueue, entropyProtocol, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dDescs iDescs).1.bridged.transport.configSpace =
          ds.bridged.transport.configSpace := stepMmioBridgedQueueOp_configSpace mmioCfg pol ds.bridged qIdx _
      exact serveSplit_step_prop (P := fun s => s.bridged.transport.configSpace = ds.bridged.transport.configSpace)
        (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dDescs iDescs)
        (fun req => stepMmioDeviceCompleteSplit (entropyProtocol entCfg) mmioCfg pol
          (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
        (fun s => stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aFlags uEv)
        h1
        (fun req _ => (hCompSplit _ qIdx req.headIdx).trans h1)
        (fun req _ _ _ _ =>
          (stepMmioBridgedQueueOp_configSpace mmioCfg pol _ qIdx _).trans ((hCompSplit _ qIdx req.headIdx).trans h1))
    | popPacked qIdx _ _ =>
      simp only [stepMmioDeviceQueue, entropyProtocol, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact stepMmioBridgedQueueOp_configSpace mmioCfg pol ds.bridged qIdx _
    | completePacked qIdx bufId => exact hCompPacked ds qIdx bufId
    | checkPackedNotify qIdx _ _ => exact stepMmioBridgedQueueOp_configSpace mmioCfg pol ds.bridged qIdx _
    | servePacked qIdx dDescs iDescs mode evOff =>
      simp only [stepMmioDeviceQueue, entropyProtocol, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have h1 : (stepMmioDevicePopPacked mmioCfg pol ds qIdx dDescs iDescs).1.bridged.transport.configSpace =
          ds.bridged.transport.configSpace := stepMmioBridgedQueueOp_configSpace mmioCfg pol ds.bridged qIdx _
      exact servePacked_step_prop (P := fun s => s.bridged.transport.configSpace = ds.bridged.transport.configSpace)
        (stepMmioDevicePopPacked mmioCfg pol ds qIdx dDescs iDescs)
        (fun req => stepMmioDeviceCompletePacked (entropyProtocol entCfg) mmioCfg pol
          (stepMmioDevicePopPacked mmioCfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
        (fun s => stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx mode evOff)
        h1
        (fun req _ => (hCompPacked _ qIdx req.bufferId).trans h1)
        (fun req _ _ _ _ _ =>
          (stepMmioBridgedQueueOp_configSpace mmioCfg pol _ qIdx _).trans ((hCompPacked _ qIdx req.bufferId).trans h1))

/-- **§5.4.4 PCI Zero-Config-Space Total Rejection**:
    On a PCI Entropy device with empty config space (`deviceConfig = []`), ALL config-space reads,
    writes (when permitted by status), and device config updates (including `0 []`) are
    rejected with `.configOutOfBounds`, leaving state and `configSpace.configGeneration` unchanged. -/
theorem T_entropy_pci_zero_config_space_rejected
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyPciState)
    (hEmpty : ds.bridged.transport.configSpace.deviceConfig = []) :
    (∀ offset width, canReadConfigSpace ds.bridged.transport.status = true →
      stepEntropyPci entCfg pciCfg pol ds (.transport (.driver (.readDeviceConfig offset width))) =
        (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)) ∧
    (∀ offset width val, canWriteConfigSpace ds.bridged.transport.status = true →
      stepEntropyPci entCfg pciCfg pol ds (.transport (.driver (.writeDeviceConfig offset width val))) =
        (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)) ∧
    (∀ offset newBytes,
      stepEntropyPci entCfg pciCfg pol ds (.transport (.device (.updateConfig offset newBytes))) =
        (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)) := by
  have hR : ∀ offset width, ds.bridged.transport.configSpace.readLE? offset width = none := by
    intro offset width
    exact ConfigSpaceState.readLE?_empty hEmpty offset width
  have hW : ∀ offset width val, ds.bridged.transport.configSpace.writeLE? offset width val = none := by
    intro offset width val
    exact ConfigSpaceState.writeLE?_empty hEmpty offset width val
  refine ⟨?_, ?_, ?_⟩
  · intro offset width hCan
    simp [stepEntropyPci, stepPciDevice, stepPciBridged, stepPci, hCan, hR offset width]
  · intro offset width val hCan
    simp [stepEntropyPci, stepPciDevice, entropyProtocol, stepPciBridged, stepPci, hCan, hW offset width val]
  · intro offset newBytes
    rfl

/-- **§5.4.4 MMIO Zero-Config-Space Total Rejection**:
    On a non-placeholder MMIO Entropy device with empty config space (`deviceConfig = []`), ALL config
    reads (`offset ≥ 0x100`), config writes (`offset ≥ 0x100`), and `deviceUpdateConfig` calls
    (including `0 []`) are rejected with `.configOutOfBounds` and leave state unchanged. -/
theorem T_entropy_mmio_zero_config_space_rejected
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyMmioState)
    (hDev : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hEmpty : ds.bridged.transport.configSpace.deviceConfig = []) :
    (∀ offset width, offset ≥ mmioRegisterLayout.size → canReadConfigSpace ds.bridged.transport.status = true →
      stepEntropyMmio entCfg mmioCfg pol ds (.transport (.driver (.readReg offset width))) =
        (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)) ∧
    (∀ offset width val, offset ≥ mmioRegisterLayout.size → canWriteConfigSpace ds.bridged.transport.status = true →
      stepEntropyMmio entCfg mmioCfg pol ds (.transport (.driver (.writeReg offset width val))) =
        (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)) ∧
    (∀ offset newBytes,
      stepEntropyMmio entCfg mmioCfg pol ds (.transport (.device (.updateConfig offset newBytes))) =
        (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)) := by
  have hR : ∀ off width, ds.bridged.transport.configSpace.readLE? off width = none := by
    intro off width
    exact ConfigSpaceState.readLE?_empty hEmpty off width
  have hW : ∀ off width val, ds.bridged.transport.configSpace.writeLE? off width val = none := by
    intro off width val
    exact ConfigSpaceState.writeLE?_empty hEmpty off width val
  have hDevEqFalse : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := by
    simp [beq_eq_false_iff_ne, hDev]
  refine ⟨?_, ?_, ?_⟩
  · intro offset width hOff hCan
    simp [stepEntropyMmio, stepMmioDevice, stepMmioBridged, stepMmio, stepMmioRead,
      hDevEqFalse, hOff, hCan, hR (offset - mmioRegisterLayout.size) width]
  · intro offset width val hOff hCan
    have hNeSt : (offset == mmioOffset .status) = false := by
      simp only [mmioRegisterABI] at hOff ⊢
      have : offset ≠ 0x070 := by omega
      simp [beq_eq_false_iff_ne, this]
    simp [stepEntropyMmio, stepMmioDevice, entropyProtocol, stepMmioBridged, stepMmio, stepMmioWrite,
      hDevEqFalse, hOff, hCan, hNeSt, hW (offset - mmioRegisterLayout.size) width val]
  · intro offset newBytes
    rfl

/-! ## 3. Single-Queue (`requestq = 0`) Enforcement (§5.4.2) -/

/-- **§5.4.2 PCI Single-Queue Existence Theorem**:
    Under `PciDeviceInv (entropyProtocol entCfg) pciCfg ds`, `queues.length = 1` and every
    regular `qIdx ≥ 1` has `queues[qIdx]? = none`, so whenever `queueSelect ≥ 1` is not an
    active PCI administration virtqueue (§4.1.4.3.1), `readCommon (pciCommonOffset .queueSize) 2` returns `0`
    and `writeCommon (pciCommonOffset .queueSize) 2 val` / `writeCommon (pciCommonOffset .queueEnable) 2 1` reject with
    `.invalidQueueSelect ds.bridged.transport.queueSelect.toNat`. -/
theorem T_entropy_pci_only_queue_0_exists
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyPciState)
    (hInv : PciDeviceInv (entropyProtocol entCfg) pciCfg ds) :
    ds.bridged.transport.queues.length = 1 ∧
    (∀ qIdx ≥ 1, ds.bridged.transport.queues[qIdx]? = none) ∧
    (ds.bridged.transport.queueSelect.toNat ≥ 1 →
      (pciAdminVqActive pciCfg ds.bridged.transport = false ∨
        ds.bridged.transport.queueSelect.toNat < pciCfg.adminQueueIndex.toNat ∨
        pciCfg.adminQueueIndex.toNat + pciCfg.adminQueueNum.toNat ≤ ds.bridged.transport.queueSelect.toNat) →
      stepEntropyPci entCfg pciCfg pol ds (.transport (.driver (.readCommon (pciCommonOffset .queueSize) 2))) =
        (ds, .transportStep (.readOk 0 ds.bridged.transport) none) ∧
      (∀ val, stepEntropyPci entCfg pciCfg pol ds (.transport (.driver (.writeCommon (pciCommonOffset .queueSize) 2 val))) =
        (ds, .transportStep (.rejected (.invalidQueueSelect ds.bridged.transport.queueSelect.toNat) ds.bridged.transport) none)) ∧
      stepEntropyPci entCfg pciCfg pol ds (.transport (.driver (.writeCommon (pciCommonOffset .queueEnable) 2 1))) =
        (ds, .transportStep (.rejected (.invalidQueueSelect ds.bridged.transport.queueSelect.toNat) ds.bridged.transport) none)) := by
  have hCfgProp := (DeviceProfile.pciConfigValid_iff entropyProfile pciCfg).mp hInv.1
  have hMin : 1 ≤ pciCfg.queueMaxSizes.length := hCfgProp.queue_counts.has_min_queues
  have hMax : pciCfg.queueMaxSizes.length ≤ 1 := hCfgProp.queue_counts.within_max_queues 1 rfl
  have hLen : ds.bridged.transport.queues.length = 1 := by
    have hEq := hInv.2.1.1.1
    omega
  have hNone : ∀ qIdx ≥ 1, ds.bridged.transport.queues[qIdx]? = none := by
    intro qIdx hGe
    exact List.getElem?_eq_none (by omega)
  refine ⟨hLen, hNone, ?_⟩
  intro hSel hNotAdmin
  have hSelNone : ds.bridged.transport.queues[ds.bridged.transport.queueSelect.toNat]? = none :=
    hNone ds.bridged.transport.queueSelect.toNat hSel
  have hLookupNone : lookupPciQueue? pciCfg ds.bridged.transport ds.bridged.transport.queueSelect.toNat = none := by
    unfold lookupPciQueue?
    rw [hSelNone]
    rcases hNotAdmin with hInactive | hLt | hGe
    · simp [hInactive]
    · have hFalse : decide (pciCfg.adminQueueIndex.toNat ≤ ds.bridged.transport.queueSelect.toNat) = false := by
        simp; omega
      simp [hFalse]
    · have hFalse : decide (ds.bridged.transport.queueSelect.toNat < pciCfg.adminQueueIndex.toNat + pciCfg.adminQueueNum.toNat) = false := by
        simp; omega
      simp [hFalse]
  refine ⟨?_, ?_, ?_⟩
  · simp [stepEntropyPci, stepPciDevice, stepPciBridged, stepPci, stepPciReadCommon,
      pciCommonRegisterABI, hLookupNone]
  · intro val
    simp [stepEntropyPci, stepPciDevice, stepPciBridged, stepPci, stepPciWriteCommon,
      pciCommonRegisterABI, hLookupNone]
  · simp [stepEntropyPci, stepPciDevice, stepPciBridged, stepPci, stepPciWriteCommon,
      pciCommonRegisterABI, hLookupNone]

/-- **§5.4.2 MMIO Single-Queue Existence Theorem**:
    Under `MmioDeviceInv (entropyProtocol entCfg) mmioCfg ds`, `queues.length = 1`, `deviceId = 4`,
    and every `qIdx ≥ 1` has `queues[qIdx]? = none`, so `QueueSizeMax` returns `0` and
    `QueueSize` / `QueueReady = 1` reject with `.invalidQueueSelect`. -/
theorem T_entropy_mmio_only_queue_0_exists
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyMmioState)
    (hInv : MmioDeviceInv (entropyProtocol entCfg) mmioCfg ds) :
    ds.bridged.transport.queues.length = 1 ∧
    (∀ qIdx ≥ 1, ds.bridged.transport.queues[qIdx]? = none) ∧
    (ds.bridged.transport.queueSelect.toNat ≥ 1 →
      stepEntropyMmio entCfg mmioCfg pol ds (.transport (.driver (.readReg (mmioOffset .queueSizeMax) 4))) =
        (ds, .transportStep (.readOk 0 ds.bridged.transport) none) ∧
      (∀ val, stepEntropyMmio entCfg mmioCfg pol ds (.transport (.driver (.writeReg (mmioOffset .queueSize) 4 val))) =
        (ds, .transportStep (.rejected (.invalidQueueSelect ds.bridged.transport.queueSelect.toNat) ds.bridged.transport) none)) ∧
      stepEntropyMmio entCfg mmioCfg pol ds (.transport (.driver (.writeReg (mmioOffset .queueReady) 4 1))) =
        (ds, .transportStep (.rejected (.invalidQueueSelect ds.bridged.transport.queueSelect.toNat) ds.bridged.transport) none)) := by
  have hCfgProp := (DeviceProfile.mmioConfigValid_iff entropyProfile mmioCfg).mp hInv.1
  have hMin : 1 ≤ mmioCfg.queueMaxSizes.length := hCfgProp.queue_counts.has_min_queues
  have hMax : mmioCfg.queueMaxSizes.length ≤ 1 := hCfgProp.queue_counts.within_max_queues 1 rfl
  have hDevId : mmioCfg.deviceId = 4#32 := BitVec.eq_of_toNat_eq hCfgProp.device_id_match
  have hLen : ds.bridged.transport.queues.length = 1 := by
    have hEq := hInv.2.1.1.1
    omega
  have hNone : ∀ qIdx ≥ 1, ds.bridged.transport.queues[qIdx]? = none := by
    intro qIdx hGe
    exact List.getElem?_eq_none (by omega)
  refine ⟨hLen, hNone, ?_⟩
  intro hSel
  have hSelNone : ds.bridged.transport.queues[ds.bridged.transport.queueSelect.toNat]? = none :=
    hNone ds.bridged.transport.queueSelect.toNat hSel
  refine ⟨?_, ?_, ?_⟩
  · simp [stepEntropyMmio, stepMmioDevice, stepMmioBridged, stepMmio, stepMmioRead,
      hDevId, MMIO_DEVICE_ID_PLACEHOLDER, mmioRegisterABI, hSelNone]
  · intro val
    simp [stepEntropyMmio, stepMmioDevice, stepMmioBridged, stepMmio, stepMmioWrite,
      hDevId, MMIO_DEVICE_ID_PLACEHOLDER, mmioRegisterABI, hSelNone]
  · simp [stepEntropyMmio, stepMmioDevice, stepMmioBridged, stepMmio, stepMmioWrite,
      hDevId, MMIO_DEVICE_ID_PLACEHOLDER, mmioRegisterABI, hSelNone]

/-! ## 4. End-to-End Split & Packed Completion Soundness (§5.4.6, §2.7.8.2, §2.8.4) -/

private theorem handleEntropyChain_strict_complete_sound
    (entCfg : EntropyConfig) (st st' : EntropyState)
    (qIdx : Nat) (reqBytes : List UInt8) (hasRead hasWrite : Bool) (wCap : Nat) (resp : List UInt8)
    (hStrictR : entCfg.policy.readablePolicy ≠ .completeZero)
    (hStrictZ : entCfg.policy.zeroCapPolicy = .rejectFault)
    (h : handleEntropyChain entCfg st qIdx reqBytes hasRead hasWrite wCap = .complete st' resp) :
    qIdx = ENTROPY_REQUESTQ ∧
    1 ≤ resp.length ∧
    resp.length ≤ wCap ∧
    resp.length < U32_MOD ∧
    st'.requestsServed = st.requestsServed + 1 ∧
    st'.totalBytesServed = st.totalBytesServed + resp.length := by
  unfold handleEntropyChain at h
  by_cases hQ : qIdx = ENTROPY_REQUESTQ
  · subst hQ
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
    have hWritable : ∀ s,
        (if wCap == 0 then
          match entCfg.policy.zeroCapPolicy with
          | .rejectFault => DeviceChainResult.fault s .zeroWritableCapacity
          | .completeZero => DeviceChainResult.complete { s with requestsServed := s.requestsServed + 1 } []
        else
          let n := entropyTargetFillLen entCfg wCap
          if entCfg.pool.isEmpty || n == 0 then
            DeviceChainResult.fault s .emptyEntropySource
          else
            let payload := drawCyclicBytes entCfg.pool s.cursor n
            DeviceChainResult.complete
              { cursor := s.cursor + n, totalBytesServed := s.totalBytesServed + n,
                requestsServed := s.requestsServed + 1 }
              payload) = .complete st' resp →
        1 ≤ resp.length ∧ resp.length ≤ wCap ∧ resp.length < U32_MOD ∧
        st'.requestsServed = s.requestsServed + 1 ∧ st'.totalBytesServed = s.totalBytesServed + resp.length := by
      intro s hw
      by_cases hCap0 : wCap == 0
      · simp [hCap0, hStrictZ] at hw
      · simp only [hCap0, Bool.false_eq_true, ↓reduceIte] at hw
        cases hEmp : (entCfg.pool.isEmpty || entropyTargetFillLen entCfg wCap == 0) with
        | true => simp [hEmp] at hw
        | false =>
          have hPoolNe : entCfg.pool ≠ [] := by
            intro hNil; simp [hNil] at hEmp
          have hNNe : entropyTargetFillLen entCfg wCap ≠ 0 := by
            intro hZ; simp [hZ] at hEmp
          have hNLeCap : entropyTargetFillLen entCfg wCap ≤ wCap := by
            unfold entropyTargetFillLen
            cases entCfg.maxChunk with
            | none => exact Nat.min_le_left _ _
            | some k => exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
          have hNLt32 : entropyTargetFillLen entCfg wCap < U32_MOD := by
            unfold entropyTargetFillLen
            cases entCfg.maxChunk with
            | none =>
              dsimp only
              have hM := Nat.min_le_right wCap (U32_MOD - 1)
              have hU : U32_MOD = 0x100000000 := rfl
              omega
            | some k =>
              dsimp only
              have hM := Nat.min_le_right (min wCap k) (U32_MOD - 1)
              have hU : U32_MOD = 0x100000000 := rfl
              omega
          simp only [hEmp, Bool.false_eq_true, ↓reduceIte, DeviceChainResult.complete.injEq] at hw
          rcases hw with ⟨rfl, rfl⟩
          have hLen := drawCyclicBytes_length entCfg.pool s.cursor (entropyTargetFillLen entCfg wCap) hPoolNe
          rw [hLen]
          exact ⟨by omega, hNLeCap, hNLt32, rfl, rfl⟩
    cases hReadBad : (if entCfg.policy.zeroLenReadableIsViolation then hasRead else !reqBytes.isEmpty) with
    | true =>
      simp only [hReadBad, ↓reduceIte] at h
      cases hPol : entCfg.policy.readablePolicy with
      | rejectFault => simp [hPol] at h
      | completeZero => exact absurd hPol hStrictR
      | ignoreReadableFillWritable =>
        simp only [hPol] at h
        exact ⟨rfl, hWritable st h⟩
    | false =>
      simp only [hReadBad, Bool.false_eq_true, ↓reduceIte] at h
      exact ⟨rfl, hWritable st h⟩
  · have hNe : (qIdx != ENTROPY_REQUESTQ) = true := by simp [bne_iff_ne, hQ]
    simp [hNe] at h

private theorem execEntropyProtocolChain_completed_bounds
    (entCfg : EntropyConfig) (st st' : EntropyState) (mem mem' : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange) (usedLen : Nat)
    (hStrictR : entCfg.policy.readablePolicy ≠ .completeZero)
    (hStrictZ : entCfg.policy.zeroCapPolicy = .rejectFault)
    (h : execDeviceProtocolChain (entropyProtocol entCfg) st mem qIdx readable writable =
         .completed st' mem' usedLen) :
    qIdx = ENTROPY_REQUESTQ ∧
    (∃ payload : List UInt8, EntropyDeviceResponseValid writable payload usedLen) ∧
    st'.requestsServed = st.requestsServed + 1 ∧
    st'.totalBytesServed = st.totalBytesServed + usedLen ∧
    (∀ a, a ∉ (flatRanges writable).take usedLen → mem' a = mem a) := by
  have hConf := (execDeviceProtocolChain_writes_confined (entropyProtocol entCfg)
    st st' mem mem' qIdx readable writable usedLen h).1
  rcases execDeviceProtocolChain_usedLen_sound (entropyProtocol entCfg)
    st st' mem mem' qIdx readable writable usedLen h with ⟨resp, hHandle, hSound, _⟩
  unfold entropyProtocol at hHandle
  dsimp only at hHandle
  rcases handleEntropyChain_strict_complete_sound entCfg st st' qIdx (readByteStream mem readable)
    (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable) resp hStrictR hStrictZ hHandle with
    ⟨hQ, hPos, hLe, hLt32, hReq, hTot⟩
  have hEqLen : usedLen = resp.length := hSound.exact_used_len
  exact ⟨hQ, ⟨resp, ⟨hPos, hLe, hLt32, hEqLen⟩⟩, hReq, by rw [hEqLen]; exact hTot, hConf⟩

private theorem stepSplitQueue_completeUsed_elem_len_eq
    (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState)
    (headIdx : BitVec 16) (uLen : Nat) (e : UsedElem) (b : Bool)
    (hNr : st.needsReset = false)
    (hOut : (stepSplitQueue pol ram st (.completeUsed headIdx uLen)).2 = .completed e b) :
    e.len.toNat = uLen := by
  unfold stepSplitQueue at hOut
  simp only [hNr, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hOut
  cases hF : st.inFlight.find? (fun r => r.headIdx == headIdx) with
  | none => simp [hF] at hOut
  | some r0 =>
    simp only [hF] at hOut
    split at hOut
    · cases hOut
    · split at hOut
      · cases hOut
      · split at hOut
        · cases hOut
        · rename_i hNotGe
          have hLt : uLen < U32_MOD := Nat.lt_of_not_ge hNotGe
          cases hOut
          simp [Nat.mod_eq_of_lt (by simpa [U32_MOD] using hLt)]

private theorem stepPackedQueue_completeUsed_written_eq
    (pol : QueuePolicy) (ram : RamLayout) (st : PackedDevState)
    (bufferId uLen b w : Nat) (u : PackedIndex)
    (hNr : st.needsReset = false)
    (hOut : (stepPackedQueue pol ram st (.completeUsed bufferId uLen)).2 = .completed b w u) :
    w = uLen := by
  unfold stepPackedQueue at hOut
  simp only [hNr, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hOut
  cases hF : st.inFlight.find? (fun r => r.bufferId == bufferId) with
  | none => simp [hF] at hOut
  | some r0 =>
    simp only [hF] at hOut
    split at hOut
    · cases hOut
    · split at hOut
      · cases hOut
      · split at hOut
        · cases hOut
        · cases hOut; rfl

/-- **§5.4.6 PCI Split Completion Soundness**:
    Whenever a bridged PCI Entropy `completeSplit` succeeds (under non-`completeZero` policies),
    it operated on `qIdx = 0`, wrote `elem.len.toNat = usedLen` into the Split used ring (§2.7.8.2),
    satisfied `EntropyDeviceResponseValid` (`1 ≤ usedLen ≤ writableCap < 2^32`), updated counters
    by `+1` and `+usedLen`, and left all guest bytes outside `(flatRanges req.writable).take usedLen`
    intact. -/
theorem T_entropy_pci_complete_split_sound
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds ds' : EntropyPciState) (qIdx : Nat) (headIdx : BitVec 16)
    (elem : UsedElem) (usedLen : Nat)
    (hStrictR : entCfg.policy.readablePolicy ≠ .completeZero)
    (hStrictZ : entCfg.policy.zeroCapPolicy = .rejectFault)
    (hStep : stepEntropyPci entCfg pciCfg pol ds (.queue (.completeSplit qIdx headIdx)) =
      (ds', .queueStep (.completedSplit elem usedLen))) :
    qIdx = ENTROPY_REQUESTQ ∧
    elem.len.toNat = usedLen ∧
    ∃ req : SplitInFlightReq,
      lookupSplitInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ headIdx = some req ∧
      (∃ payload : List UInt8, EntropyDeviceResponseValid req.writable payload usedLen) ∧
      ds'.devState.requestsServed = ds.devState.requestsServed + 1 ∧
      ds'.devState.totalBytesServed = ds.devState.totalBytesServed + usedLen ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  unfold stepEntropyPci stepPciDevice stepPciDeviceQueue stepPciDeviceCompleteSplit at hStep
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hq] at hStep; split at hStep <;> cases hStep
  | some q =>
    simp only [hq] at hStep
    cases hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) ds.bridged.transport.suspendTransition with
    | false => simp only [hCan0, Bool.not_false, ↓reduceIte] at hStep; split at hStep <;> cases hStep
    | true =>
      simp only [hCan0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp only [hLook] at hStep; cases hStep
      | some aq =>
        cases aq with
        | packed _ => simp only [hLook] at hStep; cases hStep
        | split st =>
          simp only [hLook] at hStep
          cases hNr : st.needsReset with
          | true => simp only [hNr, ↓reduceIte] at hStep; cases hStep
          | false =>
            simp only [hNr, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hStep
              split at hStep <;> cases hStep
            | some req =>
              simp only [hReq] at hStep
              split at hStep
              · split at hStep <;> cases hStep
              · cases hExec : execDeviceProtocolChain (entropyProtocol entCfg) ds.devState ds.mem
                    qIdx req.readable req.writable with
                | deferred _ _ => simp only [hExec] at hStep; cases hStep
                | faulted _ _ _ => simp only [hExec] at hStep; cases hStep
                | completed st' mem' uLen =>
                  simp only [hExec] at hStep
                  cases hOp : stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx
                      (.split (.completeUsed headIdx uLen)) with
                  | mk b' out =>
                    rw [hOp] at hStep
                    dsimp only at hStep
                    cases out with
                    | splitStep sOut _ _ _ =>
                      cases sOut with
                      | completed e _ =>
                        have hElemLen : e.len.toNat = uLen := by
                          have hCanU : canStepBridgedQueue ds.bridged.transport.status q
                              (.split (.completeUsed headIdx uLen)) ds.bridged.transport.suspendTransition = true := by
                            simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan0
                          have hOp2 := congrArg Prod.snd hOp
                          unfold stepPciBridgedQueueOp at hOp2
                          simp only [lookupPciQueue?_of_queues pciCfg _ hq, hCanU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook] at hOp2
                          cases hS : (stepSplitQueue pol pciCfg.ram st (.completeUsed headIdx uLen)).2 with
                          | completed e' b' =>
                            simp only [hS, BridgeStepOutcome.splitStep.injEq,
                              SplitStepOutcome.completed.injEq] at hOp2
                            rw [← hOp2.1.1]
                            exact stepSplitQueue_completeUsed_elem_len_eq pol pciCfg.ram st headIdx uLen e' b' hNr hS
                          | _ => simp [hS] at hOp2
                        cases hStep
                        have hB := execEntropyProtocolChain_completed_bounds entCfg ds.devState st'
                          ds.mem mem' qIdx req.readable req.writable usedLen hStrictR hStrictZ hExec
                        refine ⟨hB.1, hElemLen, req, ?_, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2⟩
                        rw [← hB.1]; exact hReq
                      | faultTriggered _ => cases hStep
                      | haltedNeedsReset | spuriousKick | popped _ | notified _ | eventIdxUpdated | resetDone =>
                        cases hStep
                    | blockedNotOperational | blockedQueueDisabled | invalidQueueOrMode | packedStep _ _ _ _ =>
                      cases hStep

/-- **§5.4.6 PCI Packed Completion Soundness**:
    Packed-ring counterpart to `T_entropy_pci_complete_split_sound`. -/
theorem T_entropy_pci_complete_packed_sound
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds ds' : EntropyPciState) (qIdx : Nat) (bufferId : Nat)
    (bid usedLen : Nat) (usedIdx : PackedIndex)
    (hStrictR : entCfg.policy.readablePolicy ≠ .completeZero)
    (hStrictZ : entCfg.policy.zeroCapPolicy = .rejectFault)
    (hStep : stepEntropyPci entCfg pciCfg pol ds (.queue (.completePacked qIdx bufferId)) =
      (ds', .queueStep (.completedPacked bid usedLen usedIdx))) :
    qIdx = ENTROPY_REQUESTQ ∧
    ∃ req : PackedInFlightReq,
      lookupPackedInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ bufferId = some req ∧
      (∃ payload : List UInt8, EntropyDeviceResponseValid req.writable payload usedLen) ∧
      ds'.devState.requestsServed = ds.devState.requestsServed + 1 ∧
      ds'.devState.totalBytesServed = ds.devState.totalBytesServed + usedLen ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  unfold stepEntropyPci stepPciDevice stepPciDeviceQueue stepPciDeviceCompletePacked at hStep
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hq] at hStep; split at hStep <;> cases hStep
  | some q =>
    simp only [hq] at hStep
    cases hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition with
    | false => simp only [hCan0, Bool.not_false, ↓reduceIte] at hStep; split at hStep <;> cases hStep
    | true =>
      simp only [hCan0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp only [hLook] at hStep; cases hStep
      | some aq =>
        cases aq with
        | split _ => simp only [hLook] at hStep; cases hStep
        | packed st =>
          simp only [hLook] at hStep
          cases hNr : st.needsReset with
          | true => simp only [hNr, ↓reduceIte] at hStep; cases hStep
          | false =>
            simp only [hNr, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hStep
              split at hStep <;> cases hStep
            | some req =>
              simp only [hReq] at hStep
              split at hStep
              · split at hStep <;> cases hStep
              · cases hExec : execDeviceProtocolChain (entropyProtocol entCfg) ds.devState ds.mem
                    qIdx req.readable req.writable with
                | deferred _ _ => simp only [hExec] at hStep; cases hStep
                | faulted _ _ _ => simp only [hExec] at hStep; cases hStep
                | completed st' mem' uLen =>
                  simp only [hExec] at hStep
                  cases hOp : stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx
                      (.packed (.completeUsed bufferId uLen)) with
                  | mk b' out =>
                    rw [hOp] at hStep
                    dsimp only at hStep
                    cases out with
                    | packedStep pOut _ _ _ =>
                      cases pOut with
                      | completed b w u =>
                        have hWEq : w = uLen := by
                          have hCanU : canStepBridgedQueue ds.bridged.transport.status q
                              (.packed (.completeUsed bufferId uLen)) ds.bridged.transport.suspendTransition = true := by
                            simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan0
                          have hOp2 := congrArg Prod.snd hOp
                          unfold stepPciBridgedQueueOp at hOp2
                          simp only [lookupPciQueue?_of_queues pciCfg _ hq, hCanU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook] at hOp2
                          cases hP : (stepPackedQueue pol pciCfg.ram st (.completeUsed bufferId uLen)).2 with
                          | completed b' w' u' =>
                            simp only [hP, BridgeStepOutcome.packedStep.injEq,
                              PackedStepOutcome.completed.injEq] at hOp2
                            rw [← hOp2.1.2.1]
                            exact stepPackedQueue_completeUsed_written_eq pol pciCfg.ram st bufferId uLen b' w' u' hNr hP
                          | _ => simp [hP] at hOp2
                        cases hStep
                        rw [hWEq]
                        have hB := execEntropyProtocolChain_completed_bounds entCfg ds.devState st'
                          ds.mem mem' qIdx req.readable req.writable uLen hStrictR hStrictZ hExec
                        refine ⟨hB.1, req, ?_, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2⟩
                        rw [← hB.1]; exact hReq
                      | faultTriggered _ => cases hStep
                      | haltedNeedsReset | spuriousKick | noAvail | popped _ | notified _ | resetDone =>
                        cases hStep
                    | blockedNotOperational | blockedQueueDisabled | invalidQueueOrMode | splitStep _ _ _ _ =>
                      cases hStep

/-- **§5.4.6 MMIO Split Completion Soundness**:
    MMIO counterpart to `T_entropy_pci_complete_split_sound` (including `elem.len.toNat = usedLen`,
    §2.7.8.2). -/
theorem T_entropy_mmio_complete_split_sound
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds ds' : EntropyMmioState) (qIdx : Nat) (headIdx : BitVec 16)
    (elem : UsedElem) (usedLen : Nat)
    (hStrictR : entCfg.policy.readablePolicy ≠ .completeZero)
    (hStrictZ : entCfg.policy.zeroCapPolicy = .rejectFault)
    (hStep : stepEntropyMmio entCfg mmioCfg pol ds (.queue (.completeSplit qIdx headIdx)) =
      (ds', .queueStep (.completedSplit elem usedLen))) :
    qIdx = ENTROPY_REQUESTQ ∧
    elem.len.toNat = usedLen ∧
    ∃ req : SplitInFlightReq,
      lookupSplitInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ headIdx = some req ∧
      (∃ payload : List UInt8, EntropyDeviceResponseValid req.writable payload usedLen) ∧
      ds'.devState.requestsServed = ds.devState.requestsServed + 1 ∧
      ds'.devState.totalBytesServed = ds.devState.totalBytesServed + usedLen ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  unfold stepEntropyMmio stepMmioDevice stepMmioDeviceQueue stepMmioDeviceCompleteSplit at hStep
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hq] at hStep; split at hStep <;> cases hStep
  | some q =>
    simp only [hq] at hStep
    cases hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) ds.bridged.transport.suspendTransition with
    | false => simp only [hCan0, Bool.not_false, ↓reduceIte] at hStep; split at hStep <;> cases hStep
    | true =>
      simp only [hCan0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp only [hLook] at hStep; cases hStep
      | some aq =>
        cases aq with
        | packed _ => simp only [hLook] at hStep; cases hStep
        | split st =>
          simp only [hLook] at hStep
          cases hNr : st.needsReset with
          | true => simp only [hNr, ↓reduceIte] at hStep; cases hStep
          | false =>
            simp only [hNr, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hStep
              split at hStep <;> cases hStep
            | some req =>
              simp only [hReq] at hStep
              split at hStep
              · split at hStep <;> cases hStep
              · cases hExec : execDeviceProtocolChain (entropyProtocol entCfg) ds.devState ds.mem
                    qIdx req.readable req.writable with
                | deferred _ _ => simp only [hExec] at hStep; cases hStep
                | faulted _ _ _ => simp only [hExec] at hStep; cases hStep
                | completed st' mem' uLen =>
                  simp only [hExec] at hStep
                  cases hOp : stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx
                      (.split (.completeUsed headIdx uLen)) with
                  | mk b' out =>
                    rw [hOp] at hStep
                    dsimp only at hStep
                    cases out with
                    | splitStep sOut _ _ _ =>
                      cases sOut with
                      | completed e _ =>
                        have hElemLen : e.len.toNat = uLen := by
                          have hCanU : canStepBridgedQueue ds.bridged.transport.status q
                              (.split (.completeUsed headIdx uLen)) ds.bridged.transport.suspendTransition = true := by
                            simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan0
                          have hOp2 := congrArg Prod.snd hOp
                          unfold stepMmioBridgedQueueOp at hOp2
                          simp only [hq, hCanU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook] at hOp2
                          cases hS : (stepSplitQueue pol mmioCfg.ram st (.completeUsed headIdx uLen)).2 with
                          | completed e' b' =>
                            simp only [hS, BridgeStepOutcome.splitStep.injEq,
                              SplitStepOutcome.completed.injEq] at hOp2
                            rw [← hOp2.1.1]
                            exact stepSplitQueue_completeUsed_elem_len_eq pol mmioCfg.ram st headIdx uLen e' b' hNr hS
                          | _ => simp [hS] at hOp2
                        cases hStep
                        have hB := execEntropyProtocolChain_completed_bounds entCfg ds.devState st'
                          ds.mem mem' qIdx req.readable req.writable usedLen hStrictR hStrictZ hExec
                        refine ⟨hB.1, hElemLen, req, ?_, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2⟩
                        rw [← hB.1]; exact hReq
                      | faultTriggered _ => cases hStep
                      | haltedNeedsReset | spuriousKick | popped _ | notified _ | eventIdxUpdated | resetDone =>
                        cases hStep
                    | blockedNotOperational | blockedQueueDisabled | invalidQueueOrMode | packedStep _ _ _ _ =>
                      cases hStep

/-- **§5.4.6 MMIO Packed Completion Soundness**:
    MMIO Packed-ring counterpart to `T_entropy_pci_complete_packed_sound`. -/
theorem T_entropy_mmio_complete_packed_sound
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds ds' : EntropyMmioState) (qIdx : Nat) (bufferId : Nat)
    (bid usedLen : Nat) (usedIdx : PackedIndex)
    (hStrictR : entCfg.policy.readablePolicy ≠ .completeZero)
    (hStrictZ : entCfg.policy.zeroCapPolicy = .rejectFault)
    (hStep : stepEntropyMmio entCfg mmioCfg pol ds (.queue (.completePacked qIdx bufferId)) =
      (ds', .queueStep (.completedPacked bid usedLen usedIdx))) :
    qIdx = ENTROPY_REQUESTQ ∧
    ∃ req : PackedInFlightReq,
      lookupPackedInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ bufferId = some req ∧
      (∃ payload : List UInt8, EntropyDeviceResponseValid req.writable payload usedLen) ∧
      ds'.devState.requestsServed = ds.devState.requestsServed + 1 ∧
      ds'.devState.totalBytesServed = ds.devState.totalBytesServed + usedLen ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  unfold stepEntropyMmio stepMmioDevice stepMmioDeviceQueue stepMmioDeviceCompletePacked at hStep
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hq] at hStep; split at hStep <;> cases hStep
  | some q =>
    simp only [hq] at hStep
    cases hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition with
    | false => simp only [hCan0, Bool.not_false, ↓reduceIte] at hStep; split at hStep <;> cases hStep
    | true =>
      simp only [hCan0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hStep
      cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp only [hLook] at hStep; cases hStep
      | some aq =>
        cases aq with
        | split _ => simp only [hLook] at hStep; cases hStep
        | packed st =>
          simp only [hLook] at hStep
          cases hNr : st.needsReset with
          | true => simp only [hNr, ↓reduceIte] at hStep; cases hStep
          | false =>
            simp only [hNr, Bool.false_eq_true, ↓reduceIte] at hStep
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hStep
              split at hStep <;> cases hStep
            | some req =>
              simp only [hReq] at hStep
              split at hStep
              · split at hStep <;> cases hStep
              · cases hExec : execDeviceProtocolChain (entropyProtocol entCfg) ds.devState ds.mem
                    qIdx req.readable req.writable with
                | deferred _ _ => simp only [hExec] at hStep; cases hStep
                | faulted _ _ _ => simp only [hExec] at hStep; cases hStep
                | completed st' mem' uLen =>
                  simp only [hExec] at hStep
                  cases hOp : stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx
                      (.packed (.completeUsed bufferId uLen)) with
                  | mk b' out =>
                    rw [hOp] at hStep
                    dsimp only at hStep
                    cases out with
                    | packedStep pOut _ _ _ =>
                      cases pOut with
                      | completed b w u =>
                        have hWEq : w = uLen := by
                          have hCanU : canStepBridgedQueue ds.bridged.transport.status q
                              (.packed (.completeUsed bufferId uLen)) ds.bridged.transport.suspendTransition = true := by
                            simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan0
                          have hOp2 := congrArg Prod.snd hOp
                          unfold stepMmioBridgedQueueOp at hOp2
                          simp only [hq, hCanU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook] at hOp2
                          cases hP : (stepPackedQueue pol mmioCfg.ram st (.completeUsed bufferId uLen)).2 with
                          | completed b' w' u' =>
                            simp only [hP, BridgeStepOutcome.packedStep.injEq,
                              PackedStepOutcome.completed.injEq] at hOp2
                            rw [← hOp2.1.2.1]
                            exact stepPackedQueue_completeUsed_written_eq pol mmioCfg.ram st bufferId uLen b' w' u' hNr hP
                          | _ => simp [hP] at hOp2
                        cases hStep
                        rw [hWEq]
                        have hB := execEntropyProtocolChain_completed_bounds entCfg ds.devState st'
                          ds.mem mem' qIdx req.readable req.writable uLen hStrictR hStrictZ hExec
                        refine ⟨hB.1, req, ?_, hB.2.1, hB.2.2.1, hB.2.2.2.1, hB.2.2.2.2⟩
                        rw [← hB.1]; exact hReq
                      | faultTriggered _ => cases hStep
                      | haltedNeedsReset | spuriousKick | noAvail | popped _ | notified _ | resetDone =>
                        cases hStep
                    | blockedNotOperational | blockedQueueDisabled | invalidQueueOrMode | splitStep _ _ _ _ =>
                      cases hStep

/-! ## 5. Strict Readable-Buffer Fault Propagation (`AMB-ENT-01`, §5.4.6.1, §2.1.2) -/

private theorem canStepBridgedQueue_default_to_any
    {status : BitVec 8} {q : QueueSlotConfig} {op : BridgedQueueOp} (tr : SuspendTransition)
    (h : canStepBridgedQueue status q op .none = true) :
    canStepBridgedQueue status q op tr = true := by
  unfold canStepBridgedQueue isDeviceSuspendingDrain at h ⊢
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  have hLive : isDeviceLive status = true := by
    rcases h.1.1.1.1 with hl | hr
    · exact hl
    · simp at hr
  exact ⟨⟨⟨⟨Or.inl hLive, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩

/-- **§5.4.6.1 / `AMB-ENT-01` PCI Strict Readable-Buffer Fault Propagation**:
    On a live PCI Entropy queue `0` with `readablePolicy = .rejectFault` and
    `zeroLenReadableIsViolation = true`, completing an in-flight Split chain containing any
    readable descriptor faults with `.forbiddenReadableBuffers`, leaves guest `ByteMem` untouched,
    sets `DEVICE_NEEDS_RESET`, and halts all subsequent queue actions. -/
theorem T_entropy_pci_readable_fault_triggers_needs_reset
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyPciState) (headIdx : BitVec 16) (nextAct : DeviceQueueAction)
    {q : QueueSlotConfig} {st : SplitDevState} {req : SplitInFlightReq}
    (hStrict : entCfg.policy.readablePolicy = .rejectFault)
    (hZeroRead : entCfg.policy.zeroLenReadableIsViolation = true)
    (hLive : isDeviceLive ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) = true)
    (hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.split st))
    (hNotHalted : st.needsReset = false)
    (hInFlight : lookupSplitInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ headIdx = some req)
    (hOrderOk : (st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some headIdx)) = false)
    (hHasRead : req.readable.isEmpty = false) :
    let res := stepEntropyPci entCfg pciCfg pol ds (.queue (.completeSplit ENTROPY_REQUESTQ headIdx))
    res.1.mem = ds.mem ∧
    statusHasBit res.1.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    res.2 = .queueStep (.deviceFaulted (.forbiddenReadableBuffers (readByteStream ds.mem req.readable).length)
      (pciConfigIrqWillDeliver pciCfg ds.bridged.transport)) ∧
    (stepEntropyPci entCfg pciCfg pol res.1 (.queue nextAct)).2 = .queueStep .blockedNotOperational := by
  have hExec : execDeviceProtocolChain (entropyProtocol entCfg) ds.devState ds.mem
      ENTROPY_REQUESTQ req.readable req.writable =
      .faulted ds.devState ds.mem (.forbiddenReadableBuffers (readByteStream ds.mem req.readable).length) := by
    unfold execDeviceProtocolChain entropyProtocol handleEntropyChain
    simp [hStrict, hZeroRead, hHasRead]
  have hFault := T_pciDevice_fault_propagates_needs_reset_and_halts
    (entropyProtocol entCfg) pciCfg pol ds ENTROPY_REQUESTQ nextAct hLive
  have hIrq : (latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ).2 =
      pciConfigIrqWillDeliver pciCfg ds.bridged.transport := hFault.2.2.1
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  have hStepEq : stepEntropyPci entCfg pciCfg pol ds (.queue (.completeSplit ENTROPY_REQUESTQ headIdx)) =
      ({ ds with bridged := (latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ).1 },
       .queueStep (.deviceFaulted (.forbiddenReadableBuffers (readByteStream ds.mem req.readable).length)
         (latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ).2)) := by
    unfold stepEntropyPci stepPciDevice stepPciDeviceQueue stepPciDeviceCompleteSplit
    simp [hq, hCan', hLook, hNotHalted, hInFlight, hOrderOk, hExec]
  rw [hStepEq]
  exact ⟨rfl, hFault.1, by simp [hIrq], hFault.2.2.2.1⟩

/-- **§5.4.6.1 / `AMB-ENT-01` MMIO Strict Readable-Buffer Fault Propagation**:
    MMIO counterpart to `T_entropy_pci_readable_fault_triggers_needs_reset` (additionally setting
    `MMIO_INT_CONFIG_CHANGE` with `cfgIrq = true`). -/
theorem T_entropy_mmio_readable_fault_triggers_needs_reset
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyMmioState) (headIdx : BitVec 16) (nextAct : DeviceQueueAction)
    {q : QueueSlotConfig} {st : SplitDevState} {req : SplitInFlightReq}
    (hStrict : entCfg.policy.readablePolicy = .rejectFault)
    (hZeroRead : entCfg.policy.zeroLenReadableIsViolation = true)
    (hLive : isDeviceLive ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) = true)
    (hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.split st))
    (hNotHalted : st.needsReset = false)
    (hInFlight : lookupSplitInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ headIdx = some req)
    (hOrderOk : (st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some headIdx)) = false)
    (hHasRead : req.readable.isEmpty = false) :
    let res := stepEntropyMmio entCfg mmioCfg pol ds (.queue (.completeSplit ENTROPY_REQUESTQ headIdx))
    res.1.mem = ds.mem ∧
    statusHasBit res.1.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    res.2 = .queueStep (.deviceFaulted (.forbiddenReadableBuffers (readByteStream ds.mem req.readable).length) true) ∧
    (stepEntropyMmio entCfg mmioCfg pol res.1 (.queue nextAct)).2 = .queueStep .blockedNotOperational := by
  have hExec : execDeviceProtocolChain (entropyProtocol entCfg) ds.devState ds.mem
      ENTROPY_REQUESTQ req.readable req.writable =
      .faulted ds.devState ds.mem (.forbiddenReadableBuffers (readByteStream ds.mem req.readable).length) := by
    unfold execDeviceProtocolChain entropyProtocol handleEntropyChain
    simp [hStrict, hZeroRead, hHasRead]
  have hFault := T_mmioDevice_fault_propagates_needs_reset_and_halts
    (entropyProtocol entCfg) mmioCfg pol ds ENTROPY_REQUESTQ nextAct hLive
  have hIrq : (latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ).2 = true := hFault.2.2.1
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  have hStepEq : stepEntropyMmio entCfg mmioCfg pol ds (.queue (.completeSplit ENTROPY_REQUESTQ headIdx)) =
      ({ ds with bridged := (latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ).1 },
       .queueStep (.deviceFaulted (.forbiddenReadableBuffers (readByteStream ds.mem req.readable).length)
         (latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ).2)) := by
    unfold stepEntropyMmio stepMmioDevice stepMmioDeviceQueue stepMmioDeviceCompleteSplit
    simp [hq, hCan', hLook, hNotHalted, hInFlight, hOrderOk, hExec]
  rw [hStepEq]
  exact ⟨rfl, hFault.1, by simp [hIrq], hFault.2.2.2.2.1⟩

/-! ## 6. Explicit-Fill Invariant, RAM Confinement, Overflow Non-Truncation & Halted-Queue Blocking -/

private theorem execEntropyExplicitFill_writes_confined
    (pol : EntropyPolicy) (mem : ByteMem) (readable writable : List GuestRange)
    (payload : List UInt8) (reportedUsedLen : Nat) (a : Nat)
    (ha : a ∉ flatRanges writable) :
    (execEntropyExplicitFill pol mem readable writable payload reportedUsedLen).mem' a = mem a := by
  unfold execEntropyExplicitFill
  dsimp only
  split
  · unfold writeConsumerStream
    exact writeConsumerBytes_frame mem (flatRanges writable) payload a ha
  · rfl

private theorem not_mem_flatRanges_of_not_ram_ent
    {ram : RamLayout} {ws : List GuestRange} {a : Nat}
    (hCov : ∀ w ∈ ws, ram.Covers w)
    (hOut : ¬ ram.ContainsAddr a) :
    a ∉ flatRanges ws := by
  intro hIn
  rw [mem_flatRanges_iff] at hIn
  rcases hIn with ⟨w, hwMem, haW⟩
  rw [GuestRange.mem_flat_iff] at haW
  exact hOut (hCov w hwMem a haW)

/-- `stepEntropyPciExplicitFill` preserves `PciDeviceInv` across every Split/Packed outcome. -/
theorem stepEntropyPciExplicitFill_preserves_inv
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    {ds : EntropyPciState} (hInv : PciDeviceInv (entropyProtocol entCfg) pciCfg ds)
    (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat) :
    PciDeviceInv (entropyProtocol entCfg) pciCfg
      (stepEntropyPciExplicitFill pciCfg pol entPol ds reqId payload reportedUsedLen).1 := by
  have hQInv : ∀ (op : BridgedQueueOp) (m : ByteMem) (stD : EntropyState),
      PciDeviceInv (entropyProtocol entCfg) pciCfg
        { bridged := (stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ op).1
          mem := m, devState := stD } := by
    intro op m stD
    have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged ENTROPY_REQUESTQ op
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv pciCfg pol hInv.2.1 ENTROPY_REQUESTQ op,
      stepPciBridgedQueueOp_preserves_inFlight_ram pciCfg pol ds.bridged ENTROPY_REQUESTQ op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  have hLatchInv : PciDeviceInv (entropyProtocol entCfg) pciCfg
      { ds with bridged := (latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ).1 } := by
    have hL := latchPciDeviceFault_preserves_inv pciCfg ENTROPY_REQUESTQ hInv.2.1 hInv.2.2.1
    have hF := latchPciDeviceFault_features_unchanged pciCfg ds.bridged ENTROPY_REQUESTQ
    exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepEntropyPciExplicitFill
  cases ds.bridged.transport.queues[ENTROPY_REQUESTQ]? with
  | none => dsimp only; split <;> exact hInv
  | some q =>
    dsimp only; split
    · split <;> exact hInv
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ with
      | none => exact hInv
      | some aq =>
        cases aq with
        | split st =>
          dsimp only; split
          · exact hInv
          · split
            · exact hLatchInv
            · simp only [lookupSplitInFlight, hLook]
              cases st.inFlight.find? (fun r => r.headIdx == BitVec.ofNat 16 reqId) with
              | none =>
                dsimp only; split <;> exact hQInv _ _ _
              | some req =>
                dsimp only; split
                · split <;> exact hQInv _ _ _
                · cases (execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen).error with
                  | some _ => exact hLatchInv
                  | none =>
                    dsimp only; split <;> exact hQInv _ _ _
        | packed st =>
          dsimp only; split
          · exact hInv
          · simp only [lookupPackedInFlight, hLook]
            cases st.inFlight.find? (fun r => r.bufferId == reqId) with
            | none =>
              dsimp only; split <;> exact hQInv _ _ _
            | some req =>
              dsimp only; split
              · split <;> exact hQInv _ _ _
              · cases (execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen).error with
                | some _ => exact hLatchInv
                | none =>
                  dsimp only; split <;> exact hQInv _ _ _

/-- `stepEntropyMmioExplicitFill` preserves `MmioDeviceInv` across every Split/Packed outcome. -/
theorem stepEntropyMmioExplicitFill_preserves_inv
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    {ds : EntropyMmioState} (hInv : MmioDeviceInv (entropyProtocol entCfg) mmioCfg ds)
    (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat) :
    MmioDeviceInv (entropyProtocol entCfg) mmioCfg
      (stepEntropyMmioExplicitFill mmioCfg pol entPol ds reqId payload reportedUsedLen).1 := by
  have hQInv : ∀ (op : BridgedQueueOp) (m : ByteMem) (stD : EntropyState),
      MmioDeviceInv (entropyProtocol entCfg) mmioCfg
        { bridged := (stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ op).1
          mem := m, devState := stD } := by
    intro op m stD
    have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged ENTROPY_REQUESTQ op
    exact ⟨hInv.1,
      stepMmioBridgedQueueOp_preserves_inv mmioCfg pol hInv.2.1 ENTROPY_REQUESTQ op,
      stepMmioBridgedQueueOp_preserves_inFlight_ram mmioCfg pol ds.bridged ENTROPY_REQUESTQ op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  have hLatchInv : MmioDeviceInv (entropyProtocol entCfg) mmioCfg
      { ds with bridged := (latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ).1 } := by
    have hL := latchMmioDeviceFault_preserves_inv mmioCfg ENTROPY_REQUESTQ hInv.2.1 hInv.2.2.1
    have hF := latchMmioDeviceFault_features_unchanged mmioCfg ds.bridged ENTROPY_REQUESTQ
    exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepEntropyMmioExplicitFill
  cases ds.bridged.transport.queues[ENTROPY_REQUESTQ]? with
  | none => dsimp only; split <;> exact hInv
  | some q =>
    dsimp only; split
    · split <;> exact hInv
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ with
      | none => exact hInv
      | some aq =>
        cases aq with
        | split st =>
          dsimp only; split
          · exact hInv
          · split
            · exact hLatchInv
            · simp only [lookupSplitInFlight, hLook]
              cases st.inFlight.find? (fun r => r.headIdx == BitVec.ofNat 16 reqId) with
              | none =>
                dsimp only; split <;> exact hQInv _ _ _
              | some req =>
                dsimp only; split
                · split <;> exact hQInv _ _ _
                · cases (execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen).error with
                  | some _ => exact hLatchInv
                  | none =>
                    dsimp only; split <;> exact hQInv _ _ _
        | packed st =>
          dsimp only; split
          · exact hInv
          · simp only [lookupPackedInFlight, hLook]
            cases st.inFlight.find? (fun r => r.bufferId == reqId) with
            | none =>
              dsimp only; split <;> exact hQInv _ _ _
            | some req =>
              dsimp only; split
              · split <;> exact hQInv _ _ _
              · cases (execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen).error with
                | some _ => exact hLatchInv
                | none =>
                  dsimp only; split <;> exact hQInv _ _ _

/-- **PCI Explicit-Fill Guest-RAM Spatial Confinement (§2.7.5.1, §2.8.15, §5.4.6)**:
    Under `PciDeviceInv`, `stepEntropyPciExplicitFill` leaves every address outside `pciCfg.ram`
    completely unmodified. -/
theorem T_entropy_pci_explicitFill_writes_confined_to_ram
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyPciState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    (hInv : PciDeviceInv (entropyProtocol entCfg) pciCfg ds)
    (a : Nat) (hOut : ¬ pciCfg.ram.ContainsAddr a) :
    (stepEntropyPciExplicitFill pciCfg pol entPol ds reqId payload reportedUsedLen).1.mem a = ds.mem a := by
  unfold stepEntropyPciExplicitFill
  cases ds.bridged.transport.queues[ENTROPY_REQUESTQ]? with
  | none => dsimp only; split <;> rfl
  | some q =>
    dsimp only; split
    · split <;> rfl
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ with
      | none => rfl
      | some aq =>
        cases aq with
        | split st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, pciCfg.ram.Covers w :=
            hInv.2.2.1 (ENTROPY_REQUESTQ, .split st) (lookupActiveQueue_mem hLook)
          dsimp only; split
          · rfl
          · split
            · rfl
            · simp only [lookupSplitInFlight, hLook]
              cases hFind : st.inFlight.find? (fun r => r.headIdx == BitVec.ofNat 16 reqId) with
              | none => dsimp only; split <;> rfl
              | some req =>
                have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
                dsimp only; split
                · split <;> rfl
                · cases hErr : (execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen).error with
                  | some _ => rfl
                  | none =>
                    have hFrame := execEntropyExplicitFill_writes_confined entPol ds.mem
                      req.readable req.writable payload reportedUsedLen a
                      (not_mem_flatRanges_of_not_ram_ent (hRamSt req hReqMem) hOut)
                    dsimp only; split
                    · exact hFrame
                    · rfl
                    · rfl
        | packed st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, pciCfg.ram.Covers w :=
            hInv.2.2.1 (ENTROPY_REQUESTQ, .packed st) (lookupActiveQueue_mem hLook)
          dsimp only; split
          · rfl
          · simp only [lookupPackedInFlight, hLook]
            cases hFind : st.inFlight.find? (fun r => r.bufferId == reqId) with
            | none => dsimp only; split <;> rfl
            | some req =>
              have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
              dsimp only; split
              · split <;> rfl
              · cases hErr : (execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen).error with
                | some _ => rfl
                | none =>
                  have hFrame := execEntropyExplicitFill_writes_confined entPol ds.mem
                    req.readable req.writable payload reportedUsedLen a
                    (not_mem_flatRanges_of_not_ram_ent (hRamSt req hReqMem) hOut)
                  dsimp only; split
                  · exact hFrame
                  · rfl
                  · rfl

/-- **MMIO Explicit-Fill Guest-RAM Spatial Confinement (§2.7.5.1, §2.8.15, §5.4.6)**:
    MMIO counterpart to `T_entropy_pci_explicitFill_writes_confined_to_ram`. -/
theorem T_entropy_mmio_explicitFill_writes_confined_to_ram
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyMmioState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    (hInv : MmioDeviceInv (entropyProtocol entCfg) mmioCfg ds)
    (a : Nat) (hOut : ¬ mmioCfg.ram.ContainsAddr a) :
    (stepEntropyMmioExplicitFill mmioCfg pol entPol ds reqId payload reportedUsedLen).1.mem a = ds.mem a := by
  unfold stepEntropyMmioExplicitFill
  cases ds.bridged.transport.queues[ENTROPY_REQUESTQ]? with
  | none => dsimp only; split <;> rfl
  | some q =>
    dsimp only; split
    · split <;> rfl
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ with
      | none => rfl
      | some aq =>
        cases aq with
        | split st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, mmioCfg.ram.Covers w :=
            hInv.2.2.1 (ENTROPY_REQUESTQ, .split st) (lookupActiveQueue_mem hLook)
          dsimp only; split
          · rfl
          · split
            · rfl
            · simp only [lookupSplitInFlight, hLook]
              cases hFind : st.inFlight.find? (fun r => r.headIdx == BitVec.ofNat 16 reqId) with
              | none => dsimp only; split <;> rfl
              | some req =>
                have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
                dsimp only; split
                · split <;> rfl
                · cases hErr : (execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen).error with
                  | some _ => rfl
                  | none =>
                    have hFrame := execEntropyExplicitFill_writes_confined entPol ds.mem
                      req.readable req.writable payload reportedUsedLen a
                      (not_mem_flatRanges_of_not_ram_ent (hRamSt req hReqMem) hOut)
                    dsimp only; split
                    · exact hFrame
                    · rfl
                    · rfl
        | packed st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, mmioCfg.ram.Covers w :=
            hInv.2.2.1 (ENTROPY_REQUESTQ, .packed st) (lookupActiveQueue_mem hLook)
          dsimp only; split
          · rfl
          · simp only [lookupPackedInFlight, hLook]
            cases hFind : st.inFlight.find? (fun r => r.bufferId == reqId) with
            | none => dsimp only; split <;> rfl
            | some req =>
              have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
              dsimp only; split
              · split <;> rfl
              · cases hErr : (execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen).error with
                | some _ => rfl
                | none =>
                  have hFrame := execEntropyExplicitFill_writes_confined entPol ds.mem
                    req.readable req.writable payload reportedUsedLen a
                    (not_mem_flatRanges_of_not_ram_ent (hRamSt req hReqMem) hOut)
                  dsimp only; split
                  · exact hFrame
                  · rfl
                  · rfl

/-- **§2.7.8.2 PCI Split `reqId ≥ 2^16` Overflow Non-Truncation Theorem**:
    Supplying `reqId ≥ U16_MOD` (`65536`) to `stepEntropyPciExplicitFill` on a live Split queue
    NEVER truncates `reqId` modulo `2^16` to alias an in-flight `headIdx = reqId % 65536`; it
    latches `DEVICE_NEEDS_RESET`, returns `.queueFaulted (.invalidCompletionId reqId) _`, and
    leaves guest `ByteMem`, `devState`, and all in-flight requests completely untouched. -/
theorem T_entropy_pci_explicitFill_reqId_overflow_no_truncation
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyPciState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    {q : QueueSlotConfig} {st : SplitDevState}
    (hLive : isDeviceLive ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0)) = true)
    (hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.split st))
    (hNotHalted : st.needsReset = false)
    (hOverflow : reqId ≥ U16_MOD) :
    let res := stepEntropyPciExplicitFill pciCfg pol entPol ds reqId payload reportedUsedLen
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    activeQueueInFlightCount res.1.bridged.activeQueues ENTROPY_REQUESTQ = st.inFlight.length ∧
    statusHasBit res.1.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    res.2 = .queueFaulted (.invalidCompletionId reqId) (pciConfigIrqWillDeliver pciCfg ds.bridged.transport) := by
  have hFault := T_pciDevice_fault_propagates_needs_reset_and_halts
    (entropyProtocol {}) pciCfg pol ds ENTROPY_REQUESTQ (.popSplit 0 0 0 [] []) hLive
  have hIrq : (latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ).2 =
      pciConfigIrqWillDeliver pciCfg ds.bridged.transport := hFault.2.2.1
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  simp at hCan'
  have hEq : stepEntropyPciExplicitFill pciCfg pol entPol ds reqId payload reportedUsedLen =
      ({ ds with bridged := (latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ).1 },
       .queueFaulted (.invalidCompletionId reqId) (latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ).2) := by
    unfold stepEntropyPciExplicitFill
    simp [hq, hCan', hLook, hNotHalted, hOverflow]
  rw [hEq]
  have hCount : activeQueueInFlightCount
      (latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ).1.activeQueues ENTROPY_REQUESTQ =
      st.inFlight.length := by
    unfold latchPciDeviceFault activeQueueInFlightCount
    simp [hLook, lookupActiveQueue_upsert_eq, markActiveQueueNeedsReset]
  exact ⟨rfl, rfl, hCount, hFault.1, by simp [hIrq]⟩

/-- **§2.7.8.2 MMIO Split `reqId ≥ 2^16` Overflow Non-Truncation Theorem**:
    MMIO counterpart to `T_entropy_pci_explicitFill_reqId_overflow_no_truncation`. -/
theorem T_entropy_mmio_explicitFill_reqId_overflow_no_truncation
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyMmioState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    {q : QueueSlotConfig} {st : SplitDevState}
    (hLive : isDeviceLive ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0)) = true)
    (hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.split st))
    (hNotHalted : st.needsReset = false)
    (hOverflow : reqId ≥ U16_MOD) :
    let res := stepEntropyMmioExplicitFill mmioCfg pol entPol ds reqId payload reportedUsedLen
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    activeQueueInFlightCount res.1.bridged.activeQueues ENTROPY_REQUESTQ = st.inFlight.length ∧
    statusHasBit res.1.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    res.2 = .queueFaulted (.invalidCompletionId reqId) true := by
  have hFault := T_mmioDevice_fault_propagates_needs_reset_and_halts
    (entropyProtocol {}) mmioCfg pol ds ENTROPY_REQUESTQ (.popSplit 0 0 0 [] []) hLive
  have hIrq : (latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ).2 = true := hFault.2.2.1
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  simp at hCan'
  have hEq : stepEntropyMmioExplicitFill mmioCfg pol entPol ds reqId payload reportedUsedLen =
      ({ ds with bridged := (latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ).1 },
       .queueFaulted (.invalidCompletionId reqId) (latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ).2) := by
    unfold stepEntropyMmioExplicitFill
    simp [hq, hCan', hLook, hNotHalted, hOverflow]
  rw [hEq]
  have hCount : activeQueueInFlightCount
      (latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ).1.activeQueues ENTROPY_REQUESTQ =
      st.inFlight.length := by
    unfold latchMmioDeviceFault activeQueueInFlightCount
    simp [hLook, lookupActiveQueue_upsert_eq, markActiveQueueNeedsReset]
  exact ⟨rfl, rfl, hCount, hFault.1, by simp [hIrq]⟩

/-- **§2.1.2 PCI Explicit-Fill Halted-Queue Blocking Theorem**:
    When queue `0` already has local `st.needsReset = true` (Split or Packed), `stepEntropyPciExplicitFill`
    returns `(ds, .blockedNotOperational)` without writing guest `ByteMem` or mutating state. -/
theorem T_entropy_pci_explicitFill_needsReset_blocked
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyPciState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    {q : QueueSlotConfig}
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0)) = true)
    (hHalted : (∃ st, lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.split st) ∧ st.needsReset = true) ∨
               (∃ st, lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.packed st) ∧ st.needsReset = true)) :
    stepEntropyPciExplicitFill pciCfg pol entPol ds reqId payload reportedUsedLen =
      (ds, .blockedNotOperational) := by
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  simp at hCan'
  rcases hHalted with ⟨st, hLook, hNr⟩ | ⟨st, hLook, hNr⟩
  · simp [stepEntropyPciExplicitFill, hq, hCan', hLook, hNr]
  · simp [stepEntropyPciExplicitFill, hq, hCan', hLook, hNr]

/-- **§2.1.2 MMIO Explicit-Fill Halted-Queue Blocking Theorem**:
    MMIO counterpart to `T_entropy_pci_explicitFill_needsReset_blocked`. -/
theorem T_entropy_mmio_explicitFill_needsReset_blocked
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyMmioState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    {q : QueueSlotConfig}
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0)) = true)
    (hHalted : (∃ st, lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.split st) ∧ st.needsReset = true) ∨
               (∃ st, lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.packed st) ∧ st.needsReset = true)) :
    stepEntropyMmioExplicitFill mmioCfg pol entPol ds reqId payload reportedUsedLen =
      (ds, .blockedNotOperational) := by
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  simp at hCan'
  rcases hHalted with ⟨st, hLook, hNr⟩ | ⟨st, hLook, hNr⟩
  · simp [stepEntropyMmioExplicitFill, hq, hCan', hLook, hNr]
  · simp [stepEntropyMmioExplicitFill, hq, hCan', hLook, hNr]

/-- **§2.7.9 PCI Split Explicit-Fill `VIRTIO_F_IN_ORDER` Precedence Theorem**:
    When `VIRTIO_F_IN_ORDER` is negotiated on a live Split `requestq` and an out-of-order
    in-flight `reqId` (`< 2^16`, not at `st.inFlight.head?`) is passed to `stepEntropyPciExplicitFill`,
    the queue faults with `.queueFaulted (.inOrderCompletionViolation expected actual) _` for ANY
    `payload` and `reportedUsedLen` (strictly taking precedence over `.entropyFaulted` even on
    invalid payloads) while leaving guest `ByteMem` and `devState` completely untouched. -/
theorem T_entropy_pci_explicitFill_split_inOrder_precedence
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyPciState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    {q : QueueSlotConfig} {st : SplitDevState} {req : SplitInFlightReq} {expected : BitVec 16}
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0)) = true)
    (hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.split st))
    (hNotHalted : st.needsReset = false)
    (hInRange : reqId < U16_MOD)
    (hReq : lookupSplitInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ (BitVec.ofNat 16 reqId) = some req)
    (hInOrd : st.cfg.features.inOrder = true)
    (hHead : st.inFlight.head?.map SplitInFlightReq.headIdx = some expected)
    (hNe : expected ≠ req.headIdx) :
    let res := stepEntropyPciExplicitFill pciCfg pol entPol ds reqId payload reportedUsedLen
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    ∃ cfgIrq : Bool,
      res.2 = .queueFaulted (.inOrderCompletionViolation expected.toNat req.headIdx.toNat) cfgIrq := by
  have hNotGe : ¬ reqId ≥ U16_MOD := Nat.not_le.mpr hInRange
  have hFind : st.inFlight.find? (fun r => r.headIdx == BitVec.ofNat 16 reqId) = some req := by
    simpa [lookupSplitInFlight, hLook] using hReq
  have hBeq := List.find?_some hFind
  have hHeadEq : req.headIdx = BitVec.ofNat 16 reqId := beq_iff_eq.mp (by simpa using hBeq)
  have hFindReq : st.inFlight.find? (fun r => r.headIdx == req.headIdx) = some req := by
    rw [hHeadEq]; exact hFind
  have hBne : (some expected != some req.headIdx) = true := by
    simp [bne_iff_ne, hNe]
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  have hCanReq : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed req.headIdx 0)) ds.bridged.transport.suspendTransition = true := by
    simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan'
  have hStepQ : (stepSplitQueue pol pciCfg.ram st (.completeUsed req.headIdx 0)).2 =
      .faultTriggered (.inOrderCompletionViolation expected.toNat req.headIdx.toNat) := by
    unfold stepSplitQueue
    simp [hNotHalted, hFindReq, hInOrd, hHead, hBne]
  have hOp : ∃ (b' : PciBridgedState) (doFault cfgIrq : Bool),
      stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ (.split (.completeUsed req.headIdx 0)) =
        (b', .splitStep (.faultTriggered (.inOrderCompletionViolation expected.toNat req.headIdx.toNat)) false doFault cfgIrq) := by
    unfold stepPciBridgedQueueOp
    simp only [lookupPciQueue?_of_queues pciCfg _ hq, hCanReq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook]
    cases hS : stepSplitQueue pol pciCfg.ram st (.completeUsed req.headIdx 0) with
    | mk st' sOut =>
      have hsOut : sOut = .faultTriggered (.inOrderCompletionViolation expected.toNat req.headIdx.toNat) := by
        simpa [hS] using hStepQ
      subst hsOut
      exact ⟨_, _, _, rfl⟩
  rcases hOp with ⟨b', doFault, cfgIrq, hOpEq⟩
  unfold stepEntropyPciExplicitFill
  simp only [hq, hCan', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook, hNotHalted, hNotGe,
    hReq, hInOrd, hHead, hBne, Bool.and_self, hOpEq]
  exact ⟨trivial, trivial, cfgIrq, rfl⟩

/-- **§2.8.8 PCI Packed Explicit-Fill `VIRTIO_F_IN_ORDER` Precedence Theorem**:
    Packed-ring counterpart to `T_entropy_pci_explicitFill_split_inOrder_precedence`. -/
theorem T_entropy_pci_explicitFill_packed_inOrder_precedence
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyPciState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    {q : QueueSlotConfig} {st : PackedDevState} {req : PackedInFlightReq} {expected : Nat}
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0)) = true)
    (hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.packed st))
    (hNotHalted : st.needsReset = false)
    (hReq : lookupPackedInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ reqId = some req)
    (hInOrd : st.cfg.features.inOrder = true)
    (hHead : st.inFlight.head?.map PackedInFlightReq.bufferId = some expected)
    (hNe : expected ≠ req.bufferId) :
    let res := stepEntropyPciExplicitFill pciCfg pol entPol ds reqId payload reportedUsedLen
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    ∃ cfgIrq : Bool,
      res.2 = .queueFaulted (.inOrderCompletionViolation expected req.bufferId) cfgIrq := by
  have hFind : st.inFlight.find? (fun r => r.bufferId == reqId) = some req := by
    simpa [lookupPackedInFlight, hLook] using hReq
  have hBeq := List.find?_some hFind
  have hIdEq : req.bufferId = reqId := beq_iff_eq.mp (by simpa using hBeq)
  have hFindReq : st.inFlight.find? (fun r => r.bufferId == req.bufferId) = some req := by
    rw [hIdEq]; exact hFind
  have hBne : (some expected != some req.bufferId) = true := by
    simp [bne_iff_ne, hNe]
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  have hCanReq : canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed req.bufferId 0)) ds.bridged.transport.suspendTransition = true := by
    simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan'
  have hStepQ : (stepPackedQueue pol pciCfg.ram st (.completeUsed req.bufferId 0)).2 =
      .faultTriggered (.inOrderCompletionViolation expected req.bufferId) := by
    unfold stepPackedQueue
    simp [hNotHalted, hFindReq, hInOrd, hHead, hBne]
  have hOp : ∃ (b' : PciBridgedState) (doFault cfgIrq : Bool),
      stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ (.packed (.completeUsed req.bufferId 0)) =
        (b', .packedStep (.faultTriggered (.inOrderCompletionViolation expected req.bufferId)) false doFault cfgIrq) := by
    unfold stepPciBridgedQueueOp
    simp only [lookupPciQueue?_of_queues pciCfg _ hq, hCanReq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook]
    cases hS : stepPackedQueue pol pciCfg.ram st (.completeUsed req.bufferId 0) with
    | mk st' pOut =>
      have hpOut : pOut = .faultTriggered (.inOrderCompletionViolation expected req.bufferId) := by
        simpa [hS] using hStepQ
      subst hpOut
      exact ⟨_, _, _, rfl⟩
  rcases hOp with ⟨b', doFault, cfgIrq, hOpEq⟩
  unfold stepEntropyPciExplicitFill
  simp only [hq, hCan', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook, hNotHalted,
    hReq, hInOrd, hHead, hBne, Bool.and_self, hOpEq]
  exact ⟨trivial, trivial, cfgIrq, rfl⟩

/-- **§2.7.9 MMIO Split Explicit-Fill `VIRTIO_F_IN_ORDER` Precedence Theorem**:
    MMIO Split counterpart to `T_entropy_pci_explicitFill_split_inOrder_precedence`. -/
theorem T_entropy_mmio_explicitFill_split_inOrder_precedence
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyMmioState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    {q : QueueSlotConfig} {st : SplitDevState} {req : SplitInFlightReq} {expected : BitVec 16}
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0)) = true)
    (hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.split st))
    (hNotHalted : st.needsReset = false)
    (hInRange : reqId < U16_MOD)
    (hReq : lookupSplitInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ (BitVec.ofNat 16 reqId) = some req)
    (hInOrd : st.cfg.features.inOrder = true)
    (hHead : st.inFlight.head?.map SplitInFlightReq.headIdx = some expected)
    (hNe : expected ≠ req.headIdx) :
    let res := stepEntropyMmioExplicitFill mmioCfg pol entPol ds reqId payload reportedUsedLen
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    ∃ cfgIrq : Bool,
      res.2 = .queueFaulted (.inOrderCompletionViolation expected.toNat req.headIdx.toNat) cfgIrq := by
  have hNotGe : ¬ reqId ≥ U16_MOD := Nat.not_le.mpr hInRange
  have hFind : st.inFlight.find? (fun r => r.headIdx == BitVec.ofNat 16 reqId) = some req := by
    simpa [lookupSplitInFlight, hLook] using hReq
  have hBeq := List.find?_some hFind
  have hHeadEq : req.headIdx = BitVec.ofNat 16 reqId := beq_iff_eq.mp (by simpa using hBeq)
  have hFindReq : st.inFlight.find? (fun r => r.headIdx == req.headIdx) = some req := by
    rw [hHeadEq]; exact hFind
  have hBne : (some expected != some req.headIdx) = true := by
    simp [bne_iff_ne, hNe]
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  have hCanReq : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed req.headIdx 0)) ds.bridged.transport.suspendTransition = true := by
    simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan'
  have hStepQ : (stepSplitQueue pol mmioCfg.ram st (.completeUsed req.headIdx 0)).2 =
      .faultTriggered (.inOrderCompletionViolation expected.toNat req.headIdx.toNat) := by
    unfold stepSplitQueue
    simp [hNotHalted, hFindReq, hInOrd, hHead, hBne]
  have hOp : ∃ (b' : MmioBridgedState) (doFault cfgIrq : Bool),
      stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ (.split (.completeUsed req.headIdx 0)) =
        (b', .splitStep (.faultTriggered (.inOrderCompletionViolation expected.toNat req.headIdx.toNat)) false doFault cfgIrq) := by
    unfold stepMmioBridgedQueueOp
    simp only [hq, hCanReq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook]
    cases hS : stepSplitQueue pol mmioCfg.ram st (.completeUsed req.headIdx 0) with
    | mk st' sOut =>
      have hsOut : sOut = .faultTriggered (.inOrderCompletionViolation expected.toNat req.headIdx.toNat) := by
        simpa [hS] using hStepQ
      subst hsOut
      exact ⟨_, _, _, rfl⟩
  rcases hOp with ⟨b', doFault, cfgIrq, hOpEq⟩
  unfold stepEntropyMmioExplicitFill
  simp only [hq, hCan', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook, hNotHalted, hNotGe,
    hReq, hInOrd, hHead, hBne, Bool.and_self, hOpEq]
  exact ⟨trivial, trivial, cfgIrq, rfl⟩

/-- **§2.8.8 MMIO Packed Explicit-Fill `VIRTIO_F_IN_ORDER` Precedence Theorem**:
    MMIO Packed counterpart to `T_entropy_pci_explicitFill_packed_inOrder_precedence`. -/
theorem T_entropy_mmio_explicitFill_packed_inOrder_precedence
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (entPol : EntropyPolicy)
    (ds : EntropyMmioState) (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
    {q : QueueSlotConfig} {st : PackedDevState} {req : PackedInFlightReq} {expected : Nat}
    (hq : ds.bridged.transport.queues[ENTROPY_REQUESTQ]? = some q)
    (hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0)) = true)
    (hLook : lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ = some (.packed st))
    (hNotHalted : st.needsReset = false)
    (hReq : lookupPackedInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ reqId = some req)
    (hInOrd : st.cfg.features.inOrder = true)
    (hHead : st.inFlight.head?.map PackedInFlightReq.bufferId = some expected)
    (hNe : expected ≠ req.bufferId) :
    let res := stepEntropyMmioExplicitFill mmioCfg pol entPol ds reqId payload reportedUsedLen
    res.1.mem = ds.mem ∧
    res.1.devState = ds.devState ∧
    ∃ cfgIrq : Bool,
      res.2 = .queueFaulted (.inOrderCompletionViolation expected req.bufferId) cfgIrq := by
  have hFind : st.inFlight.find? (fun r => r.bufferId == reqId) = some req := by
    simpa [lookupPackedInFlight, hLook] using hReq
  have hBeq := List.find?_some hFind
  have hIdEq : req.bufferId = reqId := beq_iff_eq.mp (by simpa using hBeq)
  have hFindReq : st.inFlight.find? (fun r => r.bufferId == req.bufferId) = some req := by
    rw [hIdEq]; exact hFind
  have hBne : (some expected != some req.bufferId) = true := by
    simp [bne_iff_ne, hNe]
  have hCan' := canStepBridgedQueue_default_to_any ds.bridged.transport.suspendTransition hCan
  have hCanReq : canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed req.bufferId 0)) ds.bridged.transport.suspendTransition = true := by
    simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan'
  have hStepQ : (stepPackedQueue pol mmioCfg.ram st (.completeUsed req.bufferId 0)).2 =
      .faultTriggered (.inOrderCompletionViolation expected req.bufferId) := by
    unfold stepPackedQueue
    simp [hNotHalted, hFindReq, hInOrd, hHead, hBne]
  have hOp : ∃ (b' : MmioBridgedState) (doFault cfgIrq : Bool),
      stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ (.packed (.completeUsed req.bufferId 0)) =
        (b', .packedStep (.faultTriggered (.inOrderCompletionViolation expected req.bufferId)) false doFault cfgIrq) := by
    unfold stepMmioBridgedQueueOp
    simp only [hq, hCanReq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook]
    cases hS : stepPackedQueue pol mmioCfg.ram st (.completeUsed req.bufferId 0) with
    | mk st' pOut =>
      have hpOut : pOut = .faultTriggered (.inOrderCompletionViolation expected req.bufferId) := by
        simpa [hS] using hStepQ
      subst hpOut
      exact ⟨_, _, _, rfl⟩
  rcases hOp with ⟨b', doFault, cfgIrq, hOpEq⟩
  unfold stepEntropyMmioExplicitFill
  simp only [hq, hCan', Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook, hNotHalted,
    hReq, hInOrd, hHead, hBne, Bool.and_self, hOpEq]
  exact ⟨trivial, trivial, cfgIrq, rfl⟩

/-! ## 5. Unified Chapter 5 Device Certificate (`T_entropy_certified`) -/

private theorem entropy_refines (cfg : EntropyConfig) (strict : cfg.policy = .oasisStrict)
    (s : EntropyState) (r : ChainRequest) :
    entropyContract.Allowed cfg s r (r.run (entropySpec.protocol cfg) s) := by
  by_cases hq : r.qIdx = ENTROPY_REQUESTQ
  · by_cases hd : r.readable = []
    · by_cases hz : totalRangeBytes r.writable = 0
      · have he : r.run (entropySpec.protocol cfg) s = .faulted s r.mem .zeroWritableCapacity := by
          simp [ChainRequest.run, execDeviceProtocolChain, entropySpec, entropyProtocol,
            handleEntropyChain, strict, EntropyPolicy.oasisStrict, hq, hd, hz]
        rw [he]
        exact ⟨trivial, ⟨rfl, hq, hd, hz⟩, rfl⟩
      have pos := Nat.pos_of_ne_zero hz
      have valid : entropyValid r := ⟨hq, hd, pos⟩
      by_cases ready : entropyReady cfg
      · have chunk : ∀ k, cfg.maxChunk = some k → 1 ≤ k := by
          intro k hk
          exact Nat.pos_of_ne_zero (fun e => ready.2 (hk.trans (congrArg some e)))
        have req : EntropyDriverRequestValid cfg.policy r.readable r.writable := by
          rw [strict]; exact valid.2
        obtain ⟨hexec, hresp, _⟩ := T_entropy_step_compliant cfg s r.mem
          r.readable r.writable req ready.1 chunk
        unfold ChainRequest.run entropySpec
        dsimp only
        rw [hq, hexec]
        exact ⟨trivial, _, hresp, ⟨valid, ready, rfl, rfl, rfl⟩,
          (T_entropy_response_bounds_and_consumer_sound hresp).2.2.2.1, rfl⟩
      · have broken : cfg.pool = [] ∨ cfg.maxChunk = some 0 := by
          by_cases hp : cfg.pool = []
          · exact Or.inl hp
          exact Or.inr (Classical.byContradiction fun hc => ready ⟨hp, hc⟩)
        have he : r.run (entropySpec.protocol cfg) s = .faulted s r.mem .emptyEntropySource := by
          rcases broken with hp | hc
          · simp [ChainRequest.run, execDeviceProtocolChain, entropySpec, entropyProtocol,
              handleEntropyChain, strict, EntropyPolicy.oasisStrict, hq, hd, hz, hp]
          · simp [ChainRequest.run, execDeviceProtocolChain, entropySpec, entropyProtocol,
              handleEntropyChain, strict, EntropyPolicy.oasisStrict, hq, hd, hz, entropyTargetFillLen, hc]
        rw [he]
        exact ⟨trivial, ⟨rfl, valid, ready⟩, rfl⟩
    · have he : r.run (entropySpec.protocol cfg) s =
          .faulted s r.mem (.forbiddenReadableBuffers (readByteStream r.mem r.readable).length) := by
        simp [ChainRequest.run, execDeviceProtocolChain, entropySpec, entropyProtocol,
          handleEntropyChain, strict, EntropyPolicy.oasisStrict, hq, hd]
      rw [he]
      exact ⟨trivial, ⟨rfl, hq, hd, rfl⟩, rfl⟩
  · have he : r.run (entropySpec.protocol cfg) s = .faulted s r.mem (.unexpectedQueue r.qIdx) := by
      simp [ChainRequest.run, execDeviceProtocolChain, entropySpec, entropyProtocol,
        handleEntropyChain, bne_iff_ne, hq]
    rw [he]
    exact ⟨trivial, ⟨rfl, rfl, hq⟩, rfl⟩

/-- **Mandatory Chapter 5 Device Certificate for OASIS VIRTIO 1.4 §5.4 Entropy (`T_entropy_certified`)**:
    unconditionally certifies `entropySpec` against its declarative `entropyContract`, discharging
    all 21 static profile, config equivalence, lifecycle/hook, refinement, safety, liveness,
    driver-compatibility, and dual-polarity constructive non-vacuity obligations. -/
theorem T_entropy_certified : DeviceCertified entropySpec entropyContract where
  profile_wf := by decide
  protocol_profile_eq := fun _ => rfl
  configValid_iff := fun cfg => by
    simp [entropySpec, entropyContract]
  transportConfigCompat_iff := fun _ _ _ _ => by
    simp [entropySpec, entropyContract]
  serviceable_valid := fun _ h => h.1
  init_inv := fun _ _ => ⟨rfl, Nat.le_refl 0⟩
  reset_sound := fun _ _ _ _ => ⟨⟨rfl, Nat.le_refl 0⟩, rfl⟩
  queueReset_preserves := fun _ _ _ _ hi => ⟨hi, fun _ _ => trivial⟩
  lock_sound := fun _ _ _ _ _ hi _ => ⟨hi, trivial⟩
  host_preserves := fun _ _ _ _ _ h => False.elim h
  initConfigBytes_length := fun _ sz _ _ hHasOrZero => by
    rcases hHasOrZero with hHas | rfl
    · cases hHas
    · rfl
  onConfigWrite_sound := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h
    simp [entropySpec, entropyProtocol] at h
  start_iff := fun _ _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  refines := fun cfg s r hCfg _ => entropy_refines cfg hCfg s r
  preserves := by
    intro cfg s r out _ hi ha
    refine ⟨?_, fun _ _ => trivial⟩
    cases out with
    | deferred s' _ =>
      rcases ha with ⟨hNot, _, _⟩
      exact False.elim (hNot trivial)
    | faulted s' _ _ =>
      change entropyInv s'
      rw [show s' = s from ha.2.1.1]
      exact hi
    | completed s' _ n =>
      obtain ⟨_, bs, hr, hn, _, _⟩ := ha
      have pos := (T_entropy_response_bounds_and_consumer_sound
        (show EntropyDeviceResponseValid r.writable bs n from hr)).1
      obtain ⟨_, _, hcur, htotal, hcount⟩ := hn
      obtain ⟨h1, h2⟩ := hi
      change s'.cursor = s'.totalBytesServed ∧ s'.requestsServed ≤ s'.totalBytesServed
      rw [hcur, htotal, hcount]
      omega
  oob_queue_faults := by
    intro cfg maxQ s r _ _ hMax hGe _
    have hMaxEq : maxQ = ENTROPY_NUM_QUEUES := Option.some.inj hMax.symm
    have hNe : r.qIdx ≠ ENTROPY_REQUESTQ := by
      rw [hMaxEq] at hGe; unfold ENTROPY_NUM_QUEUES ENTROPY_REQUESTQ at *; omega
    refine ⟨s, .unexpectedQueue r.qIdx, ?_⟩
    simp [ChainRequest.run, execDeviceProtocolChain, entropySpec, entropyProtocol,
      handleEntropyChain, bne_iff_ne, hNe]
  ready_start := fun _ _ _ _ _ _ _ => trivial
  noFault := by
    intro cfg _ r reason _ _ _ hv hr hf
    have hd : r.readable = [] := hv.2.no_readable
    have hz := Nat.ne_of_gt hv.2.has_writable_cap
    cases reason <;> simp [entropyContract, entropyFault, hv.1, hd, hz] at hf
    exact hf.2.2 hr
  witnesses := by
    intro cfg ⟨strict, ready⟩
    refine ⟨⟨EntropyOp.fill⟩, ?_, ?_⟩
    · intro op
      cases op
      let r : ChainRequest := ⟨fun _ => 0, 0, [], [⟨0x2000, 1⟩]⟩
      have ok : EntropyDriverRequestValid cfg.policy r.readable r.writable := by
        rw [strict]; exact ⟨rfl, by decide⟩
      have chunk : ∀ k, cfg.maxChunk = some k → 1 ≤ k :=
        fun _ h => Nat.pos_of_ne_zero (fun e => ready.2 (h.trans (congrArg some e)))
      obtain ⟨he, hr, _⟩ := T_entropy_step_compliant cfg initEntropyState r.mem
        r.readable r.writable ok ready.1 chunk
      exact ⟨_, r, _, _, _, .init, rfl, ⟨rfl, rfl, by decide⟩, ready, by decide, he,
        (T_entropy_response_bounds_and_consumer_sound hr).1⟩
    · let rBad : ChainRequest := ⟨fun _ => 0, 1, [], [⟨0x2000, 1⟩]⟩
      refine ⟨initEntropyState, rBad, initEntropyState, .unexpectedQueue 1, .init, ?_, rfl, rfl, by decide⟩
      simp [ChainRequest.run, execDeviceProtocolChain, entropySpec, entropyProtocol,
        handleEntropyChain, rBad, ENTROPY_REQUESTQ]
  transport_inhabited := by
    let ram : RamLayout := { ranges := [{ addr := 0x1000, len := 0x10000 }] }
    let cfg : EntropyConfig := {}
    have hServ : entropyContract.Serviceable cfg := ⟨rfl, by unfold entropyReady; decide⟩
    exact ⟨⟨cfg, mkEntropyPciConfig ram 16, hServ, by decide⟩,
           ⟨cfg, mkEntropyMmioConfig ram 16, hServ, by decide⟩⟩

/-! ## OASIS §5.4 Bridged Traceability Bindings (Refinement Theorems) -/

attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_certified

attribute [oasis "entropy.profile.id_and_single_requestq" refinement] T_entropy_pci_config_valid_mk
attribute [oasis "entropy.profile.id_and_single_requestq" refinement] T_entropy_mmio_config_valid_mk

attribute [oasis "entropy.op.no_readable_buffers" refinement] T_entropy_pci_readable_fault_triggers_needs_reset
attribute [oasis "entropy.op.no_readable_buffers" refinement] T_entropy_mmio_readable_fault_triggers_needs_reset

attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" refinement] T_entropy_pci_complete_split_sound
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" refinement] T_entropy_pci_complete_packed_sound
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" refinement] T_entropy_mmio_complete_split_sound
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" refinement] T_entropy_mmio_complete_packed_sound

attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_config_valid_mk
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_config_valid_mk
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_only_queue_0_exists
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_only_queue_0_exists
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_zero_config_space_invariant
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_zero_config_space_invariant
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_zero_config_space_rejected
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_zero_config_space_rejected
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_complete_split_sound
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_complete_packed_sound
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_complete_split_sound
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_complete_packed_sound
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] stepEntropyPciExplicitFill_preserves_inv
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] stepEntropyMmioExplicitFill_preserves_inv
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_explicitFill_writes_confined_to_ram
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_explicitFill_writes_confined_to_ram
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_explicitFill_reqId_overflow_no_truncation
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_explicitFill_reqId_overflow_no_truncation
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_explicitFill_needsReset_blocked
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_explicitFill_needsReset_blocked
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_explicitFill_split_inOrder_precedence
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_pci_explicitFill_packed_inOrder_precedence
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_explicitFill_split_inOrder_precedence
attribute [oasis "entropy.conformance.driver_and_device_clauses" refinement] T_entropy_mmio_explicitFill_packed_inOrder_precedence

end LeanVirtio.Device
