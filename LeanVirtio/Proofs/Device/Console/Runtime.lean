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
# Transport-Bridged §5.3 Console Device Proofs (PCI & MMIO)

Proves:
1. Compliant PCI & MMIO factory soundness (`T_console_pci_config_valid_mk`,
   `T_console_mmio_config_valid_mk`) for both single-port (`2` queues) and multiport
   (`2 * maxNrPorts + 2` queues) configurations (§4.1, §4.2, §5.3.1–§5.3.4).
2. Bridged PCI & MMIO trace invariant preservation (`T_console_pci_trace_preserves_inv`,
   `T_console_mmio_trace_preserves_inv`) and guest RAM spatial confinement
   (`T_console_pci_step_writes_confined_to_ram`, `T_console_mmio_step_writes_confined_to_ram`).
3. Initial 12-byte config-space layout soundness (`T_console_pci_init_config_space_sound`,
   `T_console_mmio_init_config_space_sound`).
4. Pre-init emergency write safety (`AMB-CON-02`, §5.3.5.1):
   - `T_console_pci_emergWrite_pre_init_sound`
   - `T_console_mmio_emergWrite_pre_init_sound`
   - Preserves transport/bridged invariants, `ConsolePortLifecycleInv`, and guest `ByteMem`
     even when `status = 0` (unconfigured device), and rejects when `F_EMERG_WRITE` is not offered.
-/

module

public import LeanVirtio.Spec.Device.Console.Runtime
public import LeanVirtio.Proofs.Device.Console.Protocol
public import LeanVirtio.Proofs.Device.Runtime
import all LeanVirtio.Proofs.Transport.Pci
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Proofs.Transport.Mmio

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Compliant §5.3 PCI & MMIO Factory Soundness (§4.1, §4.2, §5.3.1–§5.3.4) -/

private theorem hasFeatureBit_or_true_right_con {a b idx : Nat}
    (h : hasFeatureBit b idx = true) :
    hasFeatureBit (a ||| b) idx = true := by
  rw [hasFeatureBit_iff_testBit] at h ⊢
  rw [Nat.testBit_or, h, Bool.or_true]

/-- **§5.3 PCI Factory Soundness**: `mkConsolePciConfig` satisfies `consoleProfile.pciConfigValid`
    and `DeviceProfilePciConfigProp` whenever `0 < qMax ≤ MAX_QUEUE_SIZE`, `consoleNumQueues`
    fits in `le16` (`< U16_MOD`), `notifyCap` covers all queues (which holds for default `4096`
    when `numQ ≤ 1024`), `qMax` is power-of-two or `VIRTIO_F_RING_PACKED` is offered, and
    offered features are console-valid (§4.1.4.3.1, §4.1.4.4.1, §5.3). -/
@[model_check "console.conformance.driver_and_device_clauses",
  model_check "console.ports.one_or_more_and_queues", oasis_helper]
theorem T_console_pci_config_valid_mk
    (ram : RamLayout) (qMax : Nat) (multiport : Bool := false) (maxNrPorts : Nat := 1)
    (extraFeatures : Nat := 0) (msixEnabled : Bool := false)
    (msixTableSize : Nat := 0) (sriovCap : Bool := false)
    (hPos : 0 < qMax) (hBound : qMax ≤ MAX_QUEUE_SIZE)
    (hNumQLe : consoleNumQueues multiport maxNrPorts ≤ 1024)
    (hPow2OrPacked : hasFeatureBit extraFeatures VIRTIO_F_RING_PACKED = true ∨ isPowerOfTwo qMax = true)
    (hFeat : consoleOfferedFeaturesCheck .pci
      (featureBit VIRTIO_F_VERSION_1 ||| (if multiport then featureBit VIRTIO_CONSOLE_F_MULTIPORT else 0) ||| extraFeatures)
      sriovCap = true) :
    let cfg := mkConsolePciConfig ram qMax multiport maxNrPorts extraFeatures msixEnabled msixTableSize sriovCap
    consoleProfile.pciConfigValid cfg = true ∧
    DeviceProfilePciConfigProp consoleProfile cfg := by
  have hMinQ : 2 ≤ consoleNumQueues multiport maxNrPorts := by
    unfold consoleNumQueues CONSOLE_MIN_QUEUES
    cases multiport <;> simp <;> omega
  have hNumQLt : consoleNumQueues multiport maxNrPorts < U16_MOD := by
    unfold U16_MOD; omega
  have hProp : DeviceProfilePciConfigProp consoleProfile
      (mkConsolePciConfig ram qMax multiport maxNrPorts extraFeatures msixEnabled msixTableSize sriovCap) := by
    refine ⟨by decide, ?_, ?_, ?_, ?_, Nat.le_refl _, Or.inl rfl, ?_, ?_⟩
    · exact (DeviceProfile.offeredFeaturesValid_iff consoleProfile .pci _ [] sriovCap).mp hFeat
    · refine ⟨by simp [consoleProfile, CONSOLE_MIN_QUEUES, mkConsolePciConfig]; exact hMinQ,
              by simp [mkConsolePciConfig]; omega, ?_, ?_, ?_⟩
      · intro maxQ hMax; simp [consoleProfile] at hMax
      · intro i hi sz hget
        simp only [mkConsolePciConfig, List.getElem?_replicate] at hget
        split at hget
        · cases hget; exact hPos
        · cases hget
      · intro sz hMem
        simp only [mkConsolePciConfig, List.mem_replicate] at hMem
        rw [hMem.2]; exact hBound
    · simp [mkConsolePciConfig]; exact hNumQLt
    · intro sz hMem
      simp only [mkConsolePciConfig, List.mem_replicate] at hMem
      rw [hMem.2]
      rcases hPow2OrPacked with hPack | hPow2
      · exact Or.inr (Or.inl (hasFeatureBit_or_true_right_con hPack))
      · exact Or.inr (Or.inr hPow2)
    · simp only [mkConsolePciConfig, List.length_replicate, BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
      by_cases hNd : hasFeatureBit
          ((featureBit VIRTIO_F_VERSION_1 ||| if multiport = true then featureBit VIRTIO_CONSOLE_F_MULTIPORT else 0) ||| extraFeatures)
          VIRTIO_F_NOTIFICATION_DATA = true
      · refine ⟨by simp only [hNd, ↓reduceIte],
                by simp only [hNd, ↓reduceIte]; decide,
                by simp only [hNd, ↓reduceIte]; decide, ?_⟩
        intro off hOff
        simp only [hNd, ↓reduceIte, List.mem_range] at hOff ⊢
        omega
      · have hNdF : hasFeatureBit
            ((featureBit VIRTIO_F_VERSION_1 ||| if multiport = true then featureBit VIRTIO_CONSOLE_F_MULTIPORT else 0) ||| extraFeatures)
            VIRTIO_F_NOTIFICATION_DATA = false := Bool.eq_false_iff.mpr hNd
        refine ⟨by simp only [hNdF, Bool.false_eq_true, ↓reduceIte],
                by simp only [hNdF, Bool.false_eq_true, ↓reduceIte]; decide,
                by simp only [hNdF, Bool.false_eq_true, ↓reduceIte]; decide, ?_⟩
        intro off hOff
        simp only [hNdF, Bool.false_eq_true, ↓reduceIte, List.mem_range] at hOff ⊢
        omega
    · intro _
      simp [mkConsolePciConfig, U16_MOD]
      omega
  exact ⟨(DeviceProfile.pciConfigValid_iff consoleProfile _).mpr hProp, hProp⟩

/-- **§5.3 MMIO Factory Soundness**: `mkConsoleMmioConfig` satisfies `consoleProfile.mmioConfigValid`
    and `DeviceProfileMmioConfigProp` whenever `0 < qMax ≤ MAX_QUEUE_SIZE`, `consoleNumQueues ≤ U16_MOD`,
    and offered features are console-valid on MMIO (§4.2, §5.3). -/
@[model_check "console.conformance.driver_and_device_clauses",
  model_check "console.ports.one_or_more_and_queues", oasis_helper]
theorem T_console_mmio_config_valid_mk
    (ram : RamLayout) (qMax : Nat) (multiport : Bool := false) (maxNrPorts : Nat := 1)
    (extraFeatures : Nat := 0) (vendorId : BitVec 32 := 0)
    (hPos : 0 < qMax) (hBound : qMax ≤ MAX_QUEUE_SIZE)
    (hNumQLe : consoleNumQueues multiport maxNrPorts ≤ U16_MOD)
    (hFeat : consoleOfferedFeaturesCheck .mmio
      (featureBit VIRTIO_F_VERSION_1 ||| (if multiport then featureBit VIRTIO_CONSOLE_F_MULTIPORT else 0) ||| extraFeatures)
      false = true) :
    let cfg := mkConsoleMmioConfig ram qMax multiport maxNrPorts extraFeatures vendorId
    consoleProfile.mmioConfigValid cfg = true ∧
    DeviceProfileMmioConfigProp consoleProfile cfg := by
  have hMinQ : 2 ≤ consoleNumQueues multiport maxNrPorts := by
    unfold consoleNumQueues CONSOLE_MIN_QUEUES
    cases multiport <;> simp <;> omega
  have hProp : DeviceProfileMmioConfigProp consoleProfile
      (mkConsoleMmioConfig ram qMax multiport maxNrPorts extraFeatures vendorId) := by
    refine ⟨by decide, rfl, ?_, ?_, Nat.le_refl _, Or.inl rfl⟩
    · exact (DeviceProfile.offeredFeaturesValid_iff consoleProfile .mmio _ [] false).mp hFeat
    · refine ⟨by simp [consoleProfile, CONSOLE_MIN_QUEUES, mkConsoleMmioConfig]; exact hMinQ,
              by simp [mkConsoleMmioConfig]; exact hNumQLe, ?_, ?_, ?_⟩
      · intro maxQ hMax; simp [consoleProfile] at hMax
      · intro i hi sz hget
        simp only [mkConsoleMmioConfig, List.getElem?_replicate] at hget
        split at hget
        · cases hget; exact hPos
        · cases hget
      · intro sz hMem
        simp only [mkConsoleMmioConfig, List.mem_replicate] at hMem
        rw [hMem.2]; exact hBound
  exact ⟨(DeviceProfile.mmioConfigValid_iff consoleProfile _).mpr hProp, hProp⟩

/-! ## 2. Initial Config Space & Trace Invariant Preservation (§4.1, §4.2, §5.3.4) -/

private theorem initConsoleConfigBytesPadded_length (conCfg : ConsoleConfig) (sz : Nat) :
    (initConsoleConfigBytesPadded conCfg sz).length = max CONSOLE_CONFIG_SPACE_SIZE sz := by
  unfold initConsoleConfigBytesPadded
  have hBase : (initConsoleConfigBytes conCfg).length = CONSOLE_CONFIG_SPACE_SIZE :=
    T_console_config_encode_length _
  dsimp only
  split
  · simp [hBase]; omega
  · rw [hBase]; omega

private theorem initConsoleConfigBytesPadded_take (conCfg : ConsoleConfig) (sz : Nat) :
    (initConsoleConfigBytesPadded conCfg sz).take CONSOLE_CONFIG_SPACE_SIZE =
      initConsoleConfigBytes conCfg := by
  unfold initConsoleConfigBytesPadded
  have hBase : (initConsoleConfigBytes conCfg).length = CONSOLE_CONFIG_SPACE_SIZE :=
    T_console_config_encode_length _
  dsimp only
  split
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · exact List.take_of_length_le (by omega)

private theorem initPciDeviceState_configBytes_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (mem : ByteMem) :
    (initPciDeviceState proto cfg mem).bridged.transport.configSpace.deviceConfig =
      proto.initConfigBytes cfg.configSpaceSize := by
  unfold initPciDeviceState
  dsimp only
  split
  · rename_i hEq; exact (eq_of_beq hEq).symm
  · rfl

private theorem initMmioDeviceState_configBytes_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (mem : ByteMem) :
    (initMmioDeviceState proto cfg mem).bridged.transport.configSpace.deviceConfig =
      proto.initConfigBytes cfg.configSpaceSize := by
  unfold initMmioDeviceState
  dsimp only
  split
  · rename_i hEq; exact (eq_of_beq hEq).symm
  · rfl

/-- `initConsolePciState` populates a valid `virtio_console_config` (preserving any trailing
    `pciCfg.configSpaceSize` padding) and satisfies `PciDeviceInv` and `ConsolePortLifecycleInv`
    (§4.1, §5.3.4, §5.3.6.2.1). -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_pci_init_config_space_sound
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (mem : ByteMem)
    (hCfg : consoleProfile.pciConfigValid pciCfg = true) :
    let ds0 := initConsolePciState conCfg pciCfg mem
    ds0.bridged.transport.configSpace.deviceConfig.length = pciCfg.configSpaceSize ∧
    CONSOLE_CONFIG_SPACE_SIZE ≤ ds0.bridged.transport.configSpace.deviceConfig.length ∧
    decodeConsoleConfig? (ds0.bridged.transport.configSpace.deviceConfig.take CONSOLE_CONFIG_SPACE_SIZE) =
      some { cols := conCfg.initialCols, rows := conCfg.initialRows,
             maxNrPorts := BitVec.ofNat 32 (max 1 conCfg.maxNrPorts), emergWr := 0 } ∧
    PciDeviceInv consoleProfile pciCfg ds0 ∧
    ConsolePortLifecycleInv ds0.devState := by
  have hProp := (DeviceProfile.pciConfigValid_iff consoleProfile pciCfg).mp hCfg
  have hMin : CONSOLE_CONFIG_SPACE_SIZE ≤ pciCfg.configSpaceSize := hProp.config_min_size
  have hBytes : (initConsolePciState conCfg pciCfg mem).bridged.transport.configSpace.deviceConfig =
      initConsoleConfigBytesPadded conCfg pciCfg.configSpaceSize :=
    initPciDeviceState_configBytes_eq (consoleProtocol conCfg) pciCfg mem
  have hLen : (initConsoleConfigBytesPadded conCfg pciCfg.configSpaceSize).length = pciCfg.configSpaceSize := by
    rw [initConsoleConfigBytesPadded_length]; omega
  have hTake : (initConsoleConfigBytesPadded conCfg pciCfg.configSpaceSize).take CONSOLE_CONFIG_SPACE_SIZE =
      initConsoleConfigBytes conCfg := initConsoleConfigBytesPadded_take conCfg pciCfg.configSpaceSize
  refine ⟨by rw [hBytes, hLen], by rw [hBytes, hLen]; exact hMin, ?_, ?_, initConsoleState_portLifecycleInv conCfg⟩
  · rw [hBytes, hTake]
    exact T_console_config_roundtrip _
  · exact initPciDeviceState_inv consoleProfile (consoleProtocol conCfg) pciCfg mem hCfg

/-- `initConsoleMmioState` populates a valid `virtio_console_config` (preserving any trailing
    `mmioCfg.configSpaceSize` padding) and satisfies `MmioDeviceInv` and `ConsolePortLifecycleInv`
    (§4.2, §5.3.4, §5.3.6.2.1). -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_mmio_init_config_space_sound
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (mem : ByteMem)
    (hCfg : consoleProfile.mmioConfigValid mmioCfg = true) :
    let ds0 := initConsoleMmioState conCfg mmioCfg mem
    ds0.bridged.transport.configSpace.deviceConfig.length = mmioCfg.configSpaceSize ∧
    CONSOLE_CONFIG_SPACE_SIZE ≤ ds0.bridged.transport.configSpace.deviceConfig.length ∧
    decodeConsoleConfig? (ds0.bridged.transport.configSpace.deviceConfig.take CONSOLE_CONFIG_SPACE_SIZE) =
      some { cols := conCfg.initialCols, rows := conCfg.initialRows,
             maxNrPorts := BitVec.ofNat 32 (max 1 conCfg.maxNrPorts), emergWr := 0 } ∧
    MmioDeviceInv consoleProfile mmioCfg ds0 ∧
    ConsolePortLifecycleInv ds0.devState := by
  have hProp := (DeviceProfile.mmioConfigValid_iff consoleProfile mmioCfg).mp hCfg
  have hMin : CONSOLE_CONFIG_SPACE_SIZE ≤ mmioCfg.configSpaceSize := hProp.config_min_size
  have hBytes : (initConsoleMmioState conCfg mmioCfg mem).bridged.transport.configSpace.deviceConfig =
      initConsoleConfigBytesPadded conCfg mmioCfg.configSpaceSize :=
    initMmioDeviceState_configBytes_eq (consoleProtocol conCfg) mmioCfg mem
  have hLen : (initConsoleConfigBytesPadded conCfg mmioCfg.configSpaceSize).length = mmioCfg.configSpaceSize := by
    rw [initConsoleConfigBytesPadded_length]; omega
  have hTake : (initConsoleConfigBytesPadded conCfg mmioCfg.configSpaceSize).take CONSOLE_CONFIG_SPACE_SIZE =
      initConsoleConfigBytes conCfg := initConsoleConfigBytesPadded_take conCfg mmioCfg.configSpaceSize
  refine ⟨by rw [hBytes, hLen], by rw [hBytes, hLen]; exact hMin, ?_, ?_, initConsoleState_portLifecycleInv conCfg⟩
  · rw [hBytes, hTake]
    exact T_console_config_roundtrip _
  · exact initMmioDeviceState_inv consoleProfile (consoleProtocol conCfg) mmioCfg mem hCfg

private theorem pciWriteCommon_featuresLocked_transition_is_status
    (cfg : PciDeviceConfig) (st : PciState) (offset width val : Nat)
    (hWas : st.featuresLocked = false)
    (hNow : (stepPci cfg st (.driver (.writeCommon offset width val))).state.featuresLocked = true) :
    offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧ val ≠ 0 := by
  by_cases hSW : offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus
  · rcases hSW with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    intro hv0; subst hv0
    have hR0 := (T_pci_reset_complete cfg st).1
    rw [hR0] at hNow
    simp [PciStepOutcome.state, resetPciState, initPciState] at hNow
  · exfalso
    unfold stepPci stepPciWriteCommon at hNow
    dsimp only at hNow
    unfold writePciQueueAddrHalf at hNow
    dsimp only at hNow
    split at hNow
    all_goals try (rename_i h; exact hSW (Prod.mk.inj h))
    all_goals try (repeat (first
      | contradiction
      | (focus (simp [PciStepOutcome.state, updatePciQueue_featuresLocked, hWas] at hNow; done))
      | split at hNow))

private theorem mmioWrite_featuresLocked_transition_is_status
    (cfg : MmioDeviceConfig) (st : MmioState) (offset width val : Nat)
    (hWas : st.featuresLocked = false)
    (hNow : (stepMmio cfg st (.driver (.writeReg offset width val))).state.featuresLocked = true) :
    offset = mmioOffset .status ∧ width = 4 ∧ val % U32_MOD ≠ 0 := by
  by_cases hSW : offset = mmioOffset .status ∧ width = 4
  · rcases hSW with ⟨rfl, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    intro hv0
    unfold stepMmio stepMmioWrite at hNow
    dsimp only at hNow
    by_cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
    · simp [hPh, MmioStepOutcome.state, hWas] at hNow
    · simp only [hPh, mmioRegisterABI] at hNow
      have hR0 := validateStatusWrite_zero_always_resets st.status
        (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
         driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
        (st.negotiated VIRTIO_F_SUSPEND)
      change (BitVec.ofNat 32 val).toNat = 0 at hv0
      rw [hv0, hR0] at hNow
      simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hNow
  · exfalso
    unfold stepMmio stepMmioWrite at hNow
    dsimp only at hNow
    by_cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
    · simp [hPh, MmioStepOutcome.state, hWas] at hNow
    · simp only [hPh, Bool.false_eq_true, ite_false] at hNow
      by_cases hCfg : offset ≥ mmioRegisterLayout.size
      · simp only [hCfg, ite_true] at hNow
        repeat (first | contradiction | (focus (simp [MmioStepOutcome.state, hWas] at hNow; done)) | split at hNow)
      · simp only [hCfg, ite_false] at hNow
        by_cases hWA : (width != 4 || offset % 4 != 0) = true
        · simp [hWA, MmioStepOutcome.state, hWas] at hNow
        · simp only [hWA, Bool.false_eq_true, ite_false] at hNow
          have hW4 : width = 4 := by
            by_cases h : width = 4
            · exact h
            · exfalso; apply hWA; simp [h]
          split at hNow
          all_goals try exact hSW ⟨rfl, hW4⟩
          all_goals try ((try unfold writeMmioQueueAddrHalf at hNow; dsimp only at hNow); repeat (first
            | contradiction
            | (focus (simp [MmioStepOutcome.state, hWas] at hNow; done))
            | split at hNow))

/-- **Single-Step Bridged PCI Console Invariant Preservation**. -/
@[oasis_helper] theorem stepConsolePci_preserves_inv
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : ConsolePciState} (hInv : PciDeviceInv consoleProfile pciCfg ds)
    (act : PciDeviceAction) :
    PciDeviceInv consoleProfile pciCfg (stepConsolePci conCfg pciCfg pol ds act).1 :=
  stepPciDevice_preserves_inv consoleProfile (consoleProtocol conCfg) pciCfg pol hInv act

/-- **Bridged PCI Console Trace Invariant & RAM Confinement Theorem**. -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_pci_trace_preserves_inv
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (acts : List PciDeviceAction)
    (hInv : PciDeviceInv consoleProfile pciCfg ds) :
    PciDeviceInv consoleProfile pciCfg (runConsolePciTrace conCfg pciCfg pol ds acts).1 :=
  T_pciDevice_trace_preserves_inv consoleProfile (consoleProtocol conCfg) pciCfg pol ds acts hInv

/-- **Single-Step Bridged MMIO Console Invariant Preservation**. -/
@[oasis_helper] theorem stepConsoleMmio_preserves_inv
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : ConsoleMmioState} (hInv : MmioDeviceInv consoleProfile mmioCfg ds)
    (act : MmioDeviceAction) :
    MmioDeviceInv consoleProfile mmioCfg (stepConsoleMmio conCfg mmioCfg pol ds act).1 :=
  stepMmioDevice_preserves_inv consoleProfile (consoleProtocol conCfg) mmioCfg pol hInv act

/-- **Bridged MMIO Console Trace Invariant & RAM Confinement Theorem**. -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_mmio_trace_preserves_inv
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (acts : List MmioDeviceAction)
    (hInv : MmioDeviceInv consoleProfile mmioCfg ds) :
    MmioDeviceInv consoleProfile mmioCfg (runConsoleMmioTrace conCfg mmioCfg pol ds acts).1 :=
  T_mmioDevice_trace_preserves_inv consoleProfile (consoleProtocol conCfg) mmioCfg pol ds acts hInv

/-- Every bridged PCI Console step confines all guest memory writes strictly to configured `pciCfg.ram`. -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_pci_step_writes_confined_to_ram
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (act : PciDeviceAction)
    (hInv : PciDeviceInv consoleProfile pciCfg ds) :
    ∀ a, ¬ pciCfg.ram.ContainsAddr a →
      (stepConsolePci conCfg pciCfg pol ds act).1.mem a = ds.mem a :=
  T_pciDevice_step_writes_confined_to_ram consoleProfile (consoleProtocol conCfg) pciCfg pol ds act hInv

/-- Every bridged MMIO Console step confines all guest memory writes strictly to configured `mmioCfg.ram`. -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_mmio_step_writes_confined_to_ram
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (act : MmioDeviceAction)
    (hInv : MmioDeviceInv consoleProfile mmioCfg ds) :
    ∀ a, ¬ mmioCfg.ram.ContainsAddr a →
      (stepConsoleMmio conCfg mmioCfg pol ds act).1.mem a = ds.mem a :=
  T_mmioDevice_step_writes_confined_to_ram consoleProfile (consoleProtocol conCfg) mmioCfg pol ds act hInv

private theorem console_wire_layout_abi :
    consoleConfigLayout.offsetOf .cols (by decide) = 0 ∧
    consoleConfigLayout.offsetOf .rows (by decide) = 2 ∧
    consoleConfigLayout.offsetOf .maxNrPorts (by decide) = 4 ∧
    consoleConfigLayout.offsetOf .emergWr (by decide) = 8 ∧
    consoleConfigLayout.widthOf .emergWr (by decide) = 4 ∧
    CONSOLE_CONFIG_SPACE_SIZE = 12 ∧ CONSOLE_CONTROL_HEADER_SIZE = 8 ∧
    CONSOLE_RESIZE_PAYLOAD_SIZE = 4 := by
  decide

/-! ## 3. Pre-Init Emergency Write Soundness (`AMB-CON-02`, §5.3.4, §5.3.5.1) -/

private theorem console_emerg_config_access_valid {kind : TransportKind} (cs : ConfigSpaceState kind)
    (width : Nat) (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ cs.deviceConfig.length)
    (hWidth : width = 4) :
    cs.accessValid (consoleConfigLayout.offsetOf .emergWr (by decide)) width = true := by
  unfold ConfigSpaceState.accessValid
  simp [hWidth, console_wire_layout_abi] at hLen ⊢
  omega

/-- **§5.3.5.1 PCI Pre-Init Emergency Write Soundness (`AMB-CON-02`)**:
    When `VIRTIO_CONSOLE_F_EMERG_WRITE` is offered, `VIRTIO_STATUS_SUSPEND` is NOT set, and
    `configSpace` covers `emerg_wr` (`≥ 12` bytes), writing `val` to offset `8` (width 4)
    succeeds regardless of `ds.bridged.transport.status` (even `status = 0`), logs `val % 256`,
    and preserves `PciDeviceInv`, `ConsolePortLifecycleInv`, and `ds.mem`.
    When `VIRTIO_STATUS_SUSPEND` is set, it returns `.rejectedSuspended`; when `F_EMERG_WRITE` is
    NOT offered (and not suspended), it returns `.rejectedFeatureNotOffered`. -/
@[model_check "console.emerg.allow_unconfigured_write", oasis_helper]
theorem T_console_pci_emergWrite_pre_init_sound
    (pciCfg : PciDeviceConfig)
    (ds : ConsolePciState) (offset width : Nat) (val : BitVec 32)
    (hInv : PciDeviceInv consoleProfile pciCfg ds)
    (hPortInv : ConsolePortLifecycleInv ds.devState) :
    (hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE = true →
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = false →
      CONSOLE_CONFIG_SPACE_SIZE ≤ ds.bridged.transport.configSpace.deviceConfig.length →
      offset = consoleConfigLayout.offsetOf .emergWr (by decide) → width = 4 →
      let (ds', out) := stepConsolePciEmergWrite pciCfg ds offset width val
      out = .written (consoleEmergWrByte val) ∧
      ds'.devState.emergLog = ds.devState.emergLog ++ [consoleEmergWrByte val] ∧
      ds'.mem = ds.mem ∧
      PciDeviceInv consoleProfile pciCfg ds' ∧
      ConsolePortLifecycleInv ds'.devState) ∧
    (statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true →
      stepConsolePciEmergWrite pciCfg ds offset width val = (ds, .rejectedSuspended)) ∧
    (statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = false →
      hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE = false →
      stepConsolePciEmergWrite pciCfg ds offset width val = (ds, .rejectedFeatureNotOffered)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hFeat hNoSusp hLen hOff hW
    have hAllow : consoleEmergWriteAllowed pciCfg.offeredFeatures offset width = true := by
      simp only [consoleEmergWriteAllowed, hFeat, hOff, hW]
      rfl
    have hAcc : ds.bridged.transport.configSpace.accessValid offset width = true := by
      rw [hOff]
      exact console_emerg_config_access_valid _ width hLen hW
    unfold stepConsolePciEmergWrite
    simp only [hNoSusp, hFeat, hAcc, hAllow, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte]
    exact ⟨trivial, rfl, trivial, hInv, ⟨hPortInv.ports_in_bounds, hPortInv.ports_unique⟩⟩
  · intro hSusp
    unfold stepConsolePciEmergWrite
    simp [hSusp]
  · intro hNoSusp hNoFeat
    unfold stepConsolePciEmergWrite
    simp [hNoSusp, hNoFeat]

/-- **§5.3.5.1 MMIO Pre-Init Emergency Write Soundness (`AMB-CON-02`)**. -/
@[model_check "console.emerg.allow_unconfigured_write", oasis_helper]
theorem T_console_mmio_emergWrite_pre_init_sound
    (mmioCfg : MmioDeviceConfig)
    (ds : ConsoleMmioState) (offset width : Nat) (val : BitVec 32)
    (hInv : MmioDeviceInv consoleProfile mmioCfg ds)
    (hPortInv : ConsolePortLifecycleInv ds.devState) :
    (hasFeatureBit mmioCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE = true →
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = false →
      CONSOLE_CONFIG_SPACE_SIZE ≤ ds.bridged.transport.configSpace.deviceConfig.length →
      offset = consoleConfigLayout.offsetOf .emergWr (by decide) → width = 4 →
      let (ds', out) := stepConsoleMmioEmergWrite mmioCfg ds offset width val
      out = .written (consoleEmergWrByte val) ∧
      ds'.devState.emergLog = ds.devState.emergLog ++ [consoleEmergWrByte val] ∧
      ds'.mem = ds.mem ∧
      MmioDeviceInv consoleProfile mmioCfg ds' ∧
      ConsolePortLifecycleInv ds'.devState) ∧
    (statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true →
      stepConsoleMmioEmergWrite mmioCfg ds offset width val = (ds, .rejectedSuspended)) ∧
    (statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = false →
      hasFeatureBit mmioCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE = false →
      stepConsoleMmioEmergWrite mmioCfg ds offset width val = (ds, .rejectedFeatureNotOffered)) := by
  have hCfgProp := (DeviceProfile.mmioConfigValid_iff consoleProfile mmioCfg).mp hInv.1
  have hNotPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := by
    have hId : mmioCfg.deviceId = 3#32 := BitVec.eq_of_toNat_eq hCfgProp.device_id_match
    rw [hId]
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro hFeat hNoSusp hLen hOff hW
    have hAllow : consoleEmergWriteAllowed mmioCfg.offeredFeatures offset width = true := by
      simp only [consoleEmergWriteAllowed, hFeat, hOff, hW]
      rfl
    have hAcc : ds.bridged.transport.configSpace.accessValid offset width = true := by
      rw [hOff]
      exact console_emerg_config_access_valid _ width hLen hW
    unfold stepConsoleMmioEmergWrite
    simp only [hNotPh, hNoSusp, hFeat, hAcc, hAllow, Bool.not_true, Bool.false_eq_true, Bool.or_self, ↓reduceIte]
    exact ⟨trivial, rfl, trivial, hInv, ⟨hPortInv.ports_in_bounds, hPortInv.ports_unique⟩⟩
  · intro hSusp
    unfold stepConsoleMmioEmergWrite
    simp [hNotPh, hSusp]
  · intro hNoSusp hNoFeat
    unfold stepConsoleMmioEmergWrite
    simp [hNotPh, hNoSusp, hNoFeat]

/-- **§4.2.2.2 + §5.3.5.1 MMIO Placeholder Rejection on Emergency Write**:
    On a placeholder MMIO slot (`deviceId = 0`), `stepConsoleMmioEmergWrite` and
    `stepConsoleMmio` both reject emergency writes without mutating `emergLog` or `mem`. -/
@[oasis_helper] theorem T_console_mmio_emergWrite_placeholder_rejected
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (offset width : Nat) (val : BitVec 32)
    (hPh : mmioCfg.deviceId = MMIO_DEVICE_ID_PLACEHOLDER) :
    stepConsoleMmioEmergWrite mmioCfg ds offset width val = (ds, .rejectedPlaceholderDevice) ∧
    stepConsoleMmio conCfg mmioCfg pol ds
      (.transport (.driver (.writeReg (mmioRegisterLayout.size + offset) width val.toNat))) =
      (ds, .transportStep (.rejected .placeholderDevice ds.bridged.transport) none) := by
  constructor
  · unfold stepConsoleMmioEmergWrite
    simp [hPh]
  · unfold stepConsoleMmio stepMmioDevice consoleProtocol consoleOnConfigWrite
    have hGe : mmioRegisterLayout.size + offset ≥ mmioRegisterLayout.size := Nat.le_add_right _ _
    simp only [hGe, ↓reduceIte, Nat.add_sub_cancel_left]
    by_cases hE : (offset == consoleConfigLayout.offsetOf .emergWr (by decide)) = true
    · simp only [hE, ↓reduceIte]
      by_cases hAllow : (!statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
          consoleEmergWriteAllowed mmioCfg.offeredFeatures offset width) = true
      · simp [hAllow, hPh]
      · simp [hAllow, hPh]
    · simp only [hE, Bool.false_eq_true, ↓reduceIte]
      by_cases hLt : offset < consoleConfigLayout.offsetOf .emergWr (by decide) <;> simp [hLt, hPh]

/-- **§5.3.4 + §5.3.5.1 + §2.4 PCI Integrated `emerg_wr`, RO Config Protection, & Reset Restoration**:
    - Writing `emerg_wr` (`offset = 8`, `width = 4`) through `stepConsolePci` succeeds
      even at `status = 0` when `VIRTIO_CONSOLE_F_EMERG_WRITE` is offered (and not `SUSPEND`),
      appending the lower byte to `devState.emergLog` without mutating `configSpace` or `mem`.
    - Writing read-only `cols`/`rows`/`max_nr_ports` (`offset < 8`, valid in-bounds width)
      through `stepConsolePci` is rejected with `.readOnlyRegister offset` leaving state unchanged.
    - Writing `device_status = 0` restores `configSpace.deviceConfig = initConsoleConfigBytes conCfg`. -/
@[oasis_helper] theorem T_console_pci_config_ro_emerg_and_reset
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) :
    (∀ width val,
      hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE = true →
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = false →
      CONSOLE_CONFIG_SPACE_SIZE ≤ ds.bridged.transport.configSpace.deviceConfig.length →
      width = 4 →
      let (ds', res) := stepConsolePci conCfg pciCfg pol ds
        (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) width val)))
      res = .transportStep (.ok ds.bridged.transport) none ∧
      ds'.devState.emergLog = ds.devState.emergLog ++ [consoleEmergWrByte (BitVec.ofNat 32 val)] ∧
      ds'.bridged.transport.configSpace = ds.bridged.transport.configSpace) ∧
    (∀ offset width val,
      offset < consoleConfigLayout.offsetOf .emergWr (by decide) →
      ds.bridged.transport.configSpace.accessValid offset width = true →
      stepConsolePci conCfg pciCfg pol ds (.transport (.driver (.writeDeviceConfig offset width val))) =
        (ds, .transportStep (.rejected (.readOnlyRegister offset) ds.bridged.transport) none)) ∧
    ((stepConsolePci conCfg pciCfg pol ds (.transport (.driver (.writeCommonField .deviceStatus 0)))).1.bridged.transport.configSpace.deviceConfig =
      initConsoleConfigBytesPadded conCfg pciCfg.configSpaceSize) := by
  refine ⟨?_, ?_, ?_⟩
  · intro width val hFeat hNoSusp hLen hW
    have hAllow : consoleEmergWriteAllowed pciCfg.offeredFeatures (consoleConfigLayout.offsetOf .emergWr (by decide)) width = true := by
      simp only [consoleEmergWriteAllowed, hFeat, hW]
      rfl
    have hAcc := console_emerg_config_access_valid ds.bridged.transport.configSpace width hLen hW
    unfold stepConsolePci stepPciDevice consoleProtocol consoleProfile consoleOnConfigWrite
    simp [hAcc, hNoSusp, hAllow, applyConsoleEmergWrite]
  · intro offset width val hLt hAcc
    have hNe : (offset == consoleConfigLayout.offsetOf .emergWr (by decide)) = false := beq_false_of_ne (by omega)
    unfold stepConsolePci stepPciDevice consoleProtocol consoleProfile consoleOnConfigWrite
    simp [hAcc, hNe, hLt]
  · have hT := (T_pci_reset_complete pciCfg ds.bridged.transport).1
    have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
    unfold stepConsolePci stepPciDevice stepPciBridged consoleProtocol
    simp only [pciCommonAccess, hT, hNe, beq_self_eq_true, Bool.and_true, Bool.and_false, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hEq; exact (eq_of_beq hEq).symm
    · rfl

/-- **§5.3.4 + §5.3.5.1 + §2.4 MMIO Integrated `emerg_wr`, RO Config Protection, & Reset Restoration**. -/
@[oasis_helper] theorem T_console_mmio_config_ro_emerg_and_reset
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState)
    (hDev : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
    (∀ width val,
      hasFeatureBit mmioCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE = true →
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = false →
      CONSOLE_CONFIG_SPACE_SIZE ≤ ds.bridged.transport.configSpace.deviceConfig.length →
      width = 4 →
      let (ds', res) := stepConsoleMmio conCfg mmioCfg pol ds
        (.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) width val)))
      res = .transportStep (.ok ds.bridged.transport) none ∧
      ds'.devState.emergLog = ds.devState.emergLog ++ [consoleEmergWrByte (BitVec.ofNat 32 val)] ∧
      ds'.bridged.transport.configSpace = ds.bridged.transport.configSpace) ∧
    (∀ cfgOff width val,
      cfgOff < consoleConfigLayout.offsetOf .emergWr (by decide) →
      ds.bridged.transport.configSpace.accessValid cfgOff width = true →
      stepConsoleMmio conCfg mmioCfg pol ds
        (.transport (.driver (.writeReg (mmioRegisterLayout.size + cfgOff) width val))) =
        (ds, .transportStep (.rejected (.writeToReadOnlyRegister (mmioRegisterLayout.size + cfgOff)) ds.bridged.transport) none)) ∧
    ((stepConsoleMmio conCfg mmioCfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 0)))).1.bridged.transport.configSpace.deviceConfig =
      initConsoleConfigBytesPadded conCfg mmioCfg.configSpaceSize) := by
  have hNotPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  refine ⟨?_, ?_, ?_⟩
  · intro width val hFeat hNoSusp hLen hW
    have hAllow : consoleEmergWriteAllowed mmioCfg.offeredFeatures (consoleConfigLayout.offsetOf .emergWr (by decide)) width = true := by
      simp only [consoleEmergWriteAllowed, hFeat, hW]
      rfl
    have hAcc := console_emerg_config_access_valid ds.bridged.transport.configSpace width hLen hW
    have hGe : mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide) ≥ mmioRegisterLayout.size := Nat.le_add_right _ _
    have hSub : mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide) - mmioRegisterLayout.size = consoleConfigLayout.offsetOf .emergWr (by decide) :=
      Nat.add_sub_cancel_left _ _
    unfold stepConsoleMmio stepMmioDevice consoleProtocol consoleProfile consoleOnConfigWrite
    simp [hGe, hNotPh, hSub, hAcc, hNoSusp, hAllow, applyConsoleEmergWrite]
  · intro cfgOff width val hLt hAcc
    have hGe : mmioRegisterLayout.size + cfgOff ≥ mmioRegisterLayout.size := Nat.le_add_right _ _
    have hSub : mmioRegisterLayout.size + cfgOff - mmioRegisterLayout.size = cfgOff := Nat.add_sub_cancel_left _ _
    have hNe : (cfgOff == consoleConfigLayout.offsetOf .emergWr (by decide)) = false := beq_false_of_ne (by omega)
    unfold stepConsoleMmio stepMmioDevice consoleProtocol consoleProfile consoleOnConfigWrite
    simp [hGe, hNotPh, hSub, hAcc, hNe, hLt]
  · have hT := (T_mmio_reset_complete mmioCfg ds.bridged.transport hDev).1
    have hNotCfg : ¬ (mmioOffset .status ≥ mmioRegisterLayout.size) := by decide
    have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
    have hDevB : (mmioCfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDev
    unfold stepConsoleMmio stepMmioDevice stepMmioBridged consoleProtocol
    simp only [hNotCfg, hT, hNe, hDevB, Nat.zero_mod, beq_self_eq_true,
      Bool.and_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hEq; exact (eq_of_beq hEq).symm
    · rfl

/-- **§5.3.3 + §5.3.5 Negotiated Multiport Fallback Soundness (`configureConsoleFeatures`)**:
    `configureConsoleFeatures` activates multiport iff BOTH `conCfg.multiport = true` and
    `VIRTIO_CONSOLE_F_MULTIPORT` is set in `driverFeatures`, falls back to open single-port `0`
    otherwise, preserves pre-init `emergLog`, and always preserves `ConsolePortLifecycleInv`. -/
@[model_check "console.multiport.device_add_unique_and_bounded",
  model_check "console.multiport.device_remove_existing_only",
  model_check "console.multiport.driver_device_ready",
  model_check "console.multiport.init_handshake_order",
  model_check "console.multiport.multiple_console_ports", oasis_helper]
theorem T_console_configureFeatures_sound
    (conCfg : ConsoleConfig) (driverFeatures : Nat) (st : ConsoleState) :
    let st' := configureConsoleFeatures conCfg driverFeatures st
    st'.multiport = (conCfg.multiport && hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT) ∧
    st'.emergLog = st.emergLog ∧
    ConsolePortLifecycleInv st' ∧
    (hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT = false →
      st'.multiport = false ∧
      consolePortDriverReady st'.ports 0 = true ∧
      (∀ q ≥ 2, consoleQueueValid st'.multiport st'.maxNrPorts q = false)) := by
  have hInv := initConsoleState_portLifecycleInv
    { conCfg with multiport := conCfg.multiport && hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT }
  refine ⟨rfl, rfl, ⟨hInv.ports_in_bounds, hInv.ports_unique⟩, ?_⟩
  intro hNoMp
  refine ⟨by simp [configureConsoleFeatures, initConsoleState, hNoMp],
          by simp [configureConsoleFeatures, initConsoleState, hNoMp, consolePortDriverReady, lookupConsolePort],
          ?_⟩
  intro q hq
  simp only [configureConsoleFeatures, initConsoleState, hNoMp, Bool.and_false,
    consoleQueueValid, consoleNumQueues, CONSOLE_MIN_QUEUES]
  exact decide_eq_false (by omega)

/-! ## 5. `ConsoleConfig` Bounds, Anti-Wrap, & Bridged Host Action Proofs (§5.3.2, §5.3.4, §5.3.6.2) -/

/-- Biconditional equivalence between executable `consoleConfigValid` and declarative `ConsoleConfigValid`. -/
@[oasis_helper] theorem consoleConfigValid_iff (conCfg : ConsoleConfig) :
    consoleConfigValid conCfg = true ↔ ConsoleConfigValid conCfg := by
  simp [consoleConfigValid, ConsoleConfigValid]

/-- Any valid `ConsoleConfig` (`1 ≤ maxNrPorts < 2^32`) encodes `max_nr_ports` without silent
    `BitVec 32` wrap and always exposes `≥ 4` queues (including control queues `2, 3`) in multiport mode. -/
@[oasis_helper] theorem T_console_configValid_no_u32_wrap (conCfg : ConsoleConfig)
    (hValid : consoleConfigValid conCfg = true) :
    (BitVec.ofNat 32 (max 1 conCfg.maxNrPorts)).toNat = conCfg.maxNrPorts ∧
    (conCfg.multiport = true →
      4 ≤ consoleNumQueues true conCfg.maxNrPorts ∧
      consoleQueueValid true conCfg.maxNrPorts CONSOLE_CONTROL_RXQ = true ∧
      consoleQueueValid true conCfg.maxNrPorts CONSOLE_CONTROL_TXQ = true) := by
  have ⟨hPos, hLt⟩ := (consoleConfigValid_iff conCfg).mp hValid
  have hMaxEq : max 1 conCfg.maxNrPorts = conCfg.maxNrPorts := Nat.max_eq_right (by omega)
  refine ⟨?_, ?_⟩
  · rw [hMaxEq]
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold U32_MOD at hLt; omega)
  · intro _
    have hBounds := T_console_queue_indices_in_bounds conCfg.maxNrPorts 0 hPos
    refine ⟨?_, hBounds.2.2.1, hBounds.2.2.2.1⟩
    simp only [consoleNumQueues, ↓reduceIte, hMaxEq]
    omega

/-- Combined PCI/MMIO config validators reject `maxNrPorts = 0`, `maxNrPorts ≥ 2^32`, any
    multiport transport configuration lacking control virtqueues (`< 4` queues), and any
    single-port configuration (`multiport = false`) that spuriously offers `VIRTIO_CONSOLE_F_MULTIPORT`. -/
@[model_check "console.ports.one_or_more_and_queues", oasis_helper]
theorem T_console_bridged_config_valid_rejects_bad_ports
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (mmioCfg : MmioDeviceConfig) :
    (conCfg.maxNrPorts = 0 ∨ U32_MOD ≤ conCfg.maxNrPorts →
      consolePciConfigValid conCfg pciCfg = false ∧
      consoleMmioConfigValid conCfg mmioCfg = false) ∧
    (conCfg.multiport = true → pciCfg.queueMaxSizes.length < 4 →
      consolePciConfigValid conCfg pciCfg = false) ∧
    (conCfg.multiport = true → mmioCfg.queueMaxSizes.length < 4 →
      consoleMmioConfigValid conCfg mmioCfg = false) ∧
    (conCfg.multiport = false →
      hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_MULTIPORT = true →
      consolePciConfigValid conCfg pciCfg = false) ∧
    (conCfg.multiport = false →
      hasFeatureBit mmioCfg.offeredFeatures VIRTIO_CONSOLE_F_MULTIPORT = true →
      consoleMmioConfigValid conCfg mmioCfg = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hBad
    have hCv : consoleConfigValid conCfg = false := by
      unfold consoleConfigValid
      rcases hBad with h0 | hGe
      · simp [h0]
      · have hF : decide (conCfg.maxNrPorts < U32_MOD) = false := decide_eq_false (by omega)
        simp [hF]
    simp [consolePciConfigValid, consoleMmioConfigValid, hCv]
  · intro hMp hLt
    have hGe : 4 ≤ consoleNumQueues true conCfg.maxNrPorts := by
      simp only [consoleNumQueues, ↓reduceIte]; omega
    have hNe : decide (pciCfg.queueMaxSizes.length = consoleNumQueues true conCfg.maxNrPorts) = false :=
      decide_eq_false (by omega)
    simp [consolePciConfigValid, consoleSpec, hMp, hNe]
  · intro hMp hLt
    have hGe : 4 ≤ consoleNumQueues true conCfg.maxNrPorts := by
      simp only [consoleNumQueues, ↓reduceIte]; omega
    have hNe : decide (mmioCfg.queueMaxSizes.length = consoleNumQueues true conCfg.maxNrPorts) = false :=
      decide_eq_false (by omega)
    simp [consoleMmioConfigValid, consoleSpec, hMp, hNe]
  · intro hSp hOff
    simp [consolePciConfigValid, consoleSpec, hSp, hOff]
  · intro hSp hOff
    simp [consoleMmioConfigValid, consoleSpec, hSp, hOff]

/-- Standalone PCI/MMIO validators and bundled `consoleSpec`/`consoleContract` reject any
    configuration containing a zero-sized required queue (including control or extra-port queues). -/
@[model_check "console.ports.one_or_more_and_queues", oasis_helper]
theorem T_console_config_valid_rejects_zero_queue_size
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (mmioCfg : MmioDeviceConfig) :
    (0 ∈ pciCfg.queueMaxSizes →
      consoleSpec.transportConfigCompat conCfg pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize = false ∧
      consolePciConfigValid conCfg pciCfg = false ∧
      consoleSpec.pciConfigValid conCfg pciCfg = false ∧
      ¬ consoleContract.TransportConfigCompat conCfg pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize) ∧
    (0 ∈ mmioCfg.queueMaxSizes →
      consoleSpec.transportConfigCompat conCfg mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize = false ∧
      consoleMmioConfigValid conCfg mmioCfg = false ∧
      consoleSpec.mmioConfigValid conCfg mmioCfg = false ∧
      ¬ consoleContract.TransportConfigCompat conCfg mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize) := by
  have hBad : ∀ (offered : Nat) (qMaxSizes : List Nat) (cfgSz : Nat), 0 ∈ qMaxSizes →
      consoleSpec.transportConfigCompat conCfg offered qMaxSizes cfgSz = false ∧
      ¬ consoleContract.TransportConfigCompat conCfg offered qMaxSizes cfgSz := by
    intro offered qMaxSizes cfgSz hZero
    refine ⟨?_, ?_⟩
    · have hAllF : qMaxSizes.all (fun sz => decide (0 < sz)) = false := by
        cases hAll : qMaxSizes.all (fun sz => decide (0 < sz)) with
        | false => rfl
        | true =>
          have hPos := List.all_eq_true.mp hAll 0 hZero
          simp at hPos
      simp [consoleSpec, hAllF]
    · intro hCompat
      have hPos := hCompat.2.2 0 hZero
      omega
  constructor
  · intro hZero
    have ⟨hExec, hDecl⟩ := hBad pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize hZero
    exact ⟨hExec, by simp [consolePciConfigValid, hExec], by simp [DeviceSpec.pciConfigValid, hExec], hDecl⟩
  · intro hZero
    have ⟨hExec, hDecl⟩ := hBad mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize hZero
    exact ⟨hExec, by simp [consoleMmioConfigValid, hExec], by simp [DeviceSpec.mmioConfigValid, hExec], hDecl⟩

private theorem enqueueConsoleRxBytes?_preserves_portLifecycleInv
    {st st' : ConsoleState} {portId : Nat} {bs : List UInt8}
    (hPortInv : ConsolePortLifecycleInv st)
    (hEnq : enqueueConsoleRxBytes? st portId bs = some st') :
    ConsolePortLifecycleInv st' ∧ st'.multiport = st.multiport := by
  unfold enqueueConsoleRxBytes? at hEnq
  cases hLook : lookupConsolePort st.ports portId with
  | none => simp [hLook] at hEnq
  | some p =>
    simp only [hLook, Option.some.injEq] at hEnq
    subst hEnq
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · intro q hq
      simp only [updateConsolePort, List.mem_map] at hq
      rcases hq with ⟨cur, hMem, rfl⟩
      split
      · exact hPortInv.ports_in_bounds cur hMem |> fun hLt => by
          have : (cur.portId == p.portId) = true := by assumption
          have hEq : cur.portId = p.portId := eq_of_beq this
          simpa [hEq] using hLt
      · exact hPortInv.ports_in_bounds cur hMem
    · have hMapEq : (updateConsolePort st.ports { p with rxPending := p.rxPending ++ bs }).map
          ConsolePortState.portId = st.ports.map ConsolePortState.portId := by
        unfold updateConsolePort
        rw [List.map_map]
        apply List.map_congr_left
        intro cur _
        dsimp only [Function.comp_apply]
        split
        · rename_i hBeq; exact (eq_of_beq hBeq).symm
        · rfl
      rw [hMapEq]
      exact hPortInv.ports_unique

private theorem resizeConsoleSinglePort_preserves_portLifecycleInv
    {st st' : ConsoleState} {cols rows : BitVec 16}
    (hPortInv : ConsolePortLifecycleInv st)
    (hRes : resizeConsoleSinglePort st cols rows = some st') :
    ConsolePortLifecycleInv st' ∧ st'.multiport = st.multiport := by
  unfold resizeConsoleSinglePort at hRes
  split at hRes
  · cases hRes
  · cases hLook : lookupConsolePort st.ports 0 with
    | none => simp [hLook] at hRes
    | some p =>
      simp only [hLook, Option.some.injEq] at hRes
      subst hRes
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro q hq
        simp only [updateConsolePort, List.mem_map] at hq
        rcases hq with ⟨cur, hMem, rfl⟩
        split
        · exact hPortInv.ports_in_bounds cur hMem |> fun hLt => by
            have : (cur.portId == p.portId) = true := by assumption
            have hEq : cur.portId = p.portId := eq_of_beq this
            simpa [hEq] using hLt
        · exact hPortInv.ports_in_bounds cur hMem
      · have hMapEq : (updateConsolePort st.ports { p with cols := cols, rows := rows }).map
            ConsolePortState.portId = st.ports.map ConsolePortState.portId := by
          unfold updateConsolePort
          rw [List.map_map]
          apply List.map_congr_left
          intro cur _
          dsimp only [Function.comp_apply]
          split
          · rename_i hBeq; exact (eq_of_beq hBeq).symm
          · rfl
        rw [hMapEq]
        exact hPortInv.ports_unique

private theorem stepPci_deviceUpdateConfig_ok_preserves_deviceInv
    (pciCfg : PciDeviceConfig)
    {ds : ConsolePciState} (hInv : PciDeviceInv consoleProfile pciCfg ds)
    (offset : Nat) (newBytes : List UInt8) (t' : PciState)
    (hOk : stepPci pciCfg ds.bridged.transport (.device (.updateConfig offset newBytes)) = .ok t')
    (dev' : ConsoleState) :
    PciDeviceInv consoleProfile pciCfg
      { ds with bridged := { ds.bridged with transport := t' }, devState := dev' } := by
  have hBr : stepPciBridged pciCfg QueuePolicy.oasisStrict ds.bridged (.device (.updateConfig offset newBytes)) none =
      ({ ds.bridged with transport := t' }, .ok t', none) := by
    unfold stepPciBridged; rw [hOk]
  have hBInv := stepPciBridged_preserves_inv pciCfg QueuePolicy.oasisStrict hInv.2.1 (.device (.updateConfig offset newBytes)) none
  rw [hBr] at hBInv
  have hF : t'.featuresLocked = ds.bridged.transport.featuresLocked ∧
      t'.driverFeatures = ds.bridged.transport.driverFeatures := by
    unfold stepPci at hOk; dsimp only at hOk
    have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).featuresLocked = s.featuresLocked ∧
        (deliverPciConfigIrq pciCfg s).driverFeatures = s.driverFeatures := by
      intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
    split at hOk
    · cases hU : (ds.bridged.transport.pendingConfigSpace.getD ds.bridged.transport.configSpace).deviceUpdate? offset newBytes with
      | none => simp [hU] at hOk
      | some cs' => simp [hU] at hOk; subst hOk; exact ⟨rfl, rfl⟩
    · cases hU : ds.bridged.transport.configSpace.deviceUpdate? offset newBytes with
      | none => simp [hU] at hOk
      | some cs' =>
        simp only [hU] at hOk
        split at hOk
        · cases hOk; exact hDc _
        · cases hOk; exact ⟨rfl, rfl⟩
  exact ⟨hInv.1, hBInv, hInv.2.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩

private theorem stepMmio_deviceUpdateConfig_ok_preserves_deviceInv
    (mmioCfg : MmioDeviceConfig)
    {ds : ConsoleMmioState} (hInv : MmioDeviceInv consoleProfile mmioCfg ds)
    (offset : Nat) (newBytes : List UInt8) (t' : MmioState)
    (hOk : stepMmio mmioCfg ds.bridged.transport (.device (.updateConfig offset newBytes)) = .ok t')
    (dev' : ConsoleState) :
    MmioDeviceInv consoleProfile mmioCfg
      { ds with bridged := { ds.bridged with transport := t' }, devState := dev' } := by
  have hBInv := stepMmioBridged_preserves_inv mmioCfg QueuePolicy.oasisStrict hInv.2.1 (.device (.updateConfig offset newBytes)) none
  have hBr : stepMmioBridged mmioCfg QueuePolicy.oasisStrict ds.bridged (.device (.updateConfig offset newBytes)) none =
      ({ ds.bridged with transport := t' }, .ok t', none) := by
    unfold stepMmioBridged; rw [hOk]
  rw [hBr] at hBInv
  have hF : t'.featuresLocked = ds.bridged.transport.featuresLocked ∧
      t'.driverFeatures = ds.bridged.transport.driverFeatures := by
    unfold stepMmio at hOk; dsimp only at hOk
    split at hOk
    · cases hOk
    · split at hOk
      · cases hU : (ds.bridged.transport.pendingConfigSpace.getD ds.bridged.transport.configSpace).deviceUpdate? offset newBytes with
        | none => simp [hU] at hOk
        | some cs' => simp [hU] at hOk; subst hOk; exact ⟨rfl, rfl⟩
      · cases hU : ds.bridged.transport.configSpace.deviceUpdate? offset newBytes with
        | none => simp [hU] at hOk
        | some cs' =>
          simp only [hU] at hOk
          split at hOk <;> (cases hOk; exact ⟨rfl, rfl⟩)
  exact ⟨hInv.1, hBInv, hInv.2.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩

/-- `stepConsolePciHost` preserves `PciDeviceInv`, `ConsolePortLifecycleInv`, and guest `ByteMem`
    across all control emissions, single-port resizes, and host RX injections (§5.3.6.2, §2.5). -/
@[model_check "console.multiport.init_handshake_order", oasis_helper]
theorem stepConsolePciHost_preserves_inv
    (pciCfg : PciDeviceConfig)
    {ds : ConsolePciState}
    (hInv : PciDeviceInv consoleProfile pciCfg ds)
    (hPortInv : ConsolePortLifecycleInv ds.devState)
    (act : ConsoleHostAction) :
    let (ds', _) := stepConsolePciHost pciCfg ds act
    PciDeviceInv consoleProfile pciCfg ds' ∧
    ConsolePortLifecycleInv ds'.devState ∧
    ds'.mem = ds.mem := by
  cases act with
  | enqueueRx portId bs =>
    unfold stepConsolePciHost
    dsimp only
    split
    · exact ⟨hInv, hPortInv, rfl⟩
    · cases hEnq : enqueueConsoleRxBytes? ds.devState portId bs with
      | none => exact ⟨hInv, hPortInv, rfl⟩
      | some dev' =>
        exact ⟨hInv, (enqueueConsoleRxBytes?_preserves_portLifecycleInv hPortInv hEnq).1, rfl⟩
  | resizeSinglePort cols rows =>
    unfold stepConsolePciHost
    dsimp only
    split
    · exact ⟨hInv, hPortInv, rfl⟩
    · cases hRes : resizeConsoleSinglePort ds.devState cols rows with
      | none => exact ⟨hInv, hPortInv, rfl⟩
      | some dev' =>
        have hP' := (resizeConsoleSinglePort_preserves_portLifecycleInv hPortInv hRes).1
        cases hStep : stepPci pciCfg ds.bridged.transport
            (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows))) with
        | ok t' =>
          exact ⟨stepPci_deviceUpdateConfig_ok_preserves_deviceInv pciCfg hInv _ _ t' hStep dev', hP', rfl⟩
        | readOk _ _ | featuresRejected _ | rejected _ _ =>
          exact ⟨hInv, hPortInv, rfl⟩
  | emitControl msg =>
    unfold stepConsolePciHost
    dsimp only
    split
    · exact ⟨hInv, hPortInv, rfl⟩
    · cases hEmit : emitConsoleDeviceControl ds.devState msg with
      | none => exact ⟨hInv, hPortInv, rfl⟩
      | some dev' =>
        have hPortInv' := T_console_emit_preserves_portLifecycleInv ds.devState dev' msg hPortInv hEmit
        cases msg with
        | resize pid cols rows =>
          dsimp only
          split
          · cases hStep : stepPci pciCfg ds.bridged.transport
                (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows))) with
            | ok t' =>
              exact ⟨stepPci_deviceUpdateConfig_ok_preserves_deviceInv pciCfg hInv _ _ t' hStep dev', hPortInv', rfl⟩
            | readOk _ _ | featuresRejected _ | rejected _ _ =>
              exact ⟨hInv, hPortInv, rfl⟩
          · exact ⟨hInv, hPortInv', rfl⟩
        | deviceAdd _ | deviceRemove _ | consolePort _ _ | portOpen _ _ | portName _ _ | deviceReady _ | portReady _ _ =>
          exact ⟨hInv, hPortInv', rfl⟩

/-- `stepConsoleMmioHost` preserves `MmioDeviceInv`, `ConsolePortLifecycleInv`, and guest `ByteMem`
    across all control emissions, single-port resizes, and host RX injections (§5.3.6.2, §2.5). -/
@[model_check "console.multiport.init_handshake_order", oasis_helper]
theorem stepConsoleMmioHost_preserves_inv
    (mmioCfg : MmioDeviceConfig)
    {ds : ConsoleMmioState}
    (hInv : MmioDeviceInv consoleProfile mmioCfg ds)
    (hPortInv : ConsolePortLifecycleInv ds.devState)
    (act : ConsoleHostAction) :
    let (ds', _) := stepConsoleMmioHost mmioCfg ds act
    MmioDeviceInv consoleProfile mmioCfg ds' ∧
    ConsolePortLifecycleInv ds'.devState ∧
    ds'.mem = ds.mem := by
  unfold stepConsoleMmioHost
  dsimp only
  split
  · cases act <;> exact ⟨hInv, hPortInv, rfl⟩
  · cases act with
    | enqueueRx portId bs =>
      dsimp only
      split
      · exact ⟨hInv, hPortInv, rfl⟩
      · cases hEnq : enqueueConsoleRxBytes? ds.devState portId bs with
        | none => exact ⟨hInv, hPortInv, rfl⟩
        | some dev' =>
          exact ⟨hInv, (enqueueConsoleRxBytes?_preserves_portLifecycleInv hPortInv hEnq).1, rfl⟩
    | resizeSinglePort cols rows =>
      dsimp only
      split
      · exact ⟨hInv, hPortInv, rfl⟩
      · cases hRes : resizeConsoleSinglePort ds.devState cols rows with
        | none => exact ⟨hInv, hPortInv, rfl⟩
        | some dev' =>
          have hP' := (resizeConsoleSinglePort_preserves_portLifecycleInv hPortInv hRes).1
          cases hStep : stepMmio mmioCfg ds.bridged.transport
              (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows))) with
          | ok t' =>
            exact ⟨stepMmio_deviceUpdateConfig_ok_preserves_deviceInv mmioCfg hInv _ _ t' hStep dev', hP', rfl⟩
          | readOk _ _ | featuresRejected _ | rejected _ _ =>
            exact ⟨hInv, hPortInv, rfl⟩
    | emitControl msg =>
      dsimp only
      split
      · exact ⟨hInv, hPortInv, rfl⟩
      · cases hEmit : emitConsoleDeviceControl ds.devState msg with
        | none => exact ⟨hInv, hPortInv, rfl⟩
        | some dev' =>
          have hPortInv' := T_console_emit_preserves_portLifecycleInv ds.devState dev' msg hPortInv hEmit
          cases msg with
          | resize pid cols rows =>
            dsimp only
            split
            · cases hStep : stepMmio mmioCfg ds.bridged.transport
                  (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows))) with
              | ok t' =>
                exact ⟨stepMmio_deviceUpdateConfig_ok_preserves_deviceInv mmioCfg hInv _ _ t' hStep dev', hPortInv', rfl⟩
              | readOk _ _ | featuresRejected _ | rejected _ _ =>
                exact ⟨hInv, hPortInv, rfl⟩
            · exact ⟨hInv, hPortInv', rfl⟩
          | deviceAdd _ | deviceRemove _ | consolePort _ _ | portOpen _ _ | portName _ _ | deviceReady _ | portReady _ _ =>
            exact ⟨hInv, hPortInv', rfl⟩

/-- **§5.3.4 + §5.3.6.2 Port 0 Resize Config-Space Synchronization & IRQ Theorem (PCI & MMIO)**:
    On live (`isDeviceLive = true`, non-placeholder MMIO) Console devices with `VIRTIO_CONSOLE_F_SIZE`
    negotiated and `≥ 12` config bytes:
    1. Emitting `.resize 0 cols rows` updates BOTH `devState.{cols,rows}` and transport `configSpace`
       (`cols`/`rows` bytes `0..3` + pending generation change), returning `.controlEmitted true`,
       and fires the transport config-change interrupt (PCI INT#x/MSI-X, MMIO `MMIO_INT_CONFIG_CHANGE`).
    2. When NOT live (e.g., pre-`DRIVER_OK` or suspended per §3.4.2), `.emitControl` and
       `.resizeSinglePort` are rejected with `.controlRejected` leaving state & `configSpace` untouched. -/
@[model_check "console.multiport.multiple_console_ports", oasis_helper]
theorem T_console_resize_port0_syncs_config_space
    (pciCfg : PciDeviceConfig) (mmioCfg : MmioDeviceConfig)
    (dsP : ConsolePciState) (dsM : ConsoleMmioState)
    (cols rows : BitVec 16)
    (hDevM : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hLiveP : isDeviceLive dsP.bridged.transport.status = true)
    (hLiveM : isDeviceLive dsM.bridged.transport.status = true)
    (hSizeP : hasFeatureBit dsP.bridged.transport.driverFeatures VIRTIO_CONSOLE_F_SIZE = true)
    (hSizeM : hasFeatureBit dsM.bridged.transport.driverFeatures VIRTIO_CONSOLE_F_SIZE = true)
    (hLenP : CONSOLE_CONFIG_SPACE_SIZE ≤ dsP.bridged.transport.configSpace.deviceConfig.length)
    (hLenM : CONSOLE_CONFIG_SPACE_SIZE ≤ dsM.bridged.transport.configSpace.deviceConfig.length)
    {devP' devM' : ConsoleState}
    (hEmitP : emitConsoleDeviceControl dsP.devState (.resize 0 cols rows) = some devP')
    (hEmitM : emitConsoleDeviceControl dsM.devState (.resize 0 cols rows) = some devM') :
    let (dsP', outP) := stepConsolePciHost pciCfg dsP (.emitControl (.resize 0 cols rows))
    let (dsM', outM) := stepConsoleMmioHost mmioCfg dsM (.emitControl (.resize 0 cols rows))
    outP = .controlEmitted true ∧
    dsP'.devState.cols = cols ∧ dsP'.devState.rows = rows ∧
    dsP'.bridged.transport.configSpace.configGeneration = dsP.bridged.transport.configSpace.configGeneration ∧
    dsP'.bridged.transport.configSpace.dirty = true ∧
    dsP'.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .cols (by decide)) 2 = some cols.toNat ∧
    dsP'.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .rows (by decide)) 2 = some rows.toNat ∧
    (pciCfg.msixEnabled = false →
      (dsP'.bridged.transport.isrStatus &&& PCI_ISR_CONFIG) = PCI_ISR_CONFIG) ∧
    outM = .controlEmitted true ∧
    dsM'.devState.cols = cols ∧ dsM'.devState.rows = rows ∧
    dsM'.bridged.transport.configSpace.configGeneration = dsM.bridged.transport.configSpace.configGeneration ∧
    dsM'.bridged.transport.configSpace.dirty = true ∧
    dsM'.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .cols (by decide)) 2 = some cols.toNat ∧
    dsM'.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .rows (by decide)) 2 = some rows.toNat ∧
    (dsM'.bridged.transport.interruptStatus &&& MMIO_INT_CONFIG_CHANGE) = MMIO_INT_CONFIG_CHANGE := by
  have hSizeLen : (encodeLE16 cols ++ encodeLE16 rows).length = 4 := by
    simp [encodeLE16]
  have hDevP : devP'.cols = cols ∧ devP'.rows = rows := by
    unfold emitConsoleDeviceControl at hEmitP
    split at hEmitP
    · cases hEmitP
    · cases hEmitP; exact ⟨rfl, rfl⟩
  have hDevM' : devM'.cols = cols ∧ devM'.rows = rows := by
    unfold emitConsoleDeviceControl at hEmitM
    split at hEmitM
    · cases hEmitM
    · cases hEmitM; exact ⟨rfl, rfl⟩
  have hNotDefP : isDeviceConfigChangeDeferred dsP.bridged.transport.status dsP.bridged.transport.suspendTransition = false := by
    unfold isDeviceLive at hLiveP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLiveP
    unfold isDeviceConfigChangeDeferred isDeviceSuspended
    simp [hLiveP.1.1.2]
  have hNotDefM : isDeviceConfigChangeDeferred dsM.bridged.transport.status dsM.bridged.transport.suspendTransition = false := by
    unfold isDeviceLive at hLiveM
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLiveM
    unfold isDeviceConfigChangeDeferred isDeviceSuspended
    simp [hLiveM.1.1.2]
  have hCsUpd : ∀ {kind : TransportKind} (cs : ConfigSpaceState kind), CONSOLE_CONFIG_SPACE_SIZE ≤ cs.deviceConfig.length →
      ∃ cs', cs.deviceUpdate? (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows) = some cs' ∧
        cs'.configGeneration = cs.configGeneration ∧ cs'.dirty = true ∧
        cs'.readLE? (consoleConfigLayout.offsetOf .cols (by decide)) 2 = some cols.toNat ∧
        cs'.readLE? (consoleConfigLayout.offsetOf .rows (by decide)) 2 = some rows.toNat := by
    intro kind cs hLen
    have hInB : (consoleConfigLayout.offsetOf .cols (by decide)) + (encodeLE16 cols ++ encodeLE16 rows).length ≤ cs.deviceConfig.length := by
      exact Nat.le_trans (by decide : 4 ≤ 12) hLen
    unfold ConfigSpaceState.deviceUpdate?
    rw [ite_eq_left hInB]
    refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩ <;>
      simp [ConfigSpaceState.readLE?, ConfigSpaceState.accessValid, ConfigSpaceState.writeBytesAt,
        encodeLE16, console_wire_layout_abi, decodeLE16] <;>
      apply congrArg BitVec.toNat <;> bv_normalize
  obtain ⟨csP', hUpdP, hGenP, hDirtyP, hColsP, hRowsP⟩ := hCsUpd dsP.bridged.transport.configSpace hLenP
  obtain ⟨csM', hUpdM, hGenM, hDirtyM, hColsM, hRowsM⟩ := hCsUpd dsM.bridged.transport.configSpace hLenM
  have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDevM
  have hStepP : stepPci pciCfg dsP.bridged.transport
      (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows))) =
      .ok (deliverPciConfigIrq pciCfg { dsP.bridged.transport with configSpace := csP' }) := by
    unfold stepPci
    simp [hNotDefP, hUpdP, hLiveP]
  have hStepM : stepMmio mmioCfg dsM.bridged.transport
      (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows))) =
      .ok { dsM.bridged.transport with
        configSpace := csM'
        interruptStatus := dsM.bridged.transport.interruptStatus ||| MMIO_INT_CONFIG_CHANGE } := by
    unfold stepMmio
    simp [hPhF, hNotDefM, hUpdM, hLiveM]
  have hCsPciEq : (deliverPciConfigIrq pciCfg { dsP.bridged.transport with configSpace := csP' }).configSpace = csP' := by
    unfold deliverPciConfigIrq; repeat (first | rfl | split)
  have hPciIntx : pciCfg.msixEnabled = false →
      ((deliverPciConfigIrq pciCfg { dsP.bridged.transport with configSpace := csP' }).isrStatus &&& PCI_ISR_CONFIG) =
        PCI_ISR_CONFIG := by
    intro hNoMsix
    simp only [deliverPciConfigIrq, hNoMsix, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases BitVec.getLsbD PCI_ISR_CONFIG i <;> simp
  have hMmioIrq : ((dsM.bridged.transport.interruptStatus ||| MMIO_INT_CONFIG_CHANGE) &&& MMIO_INT_CONFIG_CHANGE) =
      MMIO_INT_CONFIG_CHANGE := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases BitVec.getLsbD MMIO_INT_CONFIG_CHANGE i <;> simp
  have hZero : (0 : BitVec 32).toNat = 0 := rfl
  unfold stepConsolePciHost stepConsoleMmioHost
  simp only [hPhF, hLiveP, hLiveM, hSizeP, hSizeM, hEmitP, hEmitM, hStepP, hStepM,
    hCsPciEq, hGenP, hDirtyP, hColsP, hRowsP, hGenM, hDirtyM, hColsM, hRowsM,
    hDevP.1, hDevP.2, hDevM'.1, hDevM'.2, hZero, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hPciIntx,
         trivial, trivial, trivial, trivial, trivial, trivial, trivial, hMmioIrq⟩

/-! ## 6. Full End-to-End Console Inductive Invariants (`ConsolePciInv`, `ConsoleMmioInv`) -/

/-- Full end-to-end inductive invariant for a bridged PCI §5.3 Console device:
    couples transport/queue `PciDeviceInv`, port lifecycle `ConsolePortLifecycleInv`,
    `≥ 12`-byte `configSpace` & `pendingConfigSpace` preservation, and `FEATURES_OK`
    multiport agreement (`featuresLocked = true → devState.multiport = conCfg.multiport && F_MULTIPORT`). -/
@[expose] def ConsolePciInv (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (ds : ConsolePciState) : Prop :=
  PciDeviceInv consoleProfile pciCfg ds ∧
  ConsolePortLifecycleInv ds.devState ∧
  CONSOLE_CONFIG_SPACE_SIZE ≤ ds.bridged.transport.configSpace.deviceConfig.length ∧
  (∀ pcs, ds.bridged.transport.pendingConfigSpace = some pcs →
    CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) ∧
  (ds.bridged.transport.featuresLocked = true →
    ds.devState.multiport =
      (conCfg.multiport && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_CONSOLE_F_MULTIPORT))

/-- Full end-to-end inductive invariant for a bridged MMIO §5.3 Console device. -/
@[expose] def ConsoleMmioInv (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (ds : ConsoleMmioState) : Prop :=
  MmioDeviceInv consoleProfile mmioCfg ds ∧
  ConsolePortLifecycleInv ds.devState ∧
  CONSOLE_CONFIG_SPACE_SIZE ≤ ds.bridged.transport.configSpace.deviceConfig.length ∧
  (∀ pcs, ds.bridged.transport.pendingConfigSpace = some pcs →
    CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) ∧
  (ds.bridged.transport.featuresLocked = true →
    ds.devState.multiport =
      (conCfg.multiport && hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_CONSOLE_F_MULTIPORT))

private theorem pendingRead_length {kind : TransportKind} {pending : Option (ConfigSpaceState kind)}
    (h : ∀ p, pending = some p → CONSOLE_CONFIG_SPACE_SIZE ≤ p.deviceConfig.length)
    (gen : BitVec kind.generationWidth) :
    ∀ p, pending.map (fun q => { q with configGeneration := gen }) = some p →
      CONSOLE_CONFIG_SPACE_SIZE ≤ p.deviceConfig.length := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact h q hq

private theorem ConfigSpaceState.writeBytesAt_length
    (bs vals : List UInt8) (offset : Nat) (hIn : offset + vals.length ≤ bs.length) :
    (ConfigSpaceState.writeBytesAt bs offset vals).length = bs.length := by
  simp only [ConfigSpaceState.writeBytesAt, List.length_append, List.length_take, List.length_drop]
  omega

private theorem ConfigSpaceState.deviceUpdate?_length
    {kind : TransportKind} {cs cs' : ConfigSpaceState kind} {offset : Nat} {vals : List UInt8}
    (h : cs.deviceUpdate? offset vals = some cs') :
    cs'.deviceConfig.length = cs.deviceConfig.length := by
  unfold ConfigSpaceState.deviceUpdate? at h
  split at h
  · rename_i hIn; cases h
    exact ConfigSpaceState.writeBytesAt_length cs.deviceConfig vals offset hIn
  · cases h

private theorem ConfigSpaceState.writeLE?_length
    {kind : TransportKind} {cs cs' : ConfigSpaceState kind} {offset width val : Nat}
    (h : cs.writeLE? offset width val = some cs') :
    cs'.deviceConfig.length = cs.deviceConfig.length := by
  unfold ConfigSpaceState.writeLE? at h
  split at h
  · cases h
  · rename_i hAcc
    have hAccT : cs.accessValid offset width = true := by
      cases hA : cs.accessValid offset width with
      | true => rfl
      | false => simp [hA] at hAcc
    unfold ConfigSpaceState.accessValid at hAccT
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAccT
    have hIn : offset + width ≤ cs.deviceConfig.length := hAccT.2
    dsimp only at h
    split at h
    · cases h
    · rename_i enc hEnc
      cases h
      have hEncLen : enc.length = width := by
        split at hEnc
        · cases hEnc; rfl
        · cases hEnc; rfl
        · cases hEnc; rfl
        · cases hEnc
      exact ConfigSpaceState.writeBytesAt_length cs.deviceConfig enc offset (by omega)

private theorem handleConsoleChain_preserves_multiport
    (conCfg : ConsoleConfig) (st st' : ConsoleState) (qIdx : Nat)
    (reqBytes : List UInt8) (hasR hasW : Bool) (wCap : Nat) (resp : List UInt8)
    (hRes : handleConsoleChain conCfg st qIdx reqBytes hasR hasW wCap = .complete st' resp) :
    st'.multiport = st.multiport := by
  have hApply : ∀ msg s', applyConsoleDriverControl st msg = some s' → s'.multiport = st.multiport := by
    intro msg s' hA
    cases msg <;> unfold applyConsoleDriverControl at hA <;> dsimp only at hA <;>
      repeat (first | contradiction | (focus (cases hA <;> rfl)) | split at hA)
  unfold handleConsoleChain at hRes
  by_cases hV : (!consoleQueueValid st.multiport st.maxNrPorts qIdx) = true
  · simp only [hV, ite_true] at hRes; cases hRes
  simp only [hV, Bool.false_eq_true, ite_false] at hRes
  cases hRole : consoleQueueRole qIdx with
  | receiveq portId =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hRB : (if conCfg.policy.zeroLenDirIsViolation = true then hasR else !reqBytes.isEmpty) = true
    · simp only [hRB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hRB, Bool.false_eq_true, ite_false] at hRes
      by_cases hZ : (wCap == 0 && conCfg.policy.rejectZeroWritableCap) = true
      · simp only [hZ, ite_true] at hRes; cases hRes
      · simp only [hZ, Bool.false_eq_true, ite_false] at hRes
        cases hP : lookupConsolePort st.ports portId with
        | none => simp only [hP] at hRes; cases hRes; rfl
        | some p =>
          simp only [hP] at hRes
          by_cases hOp : (!(p.driverReady && p.hostOpen)) = true
          · simp only [hOp, ite_true] at hRes; cases hRes; rfl
          · simp only [hOp, Bool.false_eq_true, ite_false] at hRes; cases hRes; rfl
  | transmitq portId =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hWB : (if conCfg.policy.zeroLenDirIsViolation = true then hasW else decide (wCap > 0)) = true
    · simp only [hWB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hWB, Bool.false_eq_true, ite_false] at hRes
      cases hP : lookupConsolePort st.ports portId with
      | none => simp only [hP] at hRes; cases hRes; rfl
      | some p =>
        simp only [hP] at hRes
        by_cases hOp : (!(p.driverReady && p.guestOpen)) = true
        · simp only [hOp, ite_true] at hRes; cases hRes; rfl
        · simp only [hOp, Bool.false_eq_true, ite_false] at hRes; cases hRes; rfl
  | controlRx =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hRB : (if conCfg.policy.zeroLenDirIsViolation = true then hasR else !reqBytes.isEmpty) = true
    · simp only [hRB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hRB, Bool.false_eq_true, ite_false] at hRes
      by_cases hZ : (wCap == 0 && conCfg.policy.rejectZeroWritableCap) = true
      · simp only [hZ, ite_true] at hRes; cases hRes
      · simp only [hZ, Bool.false_eq_true, ite_false] at hRes
        cases hPend : st.pendingControlRx with
        | nil => simp only [hPend] at hRes; cases hRes; rfl
        | cons m ms =>
          simp only [hPend] at hRes
          by_cases hGt : m.length > wCap
          · simp only [hGt, ite_true] at hRes; cases hRes
          · simp only [hGt, ite_false] at hRes
            by_cases hOv : m.length ≥ U32_MOD
            · simp only [hOv, ite_true] at hRes; cases hRes
            · simp only [hOv, ite_false] at hRes; cases hRes; rfl
  | controlTx =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hWB : (if conCfg.policy.zeroLenDirIsViolation = true then hasW else decide (wCap > 0)) = true
    · simp only [hWB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hWB, Bool.false_eq_true, ite_false] at hRes
      cases hDec : decodeConsoleControlMsg? reqBytes with
      | none => simp only [hDec] at hRes; cases hRes
      | some msg =>
        simp only [hDec] at hRes
        cases hA : applyConsoleDriverControl st msg with
        | none => simp only [hA] at hRes; cases hRes
        | some st1 => simp only [hA] at hRes; cases hRes; exact hApply msg st1 hA

private theorem handleConsoleChain_fault_state_eq
    (conCfg : ConsoleConfig) (st st' : ConsoleState) (qIdx : Nat)
    (reqBytes : List UInt8) (hasR hasW : Bool) (wCap : Nat) (reason : DeviceFaultReason)
    (hRes : handleConsoleChain conCfg st qIdx reqBytes hasR hasW wCap = .fault st' reason) :
    st' = st := by
  unfold handleConsoleChain at hRes
  by_cases hV : (!consoleQueueValid st.multiport st.maxNrPorts qIdx) = true
  · simp only [hV, ite_true] at hRes; cases hRes; rfl
  simp only [hV, Bool.false_eq_true, ite_false] at hRes
  cases hRole : consoleQueueRole qIdx with
  | receiveq portId =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hRB : (if conCfg.policy.zeroLenDirIsViolation = true then hasR else !reqBytes.isEmpty) = true
    · simp only [hRB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hRB, Bool.false_eq_true, ite_false] at hRes
      by_cases hZ : (wCap == 0 && conCfg.policy.rejectZeroWritableCap) = true
      · simp only [hZ, ite_true] at hRes; cases hRes; rfl
      · simp only [hZ, Bool.false_eq_true, ite_false] at hRes
        cases hP : lookupConsolePort st.ports portId with
        | none => simp only [hP] at hRes; cases hRes
        | some p =>
          simp only [hP] at hRes
          by_cases hOp : (!(p.driverReady && p.hostOpen)) = true
          · simp only [hOp, ite_true] at hRes; cases hRes
          · simp only [hOp, Bool.false_eq_true, ite_false] at hRes; cases hRes
  | transmitq portId =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hWB : (if conCfg.policy.zeroLenDirIsViolation = true then hasW else decide (wCap > 0)) = true
    · simp only [hWB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hWB, Bool.false_eq_true, ite_false] at hRes
      cases hP : lookupConsolePort st.ports portId with
      | none => simp only [hP] at hRes; cases hRes
      | some p =>
        simp only [hP] at hRes
        by_cases hOp : (!(p.driverReady && p.guestOpen)) = true
        · simp only [hOp, ite_true] at hRes; cases hRes
        · simp only [hOp, Bool.false_eq_true, ite_false] at hRes; cases hRes
  | controlRx =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hRB : (if conCfg.policy.zeroLenDirIsViolation = true then hasR else !reqBytes.isEmpty) = true
    · simp only [hRB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hRB, Bool.false_eq_true, ite_false] at hRes
      by_cases hZ : (wCap == 0 && conCfg.policy.rejectZeroWritableCap) = true
      · simp only [hZ, ite_true] at hRes; cases hRes; rfl
      · simp only [hZ, Bool.false_eq_true, ite_false] at hRes
        cases hPend : st.pendingControlRx with
        | nil => simp only [hPend] at hRes; cases hRes
        | cons m ms =>
          simp only [hPend] at hRes
          by_cases hGt : m.length > wCap
          · simp only [hGt, ite_true] at hRes; cases hRes; rfl
          · simp only [hGt, ite_false] at hRes
            by_cases hOv : m.length ≥ U32_MOD
            · simp only [hOv, ite_true] at hRes; cases hRes; rfl
            · simp only [hOv, ite_false] at hRes; cases hRes
  | controlTx =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hWB : (if conCfg.policy.zeroLenDirIsViolation = true then hasW else decide (wCap > 0)) = true
    · simp only [hWB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hWB, Bool.false_eq_true, ite_false] at hRes
      cases hDec : decodeConsoleControlMsg? reqBytes with
      | none => simp only [hDec] at hRes; cases hRes; rfl
      | some msg =>
        simp only [hDec] at hRes
        cases hA : applyConsoleDriverControl st msg with
        | none => simp only [hA] at hRes; cases hRes; rfl
        | some st1 => simp only [hA] at hRes; cases hRes

private theorem execConsoleProtocolChain_fault_state_eq
    (conCfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem) (qIdx : Nat)
    (readable writable : List GuestRange) (dev' : ConsoleState) (mem' : ByteMem) (reason : DeviceFaultReason)
    (hExec : execDeviceProtocolChain (consoleProtocol conCfg) st mem qIdx readable writable =
      .faulted dev' mem' reason) :
    dev' = st := by
  unfold execDeviceProtocolChain consoleProtocol at hExec
  dsimp only at hExec
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExec
  cases hH : handleConsoleChain conCfg st qIdx (readByteStream mem readable)
      (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable) with
  | complete _ _ =>
    simp only [hH] at hExec
    split at hExec
    · cases hExec; rfl
    · split at hExec <;> (cases hExec <;> rfl)
  | fault st' r =>
    simp only [hH] at hExec
    cases hExec
    exact handleConsoleChain_fault_state_eq conCfg st dev' qIdx _ _ _ _ reason hH

private theorem execConsoleProtocolChain_preserves_inv
    (conCfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem) (qIdx : Nat)
    (readable writable : List GuestRange) (st' : ConsoleState) (mem' : ByteMem) (usedLen : Nat)
    (hPortInv : ConsolePortLifecycleInv st)
    (hExec : execDeviceProtocolChain (consoleProtocol conCfg) st mem qIdx readable writable =
      .completed st' mem' usedLen) :
    ConsolePortLifecycleInv st' ∧ st'.multiport = st.multiport := by
  rcases execDeviceProtocolChain_usedLen_sound (consoleProtocol conCfg) st st' mem mem'
    qIdx readable writable usedLen hExec with ⟨resp, hHandle, _, _⟩
  exact ⟨T_console_handleChain_preserves_portLifecycleInv conCfg st st' qIdx _ _ _ _ resp hPortInv hHandle,
         handleConsoleChain_preserves_multiport conCfg st st' qIdx _ _ _ _ resp hHandle⟩

private theorem emitConsoleDeviceControl_preserves_multiport
    {st st' : ConsoleState} {msg : ConsoleControlMsg}
    (hEmit : emitConsoleDeviceControl st msg = some st') :
    st'.multiport = st.multiport := by
  cases msg <;> unfold emitConsoleDeviceControl at hEmit <;>
    repeat (first | contradiction | (cases hEmit; rfl) | split at hEmit)

@[oasis_helper] theorem initConsolePciState_consoleInv
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (mem : ByteMem)
    (hCfg : consoleProfile.pciConfigValid pciCfg = true) :
    ConsolePciInv conCfg pciCfg (initConsolePciState conCfg pciCfg mem) := by
  have hInit := T_console_pci_init_config_space_sound conCfg pciCfg mem hCfg
  refine ⟨hInit.2.2.2.1, hInit.2.2.2.2, hInit.2.1, ?_, ?_⟩
  · intro pcs h
    unfold initConsolePciState initPciDeviceState at h
    dsimp only at h
    split at h <;> simp [initPciBridgedState, initPciState] at h
  · intro hL
    unfold initConsolePciState initPciDeviceState at hL
    dsimp only at hL
    split at hL <;> simp [initPciBridgedState, initPciState] at hL

@[oasis_helper] theorem initConsoleMmioState_consoleInv
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (mem : ByteMem)
    (hCfg : consoleProfile.mmioConfigValid mmioCfg = true) :
    ConsoleMmioInv conCfg mmioCfg (initConsoleMmioState conCfg mmioCfg mem) := by
  have hInit := T_console_mmio_init_config_space_sound conCfg mmioCfg mem hCfg
  refine ⟨hInit.2.2.2.1, hInit.2.2.2.2, hInit.2.1, ?_, ?_⟩
  · intro pcs h
    unfold initConsoleMmioState initMmioDeviceState at h
    dsimp only at h
    split at h <;> simp [initMmioBridgedState, initMmioState] at h
  · intro hL
    unfold initConsoleMmioState initMmioDeviceState at hL
    dsimp only at hL
    split at hL <;> simp [initMmioBridgedState, initMmioState] at hL

private theorem stepPci_preserves_console_cfgLen_and_pending
    (pciCfg : PciDeviceConfig) (st : PciState) (act : PciAction)
    (_hMinCfg : CONSOLE_CONFIG_SPACE_SIZE ≤ pciCfg.configSpaceSize)
    (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ st.configSpace.deviceConfig.length)
    (hPend : ∀ pcs, st.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) :
    CONSOLE_CONFIG_SPACE_SIZE ≤ (stepPci pciCfg st act).state.configSpace.deviceConfig.length ∧
    (∀ pcs, (stepPci pciCfg st act).state.pendingConfigSpace = some pcs →
      CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) := by
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq pciCfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hDq : ∀ s : PciState, ∀ q, (deliverPciQueueIrq pciCfg s q).configSpace = s.configSpace ∧
      (deliverPciQueueIrq pciCfg s q).pendingConfigSpace = s.pendingConfigSpace := by
    intro s q; unfold deliverPciQueueIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hUpd_cs : ∀ (s : PciState) (q : Nat) (f : QueueSlotConfig → QueueSlotConfig),
      (updatePciQueue pciCfg s q f).configSpace = s.configSpace := by
    intro s q f; unfold updatePciQueue; split <;> (try split) <;> rfl
  have hUpd_p : ∀ (s : PciState) (q : Nat) (f : QueueSlotConfig → QueueSlotConfig),
      (updatePciQueue pciCfg s q f).pendingConfigSpace = s.pendingConfigSpace := by
    intro s q f; unfold updatePciQueue; split <;> (try split) <;> rfl
  rcases act with op | op <;> cases op
  case driver.readCommon offset width =>
    unfold stepPci stepPciReadCommon; dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split)
  case driver.readIsr => exact ⟨hLen, hPend⟩
  case driver.notifyQueue _ _ =>
    unfold stepPci; dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split)
  case driver.readDeviceConfig offset width =>
    unfold stepPci; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases st.configSpace.readLE? offset width
      · exact ⟨hLen, hPend⟩
      · exact ⟨hLen, pendingRead_length hPend st.configSpace.afterRead.configGeneration⟩
  case driver.writeDeviceConfig offset width val =>
    unfold stepPci; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases hW : st.configSpace.writeLE? offset width val with
      | none => exact ⟨hLen, hPend⟩
      | some cs' =>
        exact ⟨by dsimp only [PciStepOutcome.state]; rw [ConfigSpaceState.writeLE?_length hW]; exact hLen, hPend⟩
  case device.updateConfig offset newBytes =>
    unfold stepPci; dsimp only; split
    · cases hU : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
      | none => exact ⟨hLen, hPend⟩
      | some cs' =>
        refine ⟨hLen, ?_⟩
        intro pcs hEq; cases hEq
        rw [ConfigSpaceState.deviceUpdate?_length hU]
        cases hP0 : st.pendingConfigSpace with
        | none => exact hLen
        | some p0 => exact hPend p0 hP0
    · cases hU : st.configSpace.deviceUpdate? offset newBytes with
      | none => dsimp only; exact ⟨hLen, hPend⟩
      | some cs' =>
        have hCsLen : CONSOLE_CONFIG_SPACE_SIZE ≤ cs'.deviceConfig.length := by
          rw [ConfigSpaceState.deviceUpdate?_length hU]; exact hLen
        dsimp only; split
        · have hC := hDc { st with configSpace := cs' }
          exact ⟨by simpa [PciStepOutcome.state, hC.1] using hCsLen,
                 fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hC.2] using hp)⟩
        · exact ⟨hCsLen, hPend⟩
  case device.signalUsed qIdx =>
    unfold stepPci; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => exact ⟨hLen, hPend⟩
      | some _ =>
        dsimp only; split
        · have hQ := hDq st qIdx
          exact ⟨by simpa [PciStepOutcome.state, hQ.1] using hLen,
                 fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hQ.2] using hp)⟩
        · exact ⟨hLen, hPend⟩
  case device.signalNeedsReset =>
    unfold stepPci; dsimp only; split
    · have hC := hDc ({ st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none })
      exact ⟨by simpa [PciStepOutcome.state, hC.1] using hLen,
             fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
    · exact ⟨hLen, fun pcs hp => by cases hp⟩
  case device.completeQueueReset qIdx =>
    unfold stepPci; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => exact ⟨hLen, hPend⟩
      | some _ =>
        dsimp only; split
        · exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
                 fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩
        · exact ⟨hLen, hPend⟩
  case device.completeSuspend succeeded =>
    unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hC := hDc ({ st with
            status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
            suspendTransition := .none
            deferredConfigChange := false
            pendingConfigSpace := none })
        exact ⟨by simpa [PciStepOutcome.state, hC.1] using hLen,
               fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
      · simp only [↓reduceIte]; exact ⟨hLen, hPend⟩
    · exact ⟨hLen, hPend⟩
  case device.completeResume succeeded =>
    unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hC := hDc ({ st with
            status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
            suspendTransition := .none
            deferredConfigChange := false
            pendingConfigSpace := none })
        exact ⟨by simpa [PciStepOutcome.state, hC.1] using hLen,
               fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
      · simp only [↓reduceIte]
        have hFlushed : CONSOLE_CONFIG_SPACE_SIZE ≤ (st.pendingConfigSpace.getD st.configSpace).deviceConfig.length := by
          cases hP0 : st.pendingConfigSpace with
          | none => exact hLen
          | some p0 => exact hPend p0 hP0
        split
        · have hC := hDc ({ st with
              status := STATUS_INIT_DRIVER_OK
              suspendTransition := .none
              deferredConfigChange := false
              configSpace := st.pendingConfigSpace.getD st.configSpace
              pendingConfigSpace := none })
          exact ⟨by simpa [PciStepOutcome.state, hC.1] using hFlushed,
                 fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
        · exact ⟨hFlushed, fun pcs hp => by cases hp⟩
    · exact ⟨hLen, hPend⟩
  case driver.writeCommon offset width val =>
    have hWAddr : ∀ f,
        CONSOLE_CONFIG_SPACE_SIZE ≤ (writePciQueueAddrHalf pciCfg st f).state.configSpace.deviceConfig.length ∧
        (∀ pcs, (writePciQueueAddrHalf pciCfg st f).state.pendingConfigSpace = some pcs →
          CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) := by
      intro f; unfold writePciQueueAddrHalf
      dsimp only
      repeat (first | exact ⟨hLen, hPend⟩ | split |
        exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
          fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)
    unfold stepPci stepPciWriteCommon; dsimp only
    split
    all_goals try exact ⟨hLen, hPend⟩
    all_goals try (split <;> exact ⟨hLen, hPend⟩)
    all_goals try exact hWAddr _
    · cases validateStatusWrite st.status val _ _ with
      | reset =>
        exact ⟨by simpa [PciStepOutcome.state, resetPciState, initPciState] using hLen,
               fun pcs hp => by simp [PciStepOutcome.state, resetPciState, initPciState] at hp⟩
      | failedLatched _ =>
        exact ⟨hLen, fun pcs hp => by cases hp⟩
      | advanced _ | suspendRequested _ | resumeRequested _ | featuresOkRejected _ | rejected _ =>
        exact ⟨hLen, hPend⟩
    · cases lookupPciQueue? pciCfg st st.queueSelect.toNat with
      | none => exact ⟨hLen, hPend⟩
      | some _ =>
        dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split |
          exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
            fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)
    · split
      · exact ⟨hLen, hPend⟩
      · cases lookupPciQueue? pciCfg st st.queueSelect.toNat with
        | none => exact ⟨hLen, hPend⟩
        | some _ =>
          dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split |
            exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
              fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)
    · repeat (first | exact ⟨hLen, hPend⟩ | split |
        exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
          fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)
    · repeat (first | exact ⟨hLen, hPend⟩ | split |
        exact ⟨by simpa [PciStepOutcome.state, hUpd_cs] using hLen,
          fun pcs hp => hPend pcs (by simpa [PciStepOutcome.state, hUpd_p] using hp)⟩)

private theorem stepMmio_preserves_console_cfgLen_and_pending
    (mmioCfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction)
    (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ st.configSpace.deviceConfig.length)
    (hPend : ∀ pcs, st.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) :
    CONSOLE_CONFIG_SPACE_SIZE ≤ (stepMmio mmioCfg st act).state.configSpace.deviceConfig.length ∧
    (∀ pcs, (stepMmio mmioCfg st act).state.pendingConfigSpace = some pcs →
      CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) := by
  rcases act with op | op <;> cases op
  case driver.readReg offset width =>
    unfold stepMmio stepMmioRead; dsimp only
    repeat (first | exact ⟨hLen, hPend⟩ | split |
      (exact ⟨hLen, pendingRead_length hPend st.configSpace.afterRead.configGeneration⟩) |
      (cases st.queues[st.queueSelect.toNat]? <;> exact ⟨hLen, hPend⟩) |
      (cases st.shmRegions[st.shmSel]? <;> exact ⟨hLen, hPend⟩))
  case device.signalUsed qIdx =>
    unfold stepMmio; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases st.queues[qIdx]? with
      | none => exact ⟨hLen, hPend⟩
      | some _ => dsimp only; split <;> exact ⟨hLen, hPend⟩
  case device.updateConfig offset newBytes =>
    unfold stepMmio; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · split
      · cases hU : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
        | none => exact ⟨hLen, hPend⟩
        | some cs' =>
          refine ⟨hLen, ?_⟩
          intro pcs hEq; cases hEq
          rw [ConfigSpaceState.deviceUpdate?_length hU]
          cases hP0 : st.pendingConfigSpace with
          | none => exact hLen
          | some p0 => exact hPend p0 hP0
      · cases hU : st.configSpace.deviceUpdate? offset newBytes with
        | none => dsimp only; exact ⟨hLen, hPend⟩
        | some cs' =>
          have hCsLen : CONSOLE_CONFIG_SPACE_SIZE ≤ cs'.deviceConfig.length := by
            rw [ConfigSpaceState.deviceUpdate?_length hU]; exact hLen
          dsimp only; split <;> exact ⟨hCsLen, hPend⟩
  case device.signalNeedsReset =>
    exact ⟨hLen, fun pcs hp => by cases hp⟩
  case device.completeQueueReset qIdx =>
    unfold stepMmio; dsimp only; split
    · exact ⟨hLen, hPend⟩
    · cases st.queues[qIdx]? with
      | none => exact ⟨hLen, hPend⟩
      | some _ => dsimp only; split <;> exact ⟨hLen, hPend⟩
  case device.completeSuspend succeeded =>
    unfold stepMmio; dsimp only; split
    · cases succeeded
      · exact ⟨hLen, fun pcs hp => by cases hp⟩
      · exact ⟨hLen, hPend⟩
    · exact ⟨hLen, hPend⟩
  case device.completeResume succeeded =>
    unfold stepMmio; dsimp only; split
    · cases succeeded
      · exact ⟨hLen, fun pcs hp => by cases hp⟩
      · have hFlushed : CONSOLE_CONFIG_SPACE_SIZE ≤ (st.pendingConfigSpace.getD st.configSpace).deviceConfig.length := by
          cases hP0 : st.pendingConfigSpace with
          | none => exact hLen
          | some p0 => exact hPend p0 hP0
        exact ⟨hFlushed, fun pcs hp => by cases hp⟩
    · exact ⟨hLen, hPend⟩
  case driver.writeReg offset width val =>
    unfold stepMmio stepMmioWrite; dsimp only
    by_cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
    · simp only [hPh, ite_true]; exact ⟨hLen, hPend⟩
    · simp only [hPh, Bool.false_eq_true, ite_false]
      by_cases hCfg : offset ≥ mmioRegisterLayout.size
      · simp only [hCfg, ite_true]
        by_cases hRO : (!canWriteConfigSpace st.status) = true
        · simp only [hRO, ite_true]; exact ⟨hLen, hPend⟩
        · simp only [hRO, Bool.false_eq_true, ite_false]
          cases hW : st.configSpace.writeLE? (offset - mmioRegisterLayout.size) width val with
          | none => dsimp only; exact ⟨hLen, hPend⟩
          | some cs' =>
            dsimp only [MmioStepOutcome.state]
            exact ⟨by rw [ConfigSpaceState.writeLE?_length hW]; exact hLen, hPend⟩
      · simp only [hCfg, ite_false]
        by_cases hWA : (width != 4 || offset % 4 != 0) = true
        · simp only [hWA, ite_true]; exact ⟨hLen, hPend⟩
        · simp only [hWA, Bool.false_eq_true, ite_false]
          by_cases hSt : offset = mmioOffset .status
          · subst hSt
            simp only [mmioRegisterABI]
            cases validateStatusWrite st.status (BitVec.ofNat 32 val).toNat _ _ with
            | reset => exact ⟨by simpa [MmioStepOutcome.state, resetMmioState, initMmioState] using hLen,
                              fun pcs hp => by simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hp⟩
            | failedLatched _ => exact ⟨hLen, fun pcs hp => by cases hp⟩
            | advanced _ | suspendRequested _ | resumeRequested _ | featuresOkRejected _ | rejected _ =>
              exact ⟨hLen, hPend⟩
          · split
            all_goals try exact absurd rfl hSt
            all_goals try exact ⟨hLen, hPend⟩
            all_goals try (unfold writeMmioQueueAddrHalf; dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split))
            all_goals try (repeat (first | exact ⟨hLen, hPend⟩ | split))

private theorem stepPciBridgedQueueOp_preserves_cfgLen_and_pending
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (qIdx : Nat) (op : BridgedQueueOp)
    (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ bs.transport.configSpace.deviceConfig.length)
    (hPend : ∀ pcs, bs.transport.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) :
    CONSOLE_CONFIG_SPACE_SIZE ≤ (stepPciBridgedQueueOp pciCfg pol bs qIdx op).1.transport.configSpace.deviceConfig.length ∧
    (∀ pcs, (stepPciBridgedQueueOp pciCfg pol bs qIdx op).1.transport.pendingConfigSpace = some pcs →
      CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) := by
  have hDq : ∀ s : PciState, (deliverPciQueueIrq pciCfg s qIdx).configSpace = s.configSpace ∧
      (deliverPciQueueIrq pciCfg s qIdx).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciQueueIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq pciCfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  have hNr : ∀ s : PciState,
      (stepPci pciCfg s (.device .signalNeedsReset)).state.configSpace = s.configSpace ∧
      (stepPci pciCfg s (.device .signalNeedsReset)).state.pendingConfigSpace = none := by
    intro s; unfold stepPci; dsimp only; split
    · exact ⟨(hDc _).1, (hDc _).2⟩
    · exact ⟨rfl, rfl⟩
  unfold stepPciBridgedQueueOp
  cases lookupPciQueue? pciCfg bs.transport qIdx with
  | none => dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split)
  | some q =>
    dsimp only; split
    · repeat (first | exact ⟨hLen, hPend⟩ | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => exact ⟨hLen, hPend⟩
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact ⟨hLen, hPend⟩
          | split act =>
            dsimp only
            cases (stepSplitQueue pol pciCfg.ram st act).2 with
            | notified b =>
              cases b
              · dsimp only; split
                · exact ⟨by rw [(hNr _).1]; exact hLen, fun _ hp => by rw [(hNr _).2] at hp; cases hp⟩
                · exact ⟨hLen, hPend⟩
              · dsimp only; split
                · exact ⟨by rw [(hNr _).1, (hDq _).1]; exact hLen, fun _ hp => by rw [(hNr _).2] at hp; cases hp⟩
                · exact ⟨by rw [(hDq _).1]; exact hLen, fun pcs hp => hPend pcs (by rw [(hDq _).2] at hp; exact hp)⟩
            | _ =>
              dsimp only; split
              · exact ⟨by rw [(hNr _).1]; exact hLen, fun _ hp => by rw [(hNr _).2] at hp; cases hp⟩
              · exact ⟨hLen, hPend⟩
        | packed st =>
          cases op with
          | split _ => exact ⟨hLen, hPend⟩
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol pciCfg.ram st act).2 with
            | notified b =>
              cases b
              · dsimp only; split
                · exact ⟨by rw [(hNr _).1]; exact hLen, fun _ hp => by rw [(hNr _).2] at hp; cases hp⟩
                · exact ⟨hLen, hPend⟩
              · dsimp only; split
                · exact ⟨by rw [(hNr _).1, (hDq _).1]; exact hLen, fun _ hp => by rw [(hNr _).2] at hp; cases hp⟩
                · exact ⟨by rw [(hDq _).1]; exact hLen, fun pcs hp => hPend pcs (by rw [(hDq _).2] at hp; exact hp)⟩
            | _ =>
              dsimp only; split
              · exact ⟨by rw [(hNr _).1]; exact hLen, fun _ hp => by rw [(hNr _).2] at hp; cases hp⟩
              · exact ⟨hLen, hPend⟩

private theorem stepMmioBridgedQueueOp_preserves_cfgLen_and_pending
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (qIdx : Nat) (op : BridgedQueueOp)
    (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ bs.transport.configSpace.deviceConfig.length)
    (hPend : ∀ pcs, bs.transport.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) :
    CONSOLE_CONFIG_SPACE_SIZE ≤ (stepMmioBridgedQueueOp mmioCfg pol bs qIdx op).1.transport.configSpace.deviceConfig.length ∧
    (∀ pcs, (stepMmioBridgedQueueOp mmioCfg pol bs qIdx op).1.transport.pendingConfigSpace = some pcs →
      CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) := by
  unfold stepMmioBridgedQueueOp
  cases bs.transport.queues[qIdx]? with
  | none => dsimp only; repeat (first | exact ⟨hLen, hPend⟩ | split)
  | some q =>
    dsimp only; split
    · repeat (first | exact ⟨hLen, hPend⟩ | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => exact ⟨hLen, hPend⟩
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact ⟨hLen, hPend⟩
          | split act =>
            dsimp only
            cases (stepSplitQueue pol mmioCfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> first
                | exact ⟨hLen, hPend⟩
                | exact ⟨hLen, fun _ hp => by simp [stepMmio, MmioStepOutcome.state] at hp⟩)
            | _ =>
              dsimp only; split
              · exact ⟨hLen, fun _ hp => by simp [stepMmio, MmioStepOutcome.state] at hp⟩
              · exact ⟨hLen, hPend⟩
        | packed st =>
          cases op with
          | split _ => exact ⟨hLen, hPend⟩
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol mmioCfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> first
                | exact ⟨hLen, hPend⟩
                | exact ⟨hLen, fun _ hp => by simp [stepMmio, MmioStepOutcome.state] at hp⟩)
            | _ =>
              dsimp only; split
              · exact ⟨hLen, fun _ hp => by simp [stepMmio, MmioStepOutcome.state] at hp⟩
              · exact ⟨hLen, hPend⟩

private theorem latchPciDeviceFault_preserves_cfgLen_and_pending
    (pciCfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat)
    (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ bs.transport.configSpace.deviceConfig.length)
    (hPend : ∀ pcs, bs.transport.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) :
    CONSOLE_CONFIG_SPACE_SIZE ≤ (latchPciDeviceFault pciCfg bs qIdx).1.transport.configSpace.deviceConfig.length ∧
    (∀ pcs, (latchPciDeviceFault pciCfg bs qIdx).1.transport.pendingConfigSpace = some pcs →
      CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) := by
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq pciCfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
  unfold latchPciDeviceFault; dsimp only; split
  · unfold stepPci; dsimp only; split
    · have hC := hDc ({ bs.transport with
          status := bs.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none })
      exact ⟨by simpa [PciStepOutcome.state, hC.1] using hLen,
             fun pcs hp => by simp [PciStepOutcome.state, hC.2] at hp⟩
    · exact ⟨hLen, fun pcs hp => by cases hp⟩
  · exact ⟨hLen, hPend⟩

private theorem latchMmioDeviceFault_preserves_cfgLen_and_pending
    (mmioCfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat)
    (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ bs.transport.configSpace.deviceConfig.length)
    (hPend : ∀ pcs, bs.transport.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) :
    CONSOLE_CONFIG_SPACE_SIZE ≤ (latchMmioDeviceFault mmioCfg bs qIdx).1.transport.configSpace.deviceConfig.length ∧
    (∀ pcs, (latchMmioDeviceFault mmioCfg bs qIdx).1.transport.pendingConfigSpace = some pcs →
      CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) := by
  unfold latchMmioDeviceFault; dsimp only; split
  · exact stepMmio_preserves_console_cfgLen_and_pending mmioCfg bs.transport (.device .signalNeedsReset) hLen hPend
  · exact ⟨hLen, hPend⟩

private theorem stepPci_locked_preserves_driverFeatures
    (pciCfg : PciDeviceConfig) (st : PciState) (act : PciAction)
    (hLocked : st.featuresLocked = true) :
    (stepPci pciCfg st act).state.featuresLocked = true →
    (stepPci pciCfg st act).state.driverFeatures = st.driverFeatures := by
  have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).driverFeatures = s.driverFeatures := by
    intro s; unfold deliverPciConfigIrq; repeat (first | rfl | split)
  have hDq : ∀ s : PciState, ∀ q, (deliverPciQueueIrq pciCfg s q).driverFeatures = s.driverFeatures := by
    intro s q; unfold deliverPciQueueIrq; repeat (first | rfl | split)
  rcases act with op | op <;> cases op
  case driver.readCommon offset width =>
    intro _; unfold stepPci stepPciReadCommon; dsimp only; repeat (first | rfl | split)
  case driver.readIsr => intro _; rfl
  case driver.notifyQueue _ _ => intro _; unfold stepPci; dsimp only; repeat (first | rfl | split)
  case driver.readDeviceConfig offset width =>
    intro _; unfold stepPci; dsimp only; split
    · rfl
    · cases st.configSpace.readLE? offset width <;> rfl
  case driver.writeDeviceConfig offset width val =>
    intro _; unfold stepPci; dsimp only; split
    · rfl
    · cases st.configSpace.writeLE? offset width val <;> rfl
  case device.updateConfig offset newBytes =>
    intro _; unfold stepPci; dsimp only; split
    · cases (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes <;> rfl
    · cases st.configSpace.deviceUpdate? offset newBytes with
      | none => rfl
      | some cs' => dsimp only; split <;> first | exact hDc _ | rfl
  case device.signalUsed qIdx =>
    intro _; unfold stepPci; dsimp only; split
    · rfl
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => rfl
      | some _ => dsimp only; split <;> first | exact hDq st qIdx | rfl
  case device.signalNeedsReset =>
    intro _; unfold stepPci; dsimp only; split <;> first | exact hDc _ | rfl
  case device.completeQueueReset qIdx =>
    intro _; unfold stepPci; dsimp only; split
    · rfl
    · cases lookupPciQueue? pciCfg st qIdx with
      | none => rfl
      | some _ => dsimp only; split <;> first | exact updatePciQueue_driverFeatures pciCfg st qIdx _ | rfl
  case device.completeSuspend succeeded =>
    intro _; unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact hDc _
      · rfl
    · rfl
  case device.completeResume succeeded =>
    intro _; unfold stepPci; dsimp only; split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact hDc _
      · simp only [↓reduceIte]; split <;> first | exact hDc _ | rfl
    · rfl
  case driver.writeCommon offset width val =>
    unfold stepPci stepPciWriteCommon; dsimp only
    split
    all_goals try (intro _; rfl)
    all_goals try (intro _; split <;> rfl)
    all_goals try (intro _; unfold writePciQueueAddrHalf; dsimp only; repeat (first | rfl | exact updatePciQueue_driverFeatures pciCfg st st.queueSelect.toNat _ | split))
    · intro _; simp [hLocked, PciStepOutcome.state]
    · cases validateStatusWrite st.status val _ _ with
      | reset => intro hL; simp [PciStepOutcome.state, resetPciState, initPciState] at hL
      | _ => intro _; rfl
    · intro _; cases lookupPciQueue? pciCfg st st.queueSelect.toNat with
      | none => rfl
      | some _ => dsimp only; repeat (first | rfl | exact updatePciQueue_driverFeatures pciCfg st st.queueSelect.toNat _ | split)
    · intro _; split
      · rfl
      · cases lookupPciQueue? pciCfg st st.queueSelect.toNat with
        | none => rfl
        | some _ => dsimp only; repeat (first | rfl | exact updatePciQueue_driverFeatures pciCfg st st.queueSelect.toNat _ | split)
    · intro _; repeat (first | rfl | exact updatePciQueue_driverFeatures pciCfg st st.queueSelect.toNat _ | split |
        (cases lookupPciQueue? pciCfg st st.queueSelect.toNat with | none => rfl | some _ => dsimp only; repeat (first | rfl | exact updatePciQueue_driverFeatures pciCfg st st.queueSelect.toNat _ | split)))
    · intro _; repeat (first | rfl | exact updatePciQueue_driverFeatures pciCfg st st.queueSelect.toNat _ | split |
        (cases lookupPciQueue? pciCfg st st.queueSelect.toNat with | none => rfl | some _ => dsimp only; repeat (first | rfl | exact updatePciQueue_driverFeatures pciCfg st st.queueSelect.toNat _ | split)))

private theorem stepMmio_locked_preserves_driverFeatures
    (mmioCfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction)
    (hLocked : st.featuresLocked = true) :
    (stepMmio mmioCfg st act).state.featuresLocked = true →
    (stepMmio mmioCfg st act).state.driverFeatures = st.driverFeatures := by
  rcases act with op | op <;> cases op
  case driver.readReg offset width =>
    intro _; unfold stepMmio stepMmioRead; dsimp only
    repeat (first | rfl | split |
      (cases st.configSpace.readLE? (offset - mmioRegisterLayout.size) width <;> rfl) |
      (cases st.queues[st.queueSelect.toNat]? <;> rfl) |
      (cases st.shmRegions[st.shmSel]? <;> rfl))
  case device.signalUsed qIdx =>
    intro _; unfold stepMmio; dsimp only; split
    · rfl
    · cases st.queues[qIdx]? with | none => rfl | some _ => dsimp only; split <;> rfl
  case device.updateConfig offset newBytes =>
    intro _; unfold stepMmio; dsimp only; split
    · rfl
    · split
      · cases (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes <;> rfl
      · cases st.configSpace.deviceUpdate? offset newBytes with
        | none => rfl
        | some _ => dsimp only; split <;> rfl
  case device.signalNeedsReset => intro _; rfl
  case device.completeQueueReset qIdx =>
    intro _; unfold stepMmio; dsimp only; split
    · rfl
    · cases st.queues[qIdx]? with | none => rfl | some _ => dsimp only; split <;> rfl
  case device.completeSuspend succeeded =>
    intro _; unfold stepMmio; dsimp only; split
    · cases succeeded <;> rfl
    · rfl
  case device.completeResume succeeded =>
    intro _; unfold stepMmio; dsimp only; split
    · cases succeeded <;> rfl
    · rfl
  case driver.writeReg offset width val =>
    unfold stepMmio stepMmioWrite; dsimp only
    split
    · intro _; rfl
    · split
      · split
        · intro _; rfl
        · intro _; cases st.configSpace.writeLE? (offset - mmioRegisterLayout.size) width val <;> rfl
      · split
        · intro _; rfl
        · split
          all_goals try (intro _; rfl)
          all_goals try (intro _; split <;> rfl)
          all_goals try (intro _; unfold writeMmioQueueAddrHalf; dsimp only; repeat (first | rfl | split))
          all_goals try (intro _; cases st.queues[st.queueSelect.toNat]? with | none => rfl | some _ => dsimp only; repeat (first | rfl | split))
          · intro _; simp [hLocked, MmioStepOutcome.state]
          · intro _; repeat (first | rfl | split)
          · cases validateStatusWrite st.status (BitVec.ofNat 32 val).toNat _ _ with
            | reset => intro hL; simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hL
            | _ => intro _; rfl
          · intro _; repeat (first | rfl | split | (cases st.queues[st.queueSelect.toNat]? <;> rfl))

private theorem stepPciDeviceQueue_preserves_consoleInv
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : ConsolePciState} (hInv : ConsolePciInv conCfg pciCfg ds) (qAct : DeviceQueueAction) :
    ConsolePciInv conCfg pciCfg (stepPciDeviceQueue (consoleProtocol conCfg) pciCfg pol ds qAct).1 := by
  have hPopS : ∀ s qIdx aIdx aHead dD iD, ConsolePciInv conCfg pciCfg s →
      ConsolePciInv conCfg pciCfg (stepPciDevicePopSplit pciCfg pol s qIdx aIdx aHead dD iD).1 := by
    intro s qIdx aIdx aHead dD iD hS
    have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx
      (.split (.popAvail aIdx aHead dD iD)) hS.2.2.1 hS.2.2.2.1
    have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))
    exact ⟨stepPciDevicePopSplit_preserves_inv consoleProfile pciCfg pol hS.1 qIdx aIdx aHead dD iD,
      hS.2.1, hCP.1, hCP.2, by simpa [stepPciDevicePopSplit, hF.1, hF.2] using hS.2.2.2.2⟩
  have hChkS : ∀ s qIdx aF uE, ConsolePciInv conCfg pciCfg s →
      ConsolePciInv conCfg pciCfg (stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aF uE).1 := by
    intro s qIdx aF uE hS
    have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx
      (.split (.checkUsedNotify aF uE)) hS.2.2.1 hS.2.2.2.1
    have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.checkUsedNotify aF uE))
    exact ⟨stepPciDeviceCheckSplitNotify_preserves_inv consoleProfile pciCfg pol hS.1 qIdx aF uE,
      hS.2.1, hCP.1, hCP.2, by simpa [stepPciDeviceCheckSplitNotify, hF.1, hF.2] using hS.2.2.2.2⟩
  have hPopP : ∀ s qIdx dD iD, ConsolePciInv conCfg pciCfg s →
      ConsolePciInv conCfg pciCfg (stepPciDevicePopPacked pciCfg pol s qIdx dD iD).1 := by
    intro s qIdx dD iD hS
    have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx
      (.packed (.popAvail dD iD)) hS.2.2.1 hS.2.2.2.1
    have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.popAvail dD iD))
    exact ⟨stepPciDevicePopPacked_preserves_inv consoleProfile pciCfg pol hS.1 qIdx dD iD,
      hS.2.1, hCP.1, hCP.2, by simpa [stepPciDevicePopPacked, hF.1, hF.2] using hS.2.2.2.2⟩
  have hChkP : ∀ s qIdx mode evOff, ConsolePciInv conCfg pciCfg s →
      ConsolePciInv conCfg pciCfg (stepPciDeviceCheckPackedNotify pciCfg pol s qIdx mode evOff).1 := by
    intro s qIdx mode evOff hS
    have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx
      (.packed (.checkUsedNotify mode evOff)) hS.2.2.1 hS.2.2.2.1
    have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.checkUsedNotify mode evOff))
    exact ⟨stepPciDeviceCheckPackedNotify_preserves_inv consoleProfile pciCfg pol hS.1 qIdx mode evOff,
      hS.2.1, hCP.1, hCP.2, by simpa [stepPciDeviceCheckPackedNotify, hF.1, hF.2] using hS.2.2.2.2⟩
  have hCompS : ∀ s qIdx hid, ConsolePciInv conCfg pciCfg s →
      ConsolePciInv conCfg pciCfg (stepPciDeviceCompleteSplit (consoleProtocol conCfg) pciCfg pol s qIdx hid).1 := by
    intro s qIdx hid hS
    have hD := stepPciDeviceCompleteSplit_preserves_inv consoleProfile (consoleProtocol conCfg) pciCfg pol hS.1 qIdx hid
    refine ⟨hD, ?_⟩
    unfold stepPciDeviceCompleteSplit
    cases s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hS.2
    | some q =>
      dsimp only; split
      · split <;> exact hS.2
      · cases lookupActiveQueue s.bridged.activeQueues qIdx with
        | none => exact hS.2
        | some aq =>
          cases aq with
          | packed _ => exact hS.2
          | split st =>
            dsimp only; split
            · exact hS.2
            · cases lookupSplitInFlight s.bridged.activeQueues qIdx hid with
              | none =>
                dsimp only
                have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx (.split (.completeUsed hid 0)) hS.2.2.1 hS.2.2.2.1
                have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.completeUsed hid 0))
                split <;> exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
              | some req =>
                dsimp only; split
                · have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx (.split (.completeUsed hid 0)) hS.2.2.1 hS.2.2.2.1
                  have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.completeUsed hid 0))
                  split <;> exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                · cases hExec : execDeviceProtocolChain (consoleProtocol conCfg) s.devState s.mem qIdx req.readable req.writable with
                  | deferred _ _ => exact hS.2
                  | faulted dev' _ _ =>
                    have hDevEq : dev' = s.devState :=
                      execConsoleProtocolChain_fault_state_eq conCfg s.devState s.mem qIdx req.readable req.writable dev' _ _ hExec
                    have hCP := latchPciDeviceFault_preserves_cfgLen_and_pending pciCfg s.bridged qIdx hS.2.2.1 hS.2.2.2.1
                    have hF := latchPciDeviceFault_features_unchanged pciCfg s.bridged qIdx
                    rw [hDevEq]
                    exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                  | completed dev' mem' uLen =>
                    have hE := execConsoleProtocolChain_preserves_inv conCfg s.devState s.mem qIdx req.readable req.writable dev' mem' uLen hS.2.1 hExec
                    have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx (.split (.completeUsed hid uLen)) hS.2.2.1 hS.2.2.2.1
                    have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.completeUsed hid uLen))
                    dsimp only; split
                    · exact ⟨hE.1, hCP.1, hCP.2, by rw [hE.2]; simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                    · exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                    · exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
  have hCompP : ∀ s qIdx bid, ConsolePciInv conCfg pciCfg s →
      ConsolePciInv conCfg pciCfg (stepPciDeviceCompletePacked (consoleProtocol conCfg) pciCfg pol s qIdx bid).1 := by
    intro s qIdx bid hS
    have hD := stepPciDeviceCompletePacked_preserves_inv consoleProfile (consoleProtocol conCfg) pciCfg pol hS.1 qIdx bid
    refine ⟨hD, ?_⟩
    unfold stepPciDeviceCompletePacked
    cases s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hS.2
    | some q =>
      dsimp only; split
      · split <;> exact hS.2
      · cases lookupActiveQueue s.bridged.activeQueues qIdx with
        | none => exact hS.2
        | some aq =>
          cases aq with
          | split _ => exact hS.2
          | packed st =>
            dsimp only; split
            · exact hS.2
            · cases lookupPackedInFlight s.bridged.activeQueues qIdx bid with
              | none =>
                dsimp only
                have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx (.packed (.completeUsed bid 0)) hS.2.2.1 hS.2.2.2.1
                have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.completeUsed bid 0))
                split <;> exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
              | some req =>
                dsimp only; split
                · have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx (.packed (.completeUsed bid 0)) hS.2.2.1 hS.2.2.2.1
                  have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.completeUsed bid 0))
                  split <;> exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                · cases hExec : execDeviceProtocolChain (consoleProtocol conCfg) s.devState s.mem qIdx req.readable req.writable with
                  | deferred _ _ => exact hS.2
                  | faulted dev' _ _ =>
                    have hDevEq : dev' = s.devState :=
                      execConsoleProtocolChain_fault_state_eq conCfg s.devState s.mem qIdx req.readable req.writable dev' _ _ hExec
                    have hCP := latchPciDeviceFault_preserves_cfgLen_and_pending pciCfg s.bridged qIdx hS.2.2.1 hS.2.2.2.1
                    have hF := latchPciDeviceFault_features_unchanged pciCfg s.bridged qIdx
                    rw [hDevEq]
                    exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                  | completed dev' mem' uLen =>
                    have hE := execConsoleProtocolChain_preserves_inv conCfg s.devState s.mem qIdx req.readable req.writable dev' mem' uLen hS.2.1 hExec
                    have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx (.packed (.completeUsed bid uLen)) hS.2.2.1 hS.2.2.2.1
                    have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.completeUsed bid uLen))
                    dsimp only; split
                    · exact ⟨hE.1, hCP.1, hCP.2, by rw [hE.2]; simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                    · exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                    · exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
  cases qAct with
  | popSplit qIdx aIdx aHead dD iD =>
    unfold stepPciDeviceQueue; dsimp only
    split
    · exact hInv
    · exact hPopS ds qIdx aIdx aHead dD iD hInv
  | completeSplit qIdx hid => exact hCompS ds qIdx hid hInv
  | checkSplitNotify qIdx aF uE => exact hChkS ds qIdx aF uE hInv
  | serveSplit qIdx aIdx aHead dD iD aF uE =>
    unfold stepPciDeviceQueue; dsimp only
    split
    · exact hInv
    · have h1 := hPopS ds qIdx aIdx aHead dD iD hInv
      exact serveSplit_step_prop (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD)
        (fun req => stepPciDeviceCompleteSplit (consoleProtocol conCfg) pciCfg pol _ qIdx req.headIdx)
        (fun s => stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aF uE)
        h1 (fun req _ => hCompS _ qIdx req.headIdx h1)
        (fun req _ _ _ _ => hChkS _ qIdx aF uE (hCompS _ qIdx req.headIdx h1))
  | popPacked qIdx dD iD =>
    unfold stepPciDeviceQueue; dsimp only
    split
    · exact hInv
    · exact hPopP ds qIdx dD iD hInv
  | completePacked qIdx bid => exact hCompP ds qIdx bid hInv
  | checkPackedNotify qIdx mode evOff => exact hChkP ds qIdx mode evOff hInv
  | servePacked qIdx dD iD mode evOff =>
    unfold stepPciDeviceQueue; dsimp only
    split
    · exact hInv
    · have h1 := hPopP ds qIdx dD iD hInv
      exact servePacked_step_prop (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD)
        (fun req => stepPciDeviceCompletePacked (consoleProtocol conCfg) pciCfg pol _ qIdx req.bufferId)
        (fun s => stepPciDeviceCheckPackedNotify pciCfg pol s qIdx mode evOff)
        h1 (fun req _ => hCompP _ qIdx req.bufferId h1)
        (fun req _ _ _ _ _ => hChkP _ qIdx mode evOff (hCompP _ qIdx req.bufferId h1))

private theorem stepMmioDeviceQueue_preserves_consoleInv
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : ConsoleMmioState} (hInv : ConsoleMmioInv conCfg mmioCfg ds) (qAct : DeviceQueueAction) :
    ConsoleMmioInv conCfg mmioCfg (stepMmioDeviceQueue (consoleProtocol conCfg) mmioCfg pol ds qAct).1 := by
  have hPopS : ∀ s qIdx aIdx aHead dD iD, ConsoleMmioInv conCfg mmioCfg s →
      ConsoleMmioInv conCfg mmioCfg (stepMmioDevicePopSplit mmioCfg pol s qIdx aIdx aHead dD iD).1 := by
    intro s qIdx aIdx aHead dD iD hS
    have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx
      (.split (.popAvail aIdx aHead dD iD)) hS.2.2.1 hS.2.2.2.1
    have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))
    exact ⟨stepMmioDevicePopSplit_preserves_inv consoleProfile mmioCfg pol hS.1 qIdx aIdx aHead dD iD,
      hS.2.1, hCP.1, hCP.2, by simpa [stepMmioDevicePopSplit, hF.1, hF.2] using hS.2.2.2.2⟩
  have hChkS : ∀ s qIdx aF uE, ConsoleMmioInv conCfg mmioCfg s →
      ConsoleMmioInv conCfg mmioCfg (stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aF uE).1 := by
    intro s qIdx aF uE hS
    have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx
      (.split (.checkUsedNotify aF uE)) hS.2.2.1 hS.2.2.2.1
    have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.checkUsedNotify aF uE))
    exact ⟨stepMmioDeviceCheckSplitNotify_preserves_inv consoleProfile mmioCfg pol hS.1 qIdx aF uE,
      hS.2.1, hCP.1, hCP.2, by simpa [stepMmioDeviceCheckSplitNotify, hF.1, hF.2] using hS.2.2.2.2⟩
  have hPopP : ∀ s qIdx dD iD, ConsoleMmioInv conCfg mmioCfg s →
      ConsoleMmioInv conCfg mmioCfg (stepMmioDevicePopPacked mmioCfg pol s qIdx dD iD).1 := by
    intro s qIdx dD iD hS
    have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx
      (.packed (.popAvail dD iD)) hS.2.2.1 hS.2.2.2.1
    have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.popAvail dD iD))
    exact ⟨stepMmioDevicePopPacked_preserves_inv consoleProfile mmioCfg pol hS.1 qIdx dD iD,
      hS.2.1, hCP.1, hCP.2, by simpa [stepMmioDevicePopPacked, hF.1, hF.2] using hS.2.2.2.2⟩
  have hChkP : ∀ s qIdx mode evOff, ConsoleMmioInv conCfg mmioCfg s →
      ConsoleMmioInv conCfg mmioCfg (stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx mode evOff).1 := by
    intro s qIdx mode evOff hS
    have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx
      (.packed (.checkUsedNotify mode evOff)) hS.2.2.1 hS.2.2.2.1
    have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.checkUsedNotify mode evOff))
    exact ⟨stepMmioDeviceCheckPackedNotify_preserves_inv consoleProfile mmioCfg pol hS.1 qIdx mode evOff,
      hS.2.1, hCP.1, hCP.2, by simpa [stepMmioDeviceCheckPackedNotify, hF.1, hF.2] using hS.2.2.2.2⟩
  have hCompS : ∀ s qIdx hid, ConsoleMmioInv conCfg mmioCfg s →
      ConsoleMmioInv conCfg mmioCfg (stepMmioDeviceCompleteSplit (consoleProtocol conCfg) mmioCfg pol s qIdx hid).1 := by
    intro s qIdx hid hS
    have hD := stepMmioDeviceCompleteSplit_preserves_inv consoleProfile (consoleProtocol conCfg) mmioCfg pol hS.1 qIdx hid
    refine ⟨hD, ?_⟩
    unfold stepMmioDeviceCompleteSplit
    cases s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hS.2
    | some q =>
      dsimp only; split
      · split <;> exact hS.2
      · cases lookupActiveQueue s.bridged.activeQueues qIdx with
        | none => exact hS.2
        | some aq =>
          cases aq with
          | packed _ => exact hS.2
          | split st =>
            dsimp only; split
            · exact hS.2
            · cases lookupSplitInFlight s.bridged.activeQueues qIdx hid with
              | none =>
                dsimp only
                have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx (.split (.completeUsed hid 0)) hS.2.2.1 hS.2.2.2.1
                have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.completeUsed hid 0))
                split <;> exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
              | some req =>
                dsimp only; split
                · have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx (.split (.completeUsed hid 0)) hS.2.2.1 hS.2.2.2.1
                  have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.completeUsed hid 0))
                  split <;> exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                · cases hExec : execDeviceProtocolChain (consoleProtocol conCfg) s.devState s.mem qIdx req.readable req.writable with
                  | deferred _ _ => exact hS.2
                  | faulted dev' _ _ =>
                    have hDevEq : dev' = s.devState :=
                      execConsoleProtocolChain_fault_state_eq conCfg s.devState s.mem qIdx req.readable req.writable dev' _ _ hExec
                    have hCP := latchMmioDeviceFault_preserves_cfgLen_and_pending mmioCfg s.bridged qIdx hS.2.2.1 hS.2.2.2.1
                    have hF := latchMmioDeviceFault_features_unchanged mmioCfg s.bridged qIdx
                    rw [hDevEq]
                    exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                  | completed dev' mem' uLen =>
                    have hE := execConsoleProtocolChain_preserves_inv conCfg s.devState s.mem qIdx req.readable req.writable dev' mem' uLen hS.2.1 hExec
                    have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx (.split (.completeUsed hid uLen)) hS.2.2.1 hS.2.2.2.1
                    have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.completeUsed hid uLen))
                    dsimp only; split
                    · exact ⟨hE.1, hCP.1, hCP.2, by rw [hE.2]; simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                    · exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                    · exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
  have hCompP : ∀ s qIdx bid, ConsoleMmioInv conCfg mmioCfg s →
      ConsoleMmioInv conCfg mmioCfg (stepMmioDeviceCompletePacked (consoleProtocol conCfg) mmioCfg pol s qIdx bid).1 := by
    intro s qIdx bid hS
    have hD := stepMmioDeviceCompletePacked_preserves_inv consoleProfile (consoleProtocol conCfg) mmioCfg pol hS.1 qIdx bid
    refine ⟨hD, ?_⟩
    unfold stepMmioDeviceCompletePacked
    cases s.bridged.transport.queues[qIdx]? with
    | none => dsimp only; split <;> exact hS.2
    | some q =>
      dsimp only; split
      · split <;> exact hS.2
      · cases lookupActiveQueue s.bridged.activeQueues qIdx with
        | none => exact hS.2
        | some aq =>
          cases aq with
          | split _ => exact hS.2
          | packed st =>
            dsimp only; split
            · exact hS.2
            · cases lookupPackedInFlight s.bridged.activeQueues qIdx bid with
              | none =>
                dsimp only
                have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx (.packed (.completeUsed bid 0)) hS.2.2.1 hS.2.2.2.1
                have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.completeUsed bid 0))
                split <;> exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
              | some req =>
                dsimp only; split
                · have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx (.packed (.completeUsed bid 0)) hS.2.2.1 hS.2.2.2.1
                  have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.completeUsed bid 0))
                  split <;> exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                · cases hExec : execDeviceProtocolChain (consoleProtocol conCfg) s.devState s.mem qIdx req.readable req.writable with
                  | deferred _ _ => exact hS.2
                  | faulted dev' _ _ =>
                    have hDevEq : dev' = s.devState :=
                      execConsoleProtocolChain_fault_state_eq conCfg s.devState s.mem qIdx req.readable req.writable dev' _ _ hExec
                    have hCP := latchMmioDeviceFault_preserves_cfgLen_and_pending mmioCfg s.bridged qIdx hS.2.2.1 hS.2.2.2.1
                    have hF := latchMmioDeviceFault_features_unchanged mmioCfg s.bridged qIdx
                    rw [hDevEq]
                    exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                  | completed dev' mem' uLen =>
                    have hE := execConsoleProtocolChain_preserves_inv conCfg s.devState s.mem qIdx req.readable req.writable dev' mem' uLen hS.2.1 hExec
                    have hCP := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol s.bridged qIdx (.packed (.completeUsed bid uLen)) hS.2.2.1 hS.2.2.2.1
                    have hF := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.completeUsed bid uLen))
                    dsimp only; split
                    · exact ⟨hE.1, hCP.1, hCP.2, by rw [hE.2]; simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                    · exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
                    · exact ⟨hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
  cases qAct with
  | popSplit qIdx aIdx aHead dD iD =>
    unfold stepMmioDeviceQueue; dsimp only
    split
    · exact hInv
    · exact hPopS ds qIdx aIdx aHead dD iD hInv
  | completeSplit qIdx hid => exact hCompS ds qIdx hid hInv
  | checkSplitNotify qIdx aF uE => exact hChkS ds qIdx aF uE hInv
  | serveSplit qIdx aIdx aHead dD iD aF uE =>
    unfold stepMmioDeviceQueue; dsimp only
    split
    · exact hInv
    · have h1 := hPopS ds qIdx aIdx aHead dD iD hInv
      exact serveSplit_step_prop (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD)
        (fun req => stepMmioDeviceCompleteSplit (consoleProtocol conCfg) mmioCfg pol _ qIdx req.headIdx)
        (fun s => stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aF uE)
        h1 (fun req _ => hCompS _ qIdx req.headIdx h1)
        (fun req _ _ _ _ => hChkS _ qIdx aF uE (hCompS _ qIdx req.headIdx h1))
  | popPacked qIdx dD iD =>
    unfold stepMmioDeviceQueue; dsimp only
    split
    · exact hInv
    · exact hPopP ds qIdx dD iD hInv
  | completePacked qIdx bid => exact hCompP ds qIdx bid hInv
  | checkPackedNotify qIdx mode evOff => exact hChkP ds qIdx mode evOff hInv
  | servePacked qIdx dD iD mode evOff =>
    unfold stepMmioDeviceQueue; dsimp only
    split
    · exact hInv
    · have h1 := hPopP ds qIdx dD iD hInv
      exact servePacked_step_prop (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD)
        (fun req => stepMmioDeviceCompletePacked (consoleProtocol conCfg) mmioCfg pol _ qIdx req.bufferId)
        (fun s => stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx mode evOff)
        h1 (fun req _ => hCompP _ qIdx req.bufferId h1)
        (fun req _ _ _ _ _ => hChkP _ qIdx mode evOff (hCompP _ qIdx req.bufferId h1))

private theorem stepPciBridged_preserves_cfgLen_and_pending_and_feats
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (act : PciAction) (memAvailIdx : Option (BitVec 16))
    (hMinCfg : CONSOLE_CONFIG_SPACE_SIZE ≤ pciCfg.configSpaceSize)
    (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ bs.transport.configSpace.deviceConfig.length)
    (hPend : ∀ pcs, bs.transport.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) :
    let (b', _, _) := stepPciBridged pciCfg pol bs act memAvailIdx
    CONSOLE_CONFIG_SPACE_SIZE ≤ b'.transport.configSpace.deviceConfig.length ∧
    (∀ pcs, b'.transport.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) ∧
    b'.transport.featuresLocked = (stepPci pciCfg bs.transport act).state.featuresLocked ∧
    b'.transport.driverFeatures = (stepPci pciCfg bs.transport act).state.driverFeatures ∧
    (bs.transport.featuresLocked = true → b'.transport.featuresLocked = true →
      b'.transport.driverFeatures = bs.transport.driverFeatures) := by
  have hCP0 := stepPci_preserves_console_cfgLen_and_pending pciCfg bs.transport act hMinCfg hLen hPend
  have hDF0 := stepPci_locked_preserves_driverFeatures pciCfg bs.transport act
  unfold stepPciBridged
  cases hOut : stepPci pciCfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hCP0 hDF0; dsimp only [PciStepOutcome.state] at hCP0 hDF0
    exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
  | ok t' =>
    rw [hOut] at hCP0 hDF0; dsimp only [PciStepOutcome.state] at hCP0 hDF0
    rcases act with op | op <;> cases op
    case driver.writeCommon offset width val =>
      dsimp only; split
      · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
      · split
        · cases lookupPciQueue? pciCfg t' bs.transport.queueSelect.toNat <;>
            exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
        · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
    case driver.notifyQueue _ rawVal =>
      dsimp only
      cases resolvePciNotifyQueueIdx pciCfg t' rawVal with
      | none => exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
      | some qIdx =>
        dsimp only
        cases lookupActiveQueue bs.activeQueues qIdx with
        | none => exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
        | some aq =>
          cases aq with
          | split st =>
            let op := BridgedQueueOp.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) rawVal st memAvailIdx)
            have hCP1 := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx op hCP0.1 hCP0.2
            have hF1 := stepPciBridgedQueueOp_features_unchanged pciCfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx op
            exact ⟨hCP1.1, hCP1.2, hF1.1, hF1.2, fun hL hL' => by rw [hF1.2]; exact hDF0 hL (hF1.1 ▸ hL')⟩
          | packed st =>
            let op := BridgedQueueOp.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) rawVal st)
            have hCP1 := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx op hCP0.1 hCP0.2
            have hF1 := stepPciBridgedQueueOp_features_unchanged pciCfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx op
            exact ⟨hCP1.1, hCP1.2, hF1.1, hF1.2, fun hL hL' => by rw [hF1.2]; exact hDF0 hL (hF1.1 ▸ hL')⟩
    case device.completeSuspend succeeded =>
      dsimp only; split
      · have hFSt : t'.featuresLocked = bs.transport.featuresLocked ∧ t'.driverFeatures = bs.transport.driverFeatures := by
          unfold stepPci at hOut; dsimp only at hOut; split at hOut
          · cases succeeded
            · simp only [Bool.false_eq_true, ↓reduceIte] at hOut; cases hOut
              unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl⟩ | split)
            · simp only [↓reduceIte] at hOut; cases hOut; exact ⟨rfl, rfl⟩
          · cases hOut
        exact ⟨hLen, hPend, hFSt.1.symm, hFSt.2.symm, fun _ _ => rfl⟩
      · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
    case device.completeQueueReset _ | driver.readCommon _ _ | driver.readIsr | driver.readDeviceConfig _ _ | driver.writeDeviceConfig _ _ _
      | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset | device.completeResume _ =>
      exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩

private theorem stepMmioBridged_preserves_cfgLen_and_pending_and_feats
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (act : MmioAction) (memAvailIdx : Option (BitVec 16))
    (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ bs.transport.configSpace.deviceConfig.length)
    (hPend : ∀ pcs, bs.transport.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) :
    let (b', _, _) := stepMmioBridged mmioCfg pol bs act memAvailIdx
    CONSOLE_CONFIG_SPACE_SIZE ≤ b'.transport.configSpace.deviceConfig.length ∧
    (∀ pcs, b'.transport.pendingConfigSpace = some pcs → CONSOLE_CONFIG_SPACE_SIZE ≤ pcs.deviceConfig.length) ∧
    b'.transport.featuresLocked = (stepMmio mmioCfg bs.transport act).state.featuresLocked ∧
    b'.transport.driverFeatures = (stepMmio mmioCfg bs.transport act).state.driverFeatures ∧
    (bs.transport.featuresLocked = true → b'.transport.featuresLocked = true →
      b'.transport.driverFeatures = bs.transport.driverFeatures) := by
  have hCP0 := stepMmio_preserves_console_cfgLen_and_pending mmioCfg bs.transport act hLen hPend
  have hDF0 := stepMmio_locked_preserves_driverFeatures mmioCfg bs.transport act
  unfold stepMmioBridged
  cases hOut : stepMmio mmioCfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hCP0 hDF0; dsimp only [MmioStepOutcome.state] at hCP0 hDF0
    exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
  | ok t' =>
    rw [hOut] at hCP0 hDF0; dsimp only [MmioStepOutcome.state] at hCP0 hDF0
    rcases act with op | op <;> cases op
    case driver.writeReg offset width val =>
      dsimp only; split
      · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
      · split
        · cases t'.queues[bs.transport.queueSelect.toNat]? <;> exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
        · split
          · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
          · split
            · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
            · split
              · let qIdx := if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                    (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD
                cases lookupActiveQueue bs.activeQueues qIdx with
                | none => exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
                | some aq =>
                  cases aq with
                  | split st =>
                    let op := BridgedQueueOp.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st memAvailIdx)
                    have hCP1 := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol
                      { transport := t', activeQueues := bs.activeQueues } qIdx op hCP0.1 hCP0.2
                    have hF1 := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol
                      { transport := t', activeQueues := bs.activeQueues } qIdx op
                    exact ⟨hCP1.1, hCP1.2, hF1.1, hF1.2, fun hL hL' => by rw [hF1.2]; exact hDF0 hL (hF1.1 ▸ hL')⟩
                  | packed st =>
                    let op := BridgedQueueOp.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st)
                    have hCP1 := stepMmioBridgedQueueOp_preserves_cfgLen_and_pending mmioCfg pol
                      { transport := t', activeQueues := bs.activeQueues } qIdx op hCP0.1 hCP0.2
                    have hF1 := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol
                      { transport := t', activeQueues := bs.activeQueues } qIdx op
                    exact ⟨hCP1.1, hCP1.2, hF1.1, hF1.2, fun hL hL' => by rw [hF1.2]; exact hDF0 hL (hF1.1 ▸ hL')⟩
              · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
    case device.completeSuspend succeeded =>
      dsimp only; split
      · have hFSt : t'.featuresLocked = bs.transport.featuresLocked ∧ t'.driverFeatures = bs.transport.driverFeatures := by
          unfold stepMmio at hOut; dsimp only at hOut; split at hOut
          · cases succeeded <;> (cases hOut; exact ⟨rfl, rfl⟩)
          · cases hOut
        exact ⟨hLen, hPend, hFSt.1.symm, hFSt.2.symm, fun _ _ => rfl⟩
      · exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩
    case device.completeQueueReset _ | driver.readReg _ _ | device.signalUsed _ | device.updateConfig _ _
      | device.signalNeedsReset | device.completeResume _ =>
      exact ⟨hCP0.1, hCP0.2, rfl, rfl, hDF0⟩

private theorem validateStatusWrite_advanced_featuresOk_cases
    (cur : BitVec 8) (newVal : Nat) (acceptable suspNeg : Bool) (nextStatus : BitVec 8)
    (hVal : validateStatusWrite cur newVal acceptable suspNeg = .advanced nextStatus)
    (hFok : statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK = true) :
    (cur = STATUS_INIT_DRIVER ∧ newVal = STATUS_INIT_FEATURES_OK.toNat) ∨
    cur = STATUS_INIT_FEATURES_OK := by
  cases (validateStatusWrite_iff_rel _ _ _ _ _).mp hVal with
  | advance_ack => exact absurd hFok (by decide)
  | advance_driver => exact absurd hFok (by decide)
  | advance_features_ok => exact Or.inl ⟨rfl, rfl⟩
  | advance_driver_ok => exact Or.inr rfl

private theorem ite_bool_imp {α : Type} (b : Bool) (t e : α) (P Q : α → Prop)
    (h : P (if b = true then t else e))
    (ht : P t → Q t) (hf : P e → Q e) :
    Q (if b = true then t else e) := by
  cases b
  · exact hf h
  · exact ht h

/-- **Single-Step Full PCI Console Invariant Preservation (`ConsolePciInv`)**:
    Every `stepConsolePci` step preserves `PciDeviceInv`, `ConsolePortLifecycleInv`,
    `≥ 12`-byte `configSpace`/`pendingConfigSpace`, and `FEATURES_OK` multiport consistency. -/
@[oasis_helper] theorem stepConsolePci_preserves_consoleInv
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : ConsolePciState} (hInv : ConsolePciInv conCfg pciCfg ds)
    (act : PciDeviceAction) :
    ConsolePciInv conCfg pciCfg (stepConsolePci conCfg pciCfg pol ds act).1 := by
  have hMinCfg : CONSOLE_CONFIG_SPACE_SIZE ≤ pciCfg.configSpaceSize :=
    ((DeviceProfile.pciConfigValid_iff consoleProfile pciCfg).mp hInv.1.1).config_min_size
  cases act with
  | queue qAct =>
    exact stepPciDeviceQueue_preserves_consoleInv conCfg pciCfg pol hInv qAct
  | transport tAct memAvailIdx =>
    unfold stepConsolePci
    have hD1 := stepPciDevice_preserves_inv consoleProfile (consoleProtocol conCfg) pciCfg pol hInv.1 (.transport tAct memAvailIdx)
    have hNonCfgBranch :
        (match tAct with
        | .driver (.writeDeviceConfig _ _ _) => False
        | _ => True) →
        ConsolePciInv conCfg pciCfg
          (stepPciDevice consoleProfile (consoleProtocol conCfg) pciCfg pol ds (.transport tAct memAvailIdx)).1 := by
      intro hNotWdc
      have hB := stepPciBridged_preserves_cfgLen_and_pending_and_feats pciCfg pol ds.bridged tAct memAvailIdx
        hMinCfg hInv.2.2.1 hInv.2.2.2.1
      have hGoal : (stepPciDevice consoleProfile (consoleProtocol conCfg) pciCfg pol ds (.transport tAct memAvailIdx)) =
          (let blockedZeroCfg :=
            match tAct with
            | .device (.updateConfig _ _) =>
              !consoleProfile.hasConfigSpace || ds.bridged.transport.configSpace.deviceConfig.isEmpty
            | _ => false
          let blockedProfileFeatures :=
            match tAct with
            | .driver (.writeCommon offset width val) =>
              (offset, width) == pciCommonAccess .deviceStatus &&
              ds.bridged.transport.status == STATUS_INIT_DRIVER &&
              val == STATUS_INIT_FEATURES_OK.toNat &&
              !(consoleProfile.offeredFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap &&
                consoleProfile.acceptedFeaturesValid .pci pciCfg.offeredFeatures
                  ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap)
            | _ => false
          if blockedZeroCfg then
            match tAct with
            | .device (.updateConfig offset newBytes) =>
              (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)
            | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none)
          else if blockedProfileFeatures then
            (ds, .transportStep (.featuresRejected ds.bridged.transport) none)
          else
            let (b', tOut, kOut) := stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx
            let devState' :=
              match tOut, tAct with
              | .ok _, .driver (.writeCommon offset width val) =>
                if (offset, width) == pciCommonAccess .deviceStatus && val == 0 then
                  (consoleProtocol conCfg).onEvent .reset ds.devState
                else if (offset, width) == pciCommonAccess .deviceStatus &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    val == STATUS_INIT_FEATURES_OK.toNat then
                  (consoleProtocol conCfg).onEvent (.featuresLocked b'.transport.driverFeatures) ds.devState
                else
                  ds.devState
              | .ok _, .device (.completeQueueReset qIdx) =>
                (consoleProtocol conCfg).onEvent (.queueReset qIdx) ds.devState
              | _, _ =>
                ds.devState
            let (bFinal, tOutFinal) :=
              match tAct, tOut with
              | .driver (.writeCommon offset width val), .ok _ =>
                if (offset, width) == pciCommonAccess .deviceStatus && val == 0 then
                  let initBytes := (consoleProtocol conCfg).initConfigBytes pciCfg.configSpaceSize
                  if initBytes == b'.transport.configSpace.deviceConfig then
                    (b', tOut)
                  else
                    let cs' := { b'.transport.configSpace with deviceConfig := initBytes }
                    let t' := { b'.transport with configSpace := cs' }
                    ({ b' with transport := t' }, .ok t')
                else if (offset, width) == pciCommonAccess .deviceStatus &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    !ds.bridged.transport.featuresLocked &&
                    val == STATUS_INIT_FEATURES_OK.toNat then
                  let qs' := applyQueueFeatureMask
                    ((consoleProtocol conCfg).queueAllowedAfterFeatures b'.transport.driverFeatures) b'.transport.queues
                  if qs' == b'.transport.queues then
                    (b', tOut)
                  else
                    let t' := { b'.transport with queues := qs' }
                    ({ b' with transport := t' }, .ok t')
                else
                  (b', tOut)
              | _, _ => (b', tOut)
            ({ bridged := bFinal, mem := ds.mem, devState := devState' }, .transportStep tOutFinal kOut)) := by
        unfold stepPciDevice
        rcases tAct with op | op <;> cases op <;> first | rfl | exact False.elim hNotWdc
      rw [hGoal] at hD1 ⊢
      dsimp only at hD1 ⊢
      refine ite_bool_imp _ _ _ (fun x : ConsolePciState × PciDeviceStepResult => PciDeviceInv consoleProfile pciCfg x.1)
        (fun x : ConsolePciState × PciDeviceStepResult => ConsolePciInv conCfg pciCfg x.1) hD1 ?_ ?_
      · intro _; rcases tAct with op | op <;> cases op <;> exact hInv
      · intro hD2
        refine ite_bool_imp _ _ _ (fun x : ConsolePciState × PciDeviceStepResult => PciDeviceInv consoleProfile pciCfg x.1)
          (fun x : ConsolePciState × PciDeviceStepResult => ConsolePciInv conCfg pciCfg x.1) hD2 ?_ ?_
        · intro _; exact hInv
        · intro hD3
          have hBFinal :
              let b' := (stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx).1
              let tOut := (stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx).2.1
              let bFinal :=
                (match tAct, tOut with
                | .driver (.writeCommon offset width val), .ok _ =>
                  if (offset, width) == pciCommonAccess .deviceStatus && val == 0 then
                    let initBytes := (consoleProtocol conCfg).initConfigBytes pciCfg.configSpaceSize
                    if initBytes == b'.transport.configSpace.deviceConfig then (b', tOut)
                    else
                      let cs' := { b'.transport.configSpace with deviceConfig := initBytes }
                      let t' := { b'.transport with configSpace := cs' }
                      ({ b' with transport := t' }, .ok t')
                  else if (offset, width) == pciCommonAccess .deviceStatus &&
                      ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                      !ds.bridged.transport.featuresLocked &&
                      val == STATUS_INIT_FEATURES_OK.toNat then
                    let qs' := applyQueueFeatureMask
                      ((consoleProtocol conCfg).queueAllowedAfterFeatures b'.transport.driverFeatures) b'.transport.queues
                    if qs' == b'.transport.queues then (b', tOut)
                    else
                      let t' := { b'.transport with queues := qs' }
                      ({ b' with transport := t' }, .ok t')
                  else (b', tOut)
                | _, _ => (b', tOut)).1
              CONSOLE_CONFIG_SPACE_SIZE ≤ bFinal.transport.configSpace.deviceConfig.length ∧
              bFinal.transport.pendingConfigSpace = b'.transport.pendingConfigSpace ∧
              bFinal.transport.featuresLocked = b'.transport.featuresLocked ∧
              bFinal.transport.driverFeatures = b'.transport.driverFeatures := by
            rcases tAct with op | op <;> cases op <;> cases (stepPciBridged pciCfg pol ds.bridged _ memAvailIdx).2.1 <;>
              try exact ⟨hB.1, rfl, rfl, rfl⟩
            dsimp only
            split
            · split
              · exact ⟨hB.1, rfl, rfl, rfl⟩
              · exact ⟨by simp only [consoleProtocol, initConsoleConfigBytesPadded_length]; exact Nat.le_max_left _ _, rfl, rfl, rfl⟩
            · split
              · split <;> exact ⟨hB.1, rfl, rfl, rfl⟩
              · exact ⟨hB.1, rfl, rfl, rfl⟩
          refine ⟨hD3, ?_, hBFinal.1, ?_, ?_⟩
          · cases hOut : (stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx).2.1 with
            | ok _ =>
              rcases tAct with op | op <;> cases op
              case driver.writeCommon offset width val _ =>
                dsimp only; split
                · exact initConsoleState_portLifecycleInv conCfg
                · split
                  · exact (T_console_configureFeatures_sound conCfg _ ds.devState).2.2.1
                  · exact hInv.2.1
              all_goals exact hInv.2.1
            | readOk _ _ | featuresRejected _ | rejected _ _ => exact hInv.2.1
          · intro pcs hPcs
            rw [hBFinal.2.1] at hPcs
            exact hB.2.1 pcs hPcs
          · intro hLockNow
            dsimp only at hLockNow ⊢
            rw [hBFinal.2.2.1] at hLockNow
            rw [hBFinal.2.2.2]
            cases hWas : ds.bridged.transport.featuresLocked with
            | true =>
              have hDfEq : (stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx).1.transport.driverFeatures =
                  ds.bridged.transport.driverFeatures := hB.2.2.2.2 hWas hLockNow
              cases hOut : (stepPciBridged pciCfg pol ds.bridged tAct memAvailIdx).2.1 with
              | ok t' =>
                rcases tAct with op | op <;> cases op
                case driver.writeCommon offset width val _ =>
                  dsimp only; split
                  · rename_i hRst
                    simp only [Bool.and_eq_true, beq_iff_eq, pciCommonAccess, Prod.mk.injEq] at hRst
                    rcases hRst with ⟨⟨rfl, rfl⟩, rfl⟩
                    have hT0 := (T_pci_reset_complete pciCfg ds.bridged.transport).1
                    have hFL : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommonField .deviceStatus 0)) memAvailIdx).1.transport.featuresLocked =
                        (stepPci pciCfg ds.bridged.transport (.driver (.writeCommonField .deviceStatus 0))).state.featuresLocked :=
                      hB.2.2.1
                    rw [hT0] at hFL; simp only [PciStepOutcome.state, resetPciState, initPciState] at hFL
                    rw [hFL] at hLockNow; cases hLockNow
                  · split
                    · exact (T_console_configureFeatures_sound conCfg _ ds.devState).1
                    · rw [hDfEq]; exact hInv.2.2.2.2 hWas
                all_goals rw [hDfEq]; exact hInv.2.2.2.2 hWas
              | readOk _ _ | featuresRejected _ | rejected _ _ =>
                rw [hDfEq]; exact hInv.2.2.2.2 hWas
            | false =>
              have hNowSt : (stepPci pciCfg ds.bridged.transport tAct).state.featuresLocked = true :=
                hB.2.2.1.symm.trans hLockNow
              rcases tAct with op | op <;> cases op
              case driver.writeCommon offset width val _ =>
                have ⟨hOff, hW2, hVne⟩ := pciWriteCommon_featuresLocked_transition_is_status pciCfg
                  ds.bridged.transport offset width val hWas hNowSt
                subst hOff; subst hW2
                have hStFok : ds.bridged.transport.status = STATUS_INIT_DRIVER ∧ val = STATUS_INIT_FEATURES_OK.toNat ∧
                    (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommonField .deviceStatus val)) memAvailIdx).2.1 =
                      .ok (stepPci pciCfg ds.bridged.transport (.driver (.writeCommonField .deviceStatus val))).state := by
                  unfold stepPci stepPciWriteCommon at hNowSt
                  simp only [pciCommonRegisterABI] at hNowSt
                  cases hVal : validateStatusWrite ds.bridged.transport.status val
                      (deviceOfferedFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap &&
                       driverAcceptedFeaturesValid .pci pciCfg.offeredFeatures ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap)
                      (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) with
                  | reset =>
                    rw [hVal] at hNowSt; simp [PciStepOutcome.state, resetPciState, initPciState] at hNowSt
                  | suspendRequested _ | resumeRequested _ | failedLatched _ | featuresOkRejected _ | rejected _ =>
                    rw [hVal] at hNowSt; simp [PciStepOutcome.state, hWas] at hNowSt
                  | advanced nextStatus =>
                    rw [hVal] at hNowSt; simp only [PciStepOutcome.state, hWas, Bool.false_or] at hNowSt
                    rcases validateStatusWrite_advanced_featuresOk_cases _ _ _ _ _ hVal hNowSt with ⟨hD, hV⟩ | hF
                    · refine ⟨hD, hV, ?_⟩
                      unfold stepPciBridged
                      have hStep : stepPci pciCfg ds.bridged.transport (.driver (.writeCommonField .deviceStatus val)) =
                          .ok ({ ds.bridged.transport with
                            status := nextStatus
                            featuresLocked := ds.bridged.transport.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
                            activated := ds.bridged.transport.activated || statusHasBit nextStatus VIRTIO_STATUS_DRIVER_OK
                            suspendTransition := .none }) := by
                        unfold stepPci stepPciWriteCommon
                        simp only [pciCommonRegisterABI]
                        rw [hVal]
                      have hNot0 : (val == 0) = false := beq_false_of_ne hVne
                      rw [hStep]
                      simp [pciCommonAccess, pciCommonRegisterABI, hNot0]
                      rfl
                    · exact absurd (hInv.1.2.1.1.2.1 (by rw [hF]; decide)) (by simp [hWas])
                rw [hStFok.2.2, hStFok.2.1]
                simp only [pciCommonAccess, hStFok.1, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                exact (T_console_configureFeatures_sound conCfg _ ds.devState).1
              case driver.readCommon _ _ =>
                exfalso; unfold stepPci stepPciReadCommon at hNowSt; dsimp only at hNowSt
                repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)
              case driver.readIsr =>
                simp [stepPci, PciStepOutcome.state, hWas] at hNowSt
              case driver.notifyQueue _ _ =>
                exfalso; unfold stepPci at hNowSt; dsimp only at hNowSt
                repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)
              case driver.readDeviceConfig _ _ | driver.writeDeviceConfig _ _ _ =>
                exfalso; unfold stepPci at hNowSt; dsimp only at hNowSt
                repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)
              case device.updateConfig _ _ | device.signalNeedsReset | device.completeSuspend _ | device.completeResume _ =>
                exfalso
                have hDc : ∀ s : PciState, (deliverPciConfigIrq pciCfg s).featuresLocked = s.featuresLocked := by
                  intro s; unfold deliverPciConfigIrq; repeat (first | rfl | split)
                unfold stepPci at hNowSt; dsimp only at hNowSt
                repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hDc, hWas] at hNowSt; done)) | split at hNowSt)
              case device.signalUsed _ =>
                exfalso
                have hDq : ∀ s : PciState, ∀ q, (deliverPciQueueIrq pciCfg s q).featuresLocked = s.featuresLocked := by
                  intro s q; unfold deliverPciQueueIrq; repeat (first | rfl | split)
                unfold stepPci at hNowSt; dsimp only at hNowSt
                repeat (first | contradiction | (focus (simp [PciStepOutcome.state, hDq, hWas] at hNowSt; done)) | split at hNowSt)
              case device.completeQueueReset _ =>
                exfalso; unfold stepPci at hNowSt; dsimp only at hNowSt
                repeat (first | contradiction | (focus (simp [PciStepOutcome.state, updatePciQueue_featuresLocked, hWas] at hNowSt; done)) | split at hNowSt)
    rcases tAct with op | op <;> cases op
    case driver.writeDeviceConfig offset width val =>
      refine ⟨hD1, ?_⟩
      unfold stepPciDevice consoleProtocol consoleProfile consoleOnConfigWrite; dsimp only
      by_cases hE : (offset == consoleConfigLayout.offsetOf .emergWr (by decide)) = true
      · simp only [hE, ↓reduceIte]
        by_cases hAllow : (!statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
            consoleEmergWriteAllowed pciCfg.offeredFeatures offset width) = true
        · simp only [hAllow, ↓reduceIte]
          cases hG : (!true || !ds.bridged.transport.configSpace.accessValid offset width)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact ⟨⟨hInv.2.1.ports_in_bounds, hInv.2.1.ports_unique⟩, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2⟩
            · simp only [↓reduceIte]; exact hInv.2
          · simp only [↓reduceIte]; exact hInv.2
        · simp only [hAllow, Bool.false_eq_true, ↓reduceIte]
          cases hG : (!true || !ds.bridged.transport.configSpace.accessValid offset width) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv.2
      · simp only [hE, Bool.false_eq_true, ↓reduceIte]
        by_cases hLt : offset < consoleConfigLayout.offsetOf .emergWr (by decide)
        · simp only [hLt, ↓reduceIte]
          cases hG : (!true || !ds.bridged.transport.configSpace.accessValid offset width) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv.2
        · simp only [hLt, ↓reduceIte]
          cases hG : (!true || !ds.bridged.transport.configSpace.accessValid offset width) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv.2
    case driver.readCommon _ _ | driver.writeCommon _ _ _ | driver.readIsr | driver.notifyQueue _ _ | driver.readDeviceConfig _ _ | device.updateConfig _ _
      | device.signalUsed _ | device.signalNeedsReset | device.completeQueueReset _
      | device.completeSuspend _ | device.completeResume _ =>
      exact hNonCfgBranch trivial

/-- **Full PCI Console Trace Invariant Preservation (`ConsolePciInv`)**. -/
@[oasis_helper] theorem T_console_pci_trace_preserves_consoleInv
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (acts : List PciDeviceAction)
    (hInv : ConsolePciInv conCfg pciCfg ds) :
    ConsolePciInv conCfg pciCfg (runConsolePciTrace conCfg pciCfg pol ds acts).1 := by
  have hFold : ∀ (xs : List PciDeviceAction) (cur : ConsolePciState) (acc : List PciDeviceStepResult),
      ConsolePciInv conCfg pciCfg cur →
      ConsolePciInv conCfg pciCfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepConsolePci conCfg pciCfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepConsolePci_preserves_consoleInv conCfg pciCfg pol h a)
  exact hFold acts ds [] hInv

/-- **Single-Step Full MMIO Console Invariant Preservation (`ConsoleMmioInv`)**:
    Every `stepConsoleMmio` step preserves `MmioDeviceInv`, `ConsolePortLifecycleInv`,
    `≥ 12`-byte `configSpace`/`pendingConfigSpace`, and `FEATURES_OK` multiport consistency. -/
@[oasis_helper] theorem stepConsoleMmio_preserves_consoleInv
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : ConsoleMmioState} (hInv : ConsoleMmioInv conCfg mmioCfg ds)
    (act : MmioDeviceAction) :
    ConsoleMmioInv conCfg mmioCfg (stepConsoleMmio conCfg mmioCfg pol ds act).1 := by
  cases act with
  | queue qAct =>
    exact stepMmioDeviceQueue_preserves_consoleInv conCfg mmioCfg pol hInv qAct
  | transport tAct memAvailIdx =>
    unfold stepConsoleMmio
    have hD1 := stepMmioDevice_preserves_inv consoleProfile (consoleProtocol conCfg) mmioCfg pol hInv.1 (.transport tAct memAvailIdx)
    have hNonCfgBranch :
        (match tAct with
        | .driver (.writeReg offset _ _) => ¬ (offset ≥ mmioRegisterLayout.size)
        | _ => True) →
        ConsoleMmioInv conCfg mmioCfg
          (stepMmioDevice consoleProfile (consoleProtocol conCfg) mmioCfg pol ds (.transport tAct memAvailIdx)).1 := by
      intro hNotCfg
      have hB := stepMmioBridged_preserves_cfgLen_and_pending_and_feats mmioCfg pol ds.bridged tAct memAvailIdx
        hInv.2.2.1 hInv.2.2.2.1
      have hGoal : (stepMmioDevice consoleProfile (consoleProtocol conCfg) mmioCfg pol ds (.transport tAct memAvailIdx)) =
          (let blockedZeroCfg :=
            match tAct with
            | .device (.updateConfig _ _) =>
              !consoleProfile.hasConfigSpace || ds.bridged.transport.configSpace.deviceConfig.isEmpty
            | _ => false
          let blockedProfileFeatures :=
            match tAct with
            | .driver (.writeReg offset width val) =>
              mmioCfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER &&
              offset == mmioOffset .status && width == 4 &&
              ds.bridged.transport.status == STATUS_INIT_DRIVER &&
              (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat &&
              !(consoleProfile.offeredFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps false &&
                consoleProfile.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures
                  ds.bridged.transport.driverFeatures mmioCfg.featureDeps false)
            | _ => false
          if blockedZeroCfg then
            match tAct with
            | .device (.updateConfig offset newBytes) =>
              (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)
            | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none)
          else if blockedProfileFeatures then
            (ds, .transportStep (.featuresRejected ds.bridged.transport) none)
          else
            let (b', tOut, kOut) := stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx
            let devState' :=
              match tOut, tAct with
              | .ok _, .driver (.writeReg offset width val) =>
                if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
                  (consoleProtocol conCfg).onEvent .reset ds.devState
                else if offset == mmioOffset .status && width == 4 &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat then
                  (consoleProtocol conCfg).onEvent (.featuresLocked b'.transport.driverFeatures) ds.devState
                else if isMmioQueueConfigOffset offset && width == 4 then
                  (consoleProtocol conCfg).onEvent (.queueReset ds.bridged.transport.queueSelect.toNat) ds.devState
                else
                  ds.devState
              | .ok _, .device (.completeQueueReset qIdx) =>
                (consoleProtocol conCfg).onEvent (.queueReset qIdx) ds.devState
              | _, _ =>
                ds.devState
            let (bFinal, tOutFinal) :=
              match tAct, tOut with
              | .driver (.writeReg offset width val), .ok _ =>
                if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
                  let initBytes := (consoleProtocol conCfg).initConfigBytes mmioCfg.configSpaceSize
                  if initBytes == b'.transport.configSpace.deviceConfig then
                    (b', tOut)
                  else
                    let cs' := { b'.transport.configSpace with deviceConfig := initBytes }
                    let t' := { b'.transport with configSpace := cs' }
                    ({ b' with transport := t' }, .ok t')
                else if offset == mmioOffset .status && width == 4 &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    !ds.bridged.transport.featuresLocked &&
                    (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat then
                  let qs' := applyQueueFeatureMask
                    ((consoleProtocol conCfg).queueAllowedAfterFeatures b'.transport.driverFeatures) b'.transport.queues
                  if qs' == b'.transport.queues then
                    (b', tOut)
                  else
                    let t' := { b'.transport with queues := qs' }
                    ({ b' with transport := t' }, .ok t')
                else
                  (b', tOut)
              | _, _ => (b', tOut)
            ({ bridged := bFinal, mem := ds.mem, devState := devState' }, .transportStep tOutFinal kOut)) := by
        unfold stepMmioDevice
        rcases tAct with op | op <;> cases op
        case driver.writeReg offset width val =>
          dsimp only at hNotCfg
          simp only [hNotCfg, ↓reduceIte]
          rfl
        all_goals rfl
      rw [hGoal] at hD1 ⊢
      dsimp only at hD1 ⊢
      refine ite_bool_imp _ _ _ (fun x : ConsoleMmioState × MmioDeviceStepResult => MmioDeviceInv consoleProfile mmioCfg x.1)
        (fun x : ConsoleMmioState × MmioDeviceStepResult => ConsoleMmioInv conCfg mmioCfg x.1) hD1 ?_ ?_
      · intro _; rcases tAct with op | op <;> cases op <;> exact hInv
      · intro hD2
        refine ite_bool_imp _ _ _ (fun x : ConsoleMmioState × MmioDeviceStepResult => MmioDeviceInv consoleProfile mmioCfg x.1)
          (fun x : ConsoleMmioState × MmioDeviceStepResult => ConsoleMmioInv conCfg mmioCfg x.1) hD2 ?_ ?_
        · intro _; exact hInv
        · intro hD3
          have hBFinal :
              let b' := (stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx).1
              let tOut := (stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx).2.1
              let bFinal :=
                (match tAct, tOut with
                | .driver (.writeReg offset width val), .ok _ =>
                  if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
                    let initBytes := (consoleProtocol conCfg).initConfigBytes mmioCfg.configSpaceSize
                    if initBytes == b'.transport.configSpace.deviceConfig then (b', tOut)
                    else
                      let cs' := { b'.transport.configSpace with deviceConfig := initBytes }
                      let t' := { b'.transport with configSpace := cs' }
                      ({ b' with transport := t' }, .ok t')
                  else if offset == mmioOffset .status && width == 4 &&
                      ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                      !ds.bridged.transport.featuresLocked &&
                      (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat then
                    let qs' := applyQueueFeatureMask
                      ((consoleProtocol conCfg).queueAllowedAfterFeatures b'.transport.driverFeatures) b'.transport.queues
                    if qs' == b'.transport.queues then (b', tOut)
                    else
                      let t' := { b'.transport with queues := qs' }
                      ({ b' with transport := t' }, .ok t')
                  else (b', tOut)
                | _, _ => (b', tOut)).1
              CONSOLE_CONFIG_SPACE_SIZE ≤ bFinal.transport.configSpace.deviceConfig.length ∧
              bFinal.transport.pendingConfigSpace = b'.transport.pendingConfigSpace ∧
              bFinal.transport.featuresLocked = b'.transport.featuresLocked ∧
              bFinal.transport.driverFeatures = b'.transport.driverFeatures := by
            rcases tAct with op | op <;> cases op <;> cases (stepMmioBridged mmioCfg pol ds.bridged _ memAvailIdx).2.1 <;>
              try exact ⟨hB.1, rfl, rfl, rfl⟩
            dsimp only
            split
            · split
              · exact ⟨hB.1, rfl, rfl, rfl⟩
              · exact ⟨by simp only [consoleProtocol, initConsoleConfigBytesPadded_length]; exact Nat.le_max_left _ _, rfl, rfl, rfl⟩
            · split
              · split <;> exact ⟨hB.1, rfl, rfl, rfl⟩
              · exact ⟨hB.1, rfl, rfl, rfl⟩
          refine ⟨hD3, ?_, hBFinal.1, ?_, ?_⟩
          · cases hOut : (stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx).2.1 with
            | ok _ =>
              rcases tAct with op | op <;> cases op
              case driver.writeReg offset width val _ =>
                dsimp only; split
                · exact initConsoleState_portLifecycleInv conCfg
                · split
                  · exact (T_console_configureFeatures_sound conCfg _ ds.devState).2.2.1
                  · split <;> exact hInv.2.1
              all_goals exact hInv.2.1
            | readOk _ _ | featuresRejected _ | rejected _ _ => exact hInv.2.1
          · intro pcs hPcs
            rw [hBFinal.2.1] at hPcs
            exact hB.2.1 pcs hPcs
          · intro hLockNow
            dsimp only at hLockNow ⊢
            rw [hBFinal.2.2.1] at hLockNow
            rw [hBFinal.2.2.2]
            cases hWas : ds.bridged.transport.featuresLocked with
            | true =>
              have hDfEq : (stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx).1.transport.driverFeatures =
                  ds.bridged.transport.driverFeatures := hB.2.2.2.2 hWas hLockNow
              cases hOut : (stepMmioBridged mmioCfg pol ds.bridged tAct memAvailIdx).2.1 with
              | ok t' =>
                rcases tAct with op | op <;> cases op
                case driver.writeReg offset width val _ =>
                  dsimp only; split
                  · rename_i hRst
                    simp only [Bool.and_eq_true, beq_iff_eq] at hRst
                    rcases hRst with ⟨⟨rfl, rfl⟩, hV0⟩
                    have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
                      have hId := ((DeviceProfile.mmioConfigValid_iff consoleProfile mmioCfg).mp hInv.1.1).device_id_match
                      rw [show mmioCfg.deviceId = 3#32 from BitVec.eq_of_toNat_eq hId]; decide
                    have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDevNe
                    have hR0 := validateStatusWrite_zero_always_resets ds.bridged.transport.status
                      (deviceOfferedFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps &&
                       driverAcceptedFeaturesValid .mmio mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures mmioCfg.featureDeps)
                      (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND)
                    have hFL : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.featuresLocked =
                        (stepMmio mmioCfg ds.bridged.transport (.driver (.writeReg (mmioOffset .status) 4 val))).state.featuresLocked :=
                      hB.2.2.1
                    have hSt0 : (stepMmio mmioCfg ds.bridged.transport (.driver (.writeReg (mmioOffset .status) 4 val))).state.featuresLocked = false := by
                      unfold stepMmio stepMmioWrite
                      change (BitVec.ofNat 32 val).toNat = 0 at hV0
                      simp only [hPhF, mmioRegisterABI, show ¬(112 ≥ 256) by decide,
                          show (4 != 4 || 112 % 4 != 0) = false by decide, hV0, hR0, Bool.false_eq_true, ↓reduceIte,
                        MmioStepOutcome.state, resetMmioState, initMmioState]
                    rw [hSt0] at hFL
                    rw [hFL] at hLockNow; cases hLockNow
                  · split
                    · exact (T_console_configureFeatures_sound conCfg _ ds.devState).1
                    · split <;> (rw [hDfEq]; exact hInv.2.2.2.2 hWas)
                all_goals rw [hDfEq]; exact hInv.2.2.2.2 hWas
              | readOk _ _ | featuresRejected _ | rejected _ _ =>
                rw [hDfEq]; exact hInv.2.2.2.2 hWas
            | false =>
              have hNowSt : (stepMmio mmioCfg ds.bridged.transport tAct).state.featuresLocked = true :=
                hB.2.2.1.symm.trans hLockNow
              rcases tAct with op | op <;> cases op
              case driver.writeReg offset width val _ =>
                have ⟨hOff, hW2, hVne⟩ := mmioWrite_featuresLocked_transition_is_status mmioCfg
                  ds.bridged.transport offset width val hWas hNowSt
                subst hOff; subst hW2
                have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
                  have hId := ((DeviceProfile.mmioConfigValid_iff consoleProfile mmioCfg).mp hInv.1.1).device_id_match
                  rw [show mmioCfg.deviceId = 3#32 from BitVec.eq_of_toNat_eq hId]; decide
                have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDevNe
                have hStFok : ds.bridged.transport.status = STATUS_INIT_DRIVER ∧
                    val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat ∧
                    (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).2.1 =
                      .ok (stepMmio mmioCfg ds.bridged.transport (.driver (.writeReg (mmioOffset .status) 4 val))).state := by
                  unfold stepMmio stepMmioWrite at hNowSt
                  simp only [hPhF, mmioRegisterABI, Bool.false_eq_true, ↓reduceIte] at hNowSt
                  cases hVal : validateStatusWrite ds.bridged.transport.status (BitVec.ofNat 32 val).toNat
                      (deviceOfferedFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps &&
                       driverAcceptedFeaturesValid .mmio mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures mmioCfg.featureDeps)
                      (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) with
                  | reset =>
                    rw [hVal] at hNowSt; simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hNowSt
                  | suspendRequested _ | resumeRequested _ | failedLatched _ | featuresOkRejected _ | rejected _ =>
                    rw [hVal] at hNowSt; simp [MmioStepOutcome.state, hWas] at hNowSt
                  | advanced nextStatus =>
                    rw [hVal] at hNowSt; simp only [MmioStepOutcome.state, hWas, Bool.false_or] at hNowSt
                    rcases validateStatusWrite_advanced_featuresOk_cases _ _ _ _ _ hVal hNowSt with ⟨hD, hV⟩ | hF
                    · refine ⟨hD, hV, ?_⟩
                      unfold stepMmioBridged
                      have hStep : stepMmio mmioCfg ds.bridged.transport (.driver (.writeReg (mmioOffset .status) 4 val)) =
                          .ok ({ ds.bridged.transport with
                            status := nextStatus
                            featuresLocked := ds.bridged.transport.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
                            activated := ds.bridged.transport.activated || statusHasBit nextStatus VIRTIO_STATUS_DRIVER_OK
                            suspendTransition := .none }) := by
                        unfold stepMmio stepMmioWrite
                        simp only [hPhF, mmioRegisterABI, show ¬(112 ≥ 256) by decide,
                          show (4 != 4 || 112 % 4 != 0) = false by decide,
                          Bool.false_eq_true, ↓reduceIte, hVal]
                      have hNot0 : (val % U32_MOD == 0) = false := beq_false_of_ne hVne
                      have hNotQ : isMmioQueueConfigOffset 112 = false := by decide
                      rw [hStep]
                      simp [hNotQ, mmioRegisterABI, hNot0]
                      rfl
                    · exact absurd (hInv.1.2.1.1.2.1 (by rw [hF]; decide)) (by simp [hWas])
                rw [hStFok.2.2]
                simp only [hStFok.1, hStFok.2.1, beq_self_eq_true, Bool.and_true, ↓reduceIte]
                exact (T_console_configureFeatures_sound conCfg _ ds.devState).1
              case driver.readReg _ _ =>
                exfalso; unfold stepMmio stepMmioRead at hNowSt; dsimp only at hNowSt
                repeat (first | contradiction | (focus (simp [MmioStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)
              case device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
                | device.completeQueueReset _ | device.completeSuspend _ | device.completeResume _ =>
                exfalso; unfold stepMmio at hNowSt; dsimp only at hNowSt
                repeat (first | contradiction | (focus (simp [MmioStepOutcome.state, hWas] at hNowSt; done)) | split at hNowSt)
    rcases tAct with op | op <;> cases op
    case driver.writeReg offset width val =>
      by_cases hGe : offset ≥ mmioRegisterLayout.size
      · refine ⟨hD1, ?_⟩
        unfold stepMmioDevice consoleProtocol consoleProfile consoleOnConfigWrite; dsimp only
        simp only [hGe, ↓reduceIte]
        by_cases hE : (offset - mmioRegisterLayout.size == consoleConfigLayout.offsetOf .emergWr (by decide)) = true
        · simp only [hE, ↓reduceIte]
          by_cases hAllow : (!statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
              consoleEmergWriteAllowed mmioCfg.offeredFeatures (offset - mmioRegisterLayout.size) width) = true
          · simp only [hAllow, ↓reduceIte]
            cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hG : (!true || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨⟨hInv.2.1.ports_in_bounds, hInv.2.1.ports_unique⟩, hInv.2.2.1, hInv.2.2.2.1, hInv.2.2.2.2⟩
                · simp only [↓reduceIte]; exact hInv.2
              · simp only [↓reduceIte]; exact hInv.2
            · simp only [↓reduceIte]; exact hInv.2
          · simp only [hAllow, Bool.false_eq_true, ↓reduceIte]
            cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hG : (!true || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv.2
            · simp only [↓reduceIte]; exact hInv.2
        · simp only [hE, Bool.false_eq_true, ↓reduceIte]
          by_cases hLt : offset - mmioRegisterLayout.size < consoleConfigLayout.offsetOf .emergWr (by decide)
          · simp only [hLt, ↓reduceIte]
            cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hG : (!true || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv.2
            · simp only [↓reduceIte]; exact hInv.2
          · simp only [hLt, ↓reduceIte]
            cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hG : (!true || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv.2
            · simp only [↓reduceIte]; exact hInv.2
      · exact hNonCfgBranch hGe
    case driver.readReg _ _ | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeQueueReset _ | device.completeSuspend _ | device.completeResume _ =>
      exact hNonCfgBranch trivial

/-- **Full MMIO Console Trace Invariant Preservation (`ConsoleMmioInv`)**. -/
@[oasis_helper] theorem T_console_mmio_trace_preserves_consoleInv
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (acts : List MmioDeviceAction)
    (hInv : ConsoleMmioInv conCfg mmioCfg ds) :
    ConsoleMmioInv conCfg mmioCfg (runConsoleMmioTrace conCfg mmioCfg pol ds acts).1 := by
  have hFold : ∀ (xs : List MmioDeviceAction) (cur : ConsoleMmioState) (acc : List MmioDeviceStepResult),
      ConsoleMmioInv conCfg mmioCfg cur →
      ConsoleMmioInv conCfg mmioCfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepConsoleMmio conCfg mmioCfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepConsoleMmio_preserves_consoleInv conCfg mmioCfg pol h a)
  exact hFold acts ds [] hInv

/-! ## 7. Mandatory Chapter 5 Device Certificate (`T_console_certified`) -/

@[model_check "console.multiport.init_handshake_order"]
private theorem consoleCtlStep_iff (s : ConsoleState) (msg : ConsoleControlMsg) (s' : ConsoleState) :
    applyConsoleDriverControl s msg = some s' ↔ ConsoleCtlStep s msg s' := by
  cases msg with
  | deviceReady ok =>
    cases hm : s.multiport <;> simp [applyConsoleDriverControl, ConsoleCtlStep, hm, eq_comm]
  | portReady pid ok =>
    cases hm : s.multiport <;> cases hd : s.driverDeviceReady <;>
      simp [applyConsoleDriverControl, ConsoleCtlStep, hm, hd]
    cases h : lookupConsolePort s.ports pid.toNat <;> simp
    exact eq_comm
  | portOpen pid opened =>
    cases hm : s.multiport <;> cases hd : s.driverDeviceReady <;>
      simp [applyConsoleDriverControl, ConsoleCtlStep, hm, hd]
    cases h : lookupConsolePort s.ports pid.toNat with
    | none => simp
    | some p =>
      cases hp : p.driverReady <;> simp [hp]
      exact eq_comm
  | _ => simp [applyConsoleDriverControl, ConsoleCtlStep]

private theorem consoleCtlCheck_iff (s : ConsoleState) (bs : List UInt8) :
    consoleCtlCheck s bs = true ↔ ConsoleCtlValid s bs := by
  cases h : decodeConsoleControlMsg? bs <;>
    simp [consoleCtlCheck, ConsoleCtlValid, h, ← consoleCtlStep_iff, Option.isSome_iff_exists]

private theorem consoleQueueValid_iff (multi : Bool) (ports q : Nat) :
    consoleQueueValid multi ports q = true ↔
      if multi = true then 0 < ports ∧ q < 2 * ports + 2 else q < CONSOLE_MIN_QUEUES := by
  cases multi
  · simp [consoleQueueValid]
  · simp only [consoleQueueValid, consoleNumQueues, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega

private theorem consoleQueueRole_eq_controlRx_iff (q : Nat) :
    consoleQueueRole q = .controlRx ↔ q = CONSOLE_CONTROL_RXQ := by
  constructor
  · intro h
    unfold consoleQueueRole at h
    by_cases h0 : q = 0
    · simp [h0] at h
    · by_cases h1 : q = 1
      · simp [h1] at h
      · by_cases h2 : q = 2
        · exact h2
        · by_cases h3 : q = 3
          · simp [h3] at h
          · simp [h0, h1, h2, h3] at h
            split at h <;> cases h
  · rintro rfl; rfl

@[oasis_helper] theorem console_request_iff (s : ConsoleState) (r : ChainRequest) :
    consoleCheckRequest s r = true ↔ consoleDriverValid s r := by
  unfold consoleCheckRequest consoleDriverValid
  cases consoleQueueRole r.qIdx <;>
    simp only [Bool.and_eq_true, consoleQueueValid_iff, consoleReceiveqRequestCheck_iff,
      consoleTransmitqRequestCheck_iff, consoleCtlCheck_iff]

@[oasis_helper] theorem console_response_iff (s : ConsoleState) (r : ChainRequest) (bs : List UInt8) (n : Nat) :
    consoleCheckReply s r bs n = true ↔ consoleReply s r bs n := by
  unfold consoleCheckReply consoleReply
  cases consoleQueueRole r.qIdx <;>
    simp only [Bool.and_eq_true, consoleReceiveqResponseCheck_iff, beq_iff_eq, List.isEmpty_iff]

private theorem console_noFault (s : ConsoleState) (r : ChainRequest) (why : DeviceFaultReason)
    (hv : consoleDriverValid s r) (hr : consoleReady s r) : ¬ consoleFault s r why := by
  obtain ⟨hqDecl, hv⟩ := hv
  have hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true :=
    (consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mpr hqDecl
  unfold consoleFault
  rw [ite_eq_left hq]
  cases role : consoleQueueRole r.qIdx <;> rw [role] at hv
  case receiveq =>
    have hd : r.readable = [] := hv.no_readable
    have hn : r.capacity ≠ 0 := Nat.ne_of_gt hv.has_writable_cap
    simp [hd, hn]
  case transmitq =>
    have hd : r.writable = [] := hv.no_writable
    simp [hd]
  case controlRx =>
    have hd : r.readable = [] := hv.no_readable
    have hn : r.capacity ≠ 0 := Nat.ne_of_gt hv.has_writable_cap
    simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte, hn]
    rintro ⟨_, bs, rest, he, bad⟩
    obtain ⟨hle, hlt⟩ := hr ((consoleQueueRole_eq_controlRx_iff r.qIdx).mp role) bs rest he
    rcases bad with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact Nat.not_lt_of_ge hle h
    · exact Nat.not_le_of_gt hlt h
  case controlTx =>
    have hd : r.writable = [] := hv.1.no_writable
    obtain ⟨msg, t, he, hs⟩ := hv.2
    simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte]
    rintro ⟨_, ⟨none, _⟩ | ⟨⟨m, hm, bad⟩, _⟩⟩
    · rw [he] at none
      contradiction
    · have eq := Option.some.inj (hm.symm.trans he)
      exact bad ⟨t, eq.symm ▸ hs⟩

private theorem console_rx_valid (r : ChainRequest) (rd : r.readable = []) (hz : r.capacity ≠ 0) :
    ConsoleReceiveqRequestValid .oasisStrict r.readable r.writable :=
  ⟨rd, Nat.pos_of_ne_zero hz⟩

private theorem console_tx_valid (r : ChainRequest) (wr : r.writable = []) :
    ConsoleTransmitqRequestValid .oasisStrict r.readable r.writable := ⟨wr⟩

private theorem console_empty_reply (r : ChainRequest) :
    ConsoleReceiveqResponseValid r.writable [] 0 :=
  ⟨Nat.zero_le _, by decide, rfl⟩

private theorem console_take_length_take (bs : List UInt8) (k : Nat) :
    bs.take (bs.take k).length = bs.take k := by
  by_cases hk : k ≤ bs.length
  · rw [List.length_take, Nat.min_eq_left hk]
  · rw [List.take_of_length_le (Nat.le_of_not_ge hk), List.take_length]

private theorem console_drop_length_take (bs : List UInt8) (k : Nat) :
    bs.drop (bs.take k).length = bs.drop k := by
  by_cases hk : k ≤ bs.length
  · rw [List.length_take, Nat.min_eq_left hk]
  · rw [List.take_of_length_le (Nat.le_of_not_ge hk), List.drop_length,
        List.drop_eq_nil_of_le (Nat.le_of_not_ge hk)]

private theorem console_rx_bound (r : ChainRequest) (pool : List UInt8) :
    let bs := pool.take (min r.capacity (U32_MOD - 1))
    ConsoleReceiveqResponseValid r.writable bs bs.length := by
  intro bs
  refine ⟨?_, ?_, rfl⟩
  · change bs.length ≤ r.capacity
    simp only [bs, List.length_take]
    omega
  · simp only [bs, U32_MOD, List.length_take]
    omega

private theorem console_data_rx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) (pid : Nat)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .receiveq pid) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases rd : r.readable = []
  · by_cases hz : r.capacity = 0
    · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
        rd, hz, ConsoleResult, consoleFault]
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hz,
      Bool.false_and]
    have hv : consoleDriverValid s r :=
      ⟨(consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mp hq, by rw [role]; exact console_rx_valid r rd hz⟩
    have ready : consoleReady s r := by
      intro hQ
      have hCtrl := (consoleQueueRole_eq_controlRx_iff r.qIdx).mpr hQ
      rw [role] at hCtrl; cases hCtrl
    cases hp : lookupConsolePort s.ports pid with
    | none =>
      exact ⟨hv, ready, ⟨console_empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, consoleIdle]⟩
    | some p =>
      dsimp only
      cases ho : (p.driverReady && p.hostOpen) with
      | false =>
        exact ⟨hv, ready, ⟨console_empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, ho, consoleIdle]⟩
      | true =>
        refine ⟨hv, ready, ⟨console_rx_bound r p.rxPending, ?_⟩, ?_⟩
        · simp only [role, consoleRxSource, hp, ho, ↓reduceIte]
          exact (console_take_length_take _ _).symm
        · simp only [consoleNext, role, hp, ho, ↓reduceIte, console_drop_length_take]
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, ConsoleResult, consoleFault]

private theorem console_data_tx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) (pid : Nat)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .transmitq pid) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases wr : r.writable = []
  · have hv : consoleDriverValid s r :=
      ⟨(consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mp hq, by rw [role]; exact console_tx_valid r wr⟩
    have ready : consoleReady s r := by
      intro hQ
      have hCtrl := (consoleQueueRole_eq_controlRx_iff r.qIdx).mpr hQ
      rw [role] at hCtrl; cases hCtrl
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hp : lookupConsolePort s.ports pid with
    | none =>
      exact ⟨hv, ready, ⟨console_empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, consoleIdle]⟩
    | some p =>
      dsimp only
      cases ho : (p.driverReady && p.guestOpen) <;>
        exact ⟨hv, ready, ⟨console_empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, ho, consoleIdle]⟩
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, ConsoleResult, consoleFault]

private theorem console_control_rx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .controlRx) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases rd : r.readable = []
  · by_cases hz : r.capacity = 0
    · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
        rd, hz, ConsoleResult, consoleFault]
    have hv : consoleDriverValid s r :=
      ⟨(consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mp hq, by rw [role]; exact console_rx_valid r rd hz⟩
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hz,
      Bool.false_and]
    cases hp : s.pendingControlRx with
    | nil =>
      exact ⟨hv, by simp [consoleReady, hp], ⟨console_empty_reply r, by simp [role, hp]⟩,
        by simp [consoleNext, role, hp]⟩
    | cons bs rest =>
      dsimp only
      split
      · rename_i hgt
        refine ⟨rfl, ?_⟩
        simp only [consoleFault, hq, role, rd, ne_eq, not_true_eq_false, hz, ↓reduceIte]
        exact ⟨trivial, bs, rest, hp, Or.inl ⟨hgt, trivial⟩⟩
      · rename_i hle
        split
        · rename_i hover
          refine ⟨rfl, ?_⟩
          simp only [consoleFault, hq, role, rd, ne_eq, not_true_eq_false, hz, ↓reduceIte]
          exact ⟨trivial, bs, rest, hp, Or.inr ⟨Nat.le_of_not_gt hle, hover, rfl⟩⟩
        · rename_i hlen
          have hw := Nat.le_of_not_gt hle
          have hu := Nat.lt_of_not_ge hlen
          refine ⟨hv, ?_, ⟨⟨hw, hu, rfl⟩, ?_⟩, ?_⟩
          · intro _ b tail ht
            rw [hp] at ht
            cases ht
            exact ⟨hw, hu⟩
          · simp [role, hp]
          · simp [consoleNext, role, hp]
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, ConsoleResult, consoleFault]

private theorem console_control_tx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .controlTx) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases wr : r.writable = []
  · simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hd : decodeConsoleControlMsg? r.input with
    | none => simp [ConsoleResult, consoleFault, hq, role, wr, hd]
    | some msg =>
      dsimp only
      cases hc : applyConsoleDriverControl s msg with
      | none =>
        simp [ConsoleResult, consoleFault, hq, role, wr, hd, ← consoleCtlStep_iff, hc]
      | some u =>
        have step := (consoleCtlStep_iff s msg u).mp hc
        refine ⟨⟨(consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mp hq, ?_⟩, ?_, ⟨console_empty_reply r, by simp [role]⟩, ?_⟩
        · rw [role]
          exact ⟨console_tx_valid r wr, msg, u, hd, step⟩
        · intro hQ
          have hCtrl := (consoleQueueRole_eq_controlRx_iff r.qIdx).mpr hQ
          rw [role] at hCtrl; cases hCtrl
        · simp only [consoleNext, role]
          exact ⟨msg, u, hd, step, rfl⟩
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, ConsoleResult, consoleFault]

private theorem console_handler_sound (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) : ConsoleResult s r (consoleHandle cfg s r) := by
  cases hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx with
  | false => simp [consoleHandle, handleConsoleChain, ConsoleResult, consoleFault, hq]
  | true =>
    cases role : consoleQueueRole r.qIdx with
    | receiveq pid => exact console_data_rx cfg strict s r pid hq role
    | transmitq pid => exact console_data_tx cfg strict s r pid hq role
    | controlRx => exact console_control_rx cfg strict s r hq role
    | controlTx => exact console_control_tx cfg strict s r hq role

private theorem console_refines (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) :
    consoleContract.Allowed cfg s r (r.run (consoleProtocol cfg) s) := by
  have hs := console_handler_sound cfg strict s r
  unfold ChainRequest.run execDeviceProtocolChain
  have hCanStart : (consoleProtocol cfg).canStart s r.qIdx = true := rfl
  simp only [hCanStart, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases he : consoleHandle cfg s r with
  | fault t why =>
    rw [he] at hs
    change (consoleProtocol cfg).onEvent (.chain r.qIdx (readByteStream r.mem r.readable)
      (!r.readable.isEmpty) (!r.writable.isEmpty) (totalRangeBytes r.writable)) s = .fault t why at he
    simp only [he]
    exact ⟨trivial, hs, rfl⟩
  | complete t bs =>
    rw [he] at hs
    obtain ⟨hv, hr, hb, hn⟩ := hs
    have hw := hb.1.within_writable
    have hu := hb.1.fits_u32
    change (consoleProtocol cfg).onEvent (.chain r.qIdx (readByteStream r.mem r.readable)
      (!r.readable.isEmpty) (!r.writable.isEmpty) (totalRangeBytes r.writable)) s = .complete t bs at he
    simp only [he, Nat.not_lt.mpr hw, Nat.not_le.mpr hu, ↓reduceIte]
    exact ⟨trivial, bs, hb, ⟨hv, hr, hn⟩, ⟨rfl, hw, hu⟩, rfl⟩

private theorem consoleUpdatedIds (ps : List ConsolePortState) (p : ConsolePortState) :
    (updateConsolePort ps p).map ConsolePortState.portId = ps.map ConsolePortState.portId := by
  unfold updateConsolePort
  rw [List.map_map]
  apply List.map_congr_left
  intro cur _
  dsimp only [Function.comp_apply]
  split
  · rename_i h
    exact (eq_of_beq h).symm
  · rfl

private theorem inv_of_console_ids {s t : ConsoleState} (hi : ConsolePortLifecycleInv s)
    (hm : t.maxNrPorts = s.maxNrPorts)
    (hids : t.ports.map ConsolePortState.portId = s.ports.map ConsolePortState.portId) :
    ConsolePortLifecycleInv t := by
  constructor
  · intro p hp
    have hx : p.portId ∈ t.ports.map ConsolePortState.portId := List.mem_map_of_mem hp
    rw [hids] at hx
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hx
    rw [hm, ← heq]
    exact hi.ports_in_bounds q hq
  · rw [hids]
    exact hi.ports_unique

private theorem lookupConsolePort_portId {ports : List ConsolePortState} {pid : Nat}
    {p : ConsolePortState} (h : lookupConsolePort ports pid = some p) :
    p.portId = pid :=
  eq_of_beq (List.find?_some (p := fun q : ConsolePortState => q.portId == pid) h)

private theorem updateConsolePort_preserves_driverReady_of_nodup (ps : List ConsolePortState)
    (p : ConsolePortState) (hNodup : (ps.map ConsolePortState.portId).Nodup)
    (hFind : ∃ q, lookupConsolePort ps p.portId = some q ∧ p.driverReady = q.driverReady)
    (pid : Nat) :
    consolePortDriverReady (updateConsolePort ps p) pid = consolePortDriverReady ps pid := by
  have hAll : ∀ q ∈ ps, q.portId = p.portId → p.driverReady = q.driverReady := by
    obtain ⟨q0, hq0, hDr⟩ := hFind
    intro q hq hId
    induction ps with
    | nil => cases hq
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases List.mem_cons.mp hq with rfl | hqTl
      · simp [lookupConsolePort, hId] at hq0
        rw [hq0]; exact hDr
      · by_cases hHd : hd.portId = p.portId
        · exfalso
          exact hNodup.1 (List.mem_map.mpr ⟨q, hqTl, hId.trans hHd.symm⟩)
        · simp [lookupConsolePort, beq_false_of_ne hHd] at hq0
          exact ih hNodup.2 hq0 hqTl
  clear hFind hNodup
  induction ps with
  | nil => rfl
  | cons x rest ihx =>
    unfold consolePortDriverReady lookupConsolePort updateConsolePort at ihx ⊢
    by_cases hxp : x.portId = p.portId
    · have hDrEq := hAll x (List.mem_cons_self ..) hxp
      by_cases hxid : x.portId = pid
      · have hpid : p.portId = pid := hxp.symm.trans hxid
        simp [hxp, hpid, hDrEq]
      · have hpid : p.portId ≠ pid := fun h => hxid (hxp.trans h)
        simp only [List.map_cons, hxp, beq_self_eq_true, ↓reduceIte, List.find?_cons,
          beq_false_of_ne hpid]
        exact ihx (fun q hq => hAll q (List.mem_cons_of_mem _ hq))
    · have hxpB : (x.portId == p.portId) = false := beq_false_of_ne hxp
      simp only [List.map_cons, hxpB, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      by_cases hxid : x.portId = pid
      · simp [hxid]
      · simp only [beq_false_of_ne hxid]
        exact ihx (fun q hq => hAll q (List.mem_cons_of_mem _ hq))

private theorem emitConsoleDeviceControl_requires_multiport
    {s t : ConsoleState} {msg : ConsoleControlMsg}
    (hEmit : emitConsoleDeviceControl s msg = some t) :
    s.multiport = true := by
  unfold emitConsoleDeviceControl at hEmit
  cases hChk : consoleDeviceControlEmitCheck s msg with
  | false => simp [hChk] at hEmit
  | true =>
    have hV := (consoleDeviceControlEmitCheck_iff s msg).mp hChk
    cases msg with
    | deviceAdd _ | deviceRemove _ | consolePort _ _ | resize _ _ _ | portOpen _ _ | portName _ _ =>
      exact hV.1
    | deviceReady _ | portReady _ _ => exact hV.elim

private theorem console_aux_preserves_all (cfg : ConsoleConfig) (s t : ConsoleState)
    (hi : ConsolePortLifecycleInv s) (h : ConsoleAux s t) :
    ConsolePortLifecycleInv t ∧
    (∀ df, consoleContract.FeaturesLockedInv cfg df s → consoleContract.FeaturesLockedInv cfg df t) := by
  cases h with
  | emit msg he =>
    refine ⟨T_console_emit_preserves_portLifecycleInv s t msg hi he, ?_⟩
    intro df hF
    have hMpTrue : s.multiport = true := emitConsoleDeviceControl_requires_multiport he
    have hMpEq : t.multiport = s.multiport := emitConsoleDeviceControl_preserves_multiport he
    refine ⟨hMpEq.trans hF.1, fun hFalse => ?_⟩
    have hMpFalse := (hF.2 hFalse).1
    rw [hMpTrue] at hMpFalse; cases hMpFalse
  | inject pid bs he =>
    unfold enqueueConsoleRxBytes? at he
    cases hLook : lookupConsolePort s.ports pid with
    | none => simp [hLook] at he
    | some p =>
      simp only [hLook] at he
      cases he
      refine ⟨inv_of_console_ids hi rfl (consoleUpdatedIds _ _), ?_⟩
      intro df hF
      have hId : p.portId = pid := lookupConsolePort_portId hLook
      have hDr : consolePortDriverReady (updateConsolePort s.ports { p with rxPending := p.rxPending ++ bs }) 0 =
          consolePortDriverReady s.ports 0 :=
        updateConsolePort_preserves_driverReady_of_nodup s.ports
          { p with rxPending := p.rxPending ++ bs } hi.ports_unique
          ⟨p, by rw [hId]; exact hLook, rfl⟩ 0
      refine ⟨hF.1, fun hFalse => ?_⟩
      rcases hF.2 hFalse with ⟨h1, h2, h3⟩
      exact ⟨h1, by rw [hDr]; exact h2, h3⟩
  | resize cols rows he =>
    unfold resizeConsoleSinglePort at he
    cases hMp : s.multiport with
    | true => simp [hMp] at he
    | false =>
      simp only [hMp, Bool.false_eq_true, ↓reduceIte] at he
      cases hLook : lookupConsolePort s.ports 0 with
      | none => simp [hLook] at he
      | some p =>
        simp only [hLook] at he
        cases he
        refine ⟨inv_of_console_ids hi rfl (consoleUpdatedIds _ _), ?_⟩
        intro df hF
        have hId : p.portId = 0 := lookupConsolePort_portId hLook
        have hDr : consolePortDriverReady (updateConsolePort s.ports { p with cols := cols, rows := rows }) 0 =
            consolePortDriverReady s.ports 0 :=
          updateConsolePort_preserves_driverReady_of_nodup s.ports
            { p with cols := cols, rows := rows } hi.ports_unique
            ⟨p, by rw [hId]; exact hLook, rfl⟩ 0
        refine ⟨by simpa [hMp] using hF.1, fun hFalse => ?_⟩
        rcases hF.2 hFalse with ⟨_, h2, h3⟩
        exact ⟨rfl, by dsimp only; rw [hDr]; exact h2, by simpa [hMp] using h3⟩
  | emergency v =>
    exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩

private theorem console_preserves_all (cfg : ConsoleConfig) (s : ConsoleState) (r : ChainRequest)
    (out : DeviceExecOutcome ConsoleState) (hi : ConsolePortLifecycleInv s)
    (ha : consoleContract.Allowed cfg s r out) :
    ConsolePortLifecycleInv (outcomeState out) ∧
    (∀ df, consoleContract.FeaturesLockedInv cfg df s →
      consoleContract.FeaturesLockedInv cfg df (outcomeState out)) := by
  cases out with
  | deferred t _ =>
    exact (ha.1 trivial).elim
  | faulted t _ _ =>
    change ConsolePortLifecycleInv t ∧ _
    rw [show t = s from ha.2.1.1]
    exact ⟨hi, fun _ hF => hF⟩
  | completed t _ n =>
    obtain ⟨_, bs, _, ⟨_, _, hn⟩, _, _⟩ := ha
    change consoleNext s r bs n t at hn
    change ConsolePortLifecycleInv t ∧ _
    unfold consoleNext at hn
    cases hrole : consoleQueueRole r.qIdx with
    | controlTx =>
      rw [hrole] at hn
      obtain ⟨msg, u, _, hs, rfl⟩ := hn
      have hu := T_console_apply_driver_preserves_portLifecycleInv s u msg hi
        ((consoleCtlStep_iff s msg u).mpr hs)
      have hMpTrue : s.multiport = true := by
        cases msg <;> simp only [ConsoleCtlStep] at hs
        case deviceReady => exact hs.1
        case portReady => exact hs.1
        case portOpen => exact hs.1
        all_goals contradiction
      have hUMp : u.multiport = s.multiport := by
        cases msg <;> simp only [ConsoleCtlStep] at hs
        case deviceReady => rw [hs.2]
        case portReady => obtain ⟨_, _, _, _, rfl⟩ := hs; rfl
        case portOpen => obtain ⟨_, _, _, _, _, rfl⟩ := hs; rfl
        all_goals contradiction
      refine ⟨inv_of_console_ids hu rfl rfl, ?_⟩
      intro df hF
      refine ⟨hUMp.trans hF.1, fun hFalse => ?_⟩
      have hMpFalse := (hF.2 hFalse).1
      rw [hMpTrue] at hMpFalse; cases hMpFalse
    | controlRx =>
      simp only [hrole] at hn
      subst t
      exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩
    | receiveq pid =>
      simp only [hrole] at hn
      cases hLook : lookupConsolePort s.ports pid with
      | none =>
        simp only [hLook] at hn; subst t
        exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩
      | some p =>
        simp only [hLook] at hn
        split at hn
        · subst t
          have hId : p.portId = pid := lookupConsolePort_portId hLook
          have hDr : consolePortDriverReady (updateConsolePort s.ports { p with rxPending := p.rxPending.drop n }) 0 =
              consolePortDriverReady s.ports 0 :=
            updateConsolePort_preserves_driverReady_of_nodup s.ports
              { p with rxPending := p.rxPending.drop n } hi.ports_unique
              ⟨p, by rw [hId]; exact hLook, rfl⟩ 0
          refine ⟨inv_of_console_ids hi rfl (consoleUpdatedIds _ _), fun df hF => ⟨hF.1, fun hFalse => ?_⟩⟩
          rcases hF.2 hFalse with ⟨h1, h2, h3⟩
          exact ⟨h1, by dsimp only [outcomeState]; rw [hDr]; exact h2, h3⟩
        · subst t
          exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩
    | transmitq pid =>
      simp only [hrole] at hn
      cases hLook : lookupConsolePort s.ports pid with
      | none =>
        simp only [hLook] at hn; subst t
        exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩
      | some p =>
        simp only [hLook] at hn
        split at hn
        · subst t
          have hId : p.portId = pid := lookupConsolePort_portId hLook
          have hDr : consolePortDriverReady (updateConsolePort s.ports { p with txLog := p.txLog ++ r.input }) 0 =
              consolePortDriverReady s.ports 0 :=
            updateConsolePort_preserves_driverReady_of_nodup s.ports
              { p with txLog := p.txLog ++ r.input } hi.ports_unique
              ⟨p, by rw [hId]; exact hLook, rfl⟩ 0
          refine ⟨inv_of_console_ids hi rfl (consoleUpdatedIds _ _), fun df hF => ⟨hF.1, fun hFalse => ?_⟩⟩
          rcases hF.2 hFalse with ⟨h1, h2, h3⟩
          exact ⟨h1, by dsimp only [outcomeState]; rw [hDr]; exact h2, h3⟩
        · subst t
          exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩

private def consoleReadyRequest : ChainRequest :=
  ⟨fun a => (encodeConsoleControlMsg (.deviceReady true)).getD a 0, 3, [⟨0, 8⟩], []⟩

private theorem console_dataSuccess (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict) :
    consoleContract.HasWitness cfg .rx ∧ consoleContract.HasWitness cfg .tx := by
  let features := featureBit VIRTIO_F_VERSION_1
  let fallback := initConsoleState { cfg with multiport := false }
  have hr : ProtocolReachable consoleSpec consoleContract cfg fallback := by
    have lock := ProtocolReachable.lock (d := consoleSpec) (C := consoleContract) (cfg := cfg)
      .init .pci features (by decide)
    have hf : hasFeatureBit features VIRTIO_CONSOLE_F_MULTIPORT = false := by decide
    simp only [consoleSpec, consoleProtocol, configureConsoleFeatures, hf, Bool.and_false] at lock
    exact lock
  cases cfg with
  | mk m n c r seed pol =>
    change pol = _ at strict
    subst pol
    let cfg : ConsoleConfig := ⟨m, n, c, r, seed, .oasisStrict⟩
    constructor
    · let rx : ChainRequest := ⟨fun _ => 0, 0, [], [⟨0, 1⟩]⟩
      let injected := enqueueConsoleRxBytes fallback 0 [65]
      have hi : ProtocolReachable consoleSpec consoleContract cfg injected :=
        .host hr (ConsoleAux.inject 0 [65] rfl)
      cases seed <;>
        exact ⟨_, rx, _, _, 1, hi, trivial,
          ⟨(consoleQueueValid_iff _ _ _).mp rfl, rfl, by decide⟩,
          (by intro h; simp [rx, CONSOLE_CONTROL_RXQ] at h), by decide, rfl, by decide, rfl⟩
    · let tx : ChainRequest := ⟨fun _ => 88, 1, [⟨0, 1⟩], []⟩
      exact ⟨_, tx, _, _, 0, hr, trivial,
          ⟨(consoleQueueValid_iff _ _ _).mp rfl, ⟨rfl⟩⟩,
          (by intro h; simp [tx, CONSOLE_CONTROL_RXQ] at h), by decide, rfl, rfl, Nat.zero_lt_succ 0⟩

private theorem console_controlSuccess (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (enabled : cfg.multiport = true) (valid : ConsoleConfigValid cfg) :
    consoleContract.HasWitness cfg (.controlTx enabled) ∧
    consoleContract.HasWitness cfg (.controlRx enabled) := by
  cases cfg with
  | mk m n c r seed pol =>
    change pol = _ at strict
    change m = true at enabled
    subst pol
    subst m
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from Nat.ne_of_gt valid.1)
    let cfg : ConsoleConfig := ⟨true, n + 1, c, r, seed, .oasisStrict⟩
    let bits := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_CONSOLE_F_MULTIPORT
    let s := initConsoleState cfg
    have hs : ProtocolReachable consoleSpec consoleContract cfg s := by
      have lock := ProtocolReachable.lock (d := consoleSpec) (C := consoleContract) (cfg := cfg)
        .init .pci bits (by decide)
      have hf : hasFeatureBit bits VIRTIO_CONSOLE_F_MULTIPORT = true := by decide
      simp only [consoleSpec, consoleProtocol, configureConsoleFeatures, hf, Bool.and_true] at lock
      exact lock
    constructor
    · exact ⟨s, consoleReadyRequest, _, _, 0, hs, trivial,
        ⟨(consoleQueueValid_iff _ _ _).mp rfl, ⟨rfl⟩, ⟨.deviceReady true, _, rfl, rfl, rfl⟩⟩,
        (by intro h; simp [consoleReadyRequest, CONSOLE_CONTROL_RXQ] at h), by decide, rfl, rfl, rfl, rfl⟩
    · let ready := outcomeState (consoleReadyRequest.run (consoleSpec.protocol cfg) s)
      let announced := (emitConsoleDeviceControl ready (.deviceAdd 0)).getD ready
      have ha : ProtocolReachable consoleSpec consoleContract cfg announced :=
        .host (.step hs consoleReadyRequest) (ConsoleAux.emit (.deviceAdd 0) rfl)
      let read : ChainRequest := ⟨fun _ => 0, 2, [], [⟨0, 8⟩]⟩
      exact ⟨announced, read, _, _, 8, ha, trivial,
        ⟨(consoleQueueValid_iff _ _ _).mp rfl, rfl, by decide⟩,
        (by intro _ bs rest h; cases h; exact ⟨by decide, by decide⟩),
        by decide, rfl, by decide, rfl⟩

private theorem console_faultWitness (cfg : ConsoleConfig) (hCfg : ConsoleConfigValid cfg ∧ cfg.policy = .oasisStrict) :
    consoleContract.HasFaultWitness cfg := by
  let s := initConsoleState cfg
  let rBad : ChainRequest := ⟨fun _ => 0, 0, [⟨0, 1⟩], [⟨0x1000, 1⟩]⟩
  have hQValid : consoleQueueValid s.multiport s.maxNrPorts 0 = true := by
    unfold consoleQueueValid consoleNumQueues CONSOLE_MIN_QUEUES s initConsoleState
    cases cfg.multiport <;> simp <;> omega
  have hRun : rBad.run (consoleSpec.protocol cfg) s = .faulted s rBad.mem (.forbiddenReadableBuffers 1) := by
    unfold ChainRequest.run execDeviceProtocolChain consoleSpec consoleProtocol handleConsoleChain
    simp [rBad, hCfg.2, ConsolePolicy.oasisStrict, hQValid, consoleQueueRole,
      readByteStream, flatRanges, GuestRange.flat]
  refine ⟨s, rBad, s, .forbiddenReadableBuffers 1, .init, hRun, rfl, ?_⟩
  unfold consoleFault
  simp [rBad, hQValid, consoleQueueRole, ChainRequest.input, readByteStream, flatRanges, GuestRange.flat]

/-- **Mandatory Chapter 5 Certificate for OASIS VIRTIO 1.4 §5.3 Console Device (`T_console_certified`)**:
    discharges all 21 obligations of `DeviceCertified consoleSpec consoleContract` — static profile
    hygiene, config & transport compatibility equivalences, lifecycle / config-write / host
    invariant & `FeaturesLockedInv` preservation, protocol refinement, liveness, universal driver
    acceptance over all allowed partial fills, and constructive dual-polarity non-vacuity. -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_certified : DeviceCertified consoleSpec consoleContract where
  profile_wf := by decide
  configValid_iff := by
    intro cfg
    simp [consoleSpec, consoleContract, consoleConfigValid, ConsoleConfigValid,
      Bool.and_eq_true, beq_iff_eq]
  transportConfigCompat_iff := by
    intro cfg off qm sz
    simp [consoleSpec, consoleContract, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc]
  serviceable_valid := fun _ h => h
  init_inv := fun cfg _ => initConsoleState_portLifecycleInv cfg
  reset_sound := fun cfg _ _ _ => ⟨initConsoleState_portLifecycleInv cfg, rfl⟩
  queueReset_preserves := fun _ _ _ _ hInv => ⟨hInv, fun _ hF => hF⟩
  lock_sound := by
    intro cfg _ df s _ _ _
    obtain ⟨hm, _, hi, hf⟩ := T_console_configureFeatures_sound cfg df s
    exact ⟨hi, hm, hf⟩
  host_preserves := fun cfg s t _ hInv hAct => console_aux_preserves_all cfg s t hInv hAct
  initConfigBytes_length := by
    intro cfg sz _ hMin _
    change (initConsoleConfigBytesPadded cfg sz).length = sz
    rw [initConsoleConfigBytesPadded_length]
    change CONSOLE_CONFIG_SPACE_SIZE ≤ sz at hMin
    omega
  onConfigWrite_sound := by
    intro cfg offered df status _kind cs s cfgOff width val s' newBytes? _ hInv _ _ _ hWrite
    unfold consoleSpec consoleProtocol consoleOnConfigWrite at hWrite
    dsimp only at hWrite
    by_cases hE : (cfgOff == consoleConfigLayout.offsetOf .emergWr (by decide)) = true
    · simp only [hE, ↓reduceIte] at hWrite
      by_cases hAllow : (!statusHasBit status VIRTIO_STATUS_SUSPEND &&
          consoleEmergWriteAllowed offered cfgOff width) = true
      · simp only [hAllow, ↓reduceIte] at hWrite
        cases hWrite
        exact ⟨inv_of_console_ids hInv rfl rfl, fun hF => hF, fun _ h => by cases h⟩
      · simp only [hAllow, Bool.false_eq_true, ↓reduceIte] at hWrite; cases hWrite
    · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hWrite
      by_cases hLt : cfgOff < consoleConfigLayout.offsetOf .emergWr (by decide) <;> simp [hLt] at hWrite
  start_iff := fun _ _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  refines := fun cfg s r hCfg _ => console_refines cfg hCfg.2 s r
  preserves := fun cfg s r out _ hInv hAllowed => console_preserves_all cfg s r out hInv hAllowed
  oob_queue_faults := fun _ _ _ _ _ _ hMax => by cases hMax
  ready_start := fun _ _ _ _ _ _ _ => trivial
  noFault := fun _ s r w _ _ _ hv hr hf => console_noFault s r w hv hr hf.2
  witnesses := by
    intro cfg hServ
    refine ⟨⟨.rx⟩, ?_, console_faultWitness cfg hServ⟩
    intro op
    cases op with
    | rx => exact (console_dataSuccess cfg hServ.2).1
    | tx => exact (console_dataSuccess cfg hServ.2).2
    | controlTx e => exact (console_controlSuccess cfg hServ.2 e hServ.1).1
    | controlRx e => exact (console_controlSuccess cfg hServ.2 e hServ.1).2
  transport_inhabited := by
    refine ⟨⟨{}, mkConsolePciConfig { ranges := [⟨0x1000, 0x1000⟩] } 16,
             ⟨⟨by decide, by decide⟩, rfl⟩, by decide⟩,
            ⟨{}, mkConsoleMmioConfig { ranges := [⟨0x1000, 0x1000⟩] } 16,
             ⟨⟨by decide, by decide⟩, rfl⟩, by decide⟩⟩

/-! ## 8. Scoped Machine-Level `emerg_wr` Conformance Proofs (§5.3.5.1) -/

@[oasis_helper] theorem consoleForallSteps_of_inv {State Action Result : Type}
    (step : State → Action → State × Result)
    (Inv : State → Prop)
    (P : State → Action → State → Result → Prop)
    (hInvStep : ∀ s a, Inv s → Inv (step s a).1)
    (hStep : ∀ s a, Inv s → let (s', r) := step s a; P s a s' r) :
    ∀ s₀ acts, Inv s₀ → consoleForallSteps step P s₀ acts := by
  intro s₀ acts hInv
  induction acts generalizing s₀ with
  | nil => trivial
  | cons a rest ih => exact ⟨hStep s₀ a hInv, ih (step s₀ a).1 (hInvStep s₀ a hInv)⟩

private theorem emerg_allowed_fields {offered offset width : Nat}
    (hAllow : consoleEmergWriteAllowed offered offset width = true) :
    hasFeatureBit offered VIRTIO_CONSOLE_F_EMERG_WRITE = true ∧
    offset = consoleConfigLayout.offsetOf .emergWr (by decide) ∧
    width = 4 := by
  unfold consoleEmergWriteAllowed at hAllow
  simp only [Bool.and_eq_true, beq_iff_eq] at hAllow
  exact ⟨hAllow.1.1, hAllow.1.2, hAllow.2⟩

private theorem consolePci_emergWrite_step
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (act : PciDeviceAction)
    (hI : ConsolePciInv conCfg pciCfg ds) :
    let (ds', res) := stepConsolePci conCfg pciCfg pol ds act
    ConsolePciEmergWrite.StepMust pciCfg ds act ds' res ∧
    ConsolePciEmergWrite.StepShould pciCfg ds act ds' res := by
  cases act with
  | queue _ => simp [ConsolePciEmergWrite.StepMust, ConsolePciEmergWrite.StepShould, pciEmergWriteVal?]
  | transport tAct _ =>
    rcases tAct with op | op <;> cases op
    case driver.writeDeviceConfig offset width val =>
      rename_i memAvailIdx
      unfold ConsolePciEmergWrite.StepMust ConsolePciEmergWrite.StepShould pciEmergWriteVal?
      by_cases hApp :
          (!statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
            decide (CONSOLE_CONFIG_SPACE_SIZE ≤ pciCfg.configSpaceSize) &&
            consoleEmergWriteAllowed pciCfg.offeredFeatures offset width) = true
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hApp
        rcases hApp with ⟨⟨hNoSusp, hCfgLen⟩, hAllow⟩
        obtain ⟨hFeat, hOff, hW⟩ := emerg_allowed_fields hAllow
        subst hOff
        have hRes := (T_console_pci_config_ro_emerg_and_reset conCfg pciCfg pol ds).1
          width val hFeat hNoSusp hI.2.2.1 hW
        have hIgn : stepConsolePci conCfg pciCfg pol ds
            (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) width val)) memAvailIdx) =
            stepConsolePci conCfg pciCfg pol ds
            (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) width val))) := rfl
        rw [hIgn]
        simp only [hNoSusp, hCfgLen, hAllow, Bool.not_false, Bool.and_self, decide_true, ↓reduceIte]
        cases hS : stepConsolePci conCfg pciCfg pol ds
            (.transport (.driver (.writeDeviceConfig (consoleConfigLayout.offsetOf .emergWr (by decide)) width val))) with
        | mk ds' res =>
          rw [hS] at hRes; dsimp only at hRes
          rw [hRes.1, hRes.2.1]
          exact ⟨rfl, rfl⟩
      · simp [hApp]
    all_goals simp [ConsolePciEmergWrite.StepMust, ConsolePciEmergWrite.StepShould, pciEmergWriteVal?]

private theorem consoleMmio_emergWrite_step
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (act : MmioDeviceAction)
    (hI : ConsoleMmioInv conCfg mmioCfg ds) :
    let (ds', res) := stepConsoleMmio conCfg mmioCfg pol ds act
    ConsoleMmioEmergWrite.StepMust mmioCfg ds act ds' res ∧
    ConsoleMmioEmergWrite.StepShould mmioCfg ds act ds' res := by
  cases act with
  | queue _ => simp [ConsoleMmioEmergWrite.StepMust, ConsoleMmioEmergWrite.StepShould, mmioEmergWriteVal?]
  | transport tAct _ =>
    rcases tAct with op | op <;> cases op
    case driver.writeReg offset width val =>
      rename_i memAvailIdx
      unfold ConsoleMmioEmergWrite.StepMust ConsoleMmioEmergWrite.StepShould mmioEmergWriteVal?
      by_cases hSkip : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER || offset < mmioRegisterLayout.size) = true
      · simp [hSkip]
      · simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hSkip
        rcases hSkip with ⟨hNotPh, hGe⟩
        have hDev : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := fun h => hNotPh (beq_iff_eq.mpr h)
        have hNotPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false :=
          Bool.eq_false_iff.mpr hNotPh
        by_cases hApp :
            (!statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
              decide (CONSOLE_CONFIG_SPACE_SIZE ≤ mmioCfg.configSpaceSize) &&
              consoleEmergWriteAllowed mmioCfg.offeredFeatures (offset - mmioRegisterLayout.size) width) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hApp
          rcases hApp with ⟨⟨hNoSusp, hCfgLen⟩, hAllow⟩
          obtain ⟨hFeat, hOff, hW⟩ := emerg_allowed_fields hAllow
          have hOffEq : offset = mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide) := by omega
          have hRes := (T_console_mmio_config_ro_emerg_and_reset conCfg mmioCfg pol ds hDev).1
            width val hFeat hNoSusp hI.2.2.1 hW
          have hIgn : stepConsoleMmio conCfg mmioCfg pol ds
              (.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) width val)) memAvailIdx) =
              stepConsoleMmio conCfg mmioCfg pol ds
              (.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) width val))) := rfl
          rw [hOffEq, hIgn]
          simp only [hNotPhF, Nat.not_lt.mpr (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            hNoSusp, hCfgLen, hOff ▸ hAllow, Bool.not_false, Bool.false_or, Bool.and_self,
            Bool.false_eq_true, decide_true, decide_false, ↓reduceIte]
          cases hS : stepConsoleMmio conCfg mmioCfg pol ds
              (.transport (.driver (.writeReg (mmioRegisterLayout.size + consoleConfigLayout.offsetOf .emergWr (by decide)) width val))) with
          | mk ds' res =>
            rw [hS] at hRes; dsimp only at hRes
            rw [hRes.1, hRes.2.1]
            exact ⟨rfl, rfl⟩
        · simp [hNotPhF, hApp]
    all_goals simp [ConsoleMmioEmergWrite.StepMust, ConsoleMmioEmergWrite.StepShould, mmioEmergWriteVal?]

private theorem pciCfgValid_of_consolePciConfigValid {conCfg : ConsoleConfig} {pciCfg : PciDeviceConfig}
    (h : consolePciConfigValid conCfg pciCfg = true) :
    consoleProfile.pciConfigValid pciCfg = true := by
  unfold consolePciConfigValid at h; simp only [Bool.and_eq_true] at h; exact h.1.2

private theorem mmioCfgValid_of_consoleMmioConfigValid {conCfg : ConsoleConfig} {mmioCfg : MmioDeviceConfig}
    (h : consoleMmioConfigValid conCfg mmioCfg = true) :
    consoleProfile.mmioConfigValid mmioCfg = true := by
  unfold consoleMmioConfigValid at h; simp only [Bool.and_eq_true] at h; exact h.1.2

/-- **§5.3.5.1 Reference PCI Console `emerg_wr` Mandatory Conformance**. -/
@[oasis "console.emerg.allow_unconfigured_write" refinement]
theorem T_console_pci_emergWrite_must_conformance
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hValid : consolePciConfigValid conCfg pciCfg = true) :
    ConsolePciEmergWrite.MustConformance pciCfg
      (stepConsolePci conCfg pciCfg pol) (initConsolePciState conCfg pciCfg mem) := fun acts =>
  consoleForallSteps_of_inv _ (ConsolePciInv conCfg pciCfg) _
    (fun _ a hI => stepConsolePci_preserves_consoleInv conCfg pciCfg pol hI a)
    (fun ds a hI => (consolePci_emergWrite_step conCfg pciCfg pol ds a hI).1)
    _ acts (initConsolePciState_consoleInv conCfg pciCfg mem (pciCfgValid_of_consolePciConfigValid hValid))

/-- **§5.3.5.1 Reference PCI Console `emerg_wr` Recommended Behavior**
    (`emergLog` is a model output log, not proof of external delivery). -/
@[oasis "console.emerg.transmit_lower_byte" refinement]
theorem T_console_pci_emergWrite_should_conformance
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hValid : consolePciConfigValid conCfg pciCfg = true) :
    ConsolePciEmergWrite.ShouldConformance pciCfg
      (stepConsolePci conCfg pciCfg pol) (initConsolePciState conCfg pciCfg mem) := fun acts =>
  consoleForallSteps_of_inv _ (ConsolePciInv conCfg pciCfg) _
    (fun _ a hI => stepConsolePci_preserves_consoleInv conCfg pciCfg pol hI a)
    (fun ds a hI => (consolePci_emergWrite_step conCfg pciCfg pol ds a hI).2)
    _ acts (initConsolePciState_consoleInv conCfg pciCfg mem (pciCfgValid_of_consolePciConfigValid hValid))

/-- **§5.3.5.1 Reference PCI Console `emerg_wr` Strict Conformance**. -/
@[oasis_helper] theorem T_console_pci_emergWrite_strict_conformance
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hValid : consolePciConfigValid conCfg pciCfg = true) :
    ConsolePciEmergWrite.StrictConformance pciCfg
      (stepConsolePci conCfg pciCfg pol) (initConsolePciState conCfg pciCfg mem) :=
  ⟨T_console_pci_emergWrite_must_conformance conCfg pciCfg pol mem hValid,
   T_console_pci_emergWrite_should_conformance conCfg pciCfg pol mem hValid⟩

/-- **§5.3.5.1 Reference MMIO Console `emerg_wr` Mandatory Conformance**. -/
@[oasis "console.emerg.allow_unconfigured_write" refinement]
theorem T_console_mmio_emergWrite_must_conformance
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hValid : consoleMmioConfigValid conCfg mmioCfg = true) :
    ConsoleMmioEmergWrite.MustConformance mmioCfg
      (stepConsoleMmio conCfg mmioCfg pol) (initConsoleMmioState conCfg mmioCfg mem) := fun acts =>
  consoleForallSteps_of_inv _ (ConsoleMmioInv conCfg mmioCfg) _
    (fun _ a hI => stepConsoleMmio_preserves_consoleInv conCfg mmioCfg pol hI a)
    (fun ds a hI => (consoleMmio_emergWrite_step conCfg mmioCfg pol ds a hI).1)
    _ acts (initConsoleMmioState_consoleInv conCfg mmioCfg mem (mmioCfgValid_of_consoleMmioConfigValid hValid))

/-- **§5.3.5.1 Reference MMIO Console `emerg_wr` Recommended Behavior**
    (`emergLog` is a model output log, not proof of external delivery). -/
@[oasis "console.emerg.transmit_lower_byte" refinement]
theorem T_console_mmio_emergWrite_should_conformance
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hValid : consoleMmioConfigValid conCfg mmioCfg = true) :
    ConsoleMmioEmergWrite.ShouldConformance mmioCfg
      (stepConsoleMmio conCfg mmioCfg pol) (initConsoleMmioState conCfg mmioCfg mem) := fun acts =>
  consoleForallSteps_of_inv _ (ConsoleMmioInv conCfg mmioCfg) _
    (fun _ a hI => stepConsoleMmio_preserves_consoleInv conCfg mmioCfg pol hI a)
    (fun ds a hI => (consoleMmio_emergWrite_step conCfg mmioCfg pol ds a hI).2)
    _ acts (initConsoleMmioState_consoleInv conCfg mmioCfg mem (mmioCfgValid_of_consoleMmioConfigValid hValid))

/-- **§5.3.5.1 Reference MMIO Console `emerg_wr` Strict Conformance**. -/
@[oasis_helper] theorem T_console_mmio_emergWrite_strict_conformance
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy) (mem : ByteMem)
    (hValid : consoleMmioConfigValid conCfg mmioCfg = true) :
    ConsoleMmioEmergWrite.StrictConformance mmioCfg
      (stepConsoleMmio conCfg mmioCfg pol) (initConsoleMmioState conCfg mmioCfg mem) :=
  ⟨T_console_mmio_emergWrite_must_conformance conCfg mmioCfg pol mem hValid,
   T_console_mmio_emergWrite_should_conformance conCfg mmioCfg pol mem hValid⟩

/-! ## OASIS §5.3 Bridged Proof Traceability Bindings -/

attribute [oasis "console.emerg.allow_unconfigured_write" obligation] T_console_pci_emergWrite_must_conformance
attribute [oasis "console.emerg.allow_unconfigured_write" obligation] T_console_mmio_emergWrite_must_conformance
attribute [oasis "console.emerg.transmit_lower_byte" obligation] T_console_pci_emergWrite_should_conformance
attribute [oasis "console.emerg.transmit_lower_byte" obligation] T_console_mmio_emergWrite_should_conformance


end LeanVirtio.Device
