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
# Transport-Bridged §5.3 Console Device PCI Proofs (§4.1, §5.3)
-/

module

public import LeanVirtio.Proofs.Device.Console.Runtime.Common
public import LeanVirtio.Proofs.Device.Runtime.Pci
import LeanVirtio.Proofs.Device.Framework
import LeanVirtio.Proofs.Lifecycle
import LeanVirtio.Proofs.Transport.Pci.Inv
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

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

private theorem initPciDeviceState_configBytes_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (mem : ByteMem) :
    (initPciDeviceState proto cfg mem).bridged.transport.configSpace.deviceConfig =
      proto.initConfigBytes cfg.configSpaceSize := by
  unfold initPciDeviceState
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

/-- Every bridged PCI Console step confines all guest memory writes strictly to configured `pciCfg.ram`. -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_pci_step_writes_confined_to_ram
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (act : PciDeviceAction)
    (hInv : PciDeviceInv consoleProfile pciCfg ds) :
    ∀ a, ¬ pciCfg.ram.ContainsAddr a →
      (stepConsolePci conCfg pciCfg pol ds act).1.mem a = ds.mem a :=
  T_pciDevice_step_writes_confined_to_ram consoleProfile (consoleProtocol conCfg) pciCfg pol ds act hInv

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

private theorem stepPciDeviceQueue_preserves_consoleInv
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : ConsolePciState} (hInv : ConsolePciInv conCfg pciCfg ds) (qAct : DeviceQueueAction) :
    ConsolePciInv conCfg pciCfg (stepPciDeviceQueue (consoleProtocol conCfg) pciCfg pol ds qAct).1 := by
  have hPopS : ∀ s qIdx aIdx aHead dD iD, ConsolePciInv conCfg pciCfg s →
      ConsolePciInv conCfg pciCfg (stepPciDevicePopSplit pciCfg pol s qIdx aIdx aHead dD iD).1 := by
    intro s qIdx aIdx aHead dD iD hS
    unfold stepPciDevicePopSplit
    cases hQs : s.bridged.transport.queues[qIdx]? with
    | none => exact hS
    | some _ =>
      have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx
        (.split (.popAvail aIdx aHead dD iD)) hS.2.2.1 hS.2.2.2.1
      have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))
      have hDI := stepPciDevicePopSplit_preserves_inv consoleProfile pciCfg pol hS.1 qIdx aIdx aHead dD iD
      have hDI' : PciDeviceInv consoleProfile pciCfg
          { s with bridged := (stepPciBridgedQueueOp pciCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))).1 } := by
        simpa [stepPciDevicePopSplit, hQs] using hDI
      exact ⟨hDI', hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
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
    unfold stepPciDevicePopPacked
    cases hQs : s.bridged.transport.queues[qIdx]? with
    | none => exact hS
    | some _ =>
      have hCP := stepPciBridgedQueueOp_preserves_cfgLen_and_pending pciCfg pol s.bridged qIdx
        (.packed (.popAvail dD iD)) hS.2.2.1 hS.2.2.2.1
      have hF := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.popAvail dD iD))
      have hDI := stepPciDevicePopPacked_preserves_inv consoleProfile pciCfg pol hS.1 qIdx dD iD
      have hDI' : PciDeviceInv consoleProfile pciCfg
          { s with bridged := (stepPciBridgedQueueOp pciCfg pol s.bridged qIdx (.packed (.popAvail dD iD))).1 } := by
        simpa [stepPciDevicePopPacked, hQs] using hDI
      exact ⟨hDI', hS.2.1, hCP.1, hCP.2, by simpa [hF.1, hF.2] using hS.2.2.2.2⟩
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
    | none => exact hS.2
    | some q =>
      dsimp only; split
      · exact hS.2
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
    | none => exact hS.2
    | some q =>
      dsimp only; split
      · exact hS.2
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

private theorem pciCfgValid_of_consolePciConfigValid {conCfg : ConsoleConfig} {pciCfg : PciDeviceConfig}
    (h : consolePciConfigValid conCfg pciCfg = true) :
    consoleProfile.pciConfigValid pciCfg = true := by
  unfold consolePciConfigValid at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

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

/-! ## OASIS §5.3 PCI Traceability Bindings -/

attribute [oasis "console.emerg.allow_unconfigured_write" obligation] T_console_pci_emergWrite_must_conformance
attribute [oasis "console.emerg.transmit_lower_byte" obligation] T_console_pci_emergWrite_should_conformance

end LeanVirtio.Device
