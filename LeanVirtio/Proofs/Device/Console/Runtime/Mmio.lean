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
# Transport-Bridged §5.3 Console Device MMIO Proofs (§4.2, §5.3)
-/

module

public import LeanVirtio.Proofs.Device.Console.Runtime.Common
public import LeanVirtio.Proofs.Device.Runtime.Mmio
import LeanVirtio.Proofs.Device.Framework
import LeanVirtio.Proofs.Lifecycle
import LeanVirtio.Proofs.Transport.Mmio.Inv
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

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

private theorem initMmioDeviceState_configBytes_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (mem : ByteMem) :
    (initMmioDeviceState proto cfg mem).bridged.transport.configSpace.deviceConfig =
      proto.initConfigBytes cfg.configSpaceSize := by
  unfold initMmioDeviceState
  dsimp only
  split
  · rename_i hEq; exact (eq_of_beq hEq).symm
  · rfl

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

/-- Every bridged MMIO Console step confines all guest memory writes strictly to configured `mmioCfg.ram`. -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_mmio_step_writes_confined_to_ram
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (act : MmioDeviceAction)
    (hInv : MmioDeviceInv consoleProfile mmioCfg ds) :
    ∀ a, ¬ mmioCfg.ram.ContainsAddr a →
      (stepConsoleMmio conCfg mmioCfg pol ds act).1.mem a = ds.mem a :=
  T_mmioDevice_step_writes_confined_to_ram consoleProfile (consoleProtocol conCfg) mmioCfg pol ds act hInv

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

private theorem mmioCfgValid_of_consoleMmioConfigValid {conCfg : ConsoleConfig} {mmioCfg : MmioDeviceConfig}
    (h : consoleMmioConfigValid conCfg mmioCfg = true) :
    consoleProfile.mmioConfigValid mmioCfg = true := by
  unfold consoleMmioConfigValid at h; simp only [Bool.and_eq_true] at h; exact h.1.1.2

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

/-! ## OASIS §5.3 MMIO Traceability Bindings -/

attribute [oasis "console.emerg.allow_unconfigured_write" obligation] T_console_mmio_emergWrite_must_conformance
attribute [oasis "console.emerg.transmit_lower_byte" obligation] T_console_mmio_emergWrite_should_conformance

end LeanVirtio.Device
