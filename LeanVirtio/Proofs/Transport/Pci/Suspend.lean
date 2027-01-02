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
# VirtIO 1.4 PCI Device Suspend & Resume Consequence Theorems (§3.4, §4.1)
-/

module

public import LeanVirtio.Proofs.Transport.Pci.Inv
import LeanVirtio.Proofs.Lifecycle
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

/-! ## 7. OASIS VIRTIO 1.4 PCI Device Suspend & Resume Consequence Theorems (§3.4, §4.1) -/

/-- §3.4.1 / §3.4.2: On PCI, whenever `SUSPEND` is set in `device_status`:
    - Driver device-config writes, non-status common-config writes (`DFSELECT`, `GFSELECT`,
      `MSIX_CONFIG`, `Q_SELECT`, `Q_MSIX`, and `Q_RESET`), driver queue notifications, and
      `.completeQueueReset` are all rejected;
    - Device used-buffer notifications (`.deviceSignalUsed`) are rejected whenever NOT in the
      §3.4.2 `.suspending` drain phase (`isDeviceSuspendingDrain = false`, e.g. `STATUS_SUSPENDED`
      or `.resuming`). -/
@[model_check "lifecycle.suspend.device_ignore_config_writes_while_suspended", oasis_helper]
theorem T_pci_suspend_blocks_config_write_and_notify
    (cfg : PciDeviceConfig) (st : PciState)
    (hSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = true)
    (offset width val rawVal queueIdx : Nat) :
    stepPci cfg st (.driver (.writeDeviceConfig offset width val)) = .rejected (.configAccessNotAllowed st.status) st ∧
    stepPci cfg st (.driver (.notifyQueue width rawVal)) = .rejected (.notifyBeforeDriverOk st.status) st ∧
    (isDeviceSuspendingDrain st.status st.suspendTransition = false →
      stepPci cfg st (.device (.signalUsed queueIdx)) = .rejected (.notifyBeforeDriverOk st.status) st) ∧
    stepPci cfg st (.driver (.writeCommonField .deviceFeatureSelect val)) = .rejected (.configAccessNotAllowed st.status) st ∧
    stepPci cfg st (.driver (.writeCommonField .driverFeatureSelect val)) = .rejected (.configAccessNotAllowed st.status) st ∧
    stepPci cfg st (.driver (.writeCommonField .configMsixVector val)) = .rejected (.configAccessNotAllowed st.status) st ∧
    stepPci cfg st (.driver (.writeCommonField .queueSelect val)) = .rejected (.configAccessNotAllowed st.status) st ∧
    stepPci cfg st (.driver (.writeCommonField .queueMsixVector val)) = .rejected (.configAccessNotAllowed st.status) st ∧
    stepPci cfg st (.device (.completeQueueReset queueIdx)) = .rejected (.queueConfigNotAllowed queueIdx st.status) st := by
  have ⟨hNotLive, hNoCfg, _⟩ := T_lifecycle_suspend_blocks_live_and_config_writes hSusp
  have hNoRstSt : canResetQueueStatus st.status = false := by
    simp [canResetQueueStatus, hSusp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stepPci, hNoCfg]
  · simp [stepPci, hNotLive]
  · intro hNotDrain; simp [stepPci, hNotLive, hNotDrain]
  · simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hSusp]
  · simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hSusp]
  · simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hSusp]
  · simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hSusp]
  · simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hSusp]
  · simp [stepPci, hNoRstSt]

/-- **PCI `SUSPEND` Blocks Driver Device-Config Writes (§3.4.1)**: -/
theorem T_pci_suspend_blocks_config_write
    (cfg : PciDeviceConfig) (st : PciState)
    (hSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = true)
    (offset width val : Nat) :
    ∃ err, stepPci cfg st (.driver (.writeDeviceConfig offset width val)) = .rejected err st :=
  ⟨.configAccessNotAllowed st.status,
    (T_pci_suspend_blocks_config_write_and_notify cfg st hSusp offset width val 0 0).1⟩

/-- **PCI Device Ignores Device-Config Writes While Suspended (§3.4.2, SHOULD)**: -/
theorem T_pci_suspended_ignores_config_write
    (cfg : PciDeviceConfig) (st : PciState)
    (hSusp : st.status = STATUS_SUSPENDED)
    (offset width val : Nat) :
    ∃ err, stepPci cfg st (.driver (.writeDeviceConfig offset width val)) = .rejected err st :=
  T_pci_suspend_blocks_config_write cfg st (by rw [hSusp]; decide) offset width val

/-- **PCI `SUSPEND` Blocks Driver Queue Notifications (§3.4.1)**: -/
theorem T_pci_suspend_blocks_queue_notify
    (cfg : PciDeviceConfig) (st : PciState)
    (hSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = true)
    (width rawVal : Nat) :
    ∃ err, stepPci cfg st (.driver (.notifyQueue width rawVal)) = .rejected err st :=
  ⟨.notifyBeforeDriverOk st.status,
    (T_pci_suspend_blocks_config_write_and_notify cfg st hSusp 0 width 0 rawVal 0).2.1⟩

/-- **PCI Suspended Device Does Not Send Used-Buffer Notifications (§3.4.2)**: -/
theorem T_pci_suspend_blocks_device_signal_used
    (cfg : PciDeviceConfig) (st : PciState)
    (hSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = true)
    (hNotDrain : isDeviceSuspendingDrain st.status st.suspendTransition = false)
    (queueIdx : Nat) :
    ∃ err, stepPci cfg st (.device (.signalUsed queueIdx)) = .rejected err st :=
  ⟨.notifyBeforeDriverOk st.status,
    (T_pci_suspend_blocks_config_write_and_notify cfg st hSusp 0 0 0 0 queueIdx).2.2.1 hNotDrain⟩

/-- §3.4.2 (`AMB-22`): On PCI, a `deviceUpdateConfig` while suspended (`STATUS_SUSPENDED`)
    does NOT expose config-space modifications (`configSpace` stays frozen) and does NOT deliver
    a config-change interrupt immediately (preserving `isrStatus` and `msixDelivered`), stages
    `pendingConfigSpace = some cs'` with `deferredConfigChange = true`, and atomically exposes
    `cs'` and delivers the config-change interrupt upon resume. -/
@[oasis_helper] theorem T_pci_suspend_defers_config_irq_until_resume
    (cfg : PciDeviceConfig) (st : PciState) {offset : Nat} {newBytes : List UInt8} {cs' : ConfigSpaceState .pci}
    (hSusp : st.status = STATUS_SUSPENDED)
    (hSuspNeg : st.negotiated VIRTIO_F_SUSPEND = true)
    (hUpd : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes = some cs') :
    let o1 := stepPci cfg st (.device (.updateConfig offset newBytes))
    let o2 := stepPci cfg o1.state (.driver (.writeCommonField .deviceStatus STATUS_SUSPENDING.toNat))
    let o3 := stepPci cfg o2.state (.device (.completeResume true))
    o1.state.configSpace = st.configSpace ∧
    o1.state.pendingConfigSpace = some cs' ∧
    o1.state.isrStatus = st.isrStatus ∧
    o1.state.msixDelivered = st.msixDelivered ∧
    o1.state.deferredConfigChange = true ∧
    o3 = .ok (deliverPciConfigIrq cfg { o2.state with
      status := STATUS_INIT_DRIVER_OK
      configSpace := cs'
      suspendTransition := .none
      deferredConfigChange := false
      pendingConfigSpace := none }) ∧
    o3.state.status = STATUS_INIT_DRIVER_OK ∧
    o3.state.configSpace = cs' ∧
    o3.state.deferredConfigChange = false ∧
    o3.state.pendingConfigSpace = none := by
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  unfold PciState.negotiated at hSuspNeg
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  have hCore : ∀ (s : PciState),
      (deliverPciConfigIrq cfg s).status = s.status ∧
      (deliverPciConfigIrq cfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq cfg s).deferredConfigChange = s.deferredConfigChange ∧
      (deliverPciConfigIrq cfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
  simp only [stepPci, stepPciWriteCommon, pciCommonRegisterABI, PciStepOutcome.state,
    hSusp, hDef, hUpd, PciState.negotiated, hSuspNeg, hValRes, Option.getD_some,
    Bool.true_and, beq_self_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial,
    (hCore _).1, (hCore _).2.1, (hCore _).2.2.1, (hCore _).2.2.2⟩

/-- **PCI Suspended Device Freezes Visible Config Space (§3.4.2, `AMB-22`)**: -/
theorem T_pci_suspend_freezes_config_space
    (cfg : PciDeviceConfig) (st : PciState) {offset : Nat} {newBytes : List UInt8}
    (hSusp : st.status = STATUS_SUSPENDED) :
    (stepPci cfg st (.device (.updateConfig offset newBytes))).state.configSpace = st.configSpace := by
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  cases hUpd : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes <;>
    simp [stepPci, PciStepOutcome.state, hSusp, hDef, hUpd]

/-- **PCI Suspended Device Suppresses Immediate Config-Change Notification (§3.4.2)**: -/
theorem T_pci_suspend_suppresses_config_irq
    (cfg : PciDeviceConfig) (st : PciState) {offset : Nat} {newBytes : List UInt8}
    (hSusp : st.status = STATUS_SUSPENDED) :
    let o1 := stepPci cfg st (.device (.updateConfig offset newBytes))
    o1.state.isrStatus = st.isrStatus ∧ o1.state.msixDelivered = st.msixDelivered := by
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  cases hUpd : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes <;>
    simp [stepPci, PciStepOutcome.state, hSusp, hDef, hUpd]

/-- **PCI Deferred Config-Change Notification Delivered via INT#x on Resume (§3.4.2)**: -/
theorem T_pci_suspend_delivers_config_irq_on_resume_intx
    (cfg : PciDeviceConfig) (st : PciState) {offset : Nat} {newBytes : List UInt8}
    {st1 : PciState}
    (hNoMsix : cfg.msixEnabled = false)
    (hSusp : st.status = STATUS_SUSPENDED)
    (hSuspNeg : st.negotiated VIRTIO_F_SUSPEND = true)
    (hStep1 : stepPci cfg st (.device (.updateConfig offset newBytes)) = .ok st1) :
    let o1 := stepPci cfg st (.device (.updateConfig offset newBytes))
    let o2 := stepPci cfg o1.state (.driver (.writeCommonField .deviceStatus STATUS_SUSPENDING.toNat))
    let o3 := stepPci cfg o2.state (.device (.completeResume true))
    o3.state.isrStatus = (st.isrStatus ||| PCI_ISR_CONFIG) := by
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  simp only [stepPci, hSusp, hDef, ↓reduceIte] at hStep1
  cases hUpd : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
  | none => simp [hUpd] at hStep1
  | some cs' =>
    have h := (T_pci_suspend_defers_config_irq_until_resume cfg st hSusp hSuspNeg hUpd).2.2.2.2.2.1
    dsimp only
    rw [h]
    unfold PciState.negotiated at hSuspNeg
    have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
        .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
    simp [deliverPciConfigIrq, stepPci, stepPciWriteCommon, pciCommonRegisterABI, PciStepOutcome.state,
      hNoMsix, hSusp, hDef, hUpd, PciState.negotiated, hSuspNeg, hValRes]

/-- **PCI Deferred Config-Change Notification Delivered via MSI-X on Resume (§3.4.2)**: -/
theorem T_pci_suspend_delivers_config_irq_on_resume_msix
    (cfg : PciDeviceConfig) (st : PciState) {offset : Nat} {newBytes : List UInt8}
    {st1 : PciState}
    (hMsix : cfg.msixEnabled = true)
    (hVec : st.configMsixVector ≠ VIRTIO_MSI_NO_VECTOR)
    (hSusp : st.status = STATUS_SUSPENDED)
    (hSuspNeg : st.negotiated VIRTIO_F_SUSPEND = true)
    (hStep1 : stepPci cfg st (.device (.updateConfig offset newBytes)) = .ok st1) :
    let o1 := stepPci cfg st (.device (.updateConfig offset newBytes))
    let o2 := stepPci cfg o1.state (.driver (.writeCommonField .deviceStatus STATUS_SUSPENDING.toNat))
    let o3 := stepPci cfg o2.state (.device (.completeResume true))
    o3.state.msixDelivered = st.msixDelivered ++ [st.configMsixVector] := by
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  simp only [stepPci, hSusp, hDef, ↓reduceIte] at hStep1
  cases hUpd : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
  | none => simp [hUpd] at hStep1
  | some cs' =>
    have h := (T_pci_suspend_defers_config_irq_until_resume cfg st hSusp hSuspNeg hUpd).2.2.2.2.2.1
    dsimp only
    rw [h]
    unfold PciState.negotiated at hSuspNeg
    have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
        .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
    simp [deliverPciConfigIrq, stepPci, stepPciWriteCommon, pciCommonRegisterABI, PciStepOutcome.state,
      hMsix, bne_iff_ne.mpr hVec, hSusp, hDef, hUpd, PciState.negotiated, hSuspNeg, hValRes]

/-- §3.4.2: On PCI, a `deviceUpdateConfig` during the `.suspending` drain phase
    (`STATUS_SUSPENDING`, `suspendTransition = .suspending`) keeps driver-visible `configSpace`
    frozen, stages `pendingConfigSpace = some cs'` with `deferredConfigChange = true`,
    survives `deviceCompleteSuspend true`, and exposes `cs'` + delivers the config-change
    interrupt on resume. -/
@[oasis_helper] theorem T_pci_suspending_defers_config_irq_until_resume
    (cfg : PciDeviceConfig) (st : PciState) {offset : Nat} {newBytes : List UInt8} {cs' : ConfigSpaceState .pci}
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending)
    (hSuspNeg : st.negotiated VIRTIO_F_SUSPEND = true)
    (hUpd : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes = some cs') :
    let o1 := stepPci cfg st (.device (.updateConfig offset newBytes))
    let o2 := stepPci cfg o1.state (.device (.completeSuspend true))
    let o3 := stepPci cfg o2.state (.driver (.writeCommonField .deviceStatus STATUS_SUSPENDING.toNat))
    let o4 := stepPci cfg o3.state (.device (.completeResume true))
    o1.state.configSpace = st.configSpace ∧
    o1.state.pendingConfigSpace = some cs' ∧
    o1.state.isrStatus = st.isrStatus ∧
    o1.state.msixDelivered = st.msixDelivered ∧
    o1.state.deferredConfigChange = true ∧
    o2.state.status = STATUS_SUSPENDED ∧
    o2.state.configSpace = st.configSpace ∧
    o2.state.deferredConfigChange = true ∧
    o4 = .ok (deliverPciConfigIrq cfg { o3.state with
      status := STATUS_INIT_DRIVER_OK
      configSpace := cs'
      suspendTransition := .none
      deferredConfigChange := false
      pendingConfigSpace := none }) ∧
    o4.state.status = STATUS_INIT_DRIVER_OK ∧
    o4.state.configSpace = cs' ∧
    o4.state.deferredConfigChange = false ∧
    o4.state.pendingConfigSpace = none := by
  have hDef : isDeviceConfigChangeDeferred STATUS_SUSPENDING .suspending = true := by decide
  unfold PciState.negotiated at hSuspNeg
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  have hCore : ∀ (s : PciState),
      (deliverPciConfigIrq cfg s).status = s.status ∧
      (deliverPciConfigIrq cfg s).configSpace = s.configSpace ∧
      (deliverPciConfigIrq cfg s).deferredConfigChange = s.deferredConfigChange ∧
      (deliverPciConfigIrq cfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
  simp only [stepPci, stepPciWriteCommon, pciCommonRegisterABI, PciStepOutcome.state,
    hStatus, hTrans, hDef, hUpd, PciState.negotiated, hSuspNeg, hValRes, Option.getD_some,
    Bool.true_and, beq_self_eq_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
    (hCore _).1, (hCore _).2.1, (hCore _).2.2.1, (hCore _).2.2.2⟩

/-- §3.4.2: PCI suspend/resume completion either transitions cleanly (`STATUS_SUSPENDED` /
    `STATUS_INIT_DRIVER_OK`) or sets `DEVICE_NEEDS_RESET` (clearing `suspendTransition`,
    `deferredConfigChange`, and `pendingConfigSpace` and delivering config IRQ) on failure,
    and rejects completion for ANY `ok : Bool` whenever the corresponding transition or
    `STATUS_SUSPENDING` is not active. -/
@[model_check "lifecycle.suspend.device_completion_or_needs_reset",
  model_check "lifecycle.suspend.driver_preconditions_and_handshake", oasis_helper]
theorem T_pci_suspend_resume_completion_or_needs_reset
    (cfg : PciDeviceConfig) (st : PciState) :
    (st.status = STATUS_SUSPENDING → st.suspendTransition = .suspending →
      (stepPci cfg st (.device (.completeSuspend true))).state.status = STATUS_SUSPENDED ∧
      (stepPci cfg st (.device (.completeSuspend true))).state.suspendTransition = .none ∧
      stepPci cfg st (.device (.completeSuspend false)) =
        .ok (deliverPciConfigIrq cfg { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }) ∧
      statusHasBit (stepPci cfg st (.device (.completeSuspend false))).state.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      (stepPci cfg st (.device (.completeSuspend false))).state.suspendTransition = .none ∧
      (stepPci cfg st (.device (.completeSuspend false))).state.deferredConfigChange = false ∧
      (stepPci cfg st (.device (.completeSuspend false))).state.pendingConfigSpace = none) ∧
    (st.status = STATUS_SUSPENDING → st.suspendTransition = .resuming →
      (stepPci cfg st (.device (.completeResume true))).state.status = STATUS_INIT_DRIVER_OK ∧
      (stepPci cfg st (.device (.completeResume true))).state.suspendTransition = .none ∧
      stepPci cfg st (.device (.completeResume false)) =
        .ok (deliverPciConfigIrq cfg { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }) ∧
      statusHasBit (stepPci cfg st (.device (.completeResume false))).state.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      (stepPci cfg st (.device (.completeResume false))).state.suspendTransition = .none ∧
      (stepPci cfg st (.device (.completeResume false))).state.deferredConfigChange = false ∧
      (stepPci cfg st (.device (.completeResume false))).state.pendingConfigSpace = none) ∧
    (∀ ok : Bool, (st.suspendTransition ≠ .suspending ∨ st.status ≠ STATUS_SUSPENDING) →
      stepPci cfg st (.device (.completeSuspend ok)) =
        .rejected (.suspendTransitionNotPending st.status) st) ∧
    (∀ ok : Bool, (st.suspendTransition ≠ .resuming ∨ st.status ≠ STATUS_SUSPENDING) →
      stepPci cfg st (.device (.completeResume ok)) =
        .rejected (.suspendTransitionNotPending st.status) st) := by
  have hCoreStatus : ∀ (s : PciState),
      (deliverPciConfigIrq cfg s).status = s.status ∧
      (deliverPciConfigIrq cfg s).suspendTransition = s.suspendTransition ∧
      (deliverPciConfigIrq cfg s).deferredConfigChange = s.deferredConfigChange ∧
      (deliverPciConfigIrq cfg s).pendingConfigSpace = s.pendingConfigSpace := by
    intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
  have hNR : statusHasBit (STATUS_SUSPENDING ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET)
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hSt hTr
    simp only [stepPci, PciStepOutcome.state, hSt, hTr, beq_self_eq_true, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨trivial, trivial, trivial, by rw [(hCoreStatus _).1]; exact hNR,
      (hCoreStatus _).2.1, (hCoreStatus _).2.2.1, (hCoreStatus _).2.2.2⟩
  · intro hSt hTr
    simp only [stepPci, PciStepOutcome.state, hSt, hTr, beq_self_eq_true, Bool.and_self,
      Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, trivial, by rw [(hCoreStatus _).1]; exact hNR,
      (hCoreStatus _).2.1, (hCoreStatus _).2.2.1, (hCoreStatus _).2.2.2⟩
    · cases st.deferredConfigChange <;> simp [hCoreStatus]
    · cases st.deferredConfigChange <;> simp [hCoreStatus]
  · intro ok hNot
    rcases hNot with hNe | hStNe
    · have hNeB : (st.suspendTransition == .suspending) = false := beq_false_of_ne hNe
      simp [stepPci, hNeB]
    · have hStB : (st.status == STATUS_SUSPENDING) = false := beq_false_of_ne hStNe
      simp [stepPci, hStB]
  · intro ok hNot
    rcases hNot with hNe | hStNe
    · have hNeB : (st.suspendTransition == .resuming) = false := beq_false_of_ne hNe
      simp [stepPci, hNeB]
    · have hStB : (st.status == STATUS_SUSPENDING) = false := beq_false_of_ne hStNe
      simp [stepPci, hStB]

/-- **PCI Successful Suspend Completion (§3.4.2)**: -/
theorem T_pci_suspend_complete_sets_suspended
    (cfg : PciDeviceConfig) (st : PciState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending) :
    (stepPci cfg st (.device (.completeSuspend true))).state.status = STATUS_SUSPENDED :=
  ((T_pci_suspend_resume_completion_or_needs_reset cfg st).1 hStatus hTrans).1

/-- **PCI Failed Suspend Sets `DEVICE_NEEDS_RESET` (§3.4.2)**: -/
theorem T_pci_suspend_failure_sets_needs_reset
    (cfg : PciDeviceConfig) (st : PciState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending) :
    statusHasBit (stepPci cfg st (.device (.completeSuspend false))).state.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true :=
  ((T_pci_suspend_resume_completion_or_needs_reset cfg st).1 hStatus hTrans).2.2.2.1

/-- **PCI Failed Suspend Sends INT#x Config-Change Notification (§2.1.2)**: -/
theorem T_pci_suspend_failure_delivers_config_irq_intx
    (cfg : PciDeviceConfig) (st : PciState)
    (hNoMsix : cfg.msixEnabled = false)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending) :
    (stepPci cfg st (.device (.completeSuspend false))).state.isrStatus =
      (st.isrStatus ||| PCI_ISR_CONFIG) := by
  have h := ((T_pci_suspend_resume_completion_or_needs_reset cfg st).1 hStatus hTrans).2.2.1
  rw [h]
  simp [PciStepOutcome.state, deliverPciConfigIrq, hNoMsix]

/-- **PCI Failed Suspend Sends MSI-X Config-Change Notification (§2.1.2)**: -/
theorem T_pci_suspend_failure_delivers_config_irq_msix
    (cfg : PciDeviceConfig) (st : PciState)
    (hMsix : cfg.msixEnabled = true)
    (hVec : st.configMsixVector ≠ VIRTIO_MSI_NO_VECTOR)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending) :
    (stepPci cfg st (.device (.completeSuspend false))).state.msixDelivered =
      st.msixDelivered ++ [st.configMsixVector] := by
  have h := ((T_pci_suspend_resume_completion_or_needs_reset cfg st).1 hStatus hTrans).2.2.1
  rw [h]
  simp [PciStepOutcome.state, deliverPciConfigIrq, hMsix, bne_iff_ne.mpr hVec]

/-- **PCI Successful Resume Completion (§3.4.2)**: -/
theorem T_pci_resume_complete_sets_driver_ok
    (cfg : PciDeviceConfig) (st : PciState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .resuming) :
    (stepPci cfg st (.device (.completeResume true))).state.status = STATUS_INIT_DRIVER_OK :=
  ((T_pci_suspend_resume_completion_or_needs_reset cfg st).2.1 hStatus hTrans).1

/-- **PCI Failed Resume Sets `DEVICE_NEEDS_RESET` (§3.4.2)**: -/
theorem T_pci_resume_failure_sets_needs_reset
    (cfg : PciDeviceConfig) (st : PciState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .resuming) :
    statusHasBit (stepPci cfg st (.device (.completeResume false))).state.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true :=
  ((T_pci_suspend_resume_completion_or_needs_reset cfg st).2.1 hStatus hTrans).2.2.2.1

/-- **PCI Failed Resume Sends INT#x Config-Change Notification (§2.1.2)**: -/
theorem T_pci_resume_failure_delivers_config_irq_intx
    (cfg : PciDeviceConfig) (st : PciState)
    (hNoMsix : cfg.msixEnabled = false)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .resuming) :
    (stepPci cfg st (.device (.completeResume false))).state.isrStatus =
      (st.isrStatus ||| PCI_ISR_CONFIG) := by
  have h := ((T_pci_suspend_resume_completion_or_needs_reset cfg st).2.1 hStatus hTrans).2.2.1
  rw [h]
  simp [PciStepOutcome.state, deliverPciConfigIrq, hNoMsix]

/-- **PCI Failed Resume Sends MSI-X Config-Change Notification (§2.1.2)**: -/
theorem T_pci_resume_failure_delivers_config_irq_msix
    (cfg : PciDeviceConfig) (st : PciState)
    (hMsix : cfg.msixEnabled = true)
    (hVec : st.configMsixVector ≠ VIRTIO_MSI_NO_VECTOR)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .resuming) :
    (stepPci cfg st (.device (.completeResume false))).state.msixDelivered =
      st.msixDelivered ++ [st.configMsixVector] := by
  have h := ((T_pci_suspend_resume_completion_or_needs_reset cfg st).2.1 hStatus hTrans).2.2.1
  rw [h]
  simp [PciStepOutcome.state, deliverPciConfigIrq, hMsix, bne_iff_ne.mpr hVec]

/-- §2.9 / §4.1.5.2: `stepPci` `.notifyQueue` enforces the access width selected by
    `VIRTIO_F_NOTIFICATION_DATA` (4 bytes when negotiated, 2 bytes otherwise) and
    validates the exact raw notification payload `rawVal` (without masking upper bits)
    via `decodeDriverNotify` on the resolved active queue (with `VIRTIO_F_NOTIF_CONFIG_DATA`
    token matching). -/
@[model_check "pci.notify.notif_config_data_token",
  model_check "pci.notify.width_and_payload_data", oasis_helper]
theorem T_pci_notify_width_and_decode
    (cfg : PciDeviceConfig) (st : PciState) (width rawVal : Nat)
    (hLive : isDeviceLive st.status = true) :
    let expectedWidth := if hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA then 4 else 2
    (width ≠ expectedWidth →
      stepPci cfg st (.driver (.notifyQueue width rawVal)) =
        .rejected (.notifyWidthMismatch width expectedWidth) st) ∧
    (width = expectedWidth → rawVal ≥ U32_MOD →
      stepPci cfg st (.driver (.notifyQueue width rawVal)) =
        .rejected (.notifyInactiveQueue rawVal) st) ∧
    (width = expectedWidth → rawVal < U32_MOD →
      ∀ qIdx q,
        let notifData := hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA
        let notifCfg := hasFeatureBit st.driverFeatures VIRTIO_F_NOTIF_CONFIG_DATA
        let packed := hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED
        let raw32 := BitVec.ofNat 32 rawVal
        let vqId := if notifData then (decodeDriverNotify32 raw32).vqId.toNat else rawVal
        lookupPciNotifyToken? cfg st vqId = some (qIdx, q) →
        q.enabled = true →
        q.resetting = false →
        (stepPci cfg st (.driver (.notifyQueue width rawVal)) = .ok st ↔
          ∃ p, decodeDriverNotify .pci notifData notifCfg packed (BitVec.ofNat 16 qIdx) q.notifConfigData
            width raw32 = .ok p)) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hNe
    have hNeB : (width != (if hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA then 4 else 2)) = true := by
      simp [bne, hNe]
    simp [stepPci, hLive, hNeB]
  · intro hEq hGe
    have hNeB : (width != (if hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA then 4 else 2)) = false := by
      simp [bne, hEq]
    simp [stepPci, hLive, hNeB, hGe]
  · intro hEq hLt qIdx q hLook hEn hRes
    have hNeB : (width != (if hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA then 4 else 2)) = false := by
      simp [bne, hEq]
    have hNotGe : ¬ rawVal ≥ U32_MOD := Nat.not_le_of_lt hLt
    simp only [stepPci, hLive, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNeB, hNotGe, hLook,
      hEn, hRes, Bool.not_false, Bool.and_self]
    cases hDec : decodeDriverNotify .pci
        (hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA)
        (hasFeatureBit st.driverFeatures VIRTIO_F_NOTIF_CONFIG_DATA)
        (hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED)
        (BitVec.ofNat 16 qIdx) q.notifConfigData width (BitVec.ofNat 32 rawVal) with
    | ok p => simp
    | error e => simp

/-- §3.4.2 (`dev-device-suspend#967db59e`): `stepPci` rejects writing `SUSPEND` to `device_status`
    whenever `VIRTIO_F_SUSPEND` is unnegotiated or before `DRIVER_OK` is set. -/
@[model_check "lifecycle.suspend.device_preinit_and_unnegotiated_ignore", oasis_helper]
theorem T_stepPci_suspend_rejected_unnegotiated_or_preinit
    (cfg : PciDeviceConfig) (st : PciState)
    (hCase : (st.status = STATUS_INIT_DRIVER_OK ∧ st.negotiated VIRTIO_F_SUSPEND = false) ∨
      (st.status = 0#8 ∨ st.status = STATUS_INIT_ACK ∨ st.status = STATUS_INIT_DRIVER ∨
        st.status = STATUS_INIT_FEATURES_OK)) :
    ∃ err, stepPci cfg st (.driver (.writeCommonField .deviceStatus (st.status ||| VIRTIO_STATUS_SUSPEND).toNat)) =
      .rejected err st := by
  unfold stepPci stepPciWriteCommon
  simp only [pciCommonRegisterABI]
  rcases hCase with ⟨hDok, hNoF⟩ | hPre
  · have hVal : ∀ b, validateStatusWrite STATUS_INIT_DRIVER_OK
        (STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_SUSPEND).toNat b false =
        .rejected (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING) := fun b => by
      cases b <;> decide
    rw [hDok, hNoF]
    simp only [hVal]
    exact ⟨_, rfl⟩
  · obtain ⟨err, hErr⟩ := T_lifecycle_suspend_ignored_before_driver_ok
      (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
        driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures
          cfg.featureDeps cfg.sriovCap)
      (st.negotiated VIRTIO_F_SUSPEND) hPre
    simp only [hErr]
    exact ⟨.statusError err, rfl⟩

/-- **PCI Rejects `SUSPEND` Before `DRIVER_OK` (§3.4.2)**: -/
theorem T_pci_suspend_rejected_preinit
    (cfg : PciDeviceConfig) (st : PciState)
    (hPre : st.status = 0#8 ∨ st.status = STATUS_INIT_ACK ∨
      st.status = STATUS_INIT_DRIVER ∨ st.status = STATUS_INIT_FEATURES_OK) :
    ∃ err, stepPci cfg st (.driver (.writeCommonField .deviceStatus
      (st.status ||| VIRTIO_STATUS_SUSPEND).toNat)) = .rejected err st :=
  T_stepPci_suspend_rejected_unnegotiated_or_preinit cfg st (Or.inr hPre)


/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" obligation] T_pci_suspend_rejected_preinit
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] T_pci_suspend_blocks_config_write
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] T_pci_suspend_blocks_queue_notify
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] T_pci_suspend_blocks_device_signal_used
attribute [oasis "lifecycle.suspend.device_ignore_config_writes_while_suspended" obligation] T_pci_suspended_ignores_config_write
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] T_pci_suspend_freezes_config_space
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] T_pci_suspend_suppresses_config_irq
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] T_pci_suspend_delivers_config_irq_on_resume_intx
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] T_pci_suspend_delivers_config_irq_on_resume_msix
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" obligation] T_pci_suspend_complete_sets_suspended
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" obligation] T_pci_suspend_failure_sets_needs_reset
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" obligation] T_pci_resume_complete_sets_driver_ok
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" obligation] T_pci_resume_failure_sets_needs_reset
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_pci_suspend_failure_delivers_config_irq_intx
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_pci_suspend_failure_delivers_config_irq_msix
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_pci_resume_failure_delivers_config_irq_intx
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_pci_resume_failure_delivers_config_irq_msix

end LeanVirtio.Transport
