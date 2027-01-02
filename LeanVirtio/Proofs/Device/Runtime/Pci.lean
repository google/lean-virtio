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
# Generic Transport-Bridged PCI Device Execution Proofs (§2.1, §2.4, §2.6.1, §4.1, §5)
-/

module

public import LeanVirtio.Proofs.Device.Runtime.Common
public import LeanVirtio.Proofs.Transport.Runtime.Pci
import LeanVirtio.Proofs.Lifecycle
import LeanVirtio.Proofs.Transport.Pci.Inv
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

private theorem stepPci_deviceSignalNeedsReset_inv_and_core
    (cfg : PciDeviceConfig) {st : PciState} (hInv : PciInv cfg st) :
    let st' := (stepPci cfg st (.device .signalNeedsReset)).state
    PciInv cfg st' ∧
    st'.status = (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    st'.queues = st.queues ∧
    st'.adminQueues = st.adminQueues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  have hI' := stepPci_preserves_inv cfg hInv (.device .signalNeedsReset)
  refine ⟨hI', ?_⟩
  simp only [stepPci]
  split
  · unfold deliverPciConfigIrq
    repeat (first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | split)
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `latchPciDeviceFault` preserves `PciBridgedInv` and in-flight RAM coverage while setting
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET` (§2.1.2). -/
@[oasis_helper] theorem latchPciDeviceFault_preserves_inv
    (cfg : PciDeviceConfig) {bs : PciBridgedState} (qIdx : Nat)
    (hInv : PciBridgedInv cfg bs)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    let (bs', _) := latchPciDeviceFault cfg bs qIdx
    PciBridgedInv cfg bs' ∧
    (∀ p ∈ bs'.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
    statusHasBit bs'.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
  rcases hInv with ⟨hTInv, hSound, hComp⟩
  unfold latchPciDeviceFault
  dsimp only
  have hT' : PciInv cfg
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport) ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).queues = bs.transport.queues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).adminQueues = bs.transport.adminQueues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).driverFeatures = bs.transport.driverFeatures ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).featuresLocked = bs.transport.featuresLocked ∧
      statusHasBit
        (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
           (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
    by_cases hNr : statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true
    · simp only [hNr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hTInv, trivial, trivial, trivial, trivial, trivial⟩
    · have hNrF : statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false :=
        Bool.eq_false_iff.mpr hNr
      simp only [hNrF, Bool.not_false, ↓reduceIte]
      have ⟨hI, hS, hQ, hAQ, hF, hL⟩ := stepPci_deviceSignalNeedsReset_inv_and_core cfg hTInv
      refine ⟨hI, hQ, hAQ, hF, hL, ?_⟩
      rw [hS]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [bv8_or_64_and_64]
      decide
  have hLkpEq : ∀ idx, lookupPciQueue? cfg
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport) idx =
      lookupPciQueue? cfg bs.transport idx := by
    intro idx
    unfold lookupPciQueue? pciAdminVqActive PciState.negotiated
    rw [hT'.2.1, hT'.2.2.1, hT'.2.2.2.1, hT'.2.2.2.2.1]
  cases hLook : lookupActiveQueue bs.activeQueues qIdx with
  | none =>
    refine ⟨⟨hT'.1, ?_, ?_⟩, hRam, hT'.2.2.2.2.2⟩
    · intro p hp
      rw [hLkpEq, hT'.2.2.2.1, hT'.2.2.2.2.1]
      exact hSound p hp
    · intro i q hqi hEn
      dsimp only at hqi ⊢
      rw [hLkpEq] at hqi
      rw [hT'.2.2.2.1]
      exact hComp i q hqi hEn
  | some aq =>
    have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
    have hCore := markActiveQueueNeedsReset_core cfg.ram aq
    refine ⟨⟨hT'.1, ?_, ?_⟩, ?_, hT'.2.2.2.2.2⟩
    · intro p hp
      rw [hLkpEq, hT'.2.2.2.1, hT'.2.2.2.2.1]
      rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
      · have ⟨hL, q, hq, hEn, hCfg, hPack, hLay⟩ := hSound (qIdx, aq) hMemAq
        exact ⟨hL, q, hq, hEn, hCore.1.trans hCfg, hCore.2.1.trans hPack, by rw [hCore.1]; exact hLay⟩
      · exact hSound p hOld
    · intro i q hqi hEn
      dsimp only at hqi ⊢
      rw [hLkpEq] at hqi
      rw [hT'.2.2.2.1]
      by_cases hi : i = qIdx
      · subst hi
        have ⟨_, q0, hq0, _, hCfg0, hPack0, _⟩ := hSound (i, aq) hMemAq
        rw [hqi] at hq0; cases hq0
        exact ⟨markActiveQueueNeedsReset aq, lookupActiveQueue_upsert_eq _ _ _,
          hCore.1.trans hCfg0, hCore.2.1.trans hPack0⟩
      · rcases hComp i q hqi hEn with ⟨aqI, hLI, hCI, hPI⟩
        exact ⟨aqI, by rw [lookupActiveQueue_upsert_ne _ _ _ _ hi]; exact hLI, hCI, hPI⟩
    · intro p hp
      rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
      · exact hCore.2.2.2 (hRam (qIdx, aq) hMemAq)
      · exact hRam p hOld

@[oasis_helper] theorem stepPciBridgedQueueOp_preserves_inFlight_ram
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepPciBridgedQueueOp cfg pol bs qIdx op).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepPciBridgedQueueOp
  cases hq : lookupPciQueue? cfg bs.transport qIdx with
  | none =>
    dsimp only; repeat (first | exact hRam | split)
  | some q =>
    dsimp only
    split
    · repeat (first | exact hRam | split)
    · cases hLook : lookupActiveQueue bs.activeQueues qIdx with
      | none => exact hRam
      | some aq =>
        have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact hRam
          | split act =>
            dsimp only
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact stepSplitQueue_preserves_inFlight_ram pol cfg.ram st act (hRam (qIdx, .split st) hMemAq)
            · exact hRam p hOld
        | packed st =>
          cases op with
          | split _ => exact hRam
          | packed act =>
            dsimp only
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact stepPackedQueue_preserves_inFlight_ram pol cfg.ram st act (hRam (qIdx, .packed st) hMemAq)
            · exact hRam p hOld

@[oasis_helper] theorem stepPciBridged_preserves_inFlight_ram
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (act : PciAction) (memAvailIdx : Option (BitVec 16) := none)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepPciBridged cfg pol bs act memAvailIdx).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepPciBridged
  cases hOut : stepPci cfg bs.transport act with
  | readOk _ _ | featuresRejected _ | rejected _ _ => exact hRam
  | ok t' =>
    rcases act with op | op <;> cases op
    case driver.writeCommon offset width val =>
      dsimp only
      split
      · intro p hp; cases hp
      · split
        · cases hq : lookupPciQueue? cfg t' bs.transport.queueSelect.toNat with
          | none => exact hRam
          | some q =>
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
            · exact hRam p hOld
        · exact hRam
    case device.completeQueueReset qIdx =>
      intro p hp
      exact hRam p (mem_eraseActiveQueue hp).2
    case driver.notifyQueue _ rawVal =>
      dsimp only
      cases resolvePciNotifyQueueIdx cfg t' rawVal with
      | none => exact hRam
      | some qIdx =>
        dsimp only
        cases lookupActiveQueue bs.activeQueues qIdx with
        | none => exact hRam
        | some aq =>
          cases aq with
          | split st =>
            exact stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx _ hRam
          | packed st =>
            exact stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx _ hRam
    case driver.readCommon _ _ | driver.readIsr | driver.readDeviceConfig _ _ | driver.writeDeviceConfig _ _ _
      | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeResume _ =>
      exact hRam
    case device.completeSuspend _ =>
      dsimp only; split <;> exact hRam

private theorem deliverPciQueueIrq_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) (qIdx : Nat) :
    (deliverPciQueueIrq cfg st qIdx).featuresLocked = st.featuresLocked ∧
    (deliverPciQueueIrq cfg st qIdx).driverFeatures = st.driverFeatures := by
  unfold deliverPciQueueIrq
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem deliverPciConfigIrq_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) :
    (deliverPciConfigIrq cfg st).featuresLocked = st.featuresLocked ∧
    (deliverPciConfigIrq cfg st).driverFeatures = st.driverFeatures := by
  unfold deliverPciConfigIrq
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem stepPci_deviceSignalNeedsReset_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) :
    (stepPci cfg st (.device .signalNeedsReset)).state.featuresLocked = st.featuresLocked ∧
    (stepPci cfg st (.device .signalNeedsReset)).state.driverFeatures = st.driverFeatures := by
  unfold stepPci
  cases statusHasBit st.status VIRTIO_STATUS_DRIVER_OK with
  | true =>
    simp only [↓reduceIte, PciStepOutcome.state]
    exact deliverPciConfigIrq_features_unchanged cfg _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state, and_self]

/-- `latchPciDeviceFault` leaves `featuresLocked` and `driverFeatures` unmodified (§2.1.2). -/
@[oasis_helper] theorem latchPciDeviceFault_features_unchanged
    (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) :
    (latchPciDeviceFault cfg bs qIdx).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (latchPciDeviceFault cfg bs qIdx).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold latchPciDeviceFault
  dsimp only
  split
  · exact stepPci_deviceSignalNeedsReset_features_unchanged cfg bs.transport
  · exact ⟨rfl, rfl⟩

/-- `stepPciBridgedQueueOp` leaves `featuresLocked` and `driverFeatures` unmodified (§2.2, §4.1). -/
@[oasis_helper] theorem stepPciBridgedQueueOp_features_unchanged
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (qIdx : Nat) (op : BridgedQueueOp) :
    (stepPciBridgedQueueOp cfg pol bs qIdx op).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (stepPciBridgedQueueOp cfg pol bs qIdx op).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold stepPciBridgedQueueOp
  cases lookupPciQueue? cfg bs.transport qIdx with
  | none => dsimp only; repeat (first | exact ⟨rfl, rfl⟩ | split)
  | some q =>
    dsimp only
    split
    · repeat (first | exact ⟨rfl, rfl⟩ | split)
    · cases lookupActiveQueue bs.activeQueues qIdx with
      | none => exact ⟨rfl, rfl⟩
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact ⟨rfl, rfl⟩
          | split act =>
            dsimp only
            cases (stepSplitQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;>
                simp [stepPci_deviceSignalNeedsReset_features_unchanged, deliverPciQueueIrq_features_unchanged])
            | _ =>
              dsimp only; split <;> simp [stepPci_deviceSignalNeedsReset_features_unchanged]
        | packed st =>
          cases op with
          | split _ => exact ⟨rfl, rfl⟩
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;>
                simp [stepPci_deviceSignalNeedsReset_features_unchanged, deliverPciQueueIrq_features_unchanged])
            | _ =>
              dsimp only; split <;> simp [stepPci_deviceSignalNeedsReset_features_unchanged]

private theorem stepPciReadCommon_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) (offset width : Nat) :
    (stepPciReadCommon cfg st offset width).state.featuresLocked = st.featuresLocked ∧
    (stepPciReadCommon cfg st offset width).state.driverFeatures = st.driverFeatures := by
  unfold stepPciReadCommon
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem writePciQueueAddrHalf_features_unchanged
    (cfg : PciDeviceConfig) (st : PciState) (upd : QueueSlotConfig → QueueSlotConfig) :
    (writePciQueueAddrHalf cfg st upd).state.featuresLocked = st.featuresLocked ∧
    (writePciQueueAddrHalf cfg st upd).state.driverFeatures = st.driverFeatures := by
  unfold writePciQueueAddrHalf
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · split
    · exact ⟨rfl, rfl⟩
    · split
      · exact ⟨rfl, rfl⟩
      · exact ⟨updatePciQueue_featuresLocked cfg st st.queueSelect.toNat upd,
               updatePciQueue_driverFeatures cfg st st.queueSelect.toNat upd⟩

private theorem stepPci_preserves_features_locked_prop
    (P : Nat → Prop) (cfg : PciDeviceConfig) (st : PciState) (act : PciAction)
    (hTInv : PciInv cfg st)
    (hPrev : st.featuresLocked = true → P st.driverFeatures)
    (hGuard : ∀ offset width val, act = .driver (.writeCommon offset width val) →
      offset = pciCommonOffset .deviceStatus → width = pciAccessWidth .deviceStatus →
      st.status = STATUS_INIT_DRIVER → val = STATUS_INIT_FEATURES_OK.toNat →
      P st.driverFeatures) :
    (stepPci cfg st act).state.featuresLocked = true →
    P (stepPci cfg st act).state.driverFeatures := by
  rcases act with op | op <;> cases op
  case driver.readCommon offset width =>
    have hEq := stepPciReadCommon_features_unchanged cfg st offset width
    simpa [stepPci, hEq.1, hEq.2] using hPrev
  case driver.readIsr => exact hPrev
  case driver.notifyQueue width rawVal =>
    unfold stepPci; dsimp only
    repeat (first | exact hPrev | split)
  case driver.readDeviceConfig offset width =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases st.configSpace.readLE? offset width <;> exact hPrev
  case driver.writeDeviceConfig offset width val =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases st.configSpace.writeLE? offset width val <;> exact hPrev
  case device.updateConfig offset newBytes =>
    unfold stepPci; dsimp only
    split
    · cases (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
      | none => exact hPrev
      | some _ => exact hPrev
    · cases st.configSpace.deviceUpdate? offset newBytes with
      | none => exact hPrev
      | some cs' =>
        dsimp only; split
        · have hEq := deliverPciConfigIrq_features_unchanged cfg { st with configSpace := cs' }
          simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
        · exact hPrev
  case device.signalUsed qIdx =>
    unfold stepPci; dsimp only; split
    · exact hPrev
    · cases lookupPciQueue? cfg st qIdx with
      | none => exact hPrev
      | some q =>
        dsimp only; split
        · have hEq := deliverPciQueueIrq_features_unchanged cfg st qIdx
          simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
        · exact hPrev
  case device.signalNeedsReset =>
    have hEq := stepPci_deviceSignalNeedsReset_features_unchanged cfg st
    simpa [hEq.1, hEq.2] using hPrev
  case device.completeQueueReset qIdx =>
    unfold stepPci; dsimp only
    split
    · exact hPrev
    · cases lookupPciQueue? cfg st qIdx with
      | none => exact hPrev
      | some _ =>
        dsimp only; split
        · simpa [PciStepOutcome.state, updatePciQueue_featuresLocked,
            updatePciQueue_driverFeatures] using hPrev
        · exact hPrev
  case device.completeSuspend succeeded =>
    unfold stepPci; dsimp only
    split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEq := deliverPciConfigIrq_features_unchanged cfg
          { st with status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET, suspendTransition := .none, deferredConfigChange := false, pendingConfigSpace := none }
        simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
      · simp only [↓reduceIte]; exact hPrev
    · exact hPrev
  case device.completeResume succeeded =>
    unfold stepPci; dsimp only
    split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hEq := deliverPciConfigIrq_features_unchanged cfg
          ({ st with status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET, suspendTransition := .none, deferredConfigChange := false, pendingConfigSpace := none })
        simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
      · simp only [↓reduceIte]
        split
        · have hEq := deliverPciConfigIrq_features_unchanged cfg
            ({ st with status := STATUS_INIT_DRIVER_OK, suspendTransition := .none, deferredConfigChange := false, configSpace := st.pendingConfigSpace.getD st.configSpace, pendingConfigSpace := none })
          simpa [PciStepOutcome.state, hEq.1, hEq.2] using hPrev
        · exact hPrev
    · exact hPrev
  case driver.writeCommon offset width val =>
    simp only [stepPci]
    unfold stepPciWriteCommon
    dsimp only
    split
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · exact hPrev
    · split <;> exact hPrev
    · split <;> exact hPrev
    · cases hCan : (!canWriteDriverFeatures st.status || st.featuresLocked) with
      | true => simp only [↓reduceIte]; exact hPrev
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
        simp only [Bool.or_eq_false_iff] at hCan
        intro hL
        simp [hCan.2] at hL
    · split <;> exact hPrev
    · cases hVal : validateStatusWrite st.status val
          (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
           driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)
          (st.negotiated VIRTIO_F_SUSPEND) with
      | reset =>
        intro hL; simp [PciStepOutcome.state, resetPciState, initPciState] at hL
      | suspendRequested _ | resumeRequested _ | failedLatched _ | featuresOkRejected _ | rejected _ => exact hPrev
      | advanced nextStatus =>
        intro hL
        simp only [PciStepOutcome.state, Bool.or_eq_true] at hL ⊢
        rcases hL with hOld | hFok
        · exact hPrev hOld
        · rcases validateStatusWrite_advanced_featuresOk_cases st.status val nextStatus _ _ hVal hFok with
            ⟨hStDrv, hNewFok⟩ | hStFok
          · rename_i hAccess
            obtain ⟨hOff, hWidth⟩ := Prod.mk.inj hAccess
            exact hGuard offset width val rfl hOff hWidth hStDrv hNewFok
          · have hWasLocked : st.featuresLocked = true :=
              hTInv.2.1 (by rw [hStFok]; decide)
            exact hPrev hWasLocked
    · split <;> exact hPrev
    · cases lookupPciQueue? cfg st st.queueSelect.toNat with
      | none => exact hPrev
      | some _ =>
        dsimp only
        repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)
    · split
      · exact hPrev
      · cases lookupPciQueue? cfg st st.queueSelect.toNat with
        | none => exact hPrev
        | some _ =>
          dsimp only
          repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)
    · repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split | (cases lookupPciQueue? cfg st st.queueSelect.toNat with | none => exact hPrev | some _ => dsimp only; repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)))
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with descLo := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with descHi := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with driverLo := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with driverHi := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with deviceLo := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · have hEq := writePciQueueAddrHalf_features_unchanged cfg st (fun slot => { slot with deviceHi := BitVec.ofNat 32 val })
      simpa [hEq.1, hEq.2] using hPrev
    · repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split | (cases lookupPciQueue? cfg st st.queueSelect.toNat with | none => exact hPrev | some _ => dsimp only; repeat (first | exact hPrev | (simpa [PciStepOutcome.state, updatePciQueue_featuresLocked, updatePciQueue_driverFeatures] using hPrev) | split)))
    · exact hPrev

@[oasis_helper] theorem stepPciBridged_preserves_features_locked_prop
    (P : Nat → Prop) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (bs : PciBridgedState) (act : PciAction) (memAvailIdx : Option (BitVec 16))
    (hTInv : PciInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true → P bs.transport.driverFeatures)
    (hGuard : ∀ offset width val, act = .driver (.writeCommon offset width val) →
      offset = pciCommonOffset .deviceStatus → width = pciAccessWidth .deviceStatus →
      bs.transport.status = STATUS_INIT_DRIVER → val = STATUS_INIT_FEATURES_OK.toNat →
      P bs.transport.driverFeatures) :
    (stepPciBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    P (stepPciBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures := by
  have hStep := stepPci_preserves_features_locked_prop P cfg bs.transport act hTInv hPrev hGuard
  unfold stepPciBridged
  cases hOut : stepPci cfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hStep; exact hStep
  | ok t' =>
    rw [hOut] at hStep; dsimp only [PciStepOutcome.state] at hStep
    rcases act with op | op <;> cases op
    case driver.writeCommon offset width val =>
      dsimp only
      split
      · exact hStep
      · split
        · cases lookupPciQueue? cfg t' bs.transport.queueSelect.toNat <;> exact hStep
        · exact hStep
    case driver.notifyQueue width rawVal =>
      dsimp only
      cases resolvePciNotifyQueueIdx cfg t' rawVal with
      | none => exact hStep
      | some qIdx =>
        dsimp only
        cases lookupActiveQueue bs.activeQueues qIdx with
        | none => exact hStep
        | some aq =>
          cases aq with
          | split st =>
            have hQ := stepPciBridgedQueueOp_features_unchanged cfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx
              (.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) rawVal st memAvailIdx))
            simpa [hQ.1, hQ.2] using hStep
          | packed st =>
            have hQ := stepPciBridgedQueueOp_features_unchanged cfg pol
              { transport := t', activeQueues := bs.activeQueues } qIdx
              (.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) rawVal st))
            simpa [hQ.1, hQ.2] using hStep
    case device.completeQueueReset _ | driver.readCommon _ _ | driver.readIsr | driver.readDeviceConfig _ _
      | driver.writeDeviceConfig _ _ _ | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeResume _ =>
      exact hStep
    case device.completeSuspend _ =>
      dsimp only; split
      · exact hPrev
      · exact hStep

private theorem stepPciBridged_preserves_profile_features_locked
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (bs : PciBridgedState) (act : PciAction) (memAvailIdx : Option (BitVec 16))
    (hTInv : PciInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true →
      profile.acceptedFeaturesValid .pci cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true)
    (hGuard : ∀ offset width val, act = .driver (.writeCommon offset width val) →
      offset = pciCommonOffset .deviceStatus → width = pciAccessWidth .deviceStatus →
      bs.transport.status = STATUS_INIT_DRIVER → val = STATUS_INIT_FEATURES_OK.toNat →
      profile.acceptedFeaturesValid .pci cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true) :
    (stepPciBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    profile.acceptedFeaturesValid .pci cfg.offeredFeatures
      (stepPciBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true :=
  stepPciBridged_preserves_features_locked_prop
    (fun df => profile.acceptedFeaturesValid .pci cfg.offeredFeatures df cfg.featureDeps cfg.sriovCap = true)
    cfg pol bs act memAvailIdx hTInv hPrev hGuard

private theorem pciBridgedInv_with_configBytes
    {cfg : PciDeviceConfig} {bs : PciBridgedState} (h : PciBridgedInv cfg bs) (newBytes : List UInt8) :
    PciBridgedInv cfg
      { bs with transport := { bs.transport with
        configSpace := { bs.transport.configSpace with deviceConfig := newBytes } } } := by
  rcases h with ⟨hT, hA, hE⟩
  refine ⟨hT, hA, ?_⟩
  intro i q hLkp hEn
  exact hE i q hLkp hEn

private theorem pciBridgedInv_applyQueueFeatureMask_of_unlocked
    {cfg : PciDeviceConfig} {bs : PciBridgedState} (h : PciBridgedInv cfg bs)
    (allow : Nat → Bool)
    (hNoActive : bs.activeQueues = [])
    (hAllDis : ∀ (i : Nat) (q : QueueSlotConfig), bs.transport.queues[i]? = some q → q.enabled = false) :
    PciBridgedInv cfg
      { bs with transport := { bs.transport with
        queues := applyQueueFeatureMask allow bs.transport.queues } } := by
  rcases h with ⟨⟨hQLen, hFok, hFeat, hQEn, hAdmLen, hAdmEn⟩, _, hE⟩
  refine ⟨⟨?_, hFok, hFeat, ?_, hAdmLen, hAdmEn⟩, ?_, ?_⟩
  · dsimp only; rw [applyQueueFeatureMask_length]; exact hQLen
  · intro i q' hq' hEn
    dsimp only at hq'
    rcases applyQueueFeatureMask_bounds allow bs.transport.queues hq' with ⟨q, hq, hEnEq, _, _⟩
    rw [hAllDis i q hq] at hEnEq
    rw [hEnEq] at hEn; cases hEn
  · intro p hp; dsimp only at hp; rw [hNoActive] at hp; cases hp
  · intro i q' hLkp hEn
    unfold lookupPciQueue? at hLkp
    dsimp only at hLkp
    rw [applyQueueFeatureMask_getElem?] at hLkp
    cases hq : bs.transport.queues[i]? with
    | some q =>
      rw [hq] at hLkp
      simp only [Option.map_some, Option.some.injEq] at hLkp
      subst hLkp
      have hDis := hAllDis i q hq
      by_cases ha : allow i = true <;> simp [ha, hDis] at hEn
    | none =>
      rw [hq] at hLkp
      simp only [Option.map_none] at hLkp
      have hOld : lookupPciQueue? cfg bs.transport i = some q' := by
        unfold lookupPciQueue?
        rw [hq]
        simpa [pciAdminVqActive, PciState.negotiated, applyQueueFeatureMask_length] using hLkp
      rcases hE i q' hOld hEn with ⟨aq, hAq, _⟩
      rw [hNoActive] at hAq; simp [lookupActiveQueue] at hAq

private theorem pciBridged_unlocked_queues_disabled
    {cfg : PciDeviceConfig} {bs : PciBridgedState} (h : PciBridgedInv cfg bs)
    (hUnl : bs.transport.featuresLocked = false) :
    bs.activeQueues = [] ∧ (∀ (i : Nat) (q : QueueSlotConfig), bs.transport.queues[i]? = some q → q.enabled = false) := by
  rcases h with ⟨hT, hA, _⟩
  constructor
  · cases hAq : bs.activeQueues with
    | nil => rfl
    | cons p rest =>
      have hL := (hA p (by rw [hAq]; exact List.mem_cons_self)).1
      rw [hUnl] at hL; cases hL
  · intro i q hq
    cases hEn : q.enabled with
    | false => rfl
    | true =>
      have hL := (hT.2.2.2.1 i q hq hEn).1
      rw [hUnl] at hL; cases hL

@[oasis_helper] theorem stepPciBridged_featuresOk_preserves_queues
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (memAvailIdx : Option (BitVec 16))
    (hSt : bs.transport.status = STATUS_INIT_DRIVER) :
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.queues =
      bs.transport.queues ∧
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.activeQueues =
      bs.activeQueues := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  unfold stepPciBridged stepPci stepPciWriteCommon
  simp only [pciCommonAccess, pciCommonRegisterABI, hSt]
  cases hB : (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap)
  · simp [hRej]
  · simp [hAdv, hNe0]

private theorem isPciQueueReadyForPop_of_not_live {σ : Type}
    (ds : PciDeviceState σ) (qIdx : Nat) (isPacked : Bool)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false) :
    isPciQueueReadyForPop ds qIdx isPacked = false := by
  unfold isPciQueueReadyForPop
  cases ds.bridged.transport.queues[qIdx]? with
  | none => rfl
  | some q =>
    cases isPacked <;> simp [canStepBridgedQueue, BridgedQueueOp.isSuspendDrainOp, hNotLive]

/-- Full inductive invariant for a bridged VirtIO 1.4 PCI device (§4.1, §5):
    1. Static transport configuration complies with `profile` (`pciConfigValid`).
    2. Phase 2 `PciBridgedInv cfg ds.bridged` holds (including Phase 1a `layoutWF` on enabled queues).
    3. Every in-flight Split/Packed request's writable ranges lie within guest RAM `cfg.ram`.
    4. Once `FEATURES_OK` locks features (`featuresLocked = true`), `driverFeatures` satisfies
       `profile.acceptedFeaturesValid` (including all `deviceFeatureDeps`, §2.2, §6). -/
@[expose] def PciDeviceInv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (ds : PciDeviceState σ) : Prop :=
  profile.pciConfigValid cfg = true ∧
  PciBridgedInv cfg ds.bridged ∧
  (∀ p ∈ ds.bridged.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
  (ds.bridged.transport.featuresLocked = true →
    profile.acceptedFeaturesValid .pci cfg.offeredFeatures
      ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true)

@[oasis_helper] theorem initPciDeviceState_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hCfg : profile.pciConfigValid cfg = true) :
    PciDeviceInv profile cfg (initPciDeviceState proto cfg mem) := by
  unfold initPciDeviceState
  dsimp only
  split
  · exact ⟨hCfg, initPciBridgedState_inv cfg, (fun _ hp => by cases hp),
      (fun h => by simp [initPciBridgedState, initPciState] at h)⟩
  · exact ⟨hCfg, pciBridgedInv_with_configBytes (initPciBridgedState_inv cfg) _,
      (fun _ hp => by cases hp),
      (fun h => by simp [initPciBridgedState, initPciState] at h)⟩

@[oasis_helper] theorem stepPciDevicePopSplit_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (availIdx availHead : BitVec 16) (directDescs indDescs : List (Nat × SplitDesc)) :
    PciDeviceInv profile cfg (stepPciDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs).1 := by
  unfold stepPciDevicePopSplit
  cases ds.bridged.transport.queues[qIdx]? with
  | none => exact hInv
  | some _ =>
    have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
      (.split (.popAvail availIdx availHead directDescs indDescs))
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
      stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDeviceCompleteSplit_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (headIdx : BitVec 16) :
    PciDeviceInv profile cfg (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 := by
  have hQInv : ∀ op, PciDeviceInv profile cfg
      { ds with bridged := (stepPciBridgedQueueOp cfg pol ds.bridged qIdx op).1 } := by
    intro op
    have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx op
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx op,
      stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepPciDeviceCompleteSplit
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => exact hInv
  | some q =>
    dsimp only
    split
    · exact hInv
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hInv
      | some aq =>
        cases aq with
        | packed _ => exact hInv
        | split st =>
          dsimp only
          split
          · exact hInv
          · simp only [lookupSplitInFlight, hLook]
            cases st.inFlight.find? (fun r => r.headIdx == headIdx) with
            | none =>
              dsimp only
              split <;> exact hQInv _
            | some req =>
              dsimp only
              split
              · split <;> exact hQInv _
              · cases execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => exact hInv
                | faulted devState' mem' reason =>
                  dsimp only
                  have hL := latchPciDeviceFault_preserves_inv cfg qIdx hInv.2.1 hInv.2.2.1
                  have hF := latchPciDeviceFault_features_unchanged cfg ds.bridged qIdx
                  exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
                | completed devState' mem' usedLen =>
                  dsimp only
                  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
                    (.split (.completeUsed headIdx usedLen))
                  split <;> exact ⟨hInv.1,
                    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
                    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
                    by simpa [hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDeviceCheckSplitNotify_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (availFlags usedEvent : BitVec 16) :
    PciDeviceInv profile cfg (stepPciDeviceCheckSplitNotify cfg pol ds qIdx availFlags usedEvent).1 := by
  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.checkUsedNotify availFlags usedEvent))
  exact ⟨hInv.1,
    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepPciDeviceCheckSplitNotify, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDevicePopPacked_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc)) :
    PciDeviceInv profile cfg (stepPciDevicePopPacked cfg pol ds qIdx directDescs indDescs).1 := by
  unfold stepPciDevicePopPacked
  cases ds.bridged.transport.queues[qIdx]? with
  | none => exact hInv
  | some _ =>
    have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
      (.packed (.popAvail directDescs indDescs))
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
      stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDeviceCompletePacked_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    PciDeviceInv profile cfg (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 := by
  have hQInv : ∀ op, PciDeviceInv profile cfg
      { ds with bridged := (stepPciBridgedQueueOp cfg pol ds.bridged qIdx op).1 } := by
    intro op
    have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx op
    exact ⟨hInv.1,
      stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx op,
      stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepPciDeviceCompletePacked
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => exact hInv
  | some q =>
    dsimp only
    split
    · exact hInv
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hInv
      | some aq =>
        cases aq with
        | split _ => exact hInv
        | packed st =>
          dsimp only
          split
          · exact hInv
          · simp only [lookupPackedInFlight, hLook]
            cases st.inFlight.find? (fun r => r.bufferId == bufferId) with
            | none =>
              dsimp only
              split <;> exact hQInv _
            | some req =>
              dsimp only
              split
              · split <;> exact hQInv _
              · cases execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => exact hInv
                | faulted devState' mem' reason =>
                  dsimp only
                  have hL := latchPciDeviceFault_preserves_inv cfg qIdx hInv.2.1 hInv.2.2.1
                  have hF := latchPciDeviceFault_features_unchanged cfg ds.bridged qIdx
                  exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
                | completed devState' mem' usedLen =>
                  dsimp only
                  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
                    (.packed (.completeUsed bufferId usedLen))
                  split <;> exact ⟨hInv.1,
                    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
                    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
                    by simpa [hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDeviceCheckPackedNotify_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex) :
    PciDeviceInv profile cfg (stepPciDeviceCheckPackedNotify cfg pol ds qIdx mode eventOff).1 := by
  have hF := stepPciBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.checkUsedNotify mode eventOff))
  exact ⟨hInv.1,
    stepPciBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepPciBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepPciDeviceCheckPackedNotify, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepPciDeviceQueue_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (act : DeviceQueueAction) :
    PciDeviceInv profile cfg (stepPciDeviceQueue proto cfg pol ds act).1 := by
  cases act with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp only [stepPciDeviceQueue]
    split
    · exact hInv
    · exact stepPciDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
  | completeSplit qIdx headIdx =>
    exact stepPciDeviceCompleteSplit_preserves_inv profile proto cfg pol hInv qIdx headIdx
  | checkSplitNotify qIdx aFlags uEv =>
    exact stepPciDeviceCheckSplitNotify_preserves_inv profile cfg pol hInv qIdx aFlags uEv
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    simp only [stepPciDeviceQueue]
    split
    · exact hInv
    · have h1 := stepPciDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
      exact serveSplit_step_prop
        (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
        (fun req => stepPciDeviceCompleteSplit proto cfg pol
          (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
        (fun s => stepPciDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
        h1
        (fun req _ => stepPciDeviceCompleteSplit_preserves_inv profile proto cfg pol h1 qIdx req.headIdx)
        (fun req _ _ _ _ =>
          stepPciDeviceCheckSplitNotify_preserves_inv profile cfg pol
            (stepPciDeviceCompleteSplit_preserves_inv profile proto cfg pol h1 qIdx req.headIdx) qIdx aFlags uEv)
  | popPacked qIdx dDescs iDescs =>
    simp only [stepPciDeviceQueue]
    split
    · exact hInv
    · exact stepPciDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
  | completePacked qIdx bufId =>
    exact stepPciDeviceCompletePacked_preserves_inv profile proto cfg pol hInv qIdx bufId
  | checkPackedNotify qIdx mode evOff =>
    exact stepPciDeviceCheckPackedNotify_preserves_inv profile cfg pol hInv qIdx mode evOff
  | servePacked qIdx dDescs iDescs mode evOff =>
    simp only [stepPciDeviceQueue]
    split
    · exact hInv
    · have h1 := stepPciDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
      exact servePacked_step_prop
        (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs)
        (fun req => stepPciDeviceCompletePacked proto cfg pol
          (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
        (fun s => stepPciDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
        h1
        (fun req _ => stepPciDeviceCompletePacked_preserves_inv profile proto cfg pol h1 qIdx req.bufferId)
        (fun req _ _ _ _ _ =>
          stepPciDeviceCheckPackedNotify_preserves_inv profile cfg pol
            (stepPciDeviceCompletePacked_preserves_inv profile proto cfg pol h1 qIdx req.bufferId) qIdx mode evOff)

@[oasis_helper] theorem stepPciDevice_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {ds : PciDeviceState σ} (hInv : PciDeviceInv profile cfg ds)
    (act : PciDeviceAction) :
    PciDeviceInv profile cfg (stepPciDevice profile proto cfg pol ds act).1 := by
  cases act with
  | transport tAct memAvailIdx =>
    unfold stepPciDevice
    rcases tAct with op | op <;> cases op
    case driver.writeDeviceConfig offset width val =>
      dsimp only
      cases proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
          ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
      | delegateTransport =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hInv.1,
          stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepPciBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
      | handled dev' newBytes? =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases newBytes? with
          | none =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
          | some newBytes =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hL : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact ⟨hInv.1, pciBridgedInv_with_configBytes hInv.2.1 newBytes, hInv.2.2.1, hInv.2.2.2⟩
              · simp only [↓reduceIte]; exact hInv
            · simp only [↓reduceIte]; exact hInv
        · simp only [↓reduceIte]; exact hInv
      | rejectReadOnly =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
      | rejectNotAllowed =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
    case device.updateConfig offset newBytes =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · exact ⟨hInv.1,
          stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepPciBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
    case driver.writeCommon offset width val =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · rename_i hNotBlocked
        have hGuard : ∀ off w v, PciAction.driver (.writeCommon offset width val) = .driver (.writeCommon off w v) →
            off = pciCommonOffset .deviceStatus → w = pciAccessWidth .deviceStatus →
            ds.bridged.transport.status = STATUS_INIT_DRIVER → v = STATUS_INIT_FEATURES_OK.toNat →
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true := by
          intro off w v hEq hOff hW hSt hVal
          cases hEq
          simp only [pciCommonAccess, hOff, hW, hSt, hVal, beq_self_eq_true, Bool.true_and,
            Bool.not_eq_true'] at hNotBlocked
          cases hP : (profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) with
          | false => exact False.elim (hNotBlocked hP)
          | true => exact (Bool.and_eq_true _ _).mp hP |>.2
        have hBrInv : PciBridgedInv cfg (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1 :=
          stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx
        have hRam : ∀ p ∈ (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.activeQueues,
            ActiveQueueInFlightRamValid cfg.ram p.2 :=
          stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1
        have hFeat : (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.transport.featuresLocked = true →
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).1.transport.driverFeatures
              cfg.featureDeps cfg.sriovCap = true :=
          stepPciBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 hGuard
        dsimp only
        cases hTOut : (stepPciBridged cfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).2.1 with
        | ok _ =>
          dsimp only
          split
          · split
            · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
            · exact ⟨hInv.1, pciBridgedInv_with_configBytes hBrInv _, hRam, hFeat⟩
          · split
            · rename_i hCond
              simp only [pciCommonAccess, Prod.mk.injEq, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
              rcases hCond with ⟨⟨⟨⟨hOff, hW⟩, hSt⟩, hUnl⟩, hVal⟩
              subst hOff hW hVal
              split
              · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
              · have hDis0 := pciBridged_unlocked_queues_disabled hInv.2.1 hUnl
                have hPres := stepPciBridged_featuresOk_preserves_queues cfg pol ds.bridged memAvailIdx hSt
                have hNoAq : (stepPciBridged cfg pol ds.bridged (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.activeQueues = [] :=
                  hPres.2.trans hDis0.1
                have hAllDis : ∀ (i : Nat) (q : QueueSlotConfig),
                    (stepPciBridged cfg pol ds.bridged (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.queues[i]? = some q →
                    q.enabled = false := by
                  rw [hPres.1]; exact hDis0.2
                exact ⟨hInv.1, pciBridgedInv_applyQueueFeatureMask_of_unlocked hBrInv _ hNoAq hAllDis, hRam, hFeat⟩
            · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
        | readOk _ _ | featuresRejected _ | rejected _ _ =>
          exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hInv.1,
        stepPciBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
        stepPciBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
        stepPciBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
          hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
  | queue qAct =>
    exact stepPciDeviceQueue_preserves_inv profile proto cfg pol hInv qAct

/-- **Inductive PCI Device Trace Invariant Preservation (§4.1, §5)**:
    any finite sequence of `PciDeviceAction`s starting from a valid `PciDeviceInv` state
    preserves `PciDeviceInv`. -/
@[oasis_helper] theorem T_pciDevice_trace_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (acts : List PciDeviceAction)
    (hInv : PciDeviceInv profile cfg ds) :
    PciDeviceInv profile cfg (runPciDeviceTrace profile proto cfg pol ds acts).1 := by
  have hFold : ∀ (xs : List PciDeviceAction) (cur : PciDeviceState σ) (acc : List PciDeviceStepResult),
      PciDeviceInv profile cfg cur →
      PciDeviceInv profile cfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepPciDevice profile proto cfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepPciDevice_preserves_inv profile proto cfg pol h a)
  exact hFold acts ds [] hInv

/-- **PCI Full Reset Wiping Theorem (§2.4, §4.1.4.3.1)**:
    Writing `0` to PCI `device_status` from ANY state wipes ALL active queues and in-flight
    requests (`activeQueues = []`, `activeQueueInFlightCount = 0`), invokes `proto.onEvent .reset`,
    sets `status = 0`, and leaves guest `ByteMem` completely unmodified. -/
@[oasis_helper] theorem T_pciDevice_reset_wipes_queues_and_resets_dev {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) :
    let (ds', _) := stepPciDevice profile proto cfg pol ds
      (.transport (.driver (.writeCommonField .deviceStatus 0)))
    ds'.bridged.transport.status = 0 ∧
    ds'.bridged.activeQueues = [] ∧
    activeQueueInFlightCount ds'.bridged.activeQueues qIdx = 0 ∧
    ds'.devState = proto.onEvent .reset ds.devState ∧
    ds'.mem = ds.mem := by
  have hT := (T_pci_reset_complete cfg ds.bridged.transport).1
  have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
  unfold stepPciDevice stepPciBridged
  simp only [pciCommonAccess, hT, hNe, beq_self_eq_true, Bool.and_self,
    Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  split <;> exact ⟨by simp [resetPciState, initPciState], rfl, rfl, trivial, trivial⟩

/-- **PCI Per-Queue Reset Isolation Theorem (`VIRTIO_F_RING_RESET`, §2.6.1, §4.1.4.3.1)**:
    Completing a per-queue reset on a resetting queue `qIdx` erases `qIdx` (wiping all its
    in-flight requests), calls `proto.onEvent (.queueReset qIdx)`, leaves every sibling queue `j ≠ qIdx`
    completely intact, and leaves guest `ByteMem` unmodified. -/
@[oasis_helper] theorem T_pciDevice_ring_reset_wipes_inflight_and_isolates_siblings {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let (ds', _) := stepPciDevice profile proto cfg pol ds (.transport (.device (.completeQueueReset qIdx)))
    lookupActiveQueue ds'.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount ds'.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue ds'.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    ds'.devState = proto.onEvent (.queueReset qIdx) ds.devState ∧
    ds'.mem = ds.mem := by
  have hStep : stepPci cfg ds.bridged.transport (.device (.completeQueueReset qIdx)) =
      .ok { ds.bridged.transport with
        queues := updateListAt ds.bridged.transport.queues qIdx (QueueSlotConfig.resetQueueOnly .pci) } := by
    simp [stepPci, hCanRst, lookupPciQueue?_of_queues cfg _ hq, hRst,
      updatePciQueue_of_queues cfg _ hq]
  unfold stepPciDevice stepPciBridged
  simp only [hStep, Bool.false_eq_true, ↓reduceIte]
  exact ⟨lookupActiveQueue_erase_eq _ _,
         activeQueueInFlightCount_erase_eq _ _,
         fun j hj => lookupActiveQueue_erase_ne _ _ _ hj,
         trivial, trivial⟩

private theorem stepPciBridgedQueueOp_not_live
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hNotLive : isDeviceLive bs.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain bs.transport.status bs.transport.suspendTransition = false)
    (hNotRaw : op.isRawReset = false) :
    stepPciBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedNotOperational) := by
  unfold stepPciBridgedQueueOp
  cases lookupPciQueue? cfg bs.transport qIdx with
  | none => simp [hNotRaw, hNotLive, hNoDrain]
  | some q => simp [canStepBridgedQueue, hNotRaw, hNotLive, hNoDrain]

/-- **PCI Pre-`DRIVER_OK` / Non-Live Gating Theorem (§2.1.2, §3.4)**:
    Whenever `isDeviceLive = false` and `isDeviceSuspendingDrain = false` (before `DRIVER_OK`,
    `STATUS_SUSPENDED`, `FAILED`, or `DEVICE_NEEDS_RESET`), EVERY `DeviceQueueAction` returns
    `.rejected` and leaves state and guest `ByteMem` completely unchanged. -/
@[oasis_helper] theorem T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let (ds', outcome) := stepPciDevice profile proto cfg pol ds (.queue qAct)
    ds'.bridged = ds.bridged ∧
    ds'.mem = ds.mem ∧
    ds'.devState = ds.devState ∧
    outcome = .queueStep .rejected := by
  cases qAct with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      isPciQueueReadyForPop_of_not_live ds qIdx false hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
        classifyPopBridgeOutcome]
  | completeSplit qIdx headIdx =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCompleteSplit]
    cases ds.bridged.transport.queues[qIdx]? with
    | none => simp
    | some q => simp [canStepBridgedQueue, hNotLive, hNoDrain]
  | checkSplitNotify qIdx aFlags uEv =>
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCheckSplitNotify,
      stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.checkUsedNotify aFlags uEv)) hNotLive hNoDrain rfl,
      classifyNotifyBridgeOutcome]
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      isPciQueueReadyForPop_of_not_live ds qIdx false hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
        classifyPopBridgeOutcome]
  | popPacked qIdx dDescs iDescs =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      isPciQueueReadyForPop_of_not_live ds qIdx true hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
        classifyPopBridgeOutcome]
  | completePacked qIdx bufId =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCompletePacked]
    cases ds.bridged.transport.queues[qIdx]? with
    | none => simp
    | some q => simp [canStepBridgedQueue, hNotLive, hNoDrain]
  | checkPackedNotify qIdx mode evOff =>
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCheckPackedNotify,
      stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.checkUsedNotify mode evOff)) hNotLive hNoDrain rfl,
      classifyNotifyBridgeOutcome]
  | servePacked qIdx dDescs iDescs mode evOff =>
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      isPciQueueReadyForPop_of_not_live ds qIdx true hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [stepPciBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
        classifyPopBridgeOutcome]

/-- **PCI Device-Fault Propagation & Halting Theorem (§2.1.2, §3.2.1)**:
    When `latchPciDeviceFault` latches a device-protocol fault on a live PCI device, it sets
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET`, delivers a PCI config-change IRQ iff
    `pciConfigIrqWillDeliver cfg ds.bridged.transport`, and halts ALL subsequent
    `DeviceQueueAction`s with `.rejected` while leaving guest `ByteMem` intact. -/
@[oasis_helper] theorem T_pciDevice_fault_propagates_needs_reset_and_halts {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (nextAct : DeviceQueueAction)
    (hLive : isDeviceLive ds.bridged.transport.status = true) :
    let (b', cfgIrq) := latchPciDeviceFault cfg ds.bridged qIdx
    let ds' : PciDeviceState σ := { ds with bridged := b' }
    statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    isDeviceLive ds'.bridged.transport.status = false ∧
    cfgIrq = pciConfigIrqWillDeliver cfg ds.bridged.transport ∧
    (stepPciDevice profile proto cfg pol ds' (.queue nextAct)).2 = .queueStep .rejected ∧
    (stepPciDevice profile proto cfg pol ds' (.queue nextAct)).1.mem = ds.mem := by
  dsimp only
  have hBits : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
               statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
    unfold isDeviceLive at hLive
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLive
    exact ⟨hLive.1.1.1, hLive.2⟩
  have hNrSet : statusHasBit (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
    unfold latchPciDeviceFault
    simp only [hBits.2, Bool.not_false, ↓reduceIte, stepPci, hBits.1, PciStepOutcome.state]
    have hEqSt : (deliverPciConfigIrq cfg
        { ds.bridged.transport with
          status := ds.bridged.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }).status =
        (ds.bridged.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) := by
      unfold deliverPciConfigIrq
      repeat (first | rfl | split)
    rw [hEqSt]
    unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
    rw [bv8_or_64_and_64]
    decide
  have hNotLive' : isDeviceLive (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
    unfold isDeviceLive
    simp [hNrSet]
  have hNoDrain' : isDeviceSuspendingDrain (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
      (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
    unfold isDeviceSuspendingDrain
    simp [hNrSet]
  have hIrq : (latchPciDeviceFault cfg ds.bridged qIdx).2 = pciConfigIrqWillDeliver cfg ds.bridged.transport := by
    unfold latchPciDeviceFault
    simp [hBits.1, hBits.2]
  have hBlocked := T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged profile proto cfg pol
    { ds with bridged := (latchPciDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
  exact ⟨hNrSet, hNotLive', hIrq, hBlocked.2.2.2, hBlocked.2.1⟩

/-- **PCI Device-Profile Feature Enforcement Theorem (§2.2, §4.1, §6)**:
    Under `PciDeviceInv profile cfg ds` (for ANY `profile`, including non-empty
    `deviceFeatureDeps`), once `FEATURES_OK` locks features (`ds.bridged.transport.featuresLocked = true`),
    the negotiated `driverFeatures` is guaranteed to satisfy `DeviceProfileAcceptedFeaturesProp`
    (no undefined device-specific feature bit or unsatisfied device feature dependency can ever
    be negotiated). -/
@[oasis_helper] theorem T_pciDevice_profile_features_enforced {σ : Type}
    (profile : DeviceProfile) (cfg : PciDeviceConfig) (ds : PciDeviceState σ)
    (hInv : PciDeviceInv profile cfg ds)
    (hLocked : ds.bridged.transport.featuresLocked = true) :
    DeviceProfileAcceptedFeaturesProp profile .pci
      cfg.offeredFeatures ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap :=
  (DeviceProfile.acceptedFeaturesValid_iff profile .pci cfg.offeredFeatures
    ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap).mp (hInv.2.2.2 hLocked)

/-- **PCI `FEATURES_OK` Dynamic Profile-Enforcement Theorem (§2.2, §4.1, §5, §6)**:
    Writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER` rejects with `.featuresRejected`
    and preserves state whenever `profile.offeredFeaturesValid` or
    `profile.acceptedFeaturesValid` fails (including `deviceFeatureDeps` violations or
    undefined device-specific bits on non-compliant configs). -/
@[oasis_helper] theorem T_pciDevice_features_ok_enforces_profile {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hBad : profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = false ∨
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = false) :
    let (ds', outcome) := stepPciDevice profile proto cfg pol ds
      (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))
    ds' = ds ∧
    outcome = .transportStep (.featuresRejected ds.bridged.transport) none := by
  have hAndFalse :
      (profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
       profile.acceptedFeaturesValid .pci cfg.offeredFeatures
         ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) = false := by
    rcases hBad with h | h <;> simp [h]
  unfold stepPciDevice
  simp [pciCommonAccess, hSt, hAndFalse]

/-- **PCI Halted-Queue Local `needsReset` Blocking Theorem (§2.1.2, §2.7, §2.8)**:
    Even if transport status is live, if the target active Split or Packed queue already has
    `st.needsReset = true`, `completeSplit` / `completePacked` return `.rejected`
    without invoking `proto` or mutating guest `ByteMem`. -/
@[oasis_helper] theorem T_pciDevice_halted_queue_blocks_complete {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) :
    (∀ st headIdx,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.split st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) = true) →
      stepPciDevice profile proto cfg pol ds (.queue (.completeSplit qIdx headIdx)) =
        (ds, .queueStep .rejected)) ∧
    (∀ st bufferId,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.packed st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0)) = true) →
      stepPciDevice profile proto cfg pol ds (.queue (.completePacked qIdx bufferId)) =
        (ds, .queueStep .rejected)) := by
  constructor
  · intro st headIdx hLook hNr hLive ⟨q, hq, hCan⟩
    have hCan' : canStepBridgedQueue ds.bridged.transport.status q
        (.split (.completeUsed headIdx 0)) ds.bridged.transport.suspendTransition = true := by
      simpa [canStepBridgedQueue, hLive] using hCan
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCompleteSplit, hq, hCan', hLook, hNr]
  · intro st bufferId hLook hNr hLive ⟨q, hq, hCan⟩
    have hCan' : canStepBridgedQueue ds.bridged.transport.status q
        (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition = true := by
      simpa [canStepBridgedQueue, hLive] using hCan
    simp [stepPciDevice, stepPciDeviceQueue, stepPciDeviceCompletePacked, hq, hCan', hLook, hNr]

private theorem stepPciDeviceCompleteSplit_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16)
    (hInv : PciDeviceInv profile cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1.mem a = ds.mem a := by
  unfold stepPciDeviceCompleteSplit
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => rfl
  | some q =>
    dsimp only
    split
    · rfl
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => rfl
      | some aq =>
        cases aq with
        | packed _ => rfl
        | split st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, cfg.ram.Covers w :=
            hInv.2.2.1 (qIdx, .split st) (lookupActiveQueue_mem hLook)
          dsimp only
          split
          · rfl
          · simp only [lookupSplitInFlight, hLook]
            cases hFind : st.inFlight.find? (fun r => r.headIdx == headIdx) with
            | none =>
              dsimp only; split <;> rfl
            | some req =>
              have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
              dsimp only
              split
              · split <;> rfl
              · cases hExec : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => rfl
                | faulted devState' mem' reason =>
                  have hEq := execDeviceProtocolChain_fault_preserves_mem proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable reason hExec
                  simp [hEq]
                | completed devState' mem' usedLen =>
                  have hConf := (execDeviceProtocolChain_writes_confined proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable usedLen hExec).2 a
                    (not_mem_flatRanges_of_not_ram (hRamSt req hReqMem) hOut)
                  dsimp only
                  split
                  · exact hConf
                  · rfl
                  · rfl

private theorem stepPciDeviceCompletePacked_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hInv : PciDeviceInv profile cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).1.mem a = ds.mem a := by
  unfold stepPciDeviceCompletePacked
  cases hq : ds.bridged.transport.queues[qIdx]? with
  | none => rfl
  | some q =>
    dsimp only
    split
    · rfl
    · cases hLook : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => rfl
      | some aq =>
        cases aq with
        | split _ => rfl
        | packed st =>
          have hRamSt : ∀ req ∈ st.inFlight, ∀ w ∈ req.writable, cfg.ram.Covers w :=
            hInv.2.2.1 (qIdx, .packed st) (lookupActiveQueue_mem hLook)
          dsimp only
          split
          · rfl
          · simp only [lookupPackedInFlight, hLook]
            cases hFind : st.inFlight.find? (fun r => r.bufferId == bufferId) with
            | none =>
              dsimp only; split <;> rfl
            | some req =>
              have hReqMem : req ∈ st.inFlight := List.mem_of_find?_eq_some hFind
              dsimp only
              split
              · split <;> rfl
              · cases hExec : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => rfl
                | faulted devState' mem' reason =>
                  have hEq := execDeviceProtocolChain_fault_preserves_mem proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable reason hExec
                  simp [hEq]
                | completed devState' mem' usedLen =>
                  have hConf := (execDeviceProtocolChain_writes_confined proto ds.devState devState'
                    ds.mem mem' qIdx req.readable req.writable usedLen hExec).2 a
                    (not_mem_flatRanges_of_not_ram (hRamSt req hReqMem) hOut)
                  dsimp only
                  split
                  · exact hConf
                  · rfl
                  · rfl

/-- **End-to-End PCI Guest-RAM Spatial Confinement Theorem (§2.7.5.1, §2.8.15, §4.1, §5)**:
    Under `PciDeviceInv profile cfg ds`, ANY `PciDeviceAction` leaves every address outside
    `cfg.ram` completely unmodified; equivalently, every modified guest byte lies in `cfg.ram`
    (and strictly below `2^64`). -/
@[oasis_helper] theorem T_pciDevice_step_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction)
    (hInv : PciDeviceInv profile cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepPciDevice profile proto cfg pol ds act).1.mem a = ds.mem a := by
  cases act with
  | transport tAct _ =>
    unfold stepPciDevice
    rcases tAct with op | op <;> cases op
    case driver.writeDeviceConfig offset width val =>
      dsimp only
      cases proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
          ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
      | delegateTransport => simp only [Bool.false_eq_true, ↓reduceIte]
      | handled dev' newBytes? =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases newBytes? with
          | none =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
              simp only [Bool.false_eq_true, ↓reduceIte]
          | some newBytes =>
            cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases hL : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length) <;>
                simp only [Bool.false_eq_true, ↓reduceIte]
            · simp only [↓reduceIte]
        · simp only [↓reduceIte]
      | rejectReadOnly =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
      | rejectNotAllowed =>
        dsimp only
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
    case device.updateConfig _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    case driver.writeCommon _ _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  | queue qAct =>
    cases qAct with
    | popSplit qIdx _ _ _ _ =>
      simp only [stepPciDevice, stepPciDeviceQueue]; split
      · rfl
      · unfold stepPciDevicePopSplit; cases ds.bridged.transport.queues[qIdx]? <;> rfl
    | completeSplit qIdx headIdx =>
      exact stepPciDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol ds qIdx headIdx hInv a hOut
    | checkSplitNotify _ _ _ => rfl
    | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
      simp only [stepPciDevice, stepPciDeviceQueue]
      split
      · rfl
      · have h1 := stepPciDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
        have hMem1 : (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1.mem a = ds.mem a := by
          unfold stepPciDevicePopSplit; cases ds.bridged.transport.queues[qIdx]? <;> rfl
        exact serveSplit_step_prop (P := fun s => s.mem a = ds.mem a)
          (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
          (fun req => stepPciDeviceCompleteSplit proto cfg pol
            (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
          (fun s => stepPciDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
          hMem1
          (fun req _ => (stepPciDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol _ qIdx req.headIdx h1 a hOut).trans hMem1)
          (fun req _ _ _ _ => (stepPciDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol _ qIdx req.headIdx h1 a hOut).trans hMem1)
    | popPacked qIdx _ _ =>
      simp only [stepPciDevice, stepPciDeviceQueue]; split
      · rfl
      · unfold stepPciDevicePopPacked; cases ds.bridged.transport.queues[qIdx]? <;> rfl
    | completePacked qIdx bufId =>
      exact stepPciDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol ds qIdx bufId hInv a hOut
    | checkPackedNotify _ _ _ => rfl
    | servePacked qIdx dDescs iDescs mode evOff =>
      simp only [stepPciDevice, stepPciDeviceQueue]
      split
      · rfl
      · have h1 := stepPciDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
        have hMem1 : (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs).1.mem a = ds.mem a := by
          unfold stepPciDevicePopPacked; cases ds.bridged.transport.queues[qIdx]? <;> rfl
        exact servePacked_step_prop (P := fun s => s.mem a = ds.mem a)
          (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs)
          (fun req => stepPciDeviceCompletePacked proto cfg pol
            (stepPciDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
          (fun s => stepPciDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
          hMem1
          (fun req _ => (stepPciDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol _ qIdx req.bufferId h1 a hOut).trans hMem1)
          (fun req _ _ _ _ _ => (stepPciDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol _ qIdx req.bufferId h1 a hOut).trans hMem1)

/-- **PCI `FEATURES_OK` `.featuresLocked` Lifecycle Hook Soundness (§2.2, §3.1.1, §5)**:
    Writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER`:
    1. When both profile and transport accept features, locks `featuresLocked = true`, invokes
       `proto.onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState`, and preserves `mem`.
    2. When either profile or transport rejects features, leaves `devState`, `featuresLocked`,
       and `mem` unmodified (never invoking `.featuresLocked`). -/
@[oasis_helper] theorem T_pciDevice_features_ok_onFeaturesLocked {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER) :
    (profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true →
     profile.acceptedFeaturesValid .pci cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true →
     deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true →
     driverAcceptedFeaturesValid .pci cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap = true →
     let (ds', _) := stepPciDevice profile proto cfg pol ds
       (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))
     ds'.bridged.transport.featuresLocked = true ∧
     ds'.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
     ds'.devState = proto.onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState ∧
     ds'.mem = ds.mem) ∧
    (∀ tOut kOut,
      (stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))).2 =
        .transportStep tOut kOut →
      (∀ t', tOut ≠ .ok t') →
      (stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))).1.devState = ds.devState ∧
      (stepPciDevice profile proto cfg pol ds (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))).1.mem = ds.mem) := by
  constructor
  · intro hPO hPA hTO hTA
    have hVal : validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true
        (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) =
        .advanced STATUS_INIT_FEATURES_OK := by
      cases (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) <;>
        decide
    have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
    have hDok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK = false := by decide
    have hStep : stepPci cfg ds.bridged.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) =
        .ok { ds.bridged.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := ds.bridged.transport.activated
          suspendTransition := .none } := by
      unfold stepPci stepPciWriteCommon
      simp only [pciCommonRegisterABI, hSt, hTO, hTA, Bool.and_self]
      rw [hVal]
      simp [hFok, hDok]
    have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
    have hNeQ : ((pciCommonOffset .deviceStatus, pciAccessWidth .deviceStatus) ==
        (pciCommonOffset .queueEnable, pciAccessWidth .queueEnable)) = false := by decide
    unfold stepPciDevice stepPciBridged
    dsimp only
    rw [hStep]
    simp only [pciCommonAccess, hSt, hPO, hPA, hNe0, hNeQ, beq_self_eq_true, Bool.and_true,
      Bool.not_true, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    split
    · split <;> exact ⟨rfl, rfl, rfl, trivial⟩
    · exact ⟨rfl, rfl, rfl, trivial⟩
  · intro tOut kOut hRes hNotOk
    unfold stepPciDevice at hRes ⊢
    dsimp only at hRes ⊢
    simp only [pciCommonAccess, hSt, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
    by_cases hOk :
        (profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
         profile.acceptedFeaturesValid .pci cfg.offeredFeatures
           ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap) = true
    · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rcases hBr : stepPciBridged cfg pol ds.bridged (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) with
        ⟨bs', tOut', kOut'⟩
      dsimp only at hRes ⊢
      cases tOut' with
      | ok t' =>
        simp only [hBr] at hRes
        repeat (first | (split at hRes) | (injection hRes with hEq _; exact False.elim (hNotOk _ hEq.symm)))
      | readOk _ _ | featuresRejected _ | rejected _ _ => exact ⟨rfl, trivial⟩
    · simp only [Bool.eq_false_iff.mpr hOk, Bool.not_false, ↓reduceIte]
      exact ⟨trivial, trivial⟩

/-- **PCI `STATUS_SUSPENDING` Drain Soundness (§3.4.2, §5)**:
    During `isDeviceSuspendingDrain = true` (`STATUS_SUSPENDING` with `suspendTransition = .suspending`):
    1. Every new-buffer pop/serve queue action (`popSplit`, `popPacked`, `serveSplit`, `servePacked`)
       is blocked with `.rejected` without mutating `bridged`, `mem`, or `devState`.
    2. Latching a device-protocol fault (`latchPciDeviceFault`) during suspending drain sets
       `DEVICE_NEEDS_RESET` (clearing both `isDeviceLive` and `isDeviceSuspendingDrain`), emits
       config-change IRQ (`pciConfigIrqWillDeliver`), and halts ALL subsequent `DeviceQueueAction`s
       (including `completeSplit`/`completePacked`/`checkSplitNotify`/`checkPackedNotify`). -/
@[oasis_helper] theorem T_pciDevice_suspending_drain_sound {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (hDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = true) :
    (∀ qIdx aIdx aHead dDescs iDescs,
      stepPciDevice profile proto cfg pol ds (.queue (.popSplit qIdx aIdx aHead dDescs iDescs)) =
        (ds, .queueStep .rejected)) ∧
    (∀ qIdx aIdx aHead dDescs iDescs aFlags uEv,
      stepPciDevice profile proto cfg pol ds (.queue (.serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv)) =
        (ds, .queueStep .rejected)) ∧
    (∀ qIdx dDescs iDescs,
      stepPciDevice profile proto cfg pol ds (.queue (.popPacked qIdx dDescs iDescs)) =
        (ds, .queueStep .rejected)) ∧
    (∀ qIdx dDescs iDescs mode evOff,
      stepPciDevice profile proto cfg pol ds (.queue (.servePacked qIdx dDescs iDescs mode evOff)) =
        (ds, .queueStep .rejected)) ∧
    (∀ qIdx nextAct,
      let (b', cfgIrq) := latchPciDeviceFault cfg ds.bridged qIdx
      let ds' : PciDeviceState σ := { ds with bridged := b' }
      statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      isDeviceSuspendingDrain ds'.bridged.transport.status ds'.bridged.transport.suspendTransition = false ∧
      cfgIrq = pciConfigIrqWillDeliver cfg ds.bridged.transport ∧
      (stepPciDevice profile proto cfg pol ds' (.queue nextAct)).2 = .queueStep .rejected) := by
  have hParts :
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true ∧
      statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
    unfold isDeviceSuspendingDrain at hDrain
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hDrain
    exact ⟨hDrain.1.1.1.1, hDrain.1.1.1.2, hDrain.1.2⟩
  have hNotLive : isDeviceLive ds.bridged.transport.status = false := by
    unfold isDeviceLive; simp [hParts.2.1]
  have hBlockOp : ∀ qIdx op, op.isRawReset = false → op.isSuspendDrainOp = false →
      stepPciBridgedQueueOp cfg pol ds.bridged qIdx op = (ds.bridged, .blockedNotOperational) := by
    intro qIdx op hNR hND
    unfold stepPciBridgedQueueOp
    cases lookupPciQueue? cfg ds.bridged.transport qIdx <;>
      simp [canStepBridgedQueue, hNotLive, hNR, hND]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro qIdx aIdx aHead dDescs iDescs
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      isPciQueueReadyForPop_of_not_live ds qIdx false hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
        classifyPopBridgeOutcome]
  · intro qIdx aIdx aHead dDescs iDescs aFlags uEv
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopSplit,
      isPciQueueReadyForPop_of_not_live ds qIdx false hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
        classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      isPciQueueReadyForPop_of_not_live ds qIdx true hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
        classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs mode evOff
    simp only [stepPciDevice, stepPciDeviceQueue, stepPciDevicePopPacked,
      isPciQueueReadyForPop_of_not_live ds qIdx true hNotLive, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
        classifyPopBridgeOutcome]
  · intro qIdx nextAct
    have hNrSet : statusHasBit (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
      unfold latchPciDeviceFault
      simp only [hParts.2.2, Bool.not_false, ↓reduceIte, stepPci, hParts.1, PciStepOutcome.state]
      have hEqSt : (deliverPciConfigIrq cfg
          { ds.bridged.transport with
            status := ds.bridged.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
            suspendTransition := .none
            deferredConfigChange := false
            pendingConfigSpace := none }).status =
          (ds.bridged.transport.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) := by
        unfold deliverPciConfigIrq; repeat (first | rfl | split)
      rw [hEqSt]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [bv8_or_64_and_64]; decide
    have hNotLive' : isDeviceLive (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
      unfold isDeviceLive; simp [hNrSet]
    have hNoDrain' : isDeviceSuspendingDrain (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.status
        (latchPciDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
      unfold isDeviceSuspendingDrain; simp [hNrSet]
    have hIrq : (latchPciDeviceFault cfg ds.bridged qIdx).2 = pciConfigIrqWillDeliver cfg ds.bridged.transport := by
      unfold latchPciDeviceFault; simp [hParts.1, hParts.2.2]
    have hBlk := T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged profile proto cfg pol
      { ds with bridged := (latchPciDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
    exact ⟨hNrSet, hNoDrain', hIrq, hBlk.2.2.2⟩

end LeanVirtio.Device
