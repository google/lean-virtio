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
# Generic Transport-Bridged MMIO Device Execution Proofs (§2.1, §2.4, §2.6.1, §4.2, §5)
-/

module

public import LeanVirtio.Proofs.Device.Runtime.Common
public import LeanVirtio.Proofs.Transport.Runtime.Mmio
import LeanVirtio.Proofs.Lifecycle
import LeanVirtio.Proofs.Transport.Mmio.Inv
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

private theorem stepMmio_deviceSignalNeedsReset_inv_and_core
    (cfg : MmioDeviceConfig) {st : MmioState} (hInv : MmioInv cfg st) :
    let st' := (stepMmio cfg st (.device .signalNeedsReset)).state
    MmioInv cfg st' ∧
    st'.status = (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    st'.queues = st.queues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  have hI' := stepMmio_preserves_inv cfg hInv (.device .signalNeedsReset)
  refine ⟨hI', ?_⟩
  simp only [stepMmio]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- `latchMmioDeviceFault` preserves `MmioBridgedInv` and in-flight RAM coverage while setting
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET` (§2.1.2). -/
@[oasis_helper] theorem latchMmioDeviceFault_preserves_inv
    (cfg : MmioDeviceConfig) {bs : MmioBridgedState} (qIdx : Nat)
    (hInv : MmioBridgedInv cfg bs)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    let (bs', _) := latchMmioDeviceFault cfg bs qIdx
    MmioBridgedInv cfg bs' ∧
    (∀ p ∈ bs'.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
    statusHasBit bs'.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
  rcases hInv with ⟨hTInv, hSound, hComp⟩
  unfold latchMmioDeviceFault
  dsimp only
  have hT' : MmioInv cfg
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport) ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).queues = bs.transport.queues ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).driverFeatures = bs.transport.driverFeatures ∧
      (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
         (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).featuresLocked = bs.transport.featuresLocked ∧
      statusHasBit
        (if (!statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true then
           (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport).status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
    by_cases hNr : statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true
    · simp only [hNr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hTInv, trivial, trivial, trivial, trivial⟩
    · have hNrF : statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false :=
        Bool.eq_false_iff.mpr hNr
      simp only [hNrF, Bool.not_false, ↓reduceIte]
      have ⟨hI, hS, hQ, hF, hL⟩ := stepMmio_deviceSignalNeedsReset_inv_and_core cfg hTInv
      refine ⟨hI, hQ, hF, hL, ?_⟩
      rw [hS]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [bv8_or_64_and_64]
      decide
  cases hLook : lookupActiveQueue bs.activeQueues qIdx with
  | none =>
    refine ⟨⟨hT'.1, ?_, ?_⟩, hRam, hT'.2.2.2.2⟩
    · intro p hp
      rw [hT'.2.1, hT'.2.2.1, hT'.2.2.2.1]
      exact hSound p hp
    · intro i q hqi hEn
      dsimp only at hqi ⊢
      rw [hT'.2.1] at hqi
      rw [hT'.2.2.1]
      exact hComp i q hqi hEn
  | some aq =>
    have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
    have hCore := markActiveQueueNeedsReset_core cfg.ram aq
    refine ⟨⟨hT'.1, ?_, ?_⟩, ?_, hT'.2.2.2.2⟩
    · intro p hp
      rw [hT'.2.1, hT'.2.2.1, hT'.2.2.2.1]
      rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
      · have ⟨hL, q, hq, hCfg, hPack, hLay⟩ := hSound (qIdx, aq) hMemAq
        exact ⟨hL, q, hq, hCore.1.trans hCfg, hCore.2.1.trans hPack, by rw [hCore.1]; exact hLay⟩
      · exact hSound p hOld
    · intro i q hqi hEn
      dsimp only at hqi ⊢
      rw [hT'.2.1] at hqi
      rw [hT'.2.2.1]
      by_cases hi : i = qIdx
      · subst hi
        have ⟨_, q0, hq0, hCfg0, hPack0, _⟩ := hSound (i, aq) hMemAq
        rw [hqi] at hq0; cases hq0
        exact ⟨markActiveQueueNeedsReset aq, lookupActiveQueue_upsert_eq _ _ _,
          hCore.1.trans hCfg0, hCore.2.1.trans hPack0⟩
      · rcases hComp i q hqi hEn with ⟨aqI, hLI, hCI, hPI⟩
        exact ⟨aqI, by rw [lookupActiveQueue_upsert_ne _ _ _ _ hi]; exact hLI, hCI, hPI⟩
    · intro p hp
      rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
      · exact hCore.2.2.2 (hRam (qIdx, aq) hMemAq)
      · exact hRam p hOld

@[oasis_helper] theorem stepMmioBridgedQueueOp_preserves_inFlight_ram
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepMmioBridgedQueueOp cfg pol bs qIdx op).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepMmioBridgedQueueOp
  cases hq : bs.transport.queues[qIdx]? with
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

@[oasis_helper] theorem stepMmioBridged_preserves_inFlight_ram
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (act : MmioAction) (memAvailIdx : Option (BitVec 16) := none)
    (hRam : ∀ p ∈ bs.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) :
    ∀ p ∈ (stepMmioBridged cfg pol bs act memAvailIdx).1.activeQueues,
      ActiveQueueInFlightRamValid cfg.ram p.2 := by
  unfold stepMmioBridged
  cases hOut : stepMmio cfg bs.transport act with
  | readOk _ _ | featuresRejected _ | rejected _ _ => exact hRam
  | ok t' =>
    rcases act with op | op <;> cases op
    case driver.writeReg offset width val =>
      dsimp only
      split
      · intro p hp; cases hp
      · split
        · cases hq : t'.queues[bs.transport.queueSelect.toNat]? with
          | none => exact hRam
          | some q =>
            intro p hp
            rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
            · cases hLook : lookupActiveQueue bs.activeQueues bs.transport.queueSelect.toNat with
              | none => exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
              | some existing =>
                dsimp only
                split
                · exact hRam (bs.transport.queueSelect.toNat, existing) (lookupActiveQueue_mem hLook)
                · exact initActiveQueueRuntime_inFlight_ram cfg.ram q t'.driverFeatures
            · exact hRam p hOld
        · split
          · exact hRam
          · split
            · intro p hp; exact hRam p (mem_eraseActiveQueue hp).2
            · split
              · cases lookupActiveQueue bs.activeQueues
                    (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                      (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD) with
                | none => exact hRam
                | some aq =>
                  cases aq with
                  | split st =>
                    exact stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol
                      { transport := t', activeQueues := bs.activeQueues } _ _ hRam
                  | packed st =>
                    exact stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol
                      { transport := t', activeQueues := bs.activeQueues } _ _ hRam
              · exact hRam
    case device.completeQueueReset qIdx =>
      intro p hp
      exact hRam p (mem_eraseActiveQueue hp).2
    case driver.readReg _ _ | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeResume _ =>
      exact hRam
    case device.completeSuspend _ =>
      dsimp only; split <;> exact hRam

private theorem stepMmio_deviceSignalNeedsReset_features_unchanged
    (cfg : MmioDeviceConfig) (st : MmioState) :
    (stepMmio cfg st (.device .signalNeedsReset)).state.featuresLocked = st.featuresLocked ∧
    (stepMmio cfg st (.device .signalNeedsReset)).state.driverFeatures = st.driverFeatures := by
  unfold stepMmio
  exact ⟨rfl, rfl⟩

/-- `latchMmioDeviceFault` leaves `featuresLocked` and `driverFeatures` unmodified (§2.1.2). -/
@[oasis_helper] theorem latchMmioDeviceFault_features_unchanged
    (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) :
    (latchMmioDeviceFault cfg bs qIdx).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (latchMmioDeviceFault cfg bs qIdx).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold latchMmioDeviceFault
  dsimp only
  split
  · exact stepMmio_deviceSignalNeedsReset_features_unchanged cfg bs.transport
  · exact ⟨rfl, rfl⟩

/-- `stepMmioBridgedQueueOp` leaves `featuresLocked` and `driverFeatures` unmodified (§2.2, §4.2). -/
@[oasis_helper] theorem stepMmioBridgedQueueOp_features_unchanged
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (qIdx : Nat) (op : BridgedQueueOp) :
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).1.transport.featuresLocked = bs.transport.featuresLocked ∧
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).1.transport.driverFeatures = bs.transport.driverFeatures := by
  unfold stepMmioBridgedQueueOp
  cases bs.transport.queues[qIdx]? with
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
              cases b <;> (dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_features_unchanged])
            | _ =>
              dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_features_unchanged]
        | packed st =>
          cases op with
          | split _ => exact ⟨rfl, rfl⟩
          | packed act =>
            dsimp only
            cases (stepPackedQueue pol cfg.ram st act).2 with
            | notified b =>
              cases b <;> (dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_features_unchanged])
            | _ =>
              dsimp only; split <;> simp [stepMmio_deviceSignalNeedsReset_features_unchanged]

private theorem stepMmioRead_features_unchanged
    (cfg : MmioDeviceConfig) (st : MmioState) (offset width : Nat) :
    (stepMmioRead cfg st offset width).state.featuresLocked = st.featuresLocked ∧
    (stepMmioRead cfg st offset width).state.driverFeatures = st.driverFeatures := by
  unfold stepMmioRead
  repeat (first | exact ⟨rfl, rfl⟩ | split | (cases st.configSpace.readLE? (offset - mmioRegisterLayout.size) width <;> exact ⟨rfl, rfl⟩) | (cases st.queues[st.queueSelect.toNat]? <;> exact ⟨rfl, rfl⟩) | (cases st.shmRegions[st.shmSel]? <;> exact ⟨rfl, rfl⟩))

private theorem writeMmioQueueAddrHalf_features_unchanged
    (st : MmioState) (upd : QueueSlotConfig → QueueSlotConfig) :
    (writeMmioQueueAddrHalf st upd).state.featuresLocked = st.featuresLocked ∧
    (writeMmioQueueAddrHalf st upd).state.driverFeatures = st.driverFeatures := by
  unfold writeMmioQueueAddrHalf
  dsimp only
  repeat (first | exact ⟨rfl, rfl⟩ | split)

private theorem stepMmio_preserves_features_locked_prop
    (P : Nat → Prop) (cfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction)
    (hTInv : MmioInv cfg st)
    (hPrev : st.featuresLocked = true → P st.driverFeatures)
    (hGuard : ∀ offset width val, act = .driver (.writeReg offset width val) →
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      offset = mmioOffset .status → width = 4 →
      st.status = STATUS_INIT_DRIVER → val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat →
      P st.driverFeatures) :
    (stepMmio cfg st act).state.featuresLocked = true →
    P (stepMmio cfg st act).state.driverFeatures := by
  rcases act with op | op <;> cases op
  case driver.readReg offset width =>
    have hEq := stepMmioRead_features_unchanged cfg st offset width
    simpa [stepMmio, hEq.1, hEq.2] using hPrev
  case device.signalUsed qIdx =>
    unfold stepMmio; dsimp only; split
    · exact hPrev
    · cases st.queues[qIdx]? with
      | none => exact hPrev
      | some _ => dsimp only; split <;> exact hPrev
  case device.updateConfig offset newBytes =>
    unfold stepMmio; dsimp only
    split
    · exact hPrev
    · split
      · cases (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes with
        | none => exact hPrev
        | some _ => exact hPrev
      · cases st.configSpace.deviceUpdate? offset newBytes with
        | none => exact hPrev
        | some _ =>
          dsimp only
          split <;> exact hPrev
  case device.signalNeedsReset =>
    exact hPrev
  case device.completeQueueReset qIdx =>
    unfold stepMmio; dsimp only
    split
    · exact hPrev
    · cases st.queues[qIdx]? with
      | none => exact hPrev
      | some _ => dsimp only; split <;> exact hPrev
  case device.completeSuspend succeeded =>
    unfold stepMmio; dsimp only
    split
    · cases succeeded <;> exact hPrev
    · exact hPrev
  case device.completeResume succeeded =>
    unfold stepMmio; dsimp only
    split
    · cases succeeded <;> exact hPrev
    · exact hPrev
  case driver.writeReg offset width val =>
    unfold stepMmio stepMmioWrite
    by_cases hPh : cfg.deviceId = MMIO_DEVICE_ID_PLACEHOLDER
    · simp only [hPh, beq_self_eq_true, ↓reduceIte]; exact hPrev
    · have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hPh
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · exact hPrev
        · cases st.configSpace.writeLE? (offset - mmioRegisterLayout.size) width val <;> exact hPrev
      · split
        · exact hPrev
        · rename_i hWA
          have hW4 : width = 4 := by
            by_cases h : width = 4
            · exact h
            · exfalso; apply hWA; simp [h]
          split
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · exact hPrev
          · split <;> exact hPrev
          · cases hCan : (!canWriteDriverFeatures st.status || st.featuresLocked) with
            | true => simp only [↓reduceIte]; exact hPrev
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
              simp only [Bool.or_eq_false_iff] at hCan
              intro hL; simp [hCan.2] at hL
          · split <;> exact hPrev
          · split <;> exact hPrev
          · cases st.queues[st.queueSelect.toNat]? with
            | none => exact hPrev
            | some _ => dsimp only; repeat (first | exact hPrev | split)
          · cases st.queues[st.queueSelect.toNat]? with
            | none => exact hPrev
            | some _ => dsimp only; repeat (first | exact hPrev | split)
          · split
            · exact hPrev
            · repeat (first | exact hPrev | split)
          · split <;> exact hPrev
          · cases hVal : validateStatusWrite st.status (BitVec.ofNat 32 val).toNat
                (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
                 driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
                (st.negotiated VIRTIO_F_SUSPEND) with
            | reset =>
              intro hL; simp [MmioStepOutcome.state, resetMmioState, initMmioState] at hL
            | suspendRequested _ | resumeRequested _ | failedLatched _ | featuresOkRejected _ | rejected _ => exact hPrev
            | advanced nextStatus =>
              intro hL
              simp only [MmioStepOutcome.state, Bool.or_eq_true] at hL ⊢
              rcases hL with hOld | hFok
              · exact hPrev hOld
              · rcases validateStatusWrite_advanced_featuresOk_cases st.status (val % U32_MOD) nextStatus _ _ hVal hFok with
                  ⟨hStDrv, hNewFok⟩ | hStFok
                · exact hGuard 0x070 width val rfl hPh rfl hW4 hStDrv hNewFok
                · have hWasLocked : st.featuresLocked = true :=
                    hTInv.2.1 (by rw [hStFok]; decide)
                  exact hPrev hWasLocked
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with descLo := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with descHi := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with driverLo := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with driverHi := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with deviceLo := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · have hEq := writeMmioQueueAddrHalf_features_unchanged st (fun slot => { slot with deviceHi := BitVec.ofNat 32 val })
            simpa [hEq.1, hEq.2] using hPrev
          · split <;> exact hPrev
          · repeat (first | exact hPrev | split | (cases st.queues[st.queueSelect.toNat]? <;> exact hPrev))
          · exact hPrev

@[oasis_helper] theorem stepMmioBridged_preserves_features_locked_prop
    (P : Nat → Prop) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (bs : MmioBridgedState) (act : MmioAction) (memAvailIdx : Option (BitVec 16))
    (hTInv : MmioInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true → P bs.transport.driverFeatures)
    (hGuard : ∀ offset width val, act = .driver (.writeReg offset width val) →
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      offset = mmioOffset .status → width = 4 →
      bs.transport.status = STATUS_INIT_DRIVER → val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat →
      P bs.transport.driverFeatures) :
    (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    P (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures := by
  have hStep := stepMmio_preserves_features_locked_prop P cfg bs.transport act hTInv hPrev hGuard
  unfold stepMmioBridged
  cases hOut : stepMmio cfg bs.transport act with
  | readOk _ t' | featuresRejected t' | rejected _ t' =>
    rw [hOut] at hStep; exact hStep
  | ok t' =>
    rw [hOut] at hStep; dsimp only [MmioStepOutcome.state] at hStep
    rcases act with op | op <;> cases op
    case driver.writeReg offset width val =>
      dsimp only
      split
      · exact hStep
      · split
        · cases t'.queues[bs.transport.queueSelect.toNat]? <;> exact hStep
        · split
          · exact hStep
          · split
            · exact hStep
            · split
              · let qIdx := if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                    (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD
                cases lookupActiveQueue bs.activeQueues qIdx with
                | none => exact hStep
                | some aq =>
                  cases aq with
                  | split st =>
                    have hQ := stepMmioBridgedQueueOp_features_unchanged cfg pol
                      { transport := t', activeQueues := bs.activeQueues }
                      (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                        (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD)
                      (.split (splitKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st memAvailIdx))
                    rw [hQ.1, hQ.2]; exact hStep
                  | packed st =>
                    have hQ := stepMmioBridgedQueueOp_features_unchanged cfg pol
                      { transport := t', activeQueues := bs.activeQueues }
                      (if hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                        (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD)
                      (.packed (packedKickActionFromNotify (hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA) (val % U32_MOD) st))
                    rw [hQ.1, hQ.2]; exact hStep
              · exact hStep
    case device.completeQueueReset _ | driver.readReg _ _ | device.signalUsed _ | device.updateConfig _ _ | device.signalNeedsReset
      | device.completeResume _ =>
      exact hStep
    case device.completeSuspend _ =>
      dsimp only; split
      · exact hPrev
      · exact hStep

private theorem stepMmioBridged_preserves_profile_features_locked
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (bs : MmioBridgedState) (act : MmioAction) (memAvailIdx : Option (BitVec 16))
    (hTInv : MmioInv cfg bs.transport)
    (hPrev : bs.transport.featuresLocked = true →
      profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps false = true)
    (hGuard : ∀ offset width val, act = .driver (.writeReg offset width val) →
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      offset = mmioOffset .status → width = 4 →
      bs.transport.status = STATUS_INIT_DRIVER → val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat →
      profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
        bs.transport.driverFeatures cfg.featureDeps false = true) :
    (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.featuresLocked = true →
    profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
      (stepMmioBridged cfg pol bs act memAvailIdx).1.transport.driverFeatures cfg.featureDeps false = true :=
  stepMmioBridged_preserves_features_locked_prop
    (fun df => profile.acceptedFeaturesValid .mmio cfg.offeredFeatures df cfg.featureDeps false = true)
    cfg pol bs act memAvailIdx hTInv hPrev hGuard

private theorem mmioBridgedInv_with_configBytes
    {cfg : MmioDeviceConfig} {bs : MmioBridgedState} (h : MmioBridgedInv cfg bs) (newBytes : List UInt8) :
    MmioBridgedInv cfg
      { bs with transport := { bs.transport with
        configSpace := { bs.transport.configSpace with deviceConfig := newBytes } } } := by
  rcases h with ⟨hT, hA, hE⟩
  exact ⟨hT, hA, hE⟩

private theorem mmioBridgedInv_applyQueueFeatureMask_of_unlocked
    {cfg : MmioDeviceConfig} {bs : MmioBridgedState} (h : MmioBridgedInv cfg bs)
    (allow : Nat → Bool)
    (hNoActive : bs.activeQueues = [])
    (hAllDis : ∀ (i : Nat) (q : QueueSlotConfig), bs.transport.queues[i]? = some q → q.enabled = false) :
    MmioBridgedInv cfg
      { bs with transport := { bs.transport with
        queues := applyQueueFeatureMask allow bs.transport.queues } } := by
  rcases h with ⟨⟨hQLen, hFok, hFeat, hQEn⟩, _, _⟩
  refine ⟨⟨?_, hFok, hFeat, ?_⟩, ?_, ?_⟩
  · dsimp only; rw [applyQueueFeatureMask_length]; exact hQLen
  · intro i q' hq' hEn
    dsimp only at hq'
    rcases applyQueueFeatureMask_bounds allow bs.transport.queues hq' with ⟨q, hq, hEnEq, _, _⟩
    rw [hAllDis i q hq] at hEnEq
    rw [hEnEq] at hEn; cases hEn
  · intro p hp; dsimp only at hp; rw [hNoActive] at hp; cases hp
  · intro i q' hq' hEn
    dsimp only at hq'
    rcases applyQueueFeatureMask_bounds allow bs.transport.queues hq' with ⟨q, hq, hEnEq, _, _⟩
    rw [hAllDis i q hq] at hEnEq
    rw [hEnEq] at hEn; cases hEn

private theorem mmioBridged_unlocked_queues_disabled
    {cfg : MmioDeviceConfig} {bs : MmioBridgedState} (h : MmioBridgedInv cfg bs)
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
      have hL := (hT.2.2.2 i q hq hEn).1
      rw [hUnl] at hL; cases hL

@[oasis_helper] theorem stepMmioBridged_featuresOk_preserves_queues
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (memAvailIdx : Option (BitVec 16))
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    {val : Nat} (hVal : val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat) :
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.queues =
      bs.transport.queues ∧
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.activeQueues =
      bs.activeQueues := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hNotQ : isMmioQueueConfigOffset (mmioOffset .status) = false := by decide
  have hNotReady : (mmioOffset .status == mmioOffset .queueReady) = false := by decide
  have hNotNotif : (mmioOffset .status == mmioOffset .queueNotify) = false := by decide
  have hBv : (BitVec.ofNat 32 val).toNat = STATUS_INIT_FEATURES_OK.toNat := by
    simpa [BitVec.toNat_ofNat, U32_MOD] using hVal
  by_cases hPh : cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER
  · unfold stepMmioBridged stepMmio stepMmioWrite
    simp [hPh]
  · cases hB : (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
        driverAcceptedFeaturesValid .mmio cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps)
    · unfold stepMmioBridged stepMmio stepMmioWrite
      simp [hPh, mmioRegisterABI, hBv, hSt, hB, hRej]
    · have hStep : stepMmio cfg bs.transport (.driver (.writeReg (mmioOffset .status) 4 val)) =
          .ok { bs.transport with
            status := STATUS_INIT_FEATURES_OK
            featuresLocked := true
            activated := bs.transport.activated || statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK
            suspendTransition := .none } := by
        unfold stepMmio stepMmioWrite
        have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
        simp only [hPh, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI, hBv, hSt, hB]
        rw [hAdv]
        simp [hFok]
      unfold stepMmioBridged
      rw [hStep]
      simp [hVal, hNe0, hNotReady, hNotNotif, hNotQ]

private theorem isMmioQueueReadyForPop_of_not_live {σ : Type}
    (ds : MmioDeviceState σ) (qIdx : Nat) (isPacked : Bool)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false) :
    isMmioQueueReadyForPop ds qIdx isPacked = false := by
  unfold isMmioQueueReadyForPop
  cases ds.bridged.transport.queues[qIdx]? with
  | none => rfl
  | some q =>
    cases isPacked <;> simp [canStepBridgedQueue, BridgedQueueOp.isSuspendDrainOp, hNotLive]

/-- Full inductive invariant for a bridged VirtIO 1.4 MMIO device (§4.2, §5):
    1. Static transport configuration complies with `profile` (`mmioConfigValid`).
    2. Phase 2 `MmioBridgedInv cfg ds.bridged` holds (including Phase 1a `layoutWF` on enabled queues).
    3. Every in-flight Split/Packed request's writable ranges lie within guest RAM `cfg.ram`.
    4. Once `FEATURES_OK` locks features (`featuresLocked = true`), `driverFeatures` satisfies
       `profile.acceptedFeaturesValid` (including all `deviceFeatureDeps`, §2.2, §6). -/
@[expose] def MmioDeviceInv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (ds : MmioDeviceState σ) : Prop :=
  profile.mmioConfigValid cfg = true ∧
  MmioBridgedInv cfg ds.bridged ∧
  (∀ p ∈ ds.bridged.activeQueues, ActiveQueueInFlightRamValid cfg.ram p.2) ∧
  (ds.bridged.transport.featuresLocked = true →
    profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
      ds.bridged.transport.driverFeatures cfg.featureDeps false = true)

@[oasis_helper] theorem initMmioDeviceState_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hCfg : profile.mmioConfigValid cfg = true) :
    MmioDeviceInv profile cfg (initMmioDeviceState proto cfg mem) := by
  unfold initMmioDeviceState
  dsimp only
  split
  · exact ⟨hCfg, initMmioBridgedState_inv cfg, (fun _ hp => by cases hp),
      (fun h => by simp [initMmioBridgedState, initMmioState] at h)⟩
  · exact ⟨hCfg, mmioBridgedInv_with_configBytes (initMmioBridgedState_inv cfg) _,
      (fun _ hp => by cases hp),
      (fun h => by simp [initMmioBridgedState, initMmioState] at h)⟩

@[oasis_helper] theorem stepMmioDevicePopSplit_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (availIdx availHead : BitVec 16) (directDescs indDescs : List (Nat × SplitDesc)) :
    MmioDeviceInv profile cfg (stepMmioDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.popAvail availIdx availHead directDescs indDescs))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDevicePopSplit, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDeviceCompleteSplit_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (headIdx : BitVec 16) :
    MmioDeviceInv profile cfg (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 := by
  have hQInv : ∀ op, MmioDeviceInv profile cfg
      { ds with bridged := (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx op).1 } := by
    intro op
    have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx op
    exact ⟨hInv.1,
      stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx op,
      stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepMmioDeviceCompleteSplit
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
                  have hL := latchMmioDeviceFault_preserves_inv cfg qIdx hInv.2.1 hInv.2.2.1
                  have hF := latchMmioDeviceFault_features_unchanged cfg ds.bridged qIdx
                  exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
                | completed devState' mem' usedLen =>
                  dsimp only
                  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
                    (.split (.completeUsed headIdx usedLen))
                  split <;> exact ⟨hInv.1,
                    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
                    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
                    by simpa [hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDeviceCheckSplitNotify_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (availFlags usedEvent : BitVec 16) :
    MmioDeviceInv profile cfg (stepMmioDeviceCheckSplitNotify cfg pol ds qIdx availFlags usedEvent).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.split (.checkUsedNotify availFlags usedEvent))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDeviceCheckSplitNotify, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDevicePopPacked_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc)) :
    MmioDeviceInv profile cfg (stepMmioDevicePopPacked cfg pol ds qIdx directDescs indDescs).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.popAvail directDescs indDescs))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDevicePopPacked, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDeviceCompletePacked_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    MmioDeviceInv profile cfg (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 := by
  have hQInv : ∀ op, MmioDeviceInv profile cfg
      { ds with bridged := (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx op).1 } := by
    intro op
    have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx op
    exact ⟨hInv.1,
      stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx op,
      stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx op hInv.2.2.1,
      by simpa [hF.1, hF.2] using hInv.2.2.2⟩
  unfold stepMmioDeviceCompletePacked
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
                  have hL := latchMmioDeviceFault_preserves_inv cfg qIdx hInv.2.1 hInv.2.2.1
                  have hF := latchMmioDeviceFault_features_unchanged cfg ds.bridged qIdx
                  exact ⟨hInv.1, hL.1, hL.2.1, by simpa [hF.1, hF.2] using hInv.2.2.2⟩
                | completed devState' mem' usedLen =>
                  dsimp only
                  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
                    (.packed (.completeUsed bufferId usedLen))
                  split <;> exact ⟨hInv.1,
                    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
                    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
                    by simpa [hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDeviceCheckPackedNotify_preserves_inv {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex) :
    MmioDeviceInv profile cfg (stepMmioDeviceCheckPackedNotify cfg pol ds qIdx mode eventOff).1 := by
  have hF := stepMmioBridgedQueueOp_features_unchanged cfg pol ds.bridged qIdx
    (.packed (.checkUsedNotify mode eventOff))
  exact ⟨hInv.1,
    stepMmioBridgedQueueOp_preserves_inv cfg pol hInv.2.1 qIdx _,
    stepMmioBridgedQueueOp_preserves_inFlight_ram cfg pol ds.bridged qIdx _ hInv.2.2.1,
    by simpa [stepMmioDeviceCheckPackedNotify, hF.1, hF.2] using hInv.2.2.2⟩

@[oasis_helper] theorem stepMmioDeviceQueue_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (act : DeviceQueueAction) :
    MmioDeviceInv profile cfg (stepMmioDeviceQueue proto cfg pol ds act).1 := by
  cases act with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp only [stepMmioDeviceQueue]
    split
    · exact hInv
    · exact stepMmioDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
  | completeSplit qIdx headIdx =>
    exact stepMmioDeviceCompleteSplit_preserves_inv profile proto cfg pol hInv qIdx headIdx
  | checkSplitNotify qIdx aFlags uEv =>
    exact stepMmioDeviceCheckSplitNotify_preserves_inv profile cfg pol hInv qIdx aFlags uEv
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    simp only [stepMmioDeviceQueue]
    split
    · exact hInv
    · have h1 := stepMmioDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
      exact serveSplit_step_prop
        (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
        (fun req => stepMmioDeviceCompleteSplit proto cfg pol
          (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
        (fun s => stepMmioDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
        h1
        (fun req _ => stepMmioDeviceCompleteSplit_preserves_inv profile proto cfg pol h1 qIdx req.headIdx)
        (fun req _ _ _ _ =>
          stepMmioDeviceCheckSplitNotify_preserves_inv profile cfg pol
            (stepMmioDeviceCompleteSplit_preserves_inv profile proto cfg pol h1 qIdx req.headIdx) qIdx aFlags uEv)
  | popPacked qIdx dDescs iDescs =>
    simp only [stepMmioDeviceQueue]
    split
    · exact hInv
    · exact stepMmioDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
  | completePacked qIdx bufId =>
    exact stepMmioDeviceCompletePacked_preserves_inv profile proto cfg pol hInv qIdx bufId
  | checkPackedNotify qIdx mode evOff =>
    exact stepMmioDeviceCheckPackedNotify_preserves_inv profile cfg pol hInv qIdx mode evOff
  | servePacked qIdx dDescs iDescs mode evOff =>
    simp only [stepMmioDeviceQueue]
    split
    · exact hInv
    · have h1 := stepMmioDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
      exact servePacked_step_prop
        (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs)
        (fun req => stepMmioDeviceCompletePacked proto cfg pol
          (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
        (fun s => stepMmioDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
        h1
        (fun req _ => stepMmioDeviceCompletePacked_preserves_inv profile proto cfg pol h1 qIdx req.bufferId)
        (fun req _ _ _ _ _ =>
          stepMmioDeviceCheckPackedNotify_preserves_inv profile cfg pol
            (stepMmioDeviceCompletePacked_preserves_inv profile proto cfg pol h1 qIdx req.bufferId) qIdx mode evOff)

@[oasis_helper] theorem stepMmioDevice_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {ds : MmioDeviceState σ} (hInv : MmioDeviceInv profile cfg ds)
    (act : MmioDeviceAction) :
    MmioDeviceInv profile cfg (stepMmioDevice profile proto cfg pol ds act).1 := by
  cases act with
  | transport tAct memAvailIdx =>
    unfold stepMmioDevice
    rcases tAct with op | op <;> cases op
    case device.updateConfig offset newBytes =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · exact hInv
      · exact ⟨hInv.1,
          stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
          stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
          stepMmioBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
            hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
    case driver.writeReg offset width val =>
      have hFallback : MmioDeviceInv profile cfg
          (let blockedProfileFeatures :=
            cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER &&
            offset == mmioOffset .status && width == 4 &&
            ds.bridged.transport.status == STATUS_INIT_DRIVER &&
            (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat &&
            !(profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
              profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
                ds.bridged.transport.driverFeatures cfg.featureDeps false)
          if blockedProfileFeatures then
            (ds, MmioDeviceStepResult.transportStep (.featuresRejected ds.bridged.transport) none)
          else
            let (b', tOut, kOut) := stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx
            let devState' :=
              match tOut, MmioAction.driver (.writeReg offset width val) with
              | .ok _, .driver (.writeReg offset width val) =>
                if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
                  proto.onEvent .reset ds.devState
                else if offset == mmioOffset .status && width == 4 &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat then
                  proto.onEvent (.featuresLocked b'.transport.driverFeatures) ds.devState
                else if isMmioQueueConfigOffset offset && width == 4 then
                  proto.onEvent (.queueReset ds.bridged.transport.queueSelect.toNat) ds.devState
                else
                  ds.devState
              | .ok _, .device (.completeQueueReset qIdx) => proto.onEvent (.queueReset qIdx) ds.devState
              | _, _ => ds.devState
            let (bFinal, tOutFinal) :=
              match MmioAction.driver (.writeReg offset width val), tOut with
              | .driver (.writeReg offset width val), .ok _ =>
                if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
                  let initBytes := proto.initConfigBytes cfg.configSpaceSize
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
                    (proto.queueAllowedAfterFeatures b'.transport.driverFeatures) b'.transport.queues
                  if qs' == b'.transport.queues then (b', tOut)
                  else
                    let t' := { b'.transport with queues := qs' }
                    ({ b' with transport := t' }, .ok t')
                else (b', tOut)
              | _, _ => (b', tOut)
            ({ bridged := bFinal, mem := ds.mem, devState := devState' }, MmioDeviceStepResult.transportStep tOutFinal kOut)).1 := by
        dsimp only
        split
        · exact hInv
        · rename_i hNotBlocked
          have hGuard : ∀ off w v, MmioAction.driver (.writeReg offset width val) = .driver (.writeReg off w v) →
              cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
              off = mmioOffset .status → w = 4 →
              ds.bridged.transport.status = STATUS_INIT_DRIVER → v % U32_MOD = STATUS_INIT_FEATURES_OK.toNat →
              profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
                ds.bridged.transport.driverFeatures cfg.featureDeps false = true := by
            intro off w v hEq hNotPh hOff hW hSt hVal
            cases hEq
            have hNeB : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hNotPh
            simp only [hNeB, hOff, hW, hSt, hVal, beq_self_eq_true, Bool.true_and,
              Bool.not_eq_true'] at hNotBlocked
            cases hP : (profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
              profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
                ds.bridged.transport.driverFeatures cfg.featureDeps false) with
            | false => exact False.elim (hNotBlocked hP)
            | true => exact (Bool.and_eq_true _ _).mp hP |>.2
          have hBrInv : MmioBridgedInv cfg (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1 :=
            stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx
          have hRam : ∀ p ∈ (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.activeQueues,
              ActiveQueueInFlightRamValid cfg.ram p.2 :=
            stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1
          have hFeat : (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.featuresLocked = true →
              profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
                (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).1.transport.driverFeatures
                cfg.featureDeps false = true :=
            stepMmioBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
              hInv.2.1.1 hInv.2.2.2 hGuard
          cases hTOut : (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).2.1 with
          | ok _ =>
            dsimp only
            split
            · split
              · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
              · exact ⟨hInv.1, mmioBridgedInv_with_configBytes hBrInv _, hRam, hFeat⟩
            · split
              · rename_i hCond
                simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hCond
                rcases hCond with ⟨⟨⟨⟨hOff, hW⟩, hSt⟩, hUnl⟩, hVal⟩
                subst hOff hW
                split
                · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
                · have hDis0 := mmioBridged_unlocked_queues_disabled hInv.2.1 hUnl
                  have hPres := stepMmioBridged_featuresOk_preserves_queues cfg pol ds.bridged memAvailIdx hSt hVal
                  have hNoAq : (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.activeQueues = [] :=
                    hPres.2.trans hDis0.1
                  have hAllDis : ∀ (i : Nat) (q : QueueSlotConfig),
                      (stepMmioBridged cfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.queues[i]? = some q →
                      q.enabled = false := by
                    rw [hPres.1]; exact hDis0.2
                  exact ⟨hInv.1, mmioBridgedInv_applyQueueFeatureMask_of_unlocked hBrInv _ hNoAq hAllDis, hRam, hFeat⟩
              · exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
          | readOk _ _ | featuresRejected _ | rejected _ _ =>
            exact ⟨hInv.1, hBrInv, hRam, hFeat⟩
      dsimp only
      by_cases hOff : offset ≥ mmioRegisterLayout.size
      · simp only [hOff, ↓reduceIte]
        cases proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
            (offset - mmioRegisterLayout.size) width val) ds.devState with
        | delegateTransport =>
          exact hFallback
        | handled dev' newBytes? =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width)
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
                    exact ⟨hInv.1, mmioBridgedInv_with_configBytes hInv.2.1 newBytes, hInv.2.2.1, hInv.2.2.2⟩
                  · simp only [↓reduceIte]; exact hInv
                · simp only [↓reduceIte]; exact hInv
            · simp only [↓reduceIte]; exact hInv
          · simp only [↓reduceIte]; exact hInv
        | rejectReadOnly =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
          · simp only [↓reduceIte]; exact hInv
        | rejectNotAllowed =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [Bool.false_eq_true, ↓reduceIte] <;> exact hInv
          · simp only [↓reduceIte]; exact hInv
      · simp only [hOff, ↓reduceIte]
        exact hFallback
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨hInv.1,
        stepMmioBridged_preserves_inv cfg pol hInv.2.1 _ memAvailIdx,
        stepMmioBridged_preserves_inFlight_ram cfg pol ds.bridged _ memAvailIdx hInv.2.2.1,
        stepMmioBridged_preserves_profile_features_locked profile cfg pol ds.bridged _ memAvailIdx
          hInv.2.1.1 hInv.2.2.2 (fun _ _ _ h => by cases h)⟩
  | queue qAct =>
    exact stepMmioDeviceQueue_preserves_inv profile proto cfg pol hInv qAct

/-- **Inductive MMIO Device Trace Invariant Preservation (§4.2, §5)**:
    any finite sequence of `MmioDeviceAction`s starting from a valid `MmioDeviceInv` state
    preserves `MmioDeviceInv`. -/
@[oasis_helper] theorem T_mmioDevice_trace_preserves_inv {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (acts : List MmioDeviceAction)
    (hInv : MmioDeviceInv profile cfg ds) :
    MmioDeviceInv profile cfg (runMmioDeviceTrace profile proto cfg pol ds acts).1 := by
  have hFold : ∀ (xs : List MmioDeviceAction) (cur : MmioDeviceState σ) (acc : List MmioDeviceStepResult),
      MmioDeviceInv profile cfg cur →
      MmioDeviceInv profile cfg
        (xs.foldl (fun (c, a) act =>
          let (c', r) := stepMmioDevice profile proto cfg pol c act
          (c', a ++ [r])) (cur, acc)).1 := by
    intro xs
    induction xs with
    | nil => intro cur acc h; exact h
    | cons a rest ih =>
      intro cur acc h
      exact ih _ _ (stepMmioDevice_preserves_inv profile proto cfg pol h a)
  exact hFold acts ds [] hInv

/-- **MMIO Full Reset Wiping Theorem (§2.4, §4.2.2.1)**:
    On any non-placeholder MMIO device (`cfg.deviceId ≠ 0`), writing `0` to MMIO `Status` wipes
    ALL active queues and in-flight requests, invokes `proto.onEvent .reset`, sets `status = 0`, and
    leaves guest `ByteMem` completely unmodified. -/
@[oasis_helper] theorem T_mmioDevice_reset_wipes_queues_and_resets_dev {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
    let (ds', _) := stepMmioDevice profile proto cfg pol ds
      (.transport (.driver (.writeReg (mmioOffset .status) 4 0)))
    ds'.bridged.transport.status = 0 ∧
    ds'.bridged.activeQueues = [] ∧
    activeQueueInFlightCount ds'.bridged.activeQueues qIdx = 0 ∧
    ds'.devState = proto.onEvent .reset ds.devState ∧
    ds'.mem = ds.mem := by
  have hT := (T_mmio_reset_complete cfg ds.bridged.transport hDev).1
  have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
  unfold stepMmioDevice stepMmioBridged
  simp only [hNotCfg, hT, hNe, Nat.zero_mod, beq_self_eq_true,
    Bool.and_self, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
  split <;> exact ⟨by simp [resetMmioState, initMmioState], rfl, rfl, trivial, trivial⟩

/-- **MMIO Per-Queue Reset Isolation Theorem (`VIRTIO_F_RING_RESET`, §2.6.1, §4.2.2.1)**:
    Completing a per-queue reset on a resetting MMIO queue `qIdx` erases `qIdx` (wiping all its
    in-flight requests), calls `proto.onEvent (.queueReset qIdx)`, leaves every sibling queue `j ≠ qIdx`
    intact, and leaves guest `ByteMem` unmodified. -/
@[oasis_helper] theorem T_mmioDevice_ring_reset_wipes_inflight_and_isolates_siblings {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let (ds', _) := stepMmioDevice profile proto cfg pol ds (.transport (.device (.completeQueueReset qIdx)))
    lookupActiveQueue ds'.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount ds'.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue ds'.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    ds'.devState = proto.onEvent (.queueReset qIdx) ds.devState ∧
    ds'.mem = ds.mem := by
  have hStep : stepMmio cfg ds.bridged.transport (.device (.completeQueueReset qIdx)) =
      .ok { ds.bridged.transport with
        queues := updateListAt ds.bridged.transport.queues qIdx (QueueSlotConfig.resetQueueOnly .mmio) } := by
    simp [stepMmio, hCanRst, hq, hRst]
  unfold stepMmioDevice stepMmioBridged
  simp only [hStep, Bool.false_eq_true, ↓reduceIte]
  exact ⟨lookupActiveQueue_erase_eq _ _,
         activeQueueInFlightCount_erase_eq _ _,
         fun j hj => lookupActiveQueue_erase_ne _ _ _ hj,
         trivial, trivial⟩

private theorem stepMmioBridgedQueueOp_not_live
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hNotLive : isDeviceLive bs.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain bs.transport.status bs.transport.suspendTransition = false)
    (hNotRaw : op.isRawReset = false) :
    stepMmioBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedNotOperational) := by
  unfold stepMmioBridgedQueueOp
  cases bs.transport.queues[qIdx]? with
  | none => simp [hNotRaw, hNotLive, hNoDrain]
  | some q => simp [canStepBridgedQueue, hNotRaw, hNotLive, hNoDrain]

/-- **MMIO Pre-`DRIVER_OK` / Non-Live Gating Theorem (§2.1.2, §3.4)**:
    Whenever `isDeviceLive = false` and `isDeviceSuspendingDrain = false`, EVERY `DeviceQueueAction`
    returns `.rejected` and leaves state and guest `ByteMem` completely unchanged. -/
@[oasis_helper] theorem T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNoDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let (ds', outcome) := stepMmioDevice profile proto cfg pol ds (.queue qAct)
    ds'.bridged = ds.bridged ∧
    ds'.mem = ds.mem ∧
    ds'.devState = ds.devState ∧
    outcome = .queueStep .rejected := by
  cases qAct with
  | popSplit qIdx aIdx aHead dDescs iDescs =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      isMmioQueueReadyForPop_of_not_live ds qIdx false hNotLive,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | completeSplit qIdx headIdx =>
    simp only [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCompleteSplit]
    cases ds.bridged.transport.queues[qIdx]? with
    | none => simp
    | some q => simp [canStepBridgedQueue, hNotLive, hNoDrain]
  | checkSplitNotify qIdx aFlags uEv =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCheckSplitNotify,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.checkUsedNotify aFlags uEv)) hNotLive hNoDrain rfl,
      classifyNotifyBridgeOutcome]
  | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      isMmioQueueReadyForPop_of_not_live ds qIdx false hNotLive,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.split (.popAvail aIdx aHead dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | popPacked qIdx dDescs iDescs =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      isMmioQueueReadyForPop_of_not_live ds qIdx true hNotLive,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]
  | completePacked qIdx bufId =>
    simp only [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCompletePacked]
    cases ds.bridged.transport.queues[qIdx]? with
    | none => simp
    | some q => simp [canStepBridgedQueue, hNotLive, hNoDrain]
  | checkPackedNotify qIdx mode evOff =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCheckPackedNotify,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.checkUsedNotify mode evOff)) hNotLive hNoDrain rfl,
      classifyNotifyBridgeOutcome]
  | servePacked qIdx dDescs iDescs mode evOff =>
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      isMmioQueueReadyForPop_of_not_live ds qIdx true hNotLive,
      stepMmioBridgedQueueOp_not_live cfg pol ds.bridged qIdx
        (.packed (.popAvail dDescs iDescs)) hNotLive hNoDrain rfl,
      classifyPopBridgeOutcome]

/-- **MMIO Device-Fault Propagation & Halting Theorem (§2.1.2, §3.2.1, §4.2.2)**:
    When `latchMmioDeviceFault` latches a device-protocol fault on a live MMIO device, it sets
    `VIRTIO_STATUS_DEVICE_NEEDS_RESET` AND `MMIO_INT_CONFIG_CHANGE` (`cfgIrq = true`), and
    halts ALL subsequent `DeviceQueueAction`s with `.rejected` while leaving
    guest `ByteMem` intact. -/
@[oasis_helper] theorem T_mmioDevice_fault_propagates_needs_reset_and_halts {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (nextAct : DeviceQueueAction)
    (hLive : isDeviceLive ds.bridged.transport.status = true) :
    let (b', cfgIrq) := latchMmioDeviceFault cfg ds.bridged qIdx
    let ds' : MmioDeviceState σ := { ds with bridged := b' }
    statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    isDeviceLive ds'.bridged.transport.status = false ∧
    cfgIrq = true ∧
    (ds'.bridged.transport.interruptStatus &&& MMIO_INT_CONFIG_CHANGE) = MMIO_INT_CONFIG_CHANGE ∧
    (stepMmioDevice profile proto cfg pol ds' (.queue nextAct)).2 = .queueStep .rejected ∧
    (stepMmioDevice profile proto cfg pol ds' (.queue nextAct)).1.mem = ds.mem := by
  dsimp only
  have hBits : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
               statusHasBit ds.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
    unfold isDeviceLive at hLive
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLive
    exact ⟨hLive.1.1.1, hLive.2⟩
  have hNrSet : statusHasBit (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
    unfold latchMmioDeviceFault
    simp only [hBits.2, Bool.not_false, ↓reduceIte, stepMmio, MmioStepOutcome.state]
    unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
    rw [bv8_or_64_and_64]
    decide
  have hNotLive' : isDeviceLive (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
    unfold isDeviceLive
    simp [hNrSet]
  have hNoDrain' : isDeviceSuspendingDrain (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
      (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
    unfold isDeviceSuspendingDrain
    simp [hNrSet]
  have hIrq : (latchMmioDeviceFault cfg ds.bridged qIdx).2 = true := by
    unfold latchMmioDeviceFault
    simp [hBits.1, hBits.2]
  have hCfgBit : ((latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.interruptStatus &&&
      MMIO_INT_CONFIG_CHANGE) = MMIO_INT_CONFIG_CHANGE := by
    unfold latchMmioDeviceFault
    simp only [hBits.2, Bool.not_false, ↓reduceIte, stepMmio, hBits.1, MmioStepOutcome.state]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases MMIO_INT_CONFIG_CHANGE.getLsbD i <;> simp
  have hBlocked := T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged profile proto cfg pol
    { ds with bridged := (latchMmioDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
  exact ⟨hNrSet, hNotLive', hIrq, hCfgBit, hBlocked.2.2.2, hBlocked.2.1⟩

/-- **MMIO Device-Profile Feature Enforcement Theorem (§2.2, §4.2, §6)**:
    Under `MmioDeviceInv profile cfg ds` (for ANY `profile`, including non-empty
    `deviceFeatureDeps`), once `FEATURES_OK` locks features, the negotiated `driverFeatures` is
    guaranteed to satisfy `DeviceProfileAcceptedFeaturesProp` (no undefined device-specific,
    PCI-only, or dependency-violating bit can ever be negotiated). -/
@[oasis_helper] theorem T_mmioDevice_profile_features_enforced {σ : Type}
    (profile : DeviceProfile) (cfg : MmioDeviceConfig) (ds : MmioDeviceState σ)
    (hInv : MmioDeviceInv profile cfg ds)
    (hLocked : ds.bridged.transport.featuresLocked = true) :
    DeviceProfileAcceptedFeaturesProp profile .mmio
      cfg.offeredFeatures ds.bridged.transport.driverFeatures cfg.featureDeps false :=
  (DeviceProfile.acceptedFeaturesValid_iff profile .mmio cfg.offeredFeatures
    ds.bridged.transport.driverFeatures cfg.featureDeps false).mp (hInv.2.2.2 hLocked)

/-- **MMIO `FEATURES_OK` Dynamic Profile-Enforcement Theorem (§2.2, §4.2, §5, §6)**:
    On any non-placeholder MMIO device, writing `STATUS_INIT_FEATURES_OK` from `STATUS_INIT_DRIVER`
    rejects with `.featuresRejected` and preserves state whenever `profile.offeredFeaturesValid`
    or `profile.acceptedFeaturesValid` fails. -/
@[oasis_helper] theorem T_mmioDevice_features_ok_enforces_profile {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hBad : profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false = false ∨
            profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps false = false) :
    let (ds', outcome) := stepMmioDevice profile proto cfg pol ds
      (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))
    ds' = ds ∧
    outcome = .transportStep (.featuresRejected ds.bridged.transport) none := by
  have hAndFalse :
      (profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
       profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
         ds.bridged.transport.driverFeatures cfg.featureDeps false) = false := by
    rcases hBad with h | h <;> simp [h]
  have hNe : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := by
    simp [bne_iff_ne, hDev]
  have hMod : STATUS_INIT_FEATURES_OK.toNat % U32_MOD = STATUS_INIT_FEATURES_OK.toNat := by decide
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
  unfold stepMmioDevice
  simp [hNotCfg, hNe, hSt, hMod, hAndFalse]

/-- **MMIO Halted-Queue Local `needsReset` Blocking Theorem (§2.1.2, §2.7, §2.8)**:
    Even if transport status is live, if the target active Split or Packed queue already has
    `st.needsReset = true`, `completeSplit` / `completePacked` return `.rejected`
    without invoking `proto` or mutating guest `ByteMem`. -/
@[oasis_helper] theorem T_mmioDevice_halted_queue_blocks_complete {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) :
    (∀ st headIdx,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.split st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0)) = true) →
      stepMmioDevice profile proto cfg pol ds (.queue (.completeSplit qIdx headIdx)) =
        (ds, .queueStep .rejected)) ∧
    (∀ st bufferId,
      lookupActiveQueue ds.bridged.activeQueues qIdx = some (.packed st) →
      st.needsReset = true →
      isDeviceLive ds.bridged.transport.status = true →
      (∃ q, ds.bridged.transport.queues[qIdx]? = some q ∧
            canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0)) = true) →
      stepMmioDevice profile proto cfg pol ds (.queue (.completePacked qIdx bufferId)) =
        (ds, .queueStep .rejected)) := by
  constructor
  · intro st headIdx hLook hNr hLive ⟨q, hq, hCan⟩
    have hCan' : canStepBridgedQueue ds.bridged.transport.status q
        (.split (.completeUsed headIdx 0)) ds.bridged.transport.suspendTransition = true := by
      simpa [canStepBridgedQueue, hLive] using hCan
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCompleteSplit, hq, hCan', hLook, hNr]
  · intro st bufferId hLook hNr hLive ⟨q, hq, hCan⟩
    have hCan' : canStepBridgedQueue ds.bridged.transport.status q
        (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition = true := by
      simpa [canStepBridgedQueue, hLive] using hCan
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDeviceCompletePacked, hq, hCan', hLook, hNr]

private theorem stepMmioDeviceCompleteSplit_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16)
    (hInv : MmioDeviceInv profile cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1.mem a = ds.mem a := by
  unfold stepMmioDeviceCompleteSplit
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

private theorem stepMmioDeviceCompletePacked_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hInv : MmioDeviceInv profile cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).1.mem a = ds.mem a := by
  unfold stepMmioDeviceCompletePacked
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

/-- **End-to-End MMIO Guest-RAM Spatial Confinement Theorem (§2.7.5.1, §2.8.15, §4.2, §5)**:
    Under `MmioDeviceInv profile cfg ds`, ANY `MmioDeviceAction` leaves every address outside
    `cfg.ram` completely unmodified. -/
@[oasis_helper] theorem T_mmioDevice_step_writes_confined_to_ram {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction)
    (hInv : MmioDeviceInv profile cfg ds)
    (a : Nat) (hOut : ¬ cfg.ram.ContainsAddr a) :
    (stepMmioDevice profile proto cfg pol ds act).1.mem a = ds.mem a := by
  cases act with
  | transport tAct _ =>
    unfold stepMmioDevice
    rcases tAct with op | op <;> cases op
    case device.updateConfig _ _ => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
    case driver.writeReg offset width val =>
      dsimp only
      by_cases hOff : offset ≥ mmioRegisterLayout.size
      · simp only [hOff, ↓reduceIte]
        cases proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
            (offset - mmioRegisterLayout.size) width val) ds.devState with
        | delegateTransport => simp only [Bool.false_eq_true, ↓reduceIte]; split <;> rfl
        | handled dev' newBytes? =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width)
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
          · simp only [↓reduceIte]
        | rejectReadOnly =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
        | rejectNotAllowed =>
          dsimp only
          cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [Bool.false_eq_true, ↓reduceIte]
          · simp only [↓reduceIte]
      · simp only [hOff, ↓reduceIte, Bool.false_eq_true]; split <;> rfl
    all_goals simp only [Bool.false_eq_true, ↓reduceIte]
  | queue qAct =>
    cases qAct with
    | popSplit _ _ _ _ _ => simp only [stepMmioDevice, stepMmioDeviceQueue]; split <;> rfl
    | completeSplit qIdx headIdx =>
      exact stepMmioDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol ds qIdx headIdx hInv a hOut
    | checkSplitNotify _ _ _ => rfl
    | serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv =>
      simp only [stepMmioDevice, stepMmioDeviceQueue]
      split
      · rfl
      · have h1 := stepMmioDevicePopSplit_preserves_inv profile cfg pol hInv qIdx aIdx aHead dDescs iDescs
        exact serveSplit_step_prop (P := fun s => s.mem a = ds.mem a)
          (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs)
          (fun req => stepMmioDeviceCompleteSplit proto cfg pol
            (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dDescs iDescs).1 qIdx req.headIdx)
          (fun s => stepMmioDeviceCheckSplitNotify cfg pol s qIdx aFlags uEv)
          rfl
          (fun req _ => stepMmioDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol _ qIdx req.headIdx h1 a hOut)
          (fun req _ _ _ _ => stepMmioDeviceCompleteSplit_writes_confined_to_ram profile proto cfg pol _ qIdx req.headIdx h1 a hOut)
    | popPacked _ _ _ => simp only [stepMmioDevice, stepMmioDeviceQueue]; split <;> rfl
    | completePacked qIdx bufId =>
      exact stepMmioDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol ds qIdx bufId hInv a hOut
    | checkPackedNotify _ _ _ => rfl
    | servePacked qIdx dDescs iDescs mode evOff =>
      simp only [stepMmioDevice, stepMmioDeviceQueue]
      split
      · rfl
      · have h1 := stepMmioDevicePopPacked_preserves_inv profile cfg pol hInv qIdx dDescs iDescs
        exact servePacked_step_prop (P := fun s => s.mem a = ds.mem a)
          (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs)
          (fun req => stepMmioDeviceCompletePacked proto cfg pol
            (stepMmioDevicePopPacked cfg pol ds qIdx dDescs iDescs).1 qIdx req.bufferId)
          (fun s => stepMmioDeviceCheckPackedNotify cfg pol s qIdx mode evOff)
          rfl
          (fun req _ => stepMmioDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol _ qIdx req.bufferId h1 a hOut)
          (fun req _ _ _ _ _ => stepMmioDeviceCompletePacked_writes_confined_to_ram profile proto cfg pol _ qIdx req.bufferId h1 a hOut)

/-- **MMIO `FEATURES_OK` `.featuresLocked` Lifecycle Hook Soundness (§2.2, §3.1.1, §4.2, §5)**:
    Symmetric MMIO proof that `.featuresLocked` runs iff `FEATURES_OK` succeeds. -/
@[oasis_helper] theorem T_mmioDevice_features_ok_onFeaturesLocked {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER) :
    (profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false = true →
     profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps false = true →
     deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps = true →
     driverAcceptedFeaturesValid .mmio cfg.offeredFeatures
       ds.bridged.transport.driverFeatures cfg.featureDeps = true →
     let (ds', _) := stepMmioDevice profile proto cfg pol ds
       (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))
     ds'.bridged.transport.featuresLocked = true ∧
     ds'.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
     ds'.devState = proto.onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState ∧
     ds'.mem = ds.mem) ∧
    (∀ tOut kOut,
      (stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))).2 =
        .transportStep tOut kOut →
      (∀ t', tOut ≠ .ok t') →
      (stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))).1.devState = ds.devState ∧
      (stepMmioDevice profile proto cfg pol ds (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))).1.mem = ds.mem) := by
  have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hPhNe : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDev
  have hMod : STATUS_INIT_FEATURES_OK.toNat % U32_MOD = STATUS_INIT_FEATURES_OK.toNat := by decide
  constructor
  · intro hPO hPA hTO hTA
    have hVal : validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true
        (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) =
        .advanced STATUS_INIT_FEATURES_OK := by
      cases (ds.bridged.transport.negotiated VIRTIO_F_SUSPEND) <;>
        decide
    have hFok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
    have hDok : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK = false := by decide
    have hStep : stepMmio cfg ds.bridged.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) =
        .ok { ds.bridged.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := ds.bridged.transport.activated
          suspendTransition := .none } := by
      unfold stepMmio stepMmioWrite
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI,
        show (BitVec.ofNat 32 STATUS_INIT_FEATURES_OK.toNat).toNat = STATUS_INIT_FEATURES_OK.toNat by decide,
        hSt, hTO, hTA, Bool.and_self]
      rw [hVal]
      simp [hFok, hDok]
    have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
    have hNotQ : isMmioQueueConfigOffset 112 = false := by decide
    have hBrEq : stepMmioBridged cfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) none =
        ({ transport := { ds.bridged.transport with
            status := STATUS_INIT_FEATURES_OK
            featuresLocked := true
            activated := ds.bridged.transport.activated
            suspendTransition := .none }
           activeQueues := ds.bridged.activeQueues },
         .ok { ds.bridged.transport with
            status := STATUS_INIT_FEATURES_OK
            featuresLocked := true
            activated := ds.bridged.transport.activated
            suspendTransition := .none },
         none) := by
      unfold stepMmioBridged
      rw [hStep]
      simp [hNotQ, mmioRegisterABI, hMod, hNe0]
    have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
    unfold stepMmioDevice
    dsimp only
    rw [hBrEq]
    simp only [hNotCfg, hPhNe, hSt, hMod, hPO, hPA, hNe0, beq_self_eq_true,
      Bool.and_self, Bool.and_true, Bool.not_true, Bool.false_eq_true,
      Bool.and_false, ↓reduceIte]
    split
    · split <;> exact ⟨rfl, rfl, trivial, trivial⟩
    · exact ⟨rfl, rfl, trivial, trivial⟩
  · intro tOut kOut hRes hNotOk
    have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
    unfold stepMmioDevice at hRes ⊢
    dsimp only at hRes ⊢
    simp only [hNotCfg, hPhNe, hSt, hMod, beq_self_eq_true, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
    by_cases hOk :
        (profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
         profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
           ds.bridged.transport.driverFeatures cfg.featureDeps false) = true
    · simp only [hOk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hRes ⊢
      rcases hBr : stepMmioBridged cfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) with
        ⟨bs', tOut', kOut'⟩
      dsimp only at hRes ⊢
      cases tOut' with
      | ok t' =>
        simp only [hBr] at hRes
        repeat (first | (split at hRes) | (injection hRes with hEq _; exact False.elim (hNotOk _ hEq.symm)))
      | readOk _ _ | featuresRejected _ | rejected _ _ => exact ⟨rfl, trivial⟩
    · simp only [Bool.eq_false_iff.mpr hOk, Bool.not_false, ↓reduceIte]
      exact ⟨trivial, trivial⟩

/-- **MMIO `STATUS_SUSPENDING` Drain Soundness (§3.4.2, §4.2, §5)**:
    Symmetric MMIO proof that during `isDeviceSuspendingDrain = true`, new-buffer pops/serves are
    blocked while protocol faults still latch `DEVICE_NEEDS_RESET` + `MMIO_INT_CONFIG_CHANGE`
    and halt all subsequent queue operations. -/
@[oasis_helper] theorem T_mmioDevice_suspending_drain_sound {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (hDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = true) :
    (∀ qIdx aIdx aHead dDescs iDescs,
      stepMmioDevice profile proto cfg pol ds (.queue (.popSplit qIdx aIdx aHead dDescs iDescs)) =
        (ds, .queueStep .rejected)) ∧
    (∀ qIdx aIdx aHead dDescs iDescs aFlags uEv,
      stepMmioDevice profile proto cfg pol ds (.queue (.serveSplit qIdx aIdx aHead dDescs iDescs aFlags uEv)) =
        (ds, .queueStep .rejected)) ∧
    (∀ qIdx dDescs iDescs,
      stepMmioDevice profile proto cfg pol ds (.queue (.popPacked qIdx dDescs iDescs)) =
        (ds, .queueStep .rejected)) ∧
    (∀ qIdx dDescs iDescs mode evOff,
      stepMmioDevice profile proto cfg pol ds (.queue (.servePacked qIdx dDescs iDescs mode evOff)) =
        (ds, .queueStep .rejected)) ∧
    (∀ qIdx nextAct,
      let (b', cfgIrq) := latchMmioDeviceFault cfg ds.bridged qIdx
      let ds' : MmioDeviceState σ := { ds with bridged := b' }
      statusHasBit ds'.bridged.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      isDeviceSuspendingDrain ds'.bridged.transport.status ds'.bridged.transport.suspendTransition = false ∧
      cfgIrq = true ∧
      (stepMmioDevice profile proto cfg pol ds' (.queue nextAct)).2 = .queueStep .rejected) := by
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
      stepMmioBridgedQueueOp cfg pol ds.bridged qIdx op = (ds.bridged, .blockedNotOperational) := by
    intro qIdx op hNR hND
    unfold stepMmioBridgedQueueOp
    cases ds.bridged.transport.queues[qIdx]? <;>
      simp [canStepBridgedQueue, hNotLive, hNR, hND]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro qIdx aIdx aHead dDescs iDescs
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      isMmioQueueReadyForPop_of_not_live ds qIdx false hNotLive,
      hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx aIdx aHead dDescs iDescs aFlags uEv
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopSplit,
      isMmioQueueReadyForPop_of_not_live ds qIdx false hNotLive,
      hBlockOp qIdx (.split (.popAvail aIdx aHead dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      isMmioQueueReadyForPop_of_not_live ds qIdx true hNotLive,
      hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx dDescs iDescs mode evOff
    simp [stepMmioDevice, stepMmioDeviceQueue, stepMmioDevicePopPacked,
      isMmioQueueReadyForPop_of_not_live ds qIdx true hNotLive,
      hBlockOp qIdx (.packed (.popAvail dDescs iDescs)) rfl rfl,
      classifyPopBridgeOutcome]
  · intro qIdx nextAct
    have hNrSet : statusHasBit (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
      unfold latchMmioDeviceFault
      simp only [hParts.2.2, Bool.not_false, ↓reduceIte, stepMmio, MmioStepOutcome.state]
      unfold statusHasBit VIRTIO_STATUS_DEVICE_NEEDS_RESET
      rw [bv8_or_64_and_64]; decide
    have hNotLive' : isDeviceLive (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status = false := by
      unfold isDeviceLive; simp [hNrSet]
    have hNoDrain' : isDeviceSuspendingDrain (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.status
        (latchMmioDeviceFault cfg ds.bridged qIdx).1.transport.suspendTransition = false := by
      unfold isDeviceSuspendingDrain; simp [hNrSet]
    have hIrq : (latchMmioDeviceFault cfg ds.bridged qIdx).2 = true := by
      unfold latchMmioDeviceFault; simp [hParts.1, hParts.2.2]
    have hBlk := T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged profile proto cfg pol
      { ds with bridged := (latchMmioDeviceFault cfg ds.bridged qIdx).1 } nextAct hNotLive' hNoDrain'
    exact ⟨hNrSet, hNoDrain', hIrq, hBlk.2.2.2⟩

end LeanVirtio.Device
