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
# VirtIO 1.4 MMIO Transport Core Invariant & Reset Proofs (§4.2)

Core `MmioInv` preservation, `mmioRegisterABI`, and complete reset (`T_mmio_reset_complete`)
shared by `Transport.Runtime` and `Device.*`.
-/

module

public import LeanVirtio.Spec.Transport.Mmio
import LeanVirtio.Proofs.Lifecycle
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

-- Literal §4.2.2 ABI check, also used to reduce concrete offsets in proofs.
@[oasis_helper] theorem mmioRegisterABI :
    mmioOffset .magicValue = 0x000 ∧
    mmioOffset .version = 0x004 ∧
    mmioOffset .deviceId = 0x008 ∧
    mmioOffset .vendorId = 0x00C ∧
    mmioOffset .deviceFeatures = 0x010 ∧
    mmioOffset .deviceFeaturesSel = 0x014 ∧
    mmioOffset .driverFeatures = 0x020 ∧
    mmioOffset .driverFeaturesSel = 0x024 ∧
    mmioOffset .queueSel = 0x030 ∧
    mmioOffset .queueSizeMax = 0x034 ∧
    mmioOffset .queueSize = 0x038 ∧
    mmioOffset .queueReady = 0x044 ∧
    mmioOffset .queueNotify = 0x050 ∧
    mmioOffset .interruptStatus = 0x060 ∧
    mmioOffset .interruptAck = 0x064 ∧
    mmioOffset .status = 0x070 ∧
    mmioOffset .queueDescLow = 0x080 ∧
    mmioOffset .queueDescHigh = 0x084 ∧
    mmioOffset .queueDriverLow = 0x090 ∧
    mmioOffset .queueDriverHigh = 0x094 ∧
    mmioOffset .queueDeviceLow = 0x0A0 ∧
    mmioOffset .queueDeviceHigh = 0x0A4 ∧
    mmioOffset .shmSel = 0x0AC ∧
    mmioOffset .shmLenLow = 0x0B0 ∧
    mmioOffset .shmLenHigh = 0x0B4 ∧
    mmioOffset .shmBaseLow = 0x0B8 ∧
    mmioOffset .shmBaseHigh = 0x0BC ∧
    mmioOffset .queueReset = 0x0C0 ∧
    mmioOffset .configGeneration = 0x0FC ∧
    mmioRegisterLayout.size = 0x100 := by decide

/-! ## 1. Inductive Safety & Conformance Invariant (`MmioInv`) -/

/-- Full inductive invariant for the VirtIO MMIO transport state machine (§4.2):
    1. Queue count remains fixed at `cfg.queueMaxSizes.length`.
    2. `FEATURES_OK` implies `featuresLocked = true` and valid modern MMIO features
       (including absence of PCI-only features `SR_IOV`, `NOTIF_CONFIG_DATA`, `ADMIN_VQ`).
    3. Every ready queue (`QueueReady = 1`) satisfies `q.sizeValueValid` and Phase 1a
       `VqConfig.layoutWF (q.toVqConfig st.driverFeatures) cfg.ram = true`. -/
@[expose] def MmioInv (cfg : MmioDeviceConfig) (st : MmioState) : Prop :=
  st.queues.length = cfg.queueMaxSizes.length ∧
  (statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true → st.featuresLocked = true) ∧
  (st.featuresLocked = true →
    deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps = true ∧
    driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps = true) ∧
  (∀ (i : Nat) (q : QueueSlotConfig), st.queues[i]? = some q → q.enabled = true →
    st.featuresLocked = true ∧
    q.sizeValueValid st.driverFeatures q.size = true ∧
    (q.toVqConfig st.driverFeatures).layoutWF cfg.ram = true)

@[oasis_helper] theorem initMmioState_inv (cfg : MmioDeviceConfig) :
    MmioInv cfg (initMmioState cfg) := by
  refine ⟨initQueueSlots_length .mmio cfg.queueMaxSizes, ?_, ?_, ?_⟩
  · intro h; simp [initMmioState, statusHasBit, VIRTIO_STATUS_FEATURES_OK] at h
  · intro h; simp [initMmioState] at h
  · intro i q hq hEn
    have hDis := (initQueueSlots_all_disabled .mmio cfg.queueMaxSizes i hq).1
    simp [hDis] at hEn

@[oasis_helper] theorem resetMmioState_inv (cfg : MmioDeviceConfig) (cs : ConfigSpaceState .mmio) :
    MmioInv cfg (resetMmioState cfg cs) := by
  simpa [resetMmioState, MmioInv] using initMmioState_inv cfg

/-! ## 2. Target Theorem 1: Complete Reset & 32-Bit Truncation Protection -/

/-- **Target Theorem 1 (MMIO Complete Reset, §2.4, §4.2.2.1)**:
    On any non-placeholder MMIO device (`cfg.deviceId ≠ 0`), writing `0` to `Status`
    (`0x070`, width 4) from ANY MMIO state restores status, feature negotiation, selectors,
    `SHMSel`, `InterruptStatus`, `queueSelect`, `activated`, and all queue
    `QueueReady`/`QueueReset`/size/ring addresses to clean initial defaults. -/
@[oasis_helper] theorem T_mmio_reset_complete (cfg : MmioDeviceConfig) (st : MmioState)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
    let out := stepMmio cfg st (.driver (.writeReg (mmioOffset .status) 4 0))
    out = .ok (resetMmioState cfg st.configSpace) ∧
    out.state.status = 0#8 ∧
    out.state.driverFeatures = 0 ∧
    out.state.featuresLocked = false ∧
    out.state.deviceFeaturesSelWritten = false ∧
    out.state.driverFeaturesSelWritten = false ∧
    out.state.shmSel = 0#32 ∧
    out.state.interruptStatus = 0#32 ∧
    out.state.queueSelect = 0#32 ∧
    out.state.activated = false ∧
    (∀ (i : Nat) (q : QueueSlotConfig), out.state.queues[i]? = some q →
      q.enabled = false ∧ q.resetting = false ∧ q.size = 0 ∧
      q.descAddr = 0#64 ∧ q.driverAreaAddr = 0#64 ∧ q.deviceAreaAddr = 0#64) := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hStep : stepMmio cfg st (.driver (.writeReg (mmioOffset .status) 4 0)) =
      .ok (resetMmioState cfg st.configSpace) := by
    simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF,
      validateStatusWrite_zero_always_resets]
  refine ⟨hStep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · intro i q hq
    simp only [hStep, MmioStepOutcome.state, resetMmioState, initMmioState] at hq
    have h := initQueueSlots_all_disabled .mmio cfg.queueMaxSizes i hq
    have hSz : q.size = 0 := by
      unfold initQueueSlots at hq
      rw [List.getElem?_zipWith] at hq
      cases hi1 : (List.range cfg.queueMaxSizes.length)[i]? with
      | none => simp [hi1] at hq
      | some idx =>
        cases hi2 : cfg.queueMaxSizes[i]? with
        | none => simp [hi1, hi2] at hq
        | some ms =>
          simp [hi1, hi2] at hq
          subst hq
          rfl
    refine ⟨h.1, h.2.1, hSz, ?_, ?_, ?_⟩
    · simp [QueueSlotConfig.descAddr, assembleAddr64, h.2.2.1, h.2.2.2.1]
    · simp [QueueSlotConfig.driverAreaAddr, assembleAddr64, h.2.2.2.2.1, h.2.2.2.2.2.1]
    · simp [QueueSlotConfig.deviceAreaAddr, assembleAddr64, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]


/-! ## 5. Trace-Level Inductive Preservation (`MmioInv`) & Resize Bounds -/

private theorem writeMmioQueueAddrHalf_preserves_inv
    (cfg : MmioDeviceConfig) {st : MmioState} (hInv : MmioInv cfg st)
    (upd : QueueSlotConfig → QueueSlotConfig)
    (hPresEn : ∀ q, (upd q).enabled = q.enabled) :
    MmioInv cfg (writeMmioQueueAddrHalf st upd).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ⟩
  unfold writeMmioQueueAddrHalf
  dsimp only
  cases hq0 : st.queues[st.queueSelect.toNat]? with
  | none => exact ⟨hLen, hFL, hFV, hQ⟩
  | some q0 =>
    by_cases hEn0 : q0.enabled = true
    · simp only [hEn0, ↓reduceIte, MmioStepOutcome.state]
      exact ⟨hLen, hFL, hFV, hQ⟩
    · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_true, ↓reduceIte, MmioStepOutcome.state]
        refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
        intro i q hqi hEn
        rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i upd hqi with
          ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
        · rw [hq0] at hPrev; cases hPrev
          rw [hPresEn] at hEn
          exact absurd hEn hEn0
        · exact hQ i q hOld hEn
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
        exact ⟨hLen, hFL, hFV, hQ⟩

private theorem stepMmioWrite_preserves_inv
    (cfg : MmioDeviceConfig) {st : MmioState} (hInv : MmioInv cfg st) (offset width val : Nat) :
    MmioInv cfg (stepMmioWrite cfg st offset width val).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ⟩
  have hInv0 : MmioInv cfg st := ⟨hLen, hFL, hFV, hQ⟩
  unfold stepMmioWrite
  split
  · exact hInv0
  · split
    · split
      · exact hInv0
      · split
        · exact ⟨hLen, hFL, hFV, hQ⟩
        · exact hInv0
    · split
      · exact hInv0
      · split
        all_goals try exact hInv0
        all_goals try exact ⟨hLen, hFL, hFV, hQ⟩
        all_goals try (split <;> exact ⟨hLen, hFL, hFV, hQ⟩)
        all_goals try exact writeMmioQueueAddrHalf_preserves_inv cfg hInv0 _ (fun _ => rfl)
        -- 0x020 DriverFeatures
        · by_cases hBlock : (!canWriteDriverFeatures st.status || st.featuresLocked) = true
          · simp only [hBlock, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
          · simp only [hBlock, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
            have hNotLock : st.featuresLocked = false := by
              cases hL : st.featuresLocked with
              | false => rfl
              | true => simp [hL] at hBlock
            refine ⟨hLen, ?_, ?_, ?_⟩
            · intro hF; exact absurd (hFL hF) (by simp [hNotLock])
            · intro hL; simp [hNotLock] at hL
            · intro i q hqi hEn
              exact absurd (hQ i q hqi hEn).1 (by simp [hNotLock])
        -- 0x038 QueueSize
        · dsimp only
          cases hq0 : st.queues[st.queueSelect.toNat]? with
          | none => exact hInv0
          | some q0 =>
            by_cases hEn0 : q0.enabled = true
            · simp only [hEn0, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
            · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
              · by_cases hSz : q0.sizeValueValid st.driverFeatures (BitVec.ofNat 32 val).toNat = true
                · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, ↓reduceIte, MmioStepOutcome.state]
                  refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
                  intro i q hqi hEn
                  rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                      (fun slot => { slot with size := (BitVec.ofNat 32 val).toNat }) hqi with
                    ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
                  · rw [hq0] at hPrev; cases hPrev
                    exact absurd hEn hEn0
                  · exact hQ i q hOld hEn
                · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
                  exact hInv0
              · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
                exact hInv0
        -- 0x044 QueueReady
        · dsimp only
          cases hq0 : st.queues[st.queueSelect.toNat]? with
          | none => exact hInv0
          | some q0 =>
            by_cases hw0 : (BitVec.ofNat 32 val == 0#32) = true
            · simp only [hw0, ↓reduceIte]
              split
              · exact hInv0
              · simp only [MmioStepOutcome.state]
                refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
                intro i q hqi hEn
                rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                    (fun slot => { slot with enabled := false }) hqi with
                  ⟨rfl, _, _, rfl⟩ | ⟨_, hOld⟩
                · simp at hEn
                · exact hQ i q hOld hEn
            · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
              by_cases hw1 : (BitVec.ofNat 32 val == 1#32) = true
              · simp only [hw1, ↓reduceIte]
                by_cases hEn0 : q0.enabled = true
                · simp only [hEn0, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
                · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
                  · by_cases hCan : q0.canEnable st.driverFeatures cfg.ram = true
                    · simp only [hEn0, hMut, hCan, Bool.false_eq_true, Bool.not_true, ↓reduceIte, MmioStepOutcome.state]
                      have hFStatus : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
                        unfold QueueSlotConfig.canMutateConfig at hMut
                        simp only [Bool.and_eq_true] at hMut
                        exact hMut.1.1.1.1.2
                      have hLocked : st.featuresLocked = true := hFL hFStatus
                      unfold QueueSlotConfig.canEnable at hCan
                      simp only [Bool.and_eq_true] at hCan
                      refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
                      intro i q hqi hEn
                      rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                          (fun slot => { slot with enabled := true, resetting := false }) hqi with
                        ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
                      · rw [hq0] at hPrev; cases hPrev
                        exact ⟨hLocked, hCan.1, hCan.2⟩
                      · exact hQ i q hOld hEn
                    · simp only [hEn0, hMut, hCan, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
                      exact hInv0
                  · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
                    exact hInv0
              · simp only [hw1, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
        -- 0x050 QueueNotify
        · dsimp only
          split
          · exact hInv0
          · split
            · split
              · split <;> exact hInv0
              · exact hInv0
            · exact hInv0
        -- 0x064 InterruptACK
        · dsimp only
          split
          · exact hInv0
          · exact ⟨hLen, hFL, hFV, hQ⟩
        -- 0x070 Status
        · dsimp only
          cases hVal : validateStatusWrite st.status (BitVec.ofNat 32 val).toNat
              (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
               driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
              (st.negotiated VIRTIO_F_SUSPEND) with
          | reset => exact resetMmioState_inv cfg st.configSpace
          | advanced nextStatus =>
            dsimp only [MmioStepOutcome.state]
            have ⟨hStep, _, hAcc⟩ := T_lifecycle_status_monotonic hVal
            refine ⟨hLen, ?_, ?_, ?_⟩
            · intro hF; simp [hF]
            · intro hL
              simp only [Bool.or_eq_true] at hL
              rcases hL with hOld | hNewF
              · exact hFV hOld
              · rcases hStep with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hPrev, rfl⟩
                · simp [STATUS_INIT_ACK, statusHasBit, VIRTIO_STATUS_ACKNOWLEDGE, VIRTIO_STATUS_FEATURES_OK] at hNewF
                · simp [STATUS_INIT_DRIVER, statusHasBit, VIRTIO_STATUS_ACKNOWLEDGE, VIRTIO_STATUS_DRIVER, VIRTIO_STATUS_FEATURES_OK] at hNewF
                · have hA := hAcc rfl
                  simp only [Bool.and_eq_true] at hA
                  exact hA
                · have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
                    rw [hPrev]; decide
                  exact hFV (hFL hOldF)
            · intro i q hqi hEn
              have ⟨hL0, hSz0, hLay0⟩ := hQ i q hqi hEn
              exact ⟨by simp [hL0], hSz0, hLay0⟩
          | suspendRequested nextStatus =>
            dsimp only [MmioStepOutcome.state]
            have ⟨hCur, _, _⟩ := validateStatusWrite_suspendRequested_eq hVal
            have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
              rw [hCur]; decide
            exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ⟩
          | resumeRequested nextStatus =>
            dsimp only [MmioStepOutcome.state]
            have ⟨hCur, _, _⟩ := validateStatusWrite_resumeRequested_eq hVal
            have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
              rw [hCur]; decide
            exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ⟩
          | failedLatched nextStatus =>
            dsimp only [MmioStepOutcome.state]
            have hEq := validateStatusWrite_failedLatched_eq hVal
            refine ⟨hLen, ?_, hFV, hQ⟩
            intro hF
            rw [hEq] at hF
            have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
              simpa [statusHasBit, VIRTIO_STATUS_FAILED, VIRTIO_STATUS_FEATURES_OK, bv8_or_128_and_8] using hF
            exact hFL hOldF
          | featuresOkRejected nextStatus =>
            dsimp only [MmioStepOutcome.state]
            rw [validateStatusWrite_featuresOkRejected_eq hVal]
            exact ⟨hLen, hFL, hFV, hQ⟩
          | rejected err => exact hInv0
        -- 0x0C0 QueueReset
        · by_cases hNoRst : (!st.negotiated VIRTIO_F_RING_RESET) = true
          · simp only [hNoRst, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
          · by_cases hv1 : (BitVec.ofNat 32 val != 1#32) = true
            · simp only [hNoRst, hv1, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
            · by_cases hNoRstSt : (!canResetQueueStatus st.status) = true
              · simp only [hNoRst, hv1, hNoRstSt, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
              · simp only [hNoRst, hv1, hNoRstSt, Bool.false_eq_true, ↓reduceIte]
                cases hq0 : st.queues[st.queueSelect.toNat]? with
                | none => exact hInv0
                | some q0 =>
                  by_cases hZero : (q0.maxSize == 0) = true
                  · simp only [hZero, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
                  · simp only [hZero, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
                    refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
                    intro i q hqi hEn
                    rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                        (fun slot => { slot with resetting := true }) hqi with
                      ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
                    · have ⟨hL0, hSz0, hLay0⟩ := hQ st.queueSelect.toNat qPrev hPrev hEn
                      exact ⟨hL0, hSz0, hLay0⟩
                    · exact hQ i q hOld hEn

@[model_check "config.access.pre_features_ok_read_only",
  model_check "lifecycle.notify.no_before_driver_ok", oasis_helper]
theorem stepMmio_preserves_inv (cfg : MmioDeviceConfig) {st : MmioState}
    (hInv : MmioInv cfg st) (act : MmioAction) :
    MmioInv cfg (stepMmio cfg st act).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ⟩
  have hInv0 : MmioInv cfg st := ⟨hLen, hFL, hFV, hQ⟩
  rcases act with op | op <;> cases op
  case driver.readReg offset width =>
    simp only [stepMmio]
    unfold stepMmioRead
    repeat (first | exact hInv0 | split)
  case driver.writeReg offset width val =>
    exact stepMmioWrite_preserves_inv cfg hInv0 offset width val
  case device.signalUsed queueIdx =>
    simp only [stepMmio]
    repeat (first | exact ⟨hLen, hFL, hFV, hQ⟩ | split)
  case device.updateConfig offset newBytes =>
    simp only [stepMmio]
    repeat (first | exact ⟨hLen, hFL, hFV, hQ⟩ | split)
  case device.signalNeedsReset =>
    simp only [stepMmio]
    have hFL' : statusHasBit (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) VIRTIO_STATUS_FEATURES_OK = true →
        st.featuresLocked = true := by
      intro hF
      have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
        simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
      exact hFL hOldF
    exact ⟨hLen, hFL', hFV, hQ⟩
  case device.completeQueueReset queueIdx =>
    simp only [stepMmio]
    split
    · exact hInv0
    · split
      · split
        · simp only [MmioStepOutcome.state]
          refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
          intro i q hqi hEn
          rcases updateListAt_getElem?_cases st.queues queueIdx i (QueueSlotConfig.resetQueueOnly .mmio) hqi with
            ⟨rfl, _, _, rfl⟩ | ⟨_, hOld⟩
          · simp [QueueSlotConfig.resetQueueOnly] at hEn
          · exact hQ i q hOld hEn
        · exact hInv0
      · exact hInv0
  case device.completeSuspend succeeded =>
    simp only [stepMmio]
    split
    · rename_i hPend
      simp only [Bool.and_eq_true, beq_iff_eq] at hPend
      cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
        refine ⟨hLen, ?_, hFV, hQ⟩
        intro hF
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
        exact hFL hOldF
      · simp only [↓reduceIte, MmioStepOutcome.state]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ⟩
    · exact hInv0
  case device.completeResume succeeded =>
    simp only [stepMmio]
    split
    · rename_i hPend
      simp only [Bool.and_eq_true, beq_iff_eq] at hPend
      cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
        refine ⟨hLen, ?_, hFV, hQ⟩
        intro hF
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
        exact hFL hOldF
      · simp only [↓reduceIte, MmioStepOutcome.state]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ⟩
    · exact hInv0

/-- **Trace-Level MMIO Soundness & Resize Safety**:
    Across ANY sequence of MMIO register operations from `initMmioState cfg`, every ready
    queue satisfies Phase 1a `VqConfig.layoutWF` (`splitWF` or `packedWF`) and
    `0 < q.size ≤ q.maxSize ≤ MAX_QUEUE_SIZE`. -/
@[oasis_helper] theorem T_mmio_trace_preserves_inv (cfg : MmioDeviceConfig) (acts : List MmioAction) :
    MmioInv cfg (runMmioTrace cfg (initMmioState cfg) acts).1 := by
  suffices h : ∀ (st : MmioState) (acc : List MmioStepOutcome),
      MmioInv cfg st →
      MmioInv cfg (acts.foldl (fun (cur, a) act =>
        let out := stepMmio cfg cur act
        (out.state, a ++ [out])) (st, acc)).1 from
    h (initMmioState cfg) [] (initMmioState_inv cfg)
  induction acts with
  | nil => intro st acc hInv; exact hInv
  | cons act rest ih =>
    intro st acc hInv
    exact ih (stepMmio cfg st act).state (acc ++ [stepMmio cfg st act]) (stepMmio_preserves_inv cfg hInv act)


end LeanVirtio.Transport
