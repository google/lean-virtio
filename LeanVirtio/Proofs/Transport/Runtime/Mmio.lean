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
# Bridged MMIO Transport-Virtqueue Inductive Invariant (`MmioBridgedInv`)
-/

module

public import LeanVirtio.Proofs.Transport.Runtime.Common
public import LeanVirtio.Proofs.Transport.Mmio.Inv
import LeanVirtio.Proofs.Lifecycle
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

open LeanVirtio

/-! ## 3. Bridged MMIO Inductive Invariant (`MmioBridgedInv`) & Trace Preservation -/

/-- Full inductive invariant for the bridged VirtIO 1.4 MMIO transport + Phase 1a virtqueue runtime:
    1. Transport invariant `MmioInv cfg bs.transport` holds.
    2. Soundness: every `(i, aq) ∈ bs.activeQueues` (whether ready `QueueReady = 1` or paused
       `QueueReady = 0`) has `featuresLocked = true` and corresponds to a valid MMIO queue slot `q`
       whose `vqConfig` equals `q.toVqConfig driverFeatures`, matches `VIRTIO_F_RING_PACKED`,
       and satisfies Phase 1a `VqConfig.layoutWF cfg.ram = true`.
    3. Completeness: every ready MMIO queue slot (`q.enabled = true`) has a matching
       `ActiveQueueRuntime` entry in `lookupActiveQueue bs.activeQueues i`. -/
@[expose] def MmioBridgedInv (cfg : MmioDeviceConfig) (bs : MmioBridgedState) : Prop :=
  MmioInv cfg bs.transport ∧
  (∀ p ∈ bs.activeQueues,
    bs.transport.featuresLocked = true ∧
    ∃ q, bs.transport.queues[p.1]? = some q ∧
      p.2.vqConfig = q.toVqConfig bs.transport.driverFeatures ∧
      p.2.isPacked = hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_PACKED ∧
      p.2.vqConfig.layoutWF cfg.ram = true) ∧
  (∀ (i : Nat) (q : QueueSlotConfig),
    bs.transport.queues[i]? = some q → q.enabled = true →
    ∃ aq, lookupActiveQueue bs.activeQueues i = some aq ∧
      aq.vqConfig = q.toVqConfig bs.transport.driverFeatures ∧
      aq.isPacked = hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_PACKED)

@[oasis_helper] theorem initMmioBridgedState_inv (cfg : MmioDeviceConfig) :
    MmioBridgedInv cfg (initMmioBridgedState cfg) := by
  refine ⟨initMmioState_inv cfg, (fun _ hp => by cases hp), ?_⟩
  intro i q hq hEn
  have hDis := (initQueueSlots_all_disabled .mmio cfg.queueMaxSizes i hq).1
  simp [hDis] at hEn

private theorem stepMmio_deviceSignalNeedsReset_core
    (cfg : MmioDeviceConfig) (st : MmioState) :
    let st' := (stepMmio cfg st (.device .signalNeedsReset)).state
    st'.status = (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    st'.queues = st.queues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  simp [stepMmio, MmioStepOutcome.state]

private theorem mmioQueueOp_post_preserves_inv
    (cfg : MmioDeviceConfig) {bs : MmioBridgedState} (hInv : MmioBridgedInv cfg bs)
    {qIdx : Nat} {q : QueueSlotConfig} {aq aq' : ActiveQueueRuntime}
    (hq : bs.transport.queues[qIdx]? = some q)
    (hLook : lookupActiveQueue bs.activeQueues qIdx = some aq)
    (hCfg : aq'.vqConfig = aq.vqConfig) (hPack : aq'.isPacked = aq.isPacked)
    {t1 : MmioState}
    (hT1 : MmioInv cfg t1 ∧ t1.queues = bs.transport.queues ∧
      t1.driverFeatures = bs.transport.driverFeatures ∧ t1.featuresLocked = bs.transport.featuresLocked)
    (faulted : Bool) :
    let t2 := if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
        (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1
    MmioBridgedInv cfg { transport := t2, activeQueues := upsertActiveQueue bs.activeQueues qIdx aq' } := by
  rcases hInv with ⟨_, hSound, hComp⟩
  have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
  have ⟨hLock, q0, hq0, hCfgEq, hPackEq, hLay⟩ := hSound (qIdx, aq) hMemAq
  rw [hq] at hq0; cases hq0
  have hT2 : MmioInv cfg
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1) ∧
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1).queues = bs.transport.queues ∧
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1).driverFeatures = bs.transport.driverFeatures ∧
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1).featuresLocked = bs.transport.featuresLocked := by
    split
    · have hI2 := stepMmio_preserves_inv cfg hT1.1 (.device .signalNeedsReset)
      have ⟨_, hQ2, hF2, hL2⟩ := stepMmio_deviceSignalNeedsReset_core cfg t1
      exact ⟨hI2, hQ2.trans hT1.2.1, hF2.trans hT1.2.2.1, hL2.trans hT1.2.2.2⟩
    · exact hT1
  refine ⟨hT2.1, ?_, ?_⟩
  · intro p hp
    rw [hT2.2.1, hT2.2.2.1, hT2.2.2.2]
    rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
    · exact ⟨hLock, q, hq, hCfg.trans hCfgEq, hPack.trans hPackEq, by rw [hCfg]; exact hLay⟩
    · exact hSound p hOld
  · intro i qi hqi hEni
    dsimp only at hqi ⊢
    rw [hT2.2.1] at hqi
    rw [hT2.2.2.1]
    by_cases hi : i = qIdx
    · subst hi; rw [hq] at hqi; cases hqi
      exact ⟨aq', lookupActiveQueue_upsert_eq _ _ _, hCfg.trans hCfgEq, hPack.trans hPackEq⟩
    · rcases hComp i qi hqi hEni with ⟨aqI, hLookI, hCfgI, hPackI⟩
      exact ⟨aqI, by rw [lookupActiveQueue_upsert_ne _ _ _ _ hi]; exact hLookI, hCfgI, hPackI⟩

@[oasis_helper] theorem stepMmioBridgedQueueOp_preserves_inv
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {bs : MmioBridgedState} (hInv : MmioBridgedInv cfg bs)
    (qIdx : Nat) (op : BridgedQueueOp) :
    MmioBridgedInv cfg (stepMmioBridgedQueueOp cfg pol bs qIdx op).1 := by
  have hTInv := hInv.1
  unfold stepMmioBridgedQueueOp
  cases hq : bs.transport.queues[qIdx]? with
  | none =>
    dsimp only
    repeat (first | exact hInv | split)
  | some q =>
    by_cases hGate : canStepBridgedQueue bs.transport.status q op bs.transport.suspendTransition = true
    · simp only [hGate, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hLook : lookupActiveQueue bs.activeQueues qIdx with
      | none => exact hInv
      | some aq =>
        cases aq with
        | split st =>
          cases op with
          | packed _ => exact hInv
          | split act =>
            dsimp only
            rcases hStep : stepSplitQueue pol cfg.ram st act with ⟨st', sOut⟩
            have hStCfg : st'.cfg = st.cfg := by
              have := stepSplitQueue_preserves_cfg pol cfg.ram st act
              rw [hStep] at this; exact this
            cases sOut
            case notified b =>
              cases b
              · dsimp only
                exact mmioQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .split st') hStCfg rfl
                  ⟨hTInv, rfl, rfl, rfl⟩ st'.needsReset
              · dsimp only
                exact mmioQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .split st') hStCfg rfl
                  (t1 := { bs.transport with interruptStatus := bs.transport.interruptStatus ||| MMIO_INT_USED_BUFFER })
                  ⟨hTInv, rfl, rfl, rfl⟩ st'.needsReset
            all_goals
              dsimp only
              exact mmioQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .split st') hStCfg rfl
                ⟨hTInv, rfl, rfl, rfl⟩ st'.needsReset
        | packed st =>
          cases op with
          | split _ => exact hInv
          | packed act =>
            dsimp only
            rcases hStep : stepPackedQueue pol cfg.ram st act with ⟨st', pOut⟩
            have hStCfg : st'.cfg = st.cfg := by
              have := stepPackedQueue_preserves_cfg pol cfg.ram st act
              rw [hStep] at this; exact this
            cases pOut
            case notified b =>
              cases b
              · dsimp only
                exact mmioQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .packed st') hStCfg rfl
                  ⟨hTInv, rfl, rfl, rfl⟩ st'.needsReset
              · dsimp only
                exact mmioQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .packed st') hStCfg rfl
                  (t1 := { bs.transport with interruptStatus := bs.transport.interruptStatus ||| MMIO_INT_USED_BUFFER })
                  ⟨hTInv, rfl, rfl, rfl⟩ st'.needsReset
            all_goals
              dsimp only
              exact mmioQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .packed st') hStCfg rfl
                ⟨hTInv, rfl, rfl, rfl⟩ st'.needsReset
    · simp only [hGate, Bool.not_false, ↓reduceIte]
      repeat (first | exact hInv | split)

private theorem writeMmioQueueAddrHalf_ok_preserves_other_slots
    {st st' : MmioState} {upd : QueueSlotConfig → QueueSlotConfig}
    (hOk : writeMmioQueueAddrHalf st upd = .ok st')
    (hPresEn : ∀ q, (upd q).enabled = q.enabled) :
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked ∧
    (∀ j, j ≠ st.queueSelect.toNat → st'.queues[j]? = st.queues[j]?) ∧
    (∀ q', st'.queues[st.queueSelect.toNat]? = some q' → q'.enabled = false) := by
  unfold writeMmioQueueAddrHalf at hOk
  cases hq0 : st.queues[st.queueSelect.toNat]? with
  | none => simp [hq0] at hOk
  | some q0 =>
    simp only [hq0] at hOk
    by_cases hEn0 : q0.enabled = true
    · simp [hEn0] at hOk
    · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOk
        cases hOk
        refine ⟨rfl, rfl, fun j hj => updateListAt_getElem?_ne _ _ _ _ hj, ?_⟩
        intro q' hq'
        rw [updateListAt_getElem?_eq, hq0] at hq'
        simp only [Option.map_some, Option.some.injEq] at hq'
        subst hq'
        rw [hPresEn]
        exact Bool.eq_false_iff.mpr hEn0
      · simp [hEn0, hMut] at hOk

private theorem stepMmioWrite_config_ok_preserves_other_slots
    (cfg : MmioDeviceConfig) {st st' : MmioState}
    (offset width val : Nat)
    (hCfgOff : isMmioQueueConfigOffset offset = true)
    (hW : width = 4)
    (hOk : stepMmioWrite cfg st offset width val = .ok st') :
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked ∧
    (∀ j, j ≠ st.queueSelect.toNat → st'.queues[j]? = st.queues[j]?) ∧
    (∀ q', st'.queues[st.queueSelect.toNat]? = some q' → q'.enabled = false) := by
  subst hW
  by_cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
  · simp [stepMmioWrite, hPh] at hOk
  unfold isMmioQueueConfigOffset at hCfgOff
  simp only [Bool.or_eq_true, beq_iff_eq] at hCfgOff
  rcases hCfgOff with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl
  · simp only [stepMmioWrite, hPh, mmioRegisterABI,
      show ¬(0x038 ≥ 0x100) by decide, show (4 != 4 || 0x038 % 4 != 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte] at hOk
    cases hq0 : st.queues[st.queueSelect.toNat]? with
    | none => simp [hq0] at hOk
    | some q0 =>
      simp only [hq0] at hOk
      by_cases hEn0 : q0.enabled = true
      · simp [hEn0] at hOk
      · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
        · by_cases hSz : q0.sizeValueValid st.driverFeatures (BitVec.ofNat 32 val).toNat = true
          · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOk
            cases hOk
            refine ⟨rfl, rfl, fun j hj => updateListAt_getElem?_ne _ _ _ _ hj, ?_⟩
            intro q' hq'
            rw [updateListAt_getElem?_eq, hq0] at hq'
            simp only [Option.map_some, Option.some.injEq] at hq'
            subst hq'
            exact Bool.eq_false_iff.mpr hEn0
          · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOk
            contradiction
        · simp [hEn0, hMut] at hOk
  all_goals
    simp only [stepMmioWrite, hPh, Bool.false_eq_true, ↓reduceIte,
      mmioRegisterABI] at hOk
    split at hOk
    · omega
    · split at hOk
      · simp at *
      · exact writeMmioQueueAddrHalf_ok_preserves_other_slots hOk (fun _ => rfl)

private theorem validateStatusWrite_reset_val_zero
    (curStatus : BitVec 8) (val : Nat) (acc suspNeg : Bool)
    (h : validateStatusWrite curStatus val acc suspNeg = .reset) : val = 0 := by
  cases (validateStatusWrite_iff_rel _ _ _ _ _).mp h
  rfl

private theorem stepMmioWrite_other_ok_preserves_active
    (cfg : MmioDeviceConfig) {st st' : MmioState} (hInv : MmioInv cfg st)
    (offset width val : Nat)
    (hNotReset : ¬(offset = mmioOffset .status ∧ width = 4 ∧ val % U32_MOD = 0))
    (hNotReady1 : ¬(offset = mmioOffset .queueReady ∧ width = 4 ∧ val % U32_MOD = 1))
    (hNotReady0 : ¬(offset = mmioOffset .queueReady ∧ width = 4 ∧ val % U32_MOD = 0))
    (hNotCfg : ¬(isMmioQueueConfigOffset offset = true ∧ width = 4))
    (hOk : stepMmioWrite cfg st offset width val = .ok st') :
    (st.featuresLocked = true → st'.featuresLocked = true ∧ st'.driverFeatures = st.driverFeatures) ∧
    (st.featuresLocked = true → ∀ (i : Nat) (q : QueueSlotConfig), st.queues[i]? = some q →
      ∃ q', st'.queues[i]? = some q' ∧ q'.enabled = q.enabled ∧
        q'.toVqConfig st'.driverFeatures = q.toVqConfig st.driverFeatures) ∧
    (∀ (i : Nat) (q' : QueueSlotConfig), st'.queues[i]? = some q' → q'.enabled = true →
      ∃ q, st.queues[i]? = some q ∧ q.enabled = true ∧
        q'.toVqConfig st'.driverFeatures = q.toVqConfig st.driverFeatures) := by
  have hId : ∀ (s : MmioState),
      s.queues = st.queues → s.driverFeatures = st.driverFeatures →
      (st.featuresLocked = true → s.featuresLocked = true) →
      (st.featuresLocked = true → s.featuresLocked = true ∧ s.driverFeatures = st.driverFeatures) ∧
      (st.featuresLocked = true → ∀ (i : Nat) (q : QueueSlotConfig), st.queues[i]? = some q →
        ∃ q', s.queues[i]? = some q' ∧ q'.enabled = q.enabled ∧
          q'.toVqConfig s.driverFeatures = q.toVqConfig st.driverFeatures) ∧
      (∀ (i : Nat) (q' : QueueSlotConfig), s.queues[i]? = some q' → q'.enabled = true →
        ∃ q, st.queues[i]? = some q ∧ q.enabled = true ∧
          q'.toVqConfig s.driverFeatures = q.toVqConfig st.driverFeatures) := by
    intro s hQ hF hL
    refine ⟨fun hl => ⟨hL hl, hF⟩,
      fun _ i q hqi => ⟨q, hQ ▸ hqi, rfl, by rw [hF]⟩,
      fun i q' hqi hEn => ⟨q', hQ ▸ hqi, hEn, by rw [hF]⟩⟩
  unfold stepMmioWrite at hOk
  by_cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
  · simp [hPh] at hOk
  simp only [hPh, Bool.false_eq_true, ↓reduceIte] at hOk
  split at hOk
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk; exact hId _ rfl rfl id
      · cases hOk
  · by_cases hBadWA : (width != 4 || offset % 4 != 0) = true
    · simp [hBadWA] at hOk
    · have hW4 : width = 4 := by
        cases hB : (width == 4) with
        | true => exact beq_iff_eq.mp hB
        | false => simp [bne, hB] at hBadWA
      simp only [hBadWA, Bool.false_eq_true, ↓reduceIte] at hOk
      split at hOk
      all_goals try cases hOk
      all_goals try exact hId _ rfl rfl id
      all_goals try exact absurd ⟨rfl, hW4⟩ hNotCfg
      all_goals try (split at hOk <;> (cases hOk <;> exact hId _ rfl rfl id))
      -- 0x020 DriverFeatures
      · by_cases hBlock : (!canWriteDriverFeatures st.status || st.featuresLocked) = true
        · simp [hBlock] at hOk
        · simp only [hBlock, Bool.false_eq_true, ↓reduceIte] at hOk
          cases hOk
          have hNotLock : st.featuresLocked = false := by
            cases hL : st.featuresLocked with
            | false => rfl
            | true => simp [hL] at hBlock
          refine ⟨fun hl => by simp [hNotLock] at hl, fun hl => by simp [hNotLock] at hl, ?_⟩
          intro i q' hqi hEn
          exact absurd (hInv.2.2.2 i q' hqi hEn).1 (by simp [hNotLock])
      -- 0x044 QueueReady
      · cases hq0 : st.queues[st.queueSelect.toNat]? with
        | none => simp [hq0] at hOk
        | some q0 =>
          simp only [hq0] at hOk
          by_cases hw0 : (BitVec.ofNat 32 val == 0#32) = true
          · exact absurd ⟨rfl, hW4, congrArg BitVec.toNat (beq_iff_eq.mp hw0)⟩ hNotReady0
          · by_cases hw1 : (BitVec.ofNat 32 val == 1#32) = true
            · exact absurd ⟨rfl, hW4, congrArg BitVec.toNat (beq_iff_eq.mp hw1)⟩ hNotReady1
            · simp only [hw0, hw1, Bool.false_eq_true, ↓reduceIte] at hOk
              contradiction
      -- 0x050 QueueNotify
      · repeat (first | (cases hOk <;> exact hId _ rfl rfl id) | split at hOk | dsimp only at hOk)
      -- 0x070 Status
      · cases hVal : validateStatusWrite st.status (BitVec.ofNat 32 val).toNat
            (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
             driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
            (st.negotiated VIRTIO_F_SUSPEND) with
        | reset =>
          exact absurd ⟨rfl, hW4, validateStatusWrite_reset_val_zero _ _ _ _ hVal⟩ hNotReset
        | advanced nextStatus =>
          rw [hVal] at hOk; cases hOk
          exact hId _ rfl rfl (fun hl => by simp [hl])
        | suspendRequested nextStatus =>
          rw [hVal] at hOk; cases hOk
          exact hId _ rfl rfl id
        | resumeRequested nextStatus =>
          rw [hVal] at hOk; cases hOk
          exact hId _ rfl rfl id
        | failedLatched nextStatus =>
          rw [hVal] at hOk; cases hOk
          exact hId _ rfl rfl id
        | featuresOkRejected _ => rw [hVal] at hOk; cases hOk
        | rejected _ => rw [hVal] at hOk; cases hOk
      -- 0x0C0 QueueReset
      · split at hOk
        · cases hOk
        · split at hOk
          · cases hOk
          · split at hOk
            · cases hOk
            · cases hq0 : st.queues[st.queueSelect.toNat]? with
              | none => simp [hq0] at hOk
              | some q0 =>
                simp only [hq0] at hOk
                by_cases hZero : (q0.maxSize == 0) = true
                · simp [hZero] at hOk
                · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk
                  refine ⟨fun hl => ⟨hl, rfl⟩, ?_, ?_⟩
                  · intro _ i q hqi
                    by_cases hi : i = st.queueSelect.toNat
                    · subst hi; rw [hq0] at hqi; cases hqi
                      exact ⟨{ q0 with resetting := true },
                        by rw [updateListAt_getElem?_eq, hq0]; rfl, rfl, rfl⟩
                    · exact ⟨q, by rw [updateListAt_getElem?_ne _ _ _ _ hi]; exact hqi, rfl, rfl⟩
                  · intro i q' hqi hEn
                    rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                        (fun slot => { slot with resetting := true }) hqi with
                      ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨_, hOld⟩
                    · exact ⟨qPrev, hPrev, hEn, rfl⟩
                    · exact ⟨q', hOld, hEn, rfl⟩

private theorem stepMmio_non_ok_preserves_core
    (cfg : MmioDeviceConfig) (st : MmioState) (act : MmioAction)
    {out : MmioStepOutcome} (hOut : stepMmio cfg st act = out)
    (hNotOk : ∀ t, out ≠ .ok t) :
    out.state.queues = st.queues ∧
    out.state.driverFeatures = st.driverFeatures ∧
    out.state.featuresLocked = st.featuresLocked := by
  rcases act with op | op <;> cases op
  case driver.readReg offset width =>
    simp only [stepMmio] at hOut; unfold stepMmioRead at hOut
    repeat (first | (subst hOut; exact ⟨rfl, rfl, rfl⟩) | split at hOut | dsimp only at hOut)
  case driver.writeReg offset width val =>
    simp only [stepMmio] at hOut; unfold stepMmioWrite at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl⟩)
      | unfold writeMmioQueueAddrHalf at hOut
      | split at hOut
      | dsimp only at hOut)
  case device.signalUsed qIdx =>
    simp only [stepMmio] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.updateConfig offset newBytes =>
    simp only [stepMmio] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.signalNeedsReset =>
    simp only [stepMmio] at hOut; subst hOut; exact absurd rfl (hNotOk _)
  case device.completeQueueReset qIdx =>
    simp only [stepMmio] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.completeSuspend _ =>
    simp only [stepMmio] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.completeResume _ =>
    simp only [stepMmio] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)

@[oasis_helper] theorem stepMmioBridged_preserves_inv
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {bs : MmioBridgedState} (hInv : MmioBridgedInv cfg bs)
    (act : MmioAction) (memAvailIdx : Option (BitVec 16) := none) :
    MmioBridgedInv cfg (stepMmioBridged cfg pol bs act memAvailIdx).1 := by
  rcases hInv with ⟨hTInv, hSound, hComp⟩
  have hInv0 : MmioBridgedInv cfg bs := ⟨hTInv, hSound, hComp⟩
  have hPostT : MmioInv cfg (stepMmio cfg bs.transport act).state :=
    stepMmio_preserves_inv cfg hTInv act
  unfold stepMmioBridged
  cases hOut : stepMmio cfg bs.transport act with
  | readOk v t' =>
    rw [hOut] at hPostT
    have hCore := stepMmio_non_ok_preserves_core cfg bs.transport act hOut (fun _ h => by cases h)
    dsimp only [MmioStepOutcome.state] at hPostT hCore ⊢
    refine ⟨hPostT, ?_, ?_⟩
    · intro p hp; dsimp only; rw [hCore.1, hCore.2.1, hCore.2.2]; exact hSound p hp
    · intro i q hqi hEn; dsimp only at hqi ⊢; rw [hCore.1] at hqi; rw [hCore.2.1]; exact hComp i q hqi hEn
  | featuresRejected t' =>
    rw [hOut] at hPostT
    have hCore := stepMmio_non_ok_preserves_core cfg bs.transport act hOut (fun _ h => by cases h)
    dsimp only [MmioStepOutcome.state] at hPostT hCore ⊢
    refine ⟨hPostT, ?_, ?_⟩
    · intro p hp; dsimp only; rw [hCore.1, hCore.2.1, hCore.2.2]; exact hSound p hp
    · intro i q hqi hEn; dsimp only at hqi ⊢; rw [hCore.1] at hqi; rw [hCore.2.1]; exact hComp i q hqi hEn
  | rejected err t' =>
    rw [hOut] at hPostT
    have hCore := stepMmio_non_ok_preserves_core cfg bs.transport act hOut (fun _ h => by cases h)
    dsimp only [MmioStepOutcome.state] at hPostT hCore ⊢
    refine ⟨hPostT, ?_, ?_⟩
    · intro p hp; dsimp only; rw [hCore.1, hCore.2.1, hCore.2.2]; exact hSound p hp
    · intro i q hqi hEn; dsimp only at hqi ⊢; rw [hCore.1] at hqi; rw [hCore.2.1]; exact hComp i q hqi hEn
  | ok t' =>
    rw [hOut] at hPostT
    dsimp only [MmioStepOutcome.state] at hPostT ⊢
    rcases act with op | op <;> cases op
    case driver.writeReg offset width val =>
      dsimp only
      by_cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
      · simp [stepMmio, stepMmioWrite, hPh] at hOut
      by_cases hRst : (offset == mmioOffset .status && width == 4 && val % U32_MOD == 0) = true
      · simp only [hRst, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq] at hRst
        rcases hRst with ⟨⟨rfl, rfl⟩, hW0⟩
        change (BitVec.ofNat 32 val).toNat = 0 at hW0
        simp only [stepMmio, stepMmioWrite, hPh, mmioRegisterABI,
          show ¬(0x070 ≥ 0x100) by decide, show (4 != 4 || 0x070 % 4 != 0) = false by decide,
          Bool.false_eq_true, ↓reduceIte, hW0, validateStatusWrite_zero_always_resets] at hOut
        cases hOut
        refine ⟨resetMmioState_inv cfg bs.transport.configSpace, (fun _ hp => by cases hp), ?_⟩
        intro i q hqi hEn
        have hDis := (initQueueSlots_all_disabled .mmio cfg.queueMaxSizes i hqi).1
        simp [hDis] at hEn
      · simp only [hRst, Bool.false_eq_true, ↓reduceIte]
        by_cases hRdy1 : (offset == mmioOffset .queueReady && width == 4 && val % U32_MOD == 1) = true
        · simp only [hRdy1, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq] at hRdy1
          rcases hRdy1 with ⟨⟨rfl, rfl⟩, hW1⟩
          have hw : BitVec.ofNat 32 val = 1#32 := BitVec.eq_of_toNat_eq hW1
          simp only [stepMmio, stepMmioWrite, hPh, mmioRegisterABI,
            show ¬(0x044 ≥ 0x100) by decide, show (4 != 4 || 0x044 % 4 != 0) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hw, show (1#32 == 0#32) = false by decide, beq_self_eq_true] at hOut
          cases hq0 : bs.transport.queues[bs.transport.queueSelect.toNat]? with
          | none => simp [hq0] at hOut
          | some q0 =>
            simp only [hq0] at hOut
            by_cases hEn0 : q0.enabled = true
            · simp [hEn0] at hOut
            · by_cases hMut : q0.canMutateConfig bs.transport.status bs.transport.driverFeatures = true
              · by_cases hCan : q0.canEnable bs.transport.driverFeatures cfg.ram = true
                · simp only [hEn0, hMut, hCan, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOut
                  cases hOut
                  let qNew : QueueSlotConfig := { q0 with enabled := true, resetting := false }
                  have hqNew : (updateListAt bs.transport.queues bs.transport.queueSelect.toNat
                      (fun slot => { slot with enabled := true, resetting := false }))[bs.transport.queueSelect.toNat]? =
                      some qNew := by
                    rw [updateListAt_getElem?_eq, hq0]; rfl
                  simp only [hqNew]
                  have hSlotInv := hPostT.2.2.2 bs.transport.queueSelect.toNat qNew hqNew rfl
                  have hDisp := initActiveQueueRuntime_dispatch qNew bs.transport.driverFeatures
                  let aqNew :=
                    match lookupActiveQueue bs.activeQueues bs.transport.queueSelect.toNat with
                    | some existing =>
                      if existing.vqConfig == qNew.toVqConfig bs.transport.driverFeatures &&
                         existing.isPacked == hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_PACKED then
                        existing
                      else
                        initActiveQueueRuntime qNew bs.transport.driverFeatures
                    | none => initActiveQueueRuntime qNew bs.transport.driverFeatures
                  have hAqProps : aqNew.vqConfig = qNew.toVqConfig bs.transport.driverFeatures ∧
                      aqNew.isPacked = hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_PACKED := by
                    dsimp only [aqNew]
                    cases lookupActiveQueue bs.activeQueues bs.transport.queueSelect.toNat with
                    | none => exact ⟨hDisp.1, hDisp.2.2.1⟩
                    | some ex =>
                      by_cases hMatch : (ex.vqConfig == qNew.toVqConfig bs.transport.driverFeatures &&
                          ex.isPacked == hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_PACKED) = true
                      · simp only [hMatch, ↓reduceIte]
                        simp only [Bool.and_eq_true, beq_iff_eq] at hMatch
                        exact hMatch
                      · simp only [hMatch, Bool.false_eq_true, ↓reduceIte]
                        exact ⟨hDisp.1, hDisp.2.2.1⟩
                  have hLayNew : aqNew.vqConfig.layoutWF cfg.ram = true := by
                    rw [hAqProps.1]; exact hSlotInv.2.2
                  refine ⟨hPostT, ?_, ?_⟩
                  · intro p hp
                    rcases mem_upsertActiveQueue hp with rfl | ⟨hne, hOld⟩
                    · exact ⟨hSlotInv.1, qNew, hqNew, hAqProps.1, hAqProps.2, hLayNew⟩
                    · have ⟨hL, qP, hqP, hCfgP, hPackP, hLayP⟩ := hSound p hOld
                      exact ⟨hL, qP, by rw [updateListAt_getElem?_ne _ _ _ _ hne]; exact hqP,
                        hCfgP, hPackP, hLayP⟩
                  · intro i qi hqi hEni
                    by_cases hi : i = bs.transport.queueSelect.toNat
                    · subst hi
                      rw [hqNew] at hqi; cases hqi
                      exact ⟨aqNew, lookupActiveQueue_upsert_eq _ _ _, hAqProps.1, hAqProps.2⟩
                    · rw [updateListAt_getElem?_ne _ _ _ _ hi] at hqi
                      rcases hComp i qi hqi hEni with ⟨aqI, hLookI, hCfgI, hPackI⟩
                      exact ⟨aqI, by rw [lookupActiveQueue_upsert_ne _ _ _ _ hi]; exact hLookI,
                        hCfgI, hPackI⟩
                · simp [hEn0, hMut, hCan] at hOut
              · simp [hEn0, hMut] at hOut
        · simp only [hRdy1, Bool.false_eq_true, ↓reduceIte]
          by_cases hRdy0 : (offset == mmioOffset .queueReady && width == 4 && val % U32_MOD == 0) = true
          · simp only [hRdy0, ↓reduceIte]
            simp only [Bool.and_eq_true, beq_iff_eq] at hRdy0
            rcases hRdy0 with ⟨⟨rfl, rfl⟩, hW0⟩
            have hw : BitVec.ofNat 32 val = 0#32 := BitVec.eq_of_toNat_eq hW0
            simp only [stepMmio, stepMmioWrite, hPh, mmioRegisterABI,
              show ¬(0x044 ≥ 0x100) by decide, show (4 != 4 || 0x044 % 4 != 0) = false by decide,
              Bool.false_eq_true, ↓reduceIte, hw, beq_self_eq_true] at hOut
            cases hq0 : bs.transport.queues[bs.transport.queueSelect.toNat]? with
            | none => simp [hq0] at hOut
            | some q0 =>
              simp only [hq0] at hOut
              split at hOut
              · cases hOut
              · cases hOut
                refine ⟨hPostT, ?_, ?_⟩
                · intro p hp
                  have ⟨hL, qP, hqP, hCfgP, hPackP, hLayP⟩ := hSound p hp
                  by_cases hpSel : p.1 = bs.transport.queueSelect.toNat
                  · rw [hpSel, hq0] at hqP; cases hqP
                    exact ⟨hL, { q0 with enabled := false },
                      by rw [hpSel, updateListAt_getElem?_eq, hq0]; rfl,
                      hCfgP, hPackP, hLayP⟩
                  · exact ⟨hL, qP, by rw [updateListAt_getElem?_ne _ _ _ _ hpSel]; exact hqP,
                      hCfgP, hPackP, hLayP⟩
                · intro i qi hqi hEni
                  rcases updateListAt_getElem?_cases bs.transport.queues bs.transport.queueSelect.toNat i
                      (fun slot => { slot with enabled := false }) hqi with
                    ⟨rfl, _, _, rfl⟩ | ⟨_, hOld⟩
                  · simp at hEni
                  · exact hComp i qi hOld hEni
          · simp only [hRdy0, Bool.false_eq_true, ↓reduceIte]
            by_cases hCfgW : (isMmioQueueConfigOffset offset && width == 4) = true
            · simp only [hCfgW, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hCfgW
              have ⟨hF', hL', hOther, hSelDis⟩ := stepMmioWrite_config_ok_preserves_other_slots cfg
                offset width val hCfgW.1 hCfgW.2 hOut
              refine ⟨hPostT, ?_, ?_⟩
              · intro p hp
                have ⟨hne, hOld⟩ := mem_eraseActiveQueue hp
                have ⟨hL, qP, hqP, hCfgP, hPackP, hLayP⟩ := hSound p hOld
                exact ⟨hL' ▸ hL, qP, by rw [hOther p.1 hne]; exact hqP,
                  by rw [hF']; exact hCfgP, by rw [hF']; exact hPackP, hLayP⟩
              · intro i qi hqi hEni
                have hne : i ≠ bs.transport.queueSelect.toNat := by
                  intro hEq; subst hEq
                  have hF := hSelDis qi hqi
                  simp [hF] at hEni
                rw [hOther i hne] at hqi
                rcases hComp i qi hqi hEni with ⟨aqI, hLookI, hCfgI, hPackI⟩
                exact ⟨aqI, by rw [lookupActiveQueue_erase_ne _ _ _ hne]; exact hLookI,
                  by rw [hF']; exact hCfgI, by rw [hF']; exact hPackI⟩
            · simp only [hCfgW, Bool.false_eq_true, ↓reduceIte]
              by_cases hNotifW : (offset == mmioOffset .queueNotify && width == 4) = true
              · simp only [hNotifW, ↓reduceIte]
                simp only [Bool.and_eq_true, beq_iff_eq] at hNotifW
                rcases hNotifW with ⟨rfl, rfl⟩
                have hEq : t' = bs.transport := by
                  simp only [stepMmio, stepMmioWrite, mmioRegisterABI,
                    show ¬(0x050 ≥ 0x100) by decide, show (4 != 4 || 0x050 % 4 != 0) = false by decide,
                    Bool.false_eq_true, ↓reduceIte] at hOut
                  repeat (first | (cases hOut <;> rfl) | split at hOut | dsimp only at hOut)
                subst hEq
                cases bs with
                | mk t0 aqs0 =>
                  dsimp only at hInv0 ⊢
                  cases lookupActiveQueue aqs0
                      (if hasFeatureBit t0.driverFeatures VIRTIO_F_NOTIFICATION_DATA then
                        (decodeDriverNotify32 (BitVec.ofNat 32 (val % U32_MOD))).vqId.toNat else val % U32_MOD) with
                  | none => exact hInv0
                  | some aq =>
                    cases aq with
                    | split st => exact stepMmioBridgedQueueOp_preserves_inv cfg pol hInv0 _ _
                    | packed st => exact stepMmioBridgedQueueOp_preserves_inv cfg pol hInv0 _ _
              · simp only [hNotifW, Bool.false_eq_true, ↓reduceIte]
                have hNR : ¬(offset = mmioOffset .status ∧ width = 4 ∧ val % U32_MOD = 0) := by
                  intro ⟨h1, h2, h3⟩; simp [h1, h2, h3] at hRst
                have hNR1 : ¬(offset = mmioOffset .queueReady ∧ width = 4 ∧ val % U32_MOD = 1) := by
                  intro ⟨h1, h2, h3⟩; simp [h1, h2, h3] at hRdy1
                have hNR0 : ¬(offset = mmioOffset .queueReady ∧ width = 4 ∧ val % U32_MOD = 0) := by
                  intro ⟨h1, h2, h3⟩; simp [h1, h2, h3] at hRdy0
                have hNC : ¬(isMmioQueueConfigOffset offset = true ∧ width = 4) := by
                  intro ⟨h1, h2⟩; simp [h1, h2] at hCfgW
                have ⟨hFL, hFwd, hBwd⟩ := stepMmioWrite_other_ok_preserves_active cfg hTInv
                  offset width val hNR hNR1 hNR0 hNC hOut
                refine ⟨hPostT, ?_, ?_⟩
                · intro p hp
                  have ⟨hL, q, hq, hCfg, hPack, hLay⟩ := hSound p hp
                  have ⟨hL', hF'⟩ := hFL hL
                  have ⟨q', hq', _, hVq'⟩ := hFwd hL p.1 q hq
                  exact ⟨hL', q', hq', by rw [hVq']; exact hCfg, by rw [hF']; exact hPack, hLay⟩
                · intro i q' hqi' hEn'
                  have ⟨q, hqi, hEn, hVq'⟩ := hBwd i q' hqi' hEn'
                  have hL : bs.transport.featuresLocked = true := (hTInv.2.2.2 i q hqi hEn).1
                  have ⟨_, hF'⟩ := hFL hL
                  rcases hComp i q hqi hEn with ⟨aq, hLook, hCfg, hPack⟩
                  exact ⟨aq, hLook, by rw [hVq']; exact hCfg, by rw [hF']; exact hPack⟩
    case device.completeQueueReset qIdx =>
      dsimp only
      simp only [stepMmio] at hOut
      split at hOut
      · cases hOut
      · cases hq0 : bs.transport.queues[qIdx]? with
        | none => simp [hq0] at hOut
        | some q0 =>
          simp only [hq0] at hOut
          by_cases hR0 : q0.resetting = true
          · simp only [hR0, ↓reduceIte] at hOut; cases hOut
            refine ⟨hPostT, ?_, ?_⟩
            · intro p hp
              have ⟨hne, hOld⟩ := mem_eraseActiveQueue hp
              have ⟨hL, qP, hqP, hCfgP, hPackP, hLayP⟩ := hSound p hOld
              exact ⟨hL, qP, by rw [updateListAt_getElem?_ne _ _ _ _ hne]; exact hqP,
                hCfgP, hPackP, hLayP⟩
            · intro i qi hqi hEni
              rcases updateListAt_getElem?_cases bs.transport.queues qIdx i
                  (QueueSlotConfig.resetQueueOnly .mmio) hqi with
                ⟨rfl, _, _, rfl⟩ | ⟨hne, hOld⟩
              · simp [QueueSlotConfig.resetQueueOnly] at hEni
              · rcases hComp i qi hOld hEni with ⟨aqI, hLookI, hCfgI, hPackI⟩
                exact ⟨aqI, by rw [lookupActiveQueue_erase_ne _ _ _ hne]; exact hLookI, hCfgI, hPackI⟩
          · simp [hR0] at hOut
    case device.signalUsed qIdx =>
      simp only [stepMmio] at hOut
      repeat (first | (cases hOut <;> exact ⟨hPostT, hSound, hComp⟩) | split at hOut | dsimp only at hOut)
    case device.updateConfig offset newBytes =>
      simp only [stepMmio] at hOut
      repeat (first | (cases hOut <;> exact ⟨hPostT, hSound, hComp⟩) | split at hOut | dsimp only at hOut)
    case device.signalNeedsReset =>
      have hCore := stepMmio_deviceSignalNeedsReset_core cfg bs.transport
      rw [hOut] at hCore
      dsimp only [MmioStepOutcome.state] at hCore
      refine ⟨hPostT, ?_, ?_⟩
      · intro p hp; dsimp only; rw [hCore.2.1, hCore.2.2.1, hCore.2.2.2]; exact hSound p hp
      · intro i q hqi hEn; dsimp only at hqi ⊢; rw [hCore.2.1] at hqi; rw [hCore.2.2.1]; exact hComp i q hqi hEn
    case device.completeSuspend succeeded =>
      dsimp only
      split
      · exact hInv0
      · simp only [stepMmio] at hOut
        repeat (first | (cases hOut <;> exact ⟨hPostT, hSound, hComp⟩) | split at hOut | dsimp only at hOut)
    case device.completeResume _ =>
      simp only [stepMmio] at hOut
      repeat (first | (cases hOut <;> exact ⟨hPostT, hSound, hComp⟩) | split at hOut | dsimp only at hOut)
    case driver.readReg _ _ =>
      simp only [stepMmio] at hOut; unfold stepMmioRead at hOut
      repeat (first | cases hOut | split at hOut)

@[oasis_helper] theorem stepMmioBridgedAction_preserves_inv
    (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    {bs : MmioBridgedState} (hInv : MmioBridgedInv cfg bs) (act : MmioBridgedAction) :
    MmioBridgedInv cfg (stepMmioBridgedAction cfg pol bs act).state := by
  cases act with
  | transport a memAvailIdx =>
    exact stepMmioBridged_preserves_inv cfg pol hInv a memAvailIdx
  | queueOp qIdx op =>
    exact stepMmioBridgedQueueOp_preserves_inv cfg pol hInv qIdx op

/-- **Trace-Level Bridged MMIO Soundness**:
    Across ANY interleaved sequence of MMIO transport actions and Phase 1a virtqueue operations
    starting from `initMmioBridgedState cfg`, `MmioBridgedInv cfg` is inductively preserved! -/
@[oasis_helper] theorem T_mmioBridged_trace_preserves_inv
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (acts : List MmioBridgedAction) :
    MmioBridgedInv cfg (runMmioBridgedTrace cfg pol (initMmioBridgedState cfg) acts).1 := by
  suffices h : ∀ (bs : MmioBridgedState) (acc : List MmioBridgedOutcome),
      MmioBridgedInv cfg bs →
      MmioBridgedInv cfg (acts.foldl (fun (cur, a) act =>
        let out := stepMmioBridgedAction cfg pol cur act
        (out.state, a ++ [out])) (bs, acc)).1 from
    h (initMmioBridgedState cfg) [] (initMmioBridgedState_inv cfg)
  induction acts with
  | nil => intro bs acc hInv; exact hInv
  | cons act rest ih =>
    intro bs acc hInv
    exact ih (stepMmioBridgedAction cfg pol bs act).state
      (acc ++ [stepMmioBridgedAction cfg pol bs act])
      (stepMmioBridgedAction_preserves_inv cfg pol hInv act)


end LeanVirtio.Transport
