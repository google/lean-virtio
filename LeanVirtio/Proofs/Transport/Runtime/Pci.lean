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
# Bridged PCI Transport-Virtqueue Inductive Invariant (`PciBridgedInv`)
-/

module

public import LeanVirtio.Proofs.Transport.Runtime.Common
public import LeanVirtio.Proofs.Transport.Pci.Inv
import LeanVirtio.Proofs.Lifecycle
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

open LeanVirtio

/-! ## 2. Bridged PCI Inductive Invariant (`PciBridgedInv`) & Trace Preservation -/

/-- Full inductive invariant for the bridged VirtIO 1.4 PCI transport + Phase 1a virtqueue runtime:
    1. Transport invariant `PciInv cfg bs.transport` holds (covering regular and admin queues).
    2. Soundness: every `(i, aq) ∈ bs.activeQueues` has `featuresLocked = true` and corresponds
       to an enabled PCI queue slot `q` (regular OR active administration virtqueue via `lookupPciQueue?`)
       whose `vqConfig` equals `q.toVqConfig driverFeatures`, matches `VIRTIO_F_RING_PACKED`,
       and satisfies Phase 1a `VqConfig.layoutWF cfg.ram = true`.
    3. Completeness: every enabled PCI queue slot `i` (regular OR active administration virtqueue)
       has a matching `ActiveQueueRuntime` entry in `lookupActiveQueue bs.activeQueues i`. -/
@[expose] def PciBridgedInv (cfg : PciDeviceConfig) (bs : PciBridgedState) : Prop :=
  PciInv cfg bs.transport ∧
  (∀ p ∈ bs.activeQueues,
    bs.transport.featuresLocked = true ∧
    ∃ q, lookupPciQueue? cfg bs.transport p.1 = some q ∧
      q.enabled = true ∧
      p.2.vqConfig = q.toVqConfig bs.transport.driverFeatures ∧
      p.2.isPacked = hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_PACKED ∧
      p.2.vqConfig.layoutWF cfg.ram = true) ∧
  (∀ (i : Nat) (q : QueueSlotConfig),
    lookupPciQueue? cfg bs.transport i = some q → q.enabled = true →
    ∃ aq, lookupActiveQueue bs.activeQueues i = some aq ∧
      aq.vqConfig = q.toVqConfig bs.transport.driverFeatures ∧
      aq.isPacked = hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_PACKED)

@[oasis_helper] theorem pciInv_lookup_enabled
    {cfg : PciDeviceConfig} {st : PciState} (hInv : PciInv cfg st)
    {i : Nat} {q : QueueSlotConfig}
    (hLkp : lookupPciQueue? cfg st i = some q) (hEn : q.enabled = true) :
    st.featuresLocked = true ∧
    q.sizeValueValid st.driverFeatures q.size = true ∧
    (q.toVqConfig st.driverFeatures).layoutWF cfg.ram = true := by
  unfold lookupPciQueue? at hLkp
  cases hReg : st.queues[i]? with
  | some q0 =>
    rw [hReg] at hLkp; cases hLkp
    exact hInv.2.2.2.1 i q hReg hEn
  | none =>
    rw [hReg] at hLkp; dsimp only at hLkp
    split at hLkp
    · exact hInv.2.2.2.2.2 (i - cfg.adminQueueIndex.toNat) q hLkp hEn
    · cases hLkp

private theorem updatePciQueue_lookup_cases
    (cfg : PciDeviceConfig) (st : PciState) (qIdx i : Nat)
    (upd : QueueSlotConfig → QueueSlotConfig) {q : QueueSlotConfig}
    (hLkp : lookupPciQueue? cfg (updatePciQueue cfg st qIdx upd) i = some q) :
    (i = qIdx ∧ ∃ qPrev, lookupPciQueue? cfg st qIdx = some qPrev ∧ q = upd qPrev) ∨
    (i ≠ qIdx ∧ lookupPciQueue? cfg st i = some q) := by
  by_cases hi : i = qIdx
  · subst hi
    cases hPrev : lookupPciQueue? cfg st i with
    | some qPrev =>
      have hEq := updatePciQueue_lookup_eq cfg st hPrev upd
      rw [hEq] at hLkp; cases hLkp
      exact Or.inl ⟨rfl, qPrev, rfl, rfl⟩
    | none =>
      exfalso
      unfold lookupPciQueue? at hPrev
      cases hReg : st.queues[i]? with
      | some q0 => rw [hReg] at hPrev; cases hPrev
      | none =>
        rw [hReg] at hPrev; dsimp only at hPrev
        have hge : ¬ (i < st.queues.length) := by
          intro hlt; exact absurd (List.getElem?_eq_getElem hlt) (by simp [hReg])
        unfold updatePciQueue at hLkp
        simp only [hge, ↓reduceIte] at hLkp
        by_cases hAdm : (pciAdminVqActive cfg st &&
            decide (cfg.adminQueueIndex.toNat ≤ i) &&
            decide (i < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true
        · simp only [hAdm, ↓reduceIte] at hPrev hLkp
          unfold lookupPciQueue? at hLkp
          have hAdm' : (pciAdminVqActive cfg { st with adminQueues := updateListAt st.adminQueues (i - cfg.adminQueueIndex.toNat) upd } &&
              decide (cfg.adminQueueIndex.toNat ≤ i) &&
              decide (i < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true := by
            simpa [pciAdminVqActive, PciState.negotiated] using hAdm
          simp only [hReg, hAdm', ↓reduceIte] at hLkp
          rw [updateListAt_getElem?_eq, hPrev] at hLkp; cases hLkp
        · simp only [hAdm, Bool.false_eq_true, ↓reduceIte] at hLkp
          unfold lookupPciQueue? at hLkp
          simp only [hReg, hAdm, Bool.false_eq_true, ↓reduceIte] at hLkp
          cases hLkp
  · rw [updatePciQueue_lookup_ne cfg st qIdx i upd hi] at hLkp
    exact Or.inr ⟨hi, hLkp⟩

private theorem lookupPciQueue?_eq_of_core
    (cfg : PciDeviceConfig) {s1 s2 : PciState}
    (hQ : s1.queues = s2.queues) (hAQ : s1.adminQueues = s2.adminQueues)
    (hF : s1.driverFeatures = s2.driverFeatures) (hL : s1.featuresLocked = s2.featuresLocked)
    (i : Nat) :
    lookupPciQueue? cfg s1 i = lookupPciQueue? cfg s2 i := by
  simp [lookupPciQueue?, pciAdminVqActive, PciState.negotiated, hQ, hAQ, hF, hL]

@[oasis_helper] theorem initPciBridgedState_inv (cfg : PciDeviceConfig) :
    PciBridgedInv cfg (initPciBridgedState cfg) := by
  refine ⟨initPciState_inv cfg, (fun _ hp => by cases hp), ?_⟩
  intro i q hq hEn
  have hInv0 := initPciState_inv cfg
  have hL := (pciInv_lookup_enabled hInv0 hq hEn).1
  simp [initPciState] at hL

private theorem deliverPciQueueIrq_preserves_inv_and_core
    (cfg : PciDeviceConfig) {st : PciState} (hInv : PciInv cfg st) (qIdx : Nat) :
    let st' := deliverPciQueueIrq cfg st qIdx
    PciInv cfg st' ∧
    st'.status = st.status ∧
    st'.queues = st.queues ∧
    st'.adminQueues = st.adminQueues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  unfold deliverPciQueueIrq
  repeat (first | exact ⟨hInv, rfl, rfl, rfl, rfl, rfl⟩ | split)

@[oasis_helper] theorem stepPci_deviceSignalNeedsReset_core
    (cfg : PciDeviceConfig) (st : PciState) :
    let st' := (stepPci cfg st (.device .signalNeedsReset)).state
    st'.status = (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) ∧
    st'.queues = st.queues ∧
    st'.adminQueues = st.adminQueues ∧
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked := by
  simp only [stepPci]
  split
  · unfold deliverPciConfigIrq
    repeat (first | exact ⟨rfl, rfl, rfl, rfl, rfl⟩ | split)
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem pciQueueOp_post_preserves_inv
    (cfg : PciDeviceConfig) {bs : PciBridgedState} (hInv : PciBridgedInv cfg bs)
    {qIdx : Nat} {q : QueueSlotConfig} {aq aq' : ActiveQueueRuntime}
    (hq : lookupPciQueue? cfg bs.transport qIdx = some q)
    (hLook : lookupActiveQueue bs.activeQueues qIdx = some aq)
    (hCfg : aq'.vqConfig = aq.vqConfig) (hPack : aq'.isPacked = aq.isPacked)
    {t1 : PciState}
    (hT1 : PciInv cfg t1 ∧ t1.queues = bs.transport.queues ∧
      t1.adminQueues = bs.transport.adminQueues ∧
      t1.driverFeatures = bs.transport.driverFeatures ∧ t1.featuresLocked = bs.transport.featuresLocked)
    (faulted : Bool) :
    let t2 := if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
        (stepPci cfg t1 (.device .signalNeedsReset)).state else t1
    PciBridgedInv cfg { transport := t2, activeQueues := upsertActiveQueue bs.activeQueues qIdx aq' } := by
  rcases hInv with ⟨_, hSound, hComp⟩
  have hMemAq : (qIdx, aq) ∈ bs.activeQueues := lookupActiveQueue_mem hLook
  have ⟨hLock, q0, hq0, hEn0, hCfgEq, hPackEq, hLay⟩ := hSound (qIdx, aq) hMemAq
  rw [hq] at hq0; cases hq0
  have hT2 : PciInv cfg
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepPci cfg t1 (.device .signalNeedsReset)).state else t1) ∧
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepPci cfg t1 (.device .signalNeedsReset)).state else t1).queues = bs.transport.queues ∧
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepPci cfg t1 (.device .signalNeedsReset)).state else t1).adminQueues = bs.transport.adminQueues ∧
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepPci cfg t1 (.device .signalNeedsReset)).state else t1).driverFeatures = bs.transport.driverFeatures ∧
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepPci cfg t1 (.device .signalNeedsReset)).state else t1).featuresLocked = bs.transport.featuresLocked := by
    split
    · have hI2 := stepPci_preserves_inv cfg hT1.1 (.device .signalNeedsReset)
      have ⟨_, hQ2, hAQ2, hF2, hL2⟩ := stepPci_deviceSignalNeedsReset_core cfg t1
      exact ⟨hI2, hQ2.trans hT1.2.1, hAQ2.trans hT1.2.2.1, hF2.trans hT1.2.2.2.1, hL2.trans hT1.2.2.2.2⟩
    · exact hT1
  have hLkpEq : ∀ idx, lookupPciQueue? cfg
      (if faulted && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
         (stepPci cfg t1 (.device .signalNeedsReset)).state else t1) idx =
      lookupPciQueue? cfg bs.transport idx :=
    lookupPciQueue?_eq_of_core cfg hT2.2.1 hT2.2.2.1 hT2.2.2.2.1 hT2.2.2.2.2
  refine ⟨hT2.1, ?_, ?_⟩
  · intro p hp
    rw [hLkpEq, hT2.2.2.2.1, hT2.2.2.2.2]
    rcases mem_upsertActiveQueue hp with rfl | ⟨_, hOld⟩
    · exact ⟨hLock, q, hq, hEn0, hCfg.trans hCfgEq, hPack.trans hPackEq, by rw [hCfg]; exact hLay⟩
    · exact hSound p hOld
  · intro i qi hqi hEni
    dsimp only at hqi ⊢
    rw [hLkpEq] at hqi
    rw [hT2.2.2.2.1]
    by_cases hi : i = qIdx
    · subst hi; rw [hq] at hqi; cases hqi
      exact ⟨aq', lookupActiveQueue_upsert_eq _ _ _, hCfg.trans hCfgEq, hPack.trans hPackEq⟩
    · rcases hComp i qi hqi hEni with ⟨aqI, hLookI, hCfgI, hPackI⟩
      exact ⟨aqI, by rw [lookupActiveQueue_upsert_ne _ _ _ _ hi]; exact hLookI, hCfgI, hPackI⟩

@[oasis_helper] theorem stepPciBridgedQueueOp_preserves_inv
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {bs : PciBridgedState} (hInv : PciBridgedInv cfg bs)
    (qIdx : Nat) (op : BridgedQueueOp) :
    PciBridgedInv cfg (stepPciBridgedQueueOp cfg pol bs qIdx op).1 := by
  have hTInv := hInv.1
  unfold stepPciBridgedQueueOp
  cases hq : lookupPciQueue? cfg bs.transport qIdx with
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
                exact pciQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .split st') hStCfg rfl
                  ⟨hTInv, rfl, rfl, rfl, rfl⟩ st'.needsReset
              · dsimp only
                have ⟨hI, _, hQ, hAQ, hF, hL⟩ := deliverPciQueueIrq_preserves_inv_and_core cfg hTInv qIdx
                exact pciQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .split st') hStCfg rfl
                  ⟨hI, hQ, hAQ, hF, hL⟩ st'.needsReset
            all_goals
              dsimp only
              exact pciQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .split st') hStCfg rfl
                ⟨hTInv, rfl, rfl, rfl, rfl⟩ st'.needsReset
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
                exact pciQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .packed st') hStCfg rfl
                  ⟨hTInv, rfl, rfl, rfl, rfl⟩ st'.needsReset
              · dsimp only
                have ⟨hI, _, hQ, hAQ, hF, hL⟩ := deliverPciQueueIrq_preserves_inv_and_core cfg hTInv qIdx
                exact pciQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .packed st') hStCfg rfl
                  ⟨hI, hQ, hAQ, hF, hL⟩ st'.needsReset
            all_goals
              dsimp only
              exact pciQueueOp_post_preserves_inv cfg hInv hq hLook (aq' := .packed st') hStCfg rfl
                ⟨hTInv, rfl, rfl, rfl, rfl⟩ st'.needsReset
    · simp only [hGate, Bool.not_false, ↓reduceIte]
      repeat (first | exact hInv | split)

private theorem writePciQueueAddrHalf_ok_preserves_enabled
    {cfg : PciDeviceConfig} {st st' : PciState} {upd : QueueSlotConfig → QueueSlotConfig}
    (hPresEn : ∀ q, (upd q).enabled = q.enabled)
    (hOk : writePciQueueAddrHalf cfg st upd = .ok st') :
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked ∧
    (∀ (i : Nat) (q : QueueSlotConfig), lookupPciQueue? cfg st i = some q → q.enabled = true →
      lookupPciQueue? cfg st' i = some q) ∧
    (∀ (i : Nat) (q' : QueueSlotConfig), lookupPciQueue? cfg st' i = some q' → q'.enabled = true →
      lookupPciQueue? cfg st i = some q') := by
  unfold writePciQueueAddrHalf at hOk
  cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none => simp [hq0] at hOk
  | some q0 =>
    simp only [hq0] at hOk
    by_cases hEn0 : q0.enabled = true
    · simp [hEn0] at hOk
    · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOk
        cases hOk
        refine ⟨updatePciQueue_driverFeatures _ _ _ _, updatePciQueue_featuresLocked _ _ _ _, ?_, ?_⟩
        · intro i q hqi hEni
          have hne : i ≠ st.queueSelect.toNat := by
            intro hEq; subst hEq; rw [hq0] at hqi; cases hqi; exact hEn0 hEni
          rw [updatePciQueue_lookup_ne cfg st st.queueSelect.toNat i upd hne]; exact hqi
        · intro i q' hqi hEni
          rcases updatePciQueue_lookup_cases cfg st st.queueSelect.toNat i upd hqi with
            ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨_, hOld⟩
          · rw [hq0] at hPrev; cases hPrev; rw [hPresEn] at hEni; exact absurd hEni hEn0
          · exact hOld
      · simp [hEn0, hMut] at hOk

private theorem stepPciWriteCommon_other_ok_preserves_active
    (cfg : PciDeviceConfig) {st st' : PciState} (hInv : PciInv cfg st)
    (offset width val : Nat)
    (hNotReset : ¬(offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧ val = 0))
    (hNotEnable : ¬(offset = pciCommonOffset .queueEnable ∧ width = pciAccessWidth .queueEnable ∧ val = 1))
    (hOk : stepPciWriteCommon cfg st offset width val = .ok st') :
    (st.featuresLocked = true → st'.featuresLocked = true ∧ st'.driverFeatures = st.driverFeatures) ∧
    (∀ (i : Nat) (q : QueueSlotConfig), lookupPciQueue? cfg st i = some q → q.enabled = true →
      ∃ q', lookupPciQueue? cfg st' i = some q' ∧ q'.enabled = true ∧
        q'.toVqConfig st'.driverFeatures = q.toVqConfig st.driverFeatures) ∧
    (∀ (i : Nat) (q' : QueueSlotConfig), lookupPciQueue? cfg st' i = some q' → q'.enabled = true →
      ∃ q, lookupPciQueue? cfg st i = some q ∧ q.enabled = true ∧
        q'.toVqConfig st'.driverFeatures = q.toVqConfig st.driverFeatures) := by
  have hId : ∀ (s : PciState),
      s.queues = st.queues → s.adminQueues = st.adminQueues →
      s.driverFeatures = st.driverFeatures →
      (st.featuresLocked = true → s.featuresLocked = true) →
      (st.featuresLocked = true → s.featuresLocked = true ∧ s.driverFeatures = st.driverFeatures) ∧
      (∀ (i : Nat) (q : QueueSlotConfig), lookupPciQueue? cfg st i = some q → q.enabled = true →
        ∃ q', lookupPciQueue? cfg s i = some q' ∧ q'.enabled = true ∧
          q'.toVqConfig s.driverFeatures = q.toVqConfig st.driverFeatures) ∧
      (∀ (i : Nat) (q' : QueueSlotConfig), lookupPciQueue? cfg s i = some q' → q'.enabled = true →
        ∃ q, lookupPciQueue? cfg st i = some q ∧ q.enabled = true ∧
          q'.toVqConfig s.driverFeatures = q.toVqConfig st.driverFeatures) := by
    intro s hQ hAQ hF hL
    have hLkpOfLock : ∀ i, st.featuresLocked = true → lookupPciQueue? cfg s i = lookupPciQueue? cfg st i := by
      intro i hLock
      exact lookupPciQueue?_eq_of_core cfg hQ hAQ hF (by rw [hL hLock, hLock]) i
    refine ⟨fun hl => ⟨hL hl, hF⟩, ?_, ?_⟩
    · intro i q hqi hEn
      have hLock := (pciInv_lookup_enabled hInv hqi hEn).1
      exact ⟨q, (hLkpOfLock i hLock).trans hqi, hEn, by rw [hF]⟩
    · intro i q' hqi hEn
      unfold lookupPciQueue? at hqi
      cases hReg : s.queues[i]? with
      | some q0 =>
        rw [hReg] at hqi; cases hqi
        rw [hQ] at hReg
        exact ⟨q', lookupPciQueue?_of_queues cfg st hReg, hEn, by rw [hF]⟩
      | none =>
        rw [hReg] at hqi; dsimp only at hqi
        split at hqi
        · rw [hAQ] at hqi
          have hLock := (hInv.2.2.2.2.2 (i - cfg.adminQueueIndex.toNat) q' hqi hEn).1
          have hge : ¬ (i < st.queues.length) := by
            rw [← hQ]; intro hlt; exact absurd (List.getElem?_eq_getElem hlt) (by simp [hReg])
          have hAdmS : (pciAdminVqActive cfg s &&
              decide (cfg.adminQueueIndex.toNat ≤ i) &&
              decide (i < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true := by assumption
          have hAdmSt : (pciAdminVqActive cfg st &&
              decide (cfg.adminQueueIndex.toNat ≤ i) &&
              decide (i < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true := by
            simpa [pciAdminVqActive, PciState.negotiated, hQ, hF, hLock, hL hLock] using hAdmS
          exact ⟨q', lookupPciQueue?_of_admin cfg st hge hAdmSt hqi, hEn, by rw [hF]⟩
        · cases hqi
  have hAddr : ∀ {upd : QueueSlotConfig → QueueSlotConfig},
      writePciQueueAddrHalf cfg st upd = .ok st' →
      (∀ q, (upd q).enabled = q.enabled) →
      (st.featuresLocked = true → st'.featuresLocked = true ∧ st'.driverFeatures = st.driverFeatures) ∧
      (∀ (i : Nat) (q : QueueSlotConfig), lookupPciQueue? cfg st i = some q → q.enabled = true →
        ∃ q', lookupPciQueue? cfg st' i = some q' ∧ q'.enabled = true ∧
          q'.toVqConfig st'.driverFeatures = q.toVqConfig st.driverFeatures) ∧
      (∀ (i : Nat) (q' : QueueSlotConfig), lookupPciQueue? cfg st' i = some q' → q'.enabled = true →
        ∃ q, lookupPciQueue? cfg st i = some q ∧ q.enabled = true ∧
          q'.toVqConfig st'.driverFeatures = q.toVqConfig st.driverFeatures) := by
    intro upd hW hPE
    have ⟨hF, hL, hFwd, hBwd⟩ := writePciQueueAddrHalf_ok_preserves_enabled hPE hW
    refine ⟨fun hl => ⟨hL ▸ hl, hF⟩,
      fun i q hqi hEn => ⟨q, hFwd i q hqi hEn, hEn, by rw [hF]⟩,
      fun i q' hqi hEn => ⟨q', hBwd i q' hqi hEn, hEn, by rw [hF]⟩⟩
  unfold stepPciWriteCommon at hOk
  split at hOk
  all_goals try (rename_i h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h)
  all_goals try cases hOk
  all_goals try exact hId _ rfl rfl rfl id
  all_goals try (split at hOk <;> (cases hOk <;> exact hId _ rfl rfl rfl id))
  all_goals try exact hAddr hOk (fun _ => rfl)
  -- 0x0C, 4 (driver_feature)
  · by_cases hBlock : (!canWriteDriverFeatures st.status || st.featuresLocked) = true
    · simp [hBlock] at hOk
    · simp only [hBlock, Bool.false_eq_true, ↓reduceIte] at hOk
      cases hOk
      have hNotLock : st.featuresLocked = false := by
        cases hL : st.featuresLocked with
        | false => rfl
        | true => simp [hL] at hBlock
      refine ⟨fun hl => by simp [hNotLock] at hl, ?_, ?_⟩
      · intro i q hqi hEn; exact absurd (pciInv_lookup_enabled hInv hqi hEn).1 (by simp [hNotLock])
      · intro i q' hqi hEn
        unfold lookupPciQueue? at hqi
        cases hReg : st.queues[i]? with
        | some q0 =>
          rw [hReg] at hqi; cases hqi
          exact absurd (hInv.2.2.2.1 i q' hReg hEn).1 (by simp [hNotLock])
        | none =>
          rw [hReg] at hqi; dsimp only at hqi
          simp [pciAdminVqActive, PciState.negotiated, hNotLock] at hqi
  -- 0x14, 1 (device_status)
  · dsimp only at hOk
    cases hVal : validateStatusWrite st.status val
        (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
         driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)
        (st.negotiated VIRTIO_F_SUSPEND) with
    | reset =>
      have hRel := (validateStatusWrite_iff_rel _ _ _ _ .reset).mp hVal
      have hv0 : val = 0 := by
        generalize st.status = cur at hRel
        generalize (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
          driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap) = acc at hRel
        generalize (st.negotiated VIRTIO_F_SUSPEND) = sn at hRel
        cases hRel; rfl
      exact absurd ⟨rfl, rfl, hv0⟩ hNotReset
    | advanced nextStatus =>
      rw [hVal] at hOk; cases hOk
      exact hId _ rfl rfl rfl (fun hl => by simp [hl])
    | suspendRequested nextStatus =>
      rw [hVal] at hOk; cases hOk
      exact hId _ rfl rfl rfl id
    | resumeRequested nextStatus =>
      rw [hVal] at hOk; cases hOk
      exact hId _ rfl rfl rfl id
    | failedLatched nextStatus =>
      rw [hVal] at hOk; cases hOk
      exact hId _ rfl rfl rfl id
    | featuresOkRejected _ => rw [hVal] at hOk; cases hOk
    | rejected _ => rw [hVal] at hOk; cases hOk
  -- 0x18, 2 (queue_size)
  · cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
    | none => simp [hq0] at hOk
    | some q0 =>
      simp only [hq0] at hOk
      by_cases hEn0 : q0.enabled = true
      · simp [hEn0] at hOk
      · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
        · by_cases hSz : q0.sizeValueValid st.driverFeatures val = true
          · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOk
            cases hOk
            refine ⟨fun hl => ⟨by rw [updatePciQueue_featuresLocked]; exact hl, updatePciQueue_driverFeatures _ _ _ _⟩, ?_, ?_⟩
            · intro i q hqi hEn
              have hne : i ≠ st.queueSelect.toNat := by
                intro hEq; subst hEq; rw [hq0] at hqi; cases hqi; exact hEn0 hEn
              exact ⟨q, by rw [updatePciQueue_lookup_ne cfg st st.queueSelect.toNat i _ hne]; exact hqi, hEn,
                by rw [updatePciQueue_driverFeatures]⟩
            · intro i q' hqi hEn
              rcases updatePciQueue_lookup_cases cfg st st.queueSelect.toNat i
                  (fun slot => { slot with size := val }) hqi with
                ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨_, hOld⟩
              · rw [hq0] at hPrev; cases hPrev; exact absurd hEn hEn0
              · exact ⟨q', hOld, hEn, by rw [updatePciQueue_driverFeatures]⟩
          · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOk
            contradiction
        · simp [hEn0, hMut] at hOk
  -- 0x1A, 2 (queue_msix_vector)
  · split at hOk
    · cases hOk
    · cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
      | none => simp [hq0] at hOk
      | some q0 =>
        simp only [hq0] at hOk
        by_cases hZero : (q0.maxSize == 0) = true
        · simp [hZero] at hOk
        · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk
          refine ⟨fun hl => ⟨by rw [updatePciQueue_featuresLocked]; exact hl, updatePciQueue_driverFeatures _ _ _ _⟩, ?_, ?_⟩
          · intro i q hqi hEn
            by_cases hi : i = st.queueSelect.toNat
            · subst hi
              exact ⟨{ q with msixVector := mapMsixVector cfg val },
                updatePciQueue_lookup_eq cfg st hqi _,
                hEn, by rw [updatePciQueue_driverFeatures]; rfl⟩
            · exact ⟨q, by rw [updatePciQueue_lookup_ne cfg st st.queueSelect.toNat i _ hi]; exact hqi, hEn,
                by rw [updatePciQueue_driverFeatures]⟩
          · intro i q' hqi hEn
            rcases updatePciQueue_lookup_cases cfg st st.queueSelect.toNat i
                (fun slot => { slot with msixVector := mapMsixVector cfg val }) hqi with
              ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨_, hOld⟩
            · exact ⟨qPrev, hPrev, hEn, by rw [updatePciQueue_driverFeatures]; rfl⟩
            · exact ⟨q', hOld, hEn, by rw [updatePciQueue_driverFeatures]⟩
  -- 0x1C, 2 (queue_enable)
  · by_cases hv0 : (val == 0) = true
    · simp [hv0] at hOk
    · by_cases hv1 : (val != 1) = true
      · simp [hv0, hv1] at hOk
      · have hvEq : val = 1 := by
          cases hB : (val == 1) with
          | true => exact beq_iff_eq.mp hB
          | false => simp [bne, hB] at hv1
        exact absurd ⟨rfl, rfl, hvEq⟩ hNotEnable
  -- 0x3A, 2 (queue_reset)
  · split at hOk
    · cases hOk
    · split at hOk
      · cases hOk
      · split at hOk
        · cases hOk
        · cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
          | none => simp [hq0] at hOk
          | some q0 =>
            simp only [hq0] at hOk
            by_cases hZero : (q0.maxSize == 0) = true
            · simp [hZero] at hOk
            · simp only [hZero, Bool.false_eq_true, ↓reduceIte] at hOk; cases hOk
              refine ⟨fun hl => ⟨by rw [updatePciQueue_featuresLocked]; exact hl, updatePciQueue_driverFeatures _ _ _ _⟩, ?_, ?_⟩
              · intro i q hqi hEn
                by_cases hi : i = st.queueSelect.toNat
                · subst hi
                  exact ⟨{ q with resetting := true },
                    updatePciQueue_lookup_eq cfg st hqi _,
                    hEn, by rw [updatePciQueue_driverFeatures]; rfl⟩
                · exact ⟨q, by rw [updatePciQueue_lookup_ne cfg st st.queueSelect.toNat i _ hi]; exact hqi, hEn,
                    by rw [updatePciQueue_driverFeatures]⟩
              · intro i q' hqi hEn
                rcases updatePciQueue_lookup_cases cfg st st.queueSelect.toNat i
                    (fun slot => { slot with resetting := true }) hqi with
                  ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨_, hOld⟩
                · exact ⟨qPrev, hPrev, hEn, by rw [updatePciQueue_driverFeatures]; rfl⟩
                · exact ⟨q', hOld, hEn, by rw [updatePciQueue_driverFeatures]⟩

private theorem stepPci_non_ok_preserves_core
    (cfg : PciDeviceConfig) (st : PciState) (act : PciAction)
    {out : PciStepOutcome} (hOut : stepPci cfg st act = out)
    (hNotOk : ∀ t, out ≠ .ok t) :
    out.state.queues = st.queues ∧
    out.state.adminQueues = st.adminQueues ∧
    out.state.driverFeatures = st.driverFeatures ∧
    out.state.featuresLocked = st.featuresLocked := by
  rcases act with op | op <;> cases op
  case driver.readCommon offset width =>
    simp only [stepPci] at hOut; unfold stepPciReadCommon at hOut
    repeat (first | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩) | split at hOut | dsimp only at hOut)
  case driver.writeCommon offset width val =>
    simp only [stepPci] at hOut; unfold stepPciWriteCommon at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | unfold writePciQueueAddrHalf at hOut
      | split at hOut
      | dsimp only at hOut)
  case driver.readIsr =>
    simp only [stepPci] at hOut; subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩
  case driver.notifyQueue width rawVal =>
    simp only [stepPci] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case driver.readDeviceConfig offset width =>
    simp only [stepPci] at hOut
    repeat (first
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case driver.writeDeviceConfig offset width val =>
    simp only [stepPci] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.signalUsed qIdx =>
    simp only [stepPci] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.updateConfig offset newBytes =>
    simp only [stepPci] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.signalNeedsReset =>
    simp only [stepPci] at hOut
    split at hOut <;> (subst hOut; exact absurd rfl (hNotOk _))
  case device.completeQueueReset qIdx =>
    simp only [stepPci] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.completeSuspend _ =>
    simp only [stepPci] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)
  case device.completeResume _ =>
    simp only [stepPci] at hOut
    repeat (first
      | (subst hOut; exact absurd rfl (hNotOk _))
      | (subst hOut; exact ⟨rfl, rfl, rfl, rfl⟩)
      | split at hOut
      | dsimp only at hOut)

@[oasis_helper] theorem stepPciBridged_preserves_inv
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {bs : PciBridgedState} (hInv : PciBridgedInv cfg bs)
    (act : PciAction) (memAvailIdx : Option (BitVec 16) := none) :
    PciBridgedInv cfg (stepPciBridged cfg pol bs act memAvailIdx).1 := by
  rcases hInv with ⟨hTInv, hSound, hComp⟩
  have hInv0 : PciBridgedInv cfg bs := ⟨hTInv, hSound, hComp⟩
  have hPostT : PciInv cfg (stepPci cfg bs.transport act).state :=
    stepPci_preserves_inv cfg hTInv act
  have hPresOfCore : ∀ (t' : PciState), PciInv cfg t' →
      t'.queues = bs.transport.queues → t'.adminQueues = bs.transport.adminQueues →
      t'.driverFeatures = bs.transport.driverFeatures → t'.featuresLocked = bs.transport.featuresLocked →
      PciBridgedInv cfg { transport := t', activeQueues := bs.activeQueues } := by
    intro t' hP hQ hAQ hF hL
    have hLkp := lookupPciQueue?_eq_of_core cfg hQ hAQ hF hL
    refine ⟨hP, ?_, ?_⟩
    · intro p hp; dsimp only; rw [hLkp, hF, hL]; exact hSound p hp
    · intro i q hqi hEn; dsimp only at hqi ⊢; rw [hLkp] at hqi; rw [hF]; exact hComp i q hqi hEn
  unfold stepPciBridged
  cases hOut : stepPci cfg bs.transport act with
  | readOk v t' =>
    rw [hOut] at hPostT
    have hCore := stepPci_non_ok_preserves_core cfg bs.transport act hOut (fun _ h => by cases h)
    exact hPresOfCore t' hPostT hCore.1 hCore.2.1 hCore.2.2.1 hCore.2.2.2
  | featuresRejected t' =>
    rw [hOut] at hPostT
    have hCore := stepPci_non_ok_preserves_core cfg bs.transport act hOut (fun _ h => by cases h)
    exact hPresOfCore t' hPostT hCore.1 hCore.2.1 hCore.2.2.1 hCore.2.2.2
  | rejected err t' =>
    rw [hOut] at hPostT
    have hCore := stepPci_non_ok_preserves_core cfg bs.transport act hOut (fun _ h => by cases h)
    exact hPresOfCore t' hPostT hCore.1 hCore.2.1 hCore.2.2.1 hCore.2.2.2
  | ok t' =>
    rw [hOut] at hPostT
    dsimp only [PciStepOutcome.state] at hPostT ⊢
    rcases act with op | op <;> cases op
    case driver.writeCommon offset width val =>
      dsimp only
      by_cases hRst : ((offset, width) == pciCommonAccess .deviceStatus && val == 0) = true
      · simp only [hRst, ↓reduceIte]
        simp only [Bool.and_eq_true, beq_iff_eq, pciCommonAccess, Prod.mk.injEq] at hRst
        rcases hRst with ⟨⟨rfl, rfl⟩, rfl⟩
        have hEq := (T_pci_reset_complete cfg bs.transport).1
        rw [hEq] at hOut; cases hOut
        refine ⟨resetPciState_inv cfg bs.transport.configSpace, (fun _ hp => by cases hp), ?_⟩
        intro i q hqi hEn
        have hL := (pciInv_lookup_enabled (resetPciState_inv cfg bs.transport.configSpace) hqi hEn).1
        simp [resetPciState, initPciState] at hL
      · simp only [hRst, Bool.false_eq_true, ↓reduceIte]
        by_cases hEnW : ((offset, width) == pciCommonAccess .queueEnable && val == 1) = true
        · simp only [hEnW, ↓reduceIte]
          simp only [Bool.and_eq_true, beq_iff_eq, pciCommonAccess, Prod.mk.injEq] at hEnW
          rcases hEnW with ⟨⟨rfl, rfl⟩, rfl⟩
          simp only [stepPci, stepPciWriteCommon, pciCommonRegisterABI] at hOut
          cases hq0 : lookupPciQueue? cfg bs.transport bs.transport.queueSelect.toNat with
          | none => simp [hq0] at hOut
          | some q0 =>
            simp only [hq0] at hOut
            by_cases hEn0 : q0.enabled = true
            · simp [hEn0] at hOut
            · by_cases hMut : q0.canMutateConfig bs.transport.status bs.transport.driverFeatures = true
              · simp [hEn0, hMut] at hOut
                split at hOut
                · cases hOut
                · cases hOut
                  let effSize := pciPresentedQueueSize bs.transport q0
                  have hqNew : lookupPciQueue? cfg
                      (updatePciQueue cfg bs.transport bs.transport.queueSelect.toNat
                        (fun slot => { slot with size := effSize, enabled := true, resetting := false }))
                      bs.transport.queueSelect.toNat =
                      some { q0 with size := effSize, enabled := true, resetting := false } :=
                    updatePciQueue_lookup_eq cfg bs.transport hq0 _
                  dsimp only [effSize] at hqNew ⊢
                  rw [hqNew]
                  have hDisp := initActiveQueueRuntime_dispatch { q0 with size := effSize, enabled := true, resetting := false }
                    (updatePciQueue cfg bs.transport bs.transport.queueSelect.toNat
                      (fun slot => { slot with size := effSize, enabled := true, resetting := false })).driverFeatures
                  have hSlotInv := pciInv_lookup_enabled hPostT hqNew rfl
                  refine ⟨hPostT, ?_, ?_⟩
                  · intro p hp
                    rcases mem_upsertActiveQueue hp with rfl | ⟨hne, hOld⟩
                    · exact ⟨hSlotInv.1, { q0 with size := effSize, enabled := true, resetting := false }, hqNew, rfl,
                        hDisp.1, hDisp.2.2.1, by rw [hDisp.1]; exact hSlotInv.2.2⟩
                    · have ⟨hL, qP, hqP, hEnP, hCfgP, hPackP, hLayP⟩ := hSound p hOld
                      exact ⟨by rw [updatePciQueue_featuresLocked]; exact hL, qP,
                        by rw [updatePciQueue_lookup_ne cfg bs.transport bs.transport.queueSelect.toNat p.1 _ hne]; exact hqP,
                        hEnP, by rw [updatePciQueue_driverFeatures]; exact hCfgP,
                        by rw [updatePciQueue_driverFeatures]; exact hPackP, hLayP⟩
                  · intro i qi hqi hEni
                    by_cases hi : i = bs.transport.queueSelect.toNat
                    · subst hi
                      rw [hqNew] at hqi; cases hqi
                      exact ⟨initActiveQueueRuntime { q0 with size := effSize, enabled := true, resetting := false }
                          (updatePciQueue cfg bs.transport bs.transport.queueSelect.toNat
                            (fun slot => { slot with size := effSize, enabled := true, resetting := false })).driverFeatures,
                        lookupActiveQueue_upsert_eq _ _ _, hDisp.1, hDisp.2.2.1⟩
                    · rw [updatePciQueue_lookup_ne cfg bs.transport bs.transport.queueSelect.toNat i _ hi] at hqi
                      rcases hComp i qi hqi hEni with ⟨aqI, hLookI, hCfgI, hPackI⟩
                      exact ⟨aqI, by rw [lookupActiveQueue_upsert_ne _ _ _ _ hi]; exact hLookI,
                        by rw [updatePciQueue_driverFeatures]; exact hCfgI,
                        by rw [updatePciQueue_driverFeatures]; exact hPackI⟩
              · simp [hEn0, hMut] at hOut
        · simp only [hEnW, Bool.false_eq_true, ↓reduceIte]
          have hNR : ¬(offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧ val = 0) := by
            intro ⟨h1, h2, h3⟩; simp [pciCommonAccess, h1, h2, h3] at hRst
          have hNE : ¬(offset = pciCommonOffset .queueEnable ∧ width = pciAccessWidth .queueEnable ∧ val = 1) := by
            intro ⟨h1, h2, h3⟩; simp [pciCommonAccess, h1, h2, h3] at hEnW
          have ⟨hFL, hFwd, hBwd⟩ := stepPciWriteCommon_other_ok_preserves_active cfg hTInv
            offset width val hNR hNE hOut
          refine ⟨hPostT, ?_, ?_⟩
          · intro p hp
            have ⟨hL, q, hq, hEn, hCfg, hPack, hLay⟩ := hSound p hp
            have ⟨hL', hF'⟩ := hFL hL
            have ⟨q', hq', hEn', hVq'⟩ := hFwd p.1 q hq hEn
            exact ⟨hL', q', hq', hEn', by rw [hVq']; exact hCfg, by rw [hF']; exact hPack, hLay⟩
          · intro i q' hqi' hEn'
            have ⟨q, hqi, hEn, hVq'⟩ := hBwd i q' hqi' hEn'
            have hL : bs.transport.featuresLocked = true := (pciInv_lookup_enabled hTInv hqi hEn).1
            have ⟨_, hF'⟩ := hFL hL
            rcases hComp i q hqi hEn with ⟨aq, hLook, hCfg, hPack⟩
            exact ⟨aq, hLook, by rw [hVq']; exact hCfg, by rw [hF']; exact hPack⟩
    case device.completeQueueReset qIdx =>
      dsimp only
      simp only [stepPci] at hOut
      split at hOut
      · cases hOut
      · cases hq0 : lookupPciQueue? cfg bs.transport qIdx with
        | none => simp [hq0] at hOut
        | some q0 =>
          simp only [hq0] at hOut
          by_cases hR0 : q0.resetting = true
          · simp only [hR0, ↓reduceIte] at hOut; cases hOut
            refine ⟨hPostT, ?_, ?_⟩
            · intro p hp
              have ⟨hne, hOld⟩ := mem_eraseActiveQueue hp
              have ⟨hL, qP, hqP, hEnP, hCfgP, hPackP, hLayP⟩ := hSound p hOld
              exact ⟨by rw [updatePciQueue_featuresLocked]; exact hL, qP,
                by rw [updatePciQueue_lookup_ne cfg bs.transport qIdx p.1 _ hne]; exact hqP,
                hEnP, by rw [updatePciQueue_driverFeatures]; exact hCfgP,
                by rw [updatePciQueue_driverFeatures]; exact hPackP, hLayP⟩
            · intro i qi hqi hEni
              rcases updatePciQueue_lookup_cases cfg bs.transport qIdx i
                  (QueueSlotConfig.resetQueueOnly .pci) hqi with
                ⟨rfl, _, _, rfl⟩ | ⟨hne, hOld⟩
              · simp [QueueSlotConfig.resetQueueOnly] at hEni
              · rcases hComp i qi hOld hEni with ⟨aqI, hLookI, hCfgI, hPackI⟩
                exact ⟨aqI, by rw [lookupActiveQueue_erase_ne _ _ _ hne]; exact hLookI,
                  by rw [updatePciQueue_driverFeatures]; exact hCfgI,
                  by rw [updatePciQueue_driverFeatures]; exact hPackI⟩
          · simp [hR0] at hOut
    case driver.notifyQueue width rawVal =>
      dsimp only
      have hEq : t' = bs.transport := by
        simp only [stepPci] at hOut
        repeat (first | (cases hOut <;> rfl) | split at hOut | dsimp only at hOut)
      subst hEq
      cases bs with
      | mk t0 aqs0 =>
        dsimp only at hInv0 ⊢
        cases hRes : resolvePciNotifyQueueIdx cfg t0 rawVal with
        | none => exact hInv0
        | some qIdx =>
          dsimp only
          cases hLook : lookupActiveQueue aqs0 qIdx with
          | none => exact hInv0
          | some aq =>
            cases aq with
            | split st => exact stepPciBridgedQueueOp_preserves_inv cfg pol hInv0 qIdx _
            | packed st => exact stepPciBridgedQueueOp_preserves_inv cfg pol hInv0 qIdx _
    case driver.writeDeviceConfig offset width val =>
      simp only [stepPci] at hOut
      split at hOut
      · cases hOut
      · split at hOut
        · cases hOut; exact ⟨hPostT, hSound, hComp⟩
        · cases hOut
    case device.signalUsed qIdx =>
      simp only [stepPci] at hOut
      split at hOut
      · cases hOut
      · split at hOut
        · split at hOut
          · cases hOut
            have ⟨_, _, hQ, hAQ, hF, hL⟩ := deliverPciQueueIrq_preserves_inv_and_core cfg hTInv qIdx
            exact hPresOfCore _ hPostT hQ hAQ hF hL
          · cases hOut
        · cases hOut
    case device.updateConfig offset newBytes =>
      simp only [stepPci] at hOut
      have hCore : ∀ (s : PciState),
          (deliverPciConfigIrq cfg s).queues = s.queues ∧
          (deliverPciConfigIrq cfg s).adminQueues = s.adminQueues ∧
          (deliverPciConfigIrq cfg s).driverFeatures = s.driverFeatures ∧
          (deliverPciConfigIrq cfg s).featuresLocked = s.featuresLocked := by
        intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
      split at hOut
      · split at hOut
        · cases hOut
        · cases hOut; exact ⟨hPostT, hSound, hComp⟩
      · split at hOut
        · cases hOut
        · split at hOut
          · cases hOut
            exact hPresOfCore _ hPostT (hCore _).1 (hCore _).2.1 (hCore _).2.2.1 (hCore _).2.2.2
          · cases hOut; exact ⟨hPostT, hSound, hComp⟩
    case device.signalNeedsReset =>
      have hCore := stepPci_deviceSignalNeedsReset_core cfg bs.transport
      rw [hOut] at hCore
      dsimp only [PciStepOutcome.state] at hCore
      exact hPresOfCore t' hPostT hCore.2.1 hCore.2.2.1 hCore.2.2.2.1 hCore.2.2.2.2
    case device.completeSuspend succeeded =>
      dsimp only
      split
      · exact hInv0
      · simp only [stepPci] at hOut
        have hCore : ∀ (s : PciState),
            (deliverPciConfigIrq cfg s).queues = s.queues ∧
            (deliverPciConfigIrq cfg s).adminQueues = s.adminQueues ∧
            (deliverPciConfigIrq cfg s).driverFeatures = s.driverFeatures ∧
            (deliverPciConfigIrq cfg s).featuresLocked = s.featuresLocked := by
          intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
        split at hOut
        · cases succeeded
          · simp only [Bool.false_eq_true, ↓reduceIte] at hOut; cases hOut
            exact hPresOfCore _ hPostT (hCore _).1 (hCore _).2.1 (hCore _).2.2.1 (hCore _).2.2.2
          · simp only [↓reduceIte] at hOut; cases hOut
            exact ⟨hPostT, hSound, hComp⟩
        · cases hOut
    case device.completeResume succeeded =>
      simp only [stepPci] at hOut
      have hCore : ∀ (s : PciState),
          (deliverPciConfigIrq cfg s).queues = s.queues ∧
          (deliverPciConfigIrq cfg s).adminQueues = s.adminQueues ∧
          (deliverPciConfigIrq cfg s).driverFeatures = s.driverFeatures ∧
          (deliverPciConfigIrq cfg s).featuresLocked = s.featuresLocked := by
        intro s; unfold deliverPciConfigIrq; repeat (first | exact ⟨rfl, rfl, rfl, rfl⟩ | split)
      split at hOut
      · cases succeeded
        · simp only [Bool.false_eq_true, ↓reduceIte] at hOut; cases hOut
          exact hPresOfCore _ hPostT (hCore _).1 (hCore _).2.1 (hCore _).2.2.1 (hCore _).2.2.2
        · simp only [↓reduceIte] at hOut
          split at hOut
          · cases hOut
            exact hPresOfCore _ hPostT (hCore _).1 (hCore _).2.1 (hCore _).2.2.1 (hCore _).2.2.2
          · cases hOut
            exact ⟨hPostT, hSound, hComp⟩
      · cases hOut
    case driver.readCommon _ _ =>
      simp only [stepPci] at hOut; unfold stepPciReadCommon at hOut
      repeat (first | cases hOut | split at hOut)
    case driver.readIsr => simp only [stepPci] at hOut; cases hOut
    case driver.readDeviceConfig _ _ =>
      simp only [stepPci] at hOut; repeat (first | cases hOut | split at hOut)

@[oasis_helper] theorem stepPciBridgedAction_preserves_inv
    (cfg : PciDeviceConfig) (pol : QueuePolicy)
    {bs : PciBridgedState} (hInv : PciBridgedInv cfg bs) (act : PciBridgedAction) :
    PciBridgedInv cfg (stepPciBridgedAction cfg pol bs act).state := by
  cases act with
  | transport a memAvailIdx =>
    exact stepPciBridged_preserves_inv cfg pol hInv a memAvailIdx
  | queueOp qIdx op =>
    exact stepPciBridgedQueueOp_preserves_inv cfg pol hInv qIdx op

/-- **Trace-Level Bridged PCI Soundness**:
    Across ANY interleaved sequence of PCI transport actions and Phase 1a virtqueue operations
    starting from `initPciBridgedState cfg`, `PciBridgedInv cfg` is inductively preserved! -/
@[oasis_helper] theorem T_pciBridged_trace_preserves_inv
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (acts : List PciBridgedAction) :
    PciBridgedInv cfg (runPciBridgedTrace cfg pol (initPciBridgedState cfg) acts).1 := by
  suffices h : ∀ (bs : PciBridgedState) (acc : List PciBridgedOutcome),
      PciBridgedInv cfg bs →
      PciBridgedInv cfg (acts.foldl (fun (cur, a) act =>
        let out := stepPciBridgedAction cfg pol cur act
        (out.state, a ++ [out])) (bs, acc)).1 from
    h (initPciBridgedState cfg) [] (initPciBridgedState_inv cfg)
  induction acts with
  | nil => intro bs acc hInv; exact hInv
  | cons act rest ih =>
    intro bs acc hInv
    exact ih (stepPciBridgedAction cfg pol bs act).state
      (acc ++ [stepPciBridgedAction cfg pol bs act])
      (stepPciBridgedAction_preserves_inv cfg pol hInv act)


end LeanVirtio.Transport
