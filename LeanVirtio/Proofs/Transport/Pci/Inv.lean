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
# VirtIO 1.4 PCI Transport Core Invariant & Reset Proofs (§4.1)

Core `PciInv` preservation, `pciCommonRegisterABI`, complete reset (`T_pci_reset_complete`),
and notify/admin-VQ config `iff` equivalences shared by `Transport.Runtime` and `Device.*`.
-/

module

public import LeanVirtio.Spec.Transport.Pci
import LeanVirtio.Proofs.Lifecycle
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

-- Normalize concrete offsets without unfolding layout lookup in subsequent proofs.
@[oasis_helper] theorem pciCommonRegisterABI :
    (pciCommonOffset .deviceFeatureSelect = 0x00 ∧ pciAccessWidth .deviceFeatureSelect = 4) ∧
    (pciCommonOffset .deviceFeature = 0x04 ∧ pciAccessWidth .deviceFeature = 4) ∧
    (pciCommonOffset .driverFeatureSelect = 0x08 ∧ pciAccessWidth .driverFeatureSelect = 4) ∧
    (pciCommonOffset .driverFeature = 0x0C ∧ pciAccessWidth .driverFeature = 4) ∧
    (pciCommonOffset .configMsixVector = 0x10 ∧ pciAccessWidth .configMsixVector = 2) ∧
    (pciCommonOffset .numQueues = 0x12 ∧ pciAccessWidth .numQueues = 2) ∧
    (pciCommonOffset .deviceStatus = 0x14 ∧ pciAccessWidth .deviceStatus = 1) ∧
    (pciCommonOffset .configGeneration = 0x15 ∧ pciAccessWidth .configGeneration = 1) ∧
    (pciCommonOffset .queueSelect = 0x16 ∧ pciAccessWidth .queueSelect = 2) ∧
    (pciCommonOffset .queueSize = 0x18 ∧ pciAccessWidth .queueSize = 2) ∧
    (pciCommonOffset .queueMsixVector = 0x1A ∧ pciAccessWidth .queueMsixVector = 2) ∧
    (pciCommonOffset .queueEnable = 0x1C ∧ pciAccessWidth .queueEnable = 2) ∧
    (pciCommonOffset .queueNotifyOff = 0x1E ∧ pciAccessWidth .queueNotifyOff = 2) ∧
    (pciCommonOffset .queueDesc = 0x20 ∧ pciAccessWidth .queueDesc = 4) ∧
    pciHighOffset .queueDesc = 0x24 ∧
    (pciCommonOffset .queueDriver = 0x28 ∧ pciAccessWidth .queueDriver = 4) ∧
    pciHighOffset .queueDriver = 0x2C ∧
    (pciCommonOffset .queueDevice = 0x30 ∧ pciAccessWidth .queueDevice = 4) ∧
    pciHighOffset .queueDevice = 0x34 ∧
    (pciCommonOffset .queueNotifConfigData = 0x38 ∧ pciAccessWidth .queueNotifConfigData = 2) ∧
    (pciCommonOffset .queueReset = 0x3A ∧ pciAccessWidth .queueReset = 2) ∧
    (pciCommonOffset .adminQueueIndex = 0x3C ∧ pciAccessWidth .adminQueueIndex = 2) ∧
    (pciCommonOffset .adminQueueNum = 0x3E ∧ pciAccessWidth .adminQueueNum = 2) := by decide

/-! ## 1. Inductive Safety & Conformance Invariant (`PciInv`) -/

/-- Full inductive invariant for the VirtIO PCI transport state machine (§4.1):
    1. Regular queue count remains fixed at `cfg.queueMaxSizes.length` and admin queue count at `cfg.adminQueueNum.toNat`.
    2. `FEATURES_OK` implies `featuresLocked = true` and valid modern PCI features.
    3. Every enabled regular OR administration virtqueue satisfies `q.sizeValueValid st.driverFeatures q.size = true`
       and Phase 1a `VqConfig.layoutWF (q.toVqConfig st.driverFeatures) cfg.ram = true`
       (hence `splitWF` or `packedWF` per `VIRTIO_F_RING_PACKED`). -/
@[expose] def PciInv (cfg : PciDeviceConfig) (st : PciState) : Prop :=
  st.queues.length = cfg.queueMaxSizes.length ∧
  (statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true → st.featuresLocked = true) ∧
  (st.featuresLocked = true →
    deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true ∧
    driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap = true) ∧
  (∀ (i : Nat) (q : QueueSlotConfig), st.queues[i]? = some q → q.enabled = true →
    st.featuresLocked = true ∧
    q.sizeValueValid st.driverFeatures q.size = true ∧
    (q.toVqConfig st.driverFeatures).layoutWF cfg.ram = true) ∧
  st.adminQueues.length = cfg.adminQueueNum.toNat ∧
  (∀ (j : Nat) (q : QueueSlotConfig), st.adminQueues[j]? = some q → q.enabled = true →
    st.featuresLocked = true ∧
    q.sizeValueValid st.driverFeatures q.size = true ∧
    (q.toVqConfig st.driverFeatures).layoutWF cfg.ram = true)

@[oasis_helper] theorem initPciState_inv (cfg : PciDeviceConfig) :
    PciInv cfg (initPciState cfg) := by
  refine ⟨initQueueSlots_length .pci cfg.queueMaxSizes, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; simp [initPciState, statusHasBit, VIRTIO_STATUS_FEATURES_OK] at h
  · intro h; simp [initPciState] at h
  · intro i q hq hEn
    have hDis := (initQueueSlots_all_disabled .pci cfg.queueMaxSizes i hq).1
    simp [hDis] at hEn
  · simp [initPciState]
  · intro j q hq hEn
    have hMem : q ∈ (initPciState cfg).adminQueues := List.mem_of_getElem? hq
    simp only [initPciState, List.mem_map] at hMem
    rcases hMem with ⟨k, _, rfl⟩
    simp [QueueSlotConfig.initFor] at hEn

@[oasis_helper] theorem resetPciState_inv (cfg : PciDeviceConfig) (cs : ConfigSpaceState .pci) :
    PciInv cfg (resetPciState cfg cs) := by
  simpa [resetPciState, PciInv] using initPciState_inv cfg

@[oasis_helper] theorem lookupPciQueue?_of_queues (cfg : PciDeviceConfig) (st : PciState)
    {qIdx : Nat} {q : QueueSlotConfig} (hq : st.queues[qIdx]? = some q) :
    lookupPciQueue? cfg st qIdx = some q := by
  simp [lookupPciQueue?, hq]

@[oasis_helper] theorem lookupPciQueue?_of_admin (cfg : PciDeviceConfig) (st : PciState)
    {qIdx : Nat} {q : QueueSlotConfig}
    (hge : ¬ (qIdx < st.queues.length))
    (hAdm : (pciAdminVqActive cfg st &&
      decide (cfg.adminQueueIndex.toNat ≤ qIdx) &&
      decide (qIdx < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true)
    (hq : st.adminQueues[qIdx - cfg.adminQueueIndex.toNat]? = some q) :
    lookupPciQueue? cfg st qIdx = some q := by
  unfold lookupPciQueue?
  have hNone : st.queues[qIdx]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hge)
  simp [hNone, hAdm, hq]

@[oasis_helper] theorem updatePciQueue_of_queues (cfg : PciDeviceConfig) (st : PciState)
    {qIdx : Nat} {q : QueueSlotConfig} (hq : st.queues[qIdx]? = some q)
    (upd : QueueSlotConfig → QueueSlotConfig) :
    updatePciQueue cfg st qIdx upd = { st with queues := updateListAt st.queues qIdx upd } := by
  have hlt : qIdx < st.queues.length :=
    Nat.lt_of_not_le fun hle => by rw [List.getElem?_eq_none hle] at hq; cases hq
  simp [updatePciQueue, hlt]

@[oasis_helper] theorem updatePciQueue_queues_length (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) :
    (updatePciQueue cfg st qIdx upd).queues.length = st.queues.length := by
  unfold updatePciQueue
  split
  · exact updateListAt_length st.queues qIdx upd
  · split <;> rfl

@[oasis_helper] theorem updatePciQueue_adminQueues_length (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) :
    (updatePciQueue cfg st qIdx upd).adminQueues.length = st.adminQueues.length := by
  unfold updatePciQueue
  split
  · rfl
  · split
    · exact updateListAt_length st.adminQueues (qIdx - cfg.adminQueueIndex.toNat) upd
    · rfl

@[oasis_helper] theorem updatePciQueue_queues_getElem? (cfg : PciDeviceConfig) (st : PciState)
    (qIdx i : Nat) (upd : QueueSlotConfig → QueueSlotConfig) {q : QueueSlotConfig}
    (hqi : (updatePciQueue cfg st qIdx upd).queues[i]? = some q) :
    (i = qIdx ∧ ∃ qPrev, st.queues[qIdx]? = some qPrev ∧ q = upd qPrev) ∨
    (i ≠ qIdx ∧ st.queues[i]? = some q) := by
  unfold updatePciQueue at hqi
  split at hqi
  · exact updateListAt_getElem?_cases st.queues qIdx i upd hqi
  · rename_i hge
    have hOld : st.queues[i]? = some q := by
      split at hqi <;> exact hqi
    have hlt : i < st.queues.length :=
      Nat.lt_of_not_le fun hle => by rw [List.getElem?_eq_none hle] at hOld; cases hOld
    exact Or.inr ⟨by omega, hOld⟩

@[oasis_helper] theorem updatePciQueue_adminQueues_getElem? (cfg : PciDeviceConfig) (st : PciState)
    (qIdx j : Nat) (upd : QueueSlotConfig → QueueSlotConfig) {q : QueueSlotConfig}
    (hqj : (updatePciQueue cfg st qIdx upd).adminQueues[j]? = some q) :
    (¬ qIdx < st.queues.length ∧
      (pciAdminVqActive cfg st &&
        decide (cfg.adminQueueIndex.toNat ≤ qIdx) &&
        decide (qIdx < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true ∧
      j = qIdx - cfg.adminQueueIndex.toNat ∧
      ∃ qPrev, st.adminQueues[qIdx - cfg.adminQueueIndex.toNat]? = some qPrev ∧ q = upd qPrev) ∨
    st.adminQueues[j]? = some q := by
  unfold updatePciQueue at hqj
  split at hqj
  · exact Or.inr hqj
  · rename_i hge
    split at hqj
    · rename_i hAdm
      rcases updateListAt_getElem?_cases st.adminQueues (qIdx - cfg.adminQueueIndex.toNat) j upd hqj with
        ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨_, hOld⟩
      · exact Or.inl ⟨hge, hAdm, rfl, qPrev, hPrev, rfl⟩
      · exact Or.inr hOld
    · exact Or.inr hqj

@[oasis_helper] theorem updatePciQueue_lookup_ne (cfg : PciDeviceConfig) (st : PciState)
    (qIdx i : Nat) (upd : QueueSlotConfig → QueueSlotConfig) (hne : i ≠ qIdx) :
    lookupPciQueue? cfg (updatePciQueue cfg st qIdx upd) i = lookupPciQueue? cfg st i := by
  unfold updatePciQueue
  split
  · rename_i hlt
    unfold lookupPciQueue?
    rw [updateListAt_getElem?_ne st.queues qIdx i upd hne]
    simp [pciAdminVqActive, PciState.negotiated, updateListAt_length]
  · split
    · rename_i hge hAdm
      unfold lookupPciQueue?
      cases hqi : st.queues[i]? with
      | some q => simp
      | none =>
        have hActive : ∀ xs, pciAdminVqActive cfg { st with adminQueues := xs } =
            pciAdminVqActive cfg st := fun _ => rfl
        simp only [hActive]
        split
        · rename_i hAdmI
          have hDiff : i - cfg.adminQueueIndex.toNat ≠ qIdx - cfg.adminQueueIndex.toNat := by
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hAdm hAdmI
            omega
          exact updateListAt_getElem?_ne st.adminQueues (qIdx - cfg.adminQueueIndex.toNat)
            (i - cfg.adminQueueIndex.toNat) upd hDiff
        · rfl
    · rfl

@[oasis_helper] theorem updatePciQueue_queues_ne (cfg : PciDeviceConfig) (st : PciState)
    (qIdx i : Nat) (upd : QueueSlotConfig → QueueSlotConfig) (hne : i ≠ qIdx) :
    (updatePciQueue cfg st qIdx upd).queues[i]? = st.queues[i]? := by
  unfold updatePciQueue
  split
  · exact updateListAt_getElem?_ne st.queues qIdx i upd hne
  · split <;> rfl

@[oasis_helper] theorem updatePciQueue_queues_eq_of_ge (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) (hge : ¬ qIdx < st.queues.length) :
    (updatePciQueue cfg st qIdx upd).queues = st.queues := by
  unfold updatePciQueue
  simp only [hge, ↓reduceIte]
  split <;> rfl

@[oasis_helper] theorem updatePciQueue_lookup_eq (cfg : PciDeviceConfig) (st : PciState)
    {qIdx : Nat} {q : QueueSlotConfig} (hq : lookupPciQueue? cfg st qIdx = some q)
    (upd : QueueSlotConfig → QueueSlotConfig) :
    lookupPciQueue? cfg (updatePciQueue cfg st qIdx upd) qIdx = some (upd q) := by
  unfold lookupPciQueue? at hq
  cases hq0 : st.queues[qIdx]? with
  | some q0 =>
    rw [hq0] at hq; cases hq
    rw [updatePciQueue_of_queues cfg st hq0 upd]
    unfold lookupPciQueue?
    rw [updateListAt_getElem?_eq, hq0]; rfl
  | none =>
    rw [hq0] at hq
    dsimp only at hq
    have hge : ¬ (qIdx < st.queues.length) := by
      intro hlt; exact absurd (List.getElem?_eq_getElem hlt) (by simp [hq0])
    by_cases hAdm : (pciAdminVqActive cfg st &&
        decide (cfg.adminQueueIndex.toNat ≤ qIdx) &&
        decide (qIdx < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true
    · simp only [hAdm, ↓reduceIte] at hq
      have hUpd : updatePciQueue cfg st qIdx upd =
          { st with adminQueues := updateListAt st.adminQueues (qIdx - cfg.adminQueueIndex.toNat) upd } := by
        unfold updatePciQueue
        simp only [hge, hAdm, ↓reduceIte]
      rw [hUpd]
      unfold lookupPciQueue?
      simp only [hq0]
      have hAdm' : (pciAdminVqActive cfg
            { st with adminQueues := updateListAt st.adminQueues (qIdx - cfg.adminQueueIndex.toNat) upd } &&
            decide (cfg.adminQueueIndex.toNat ≤ qIdx) &&
            decide (qIdx < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true := by
        simpa [pciAdminVqActive, PciState.negotiated] using hAdm
      simp only [hAdm', ↓reduceIte]
      rw [updateListAt_getElem?_eq, hq]; rfl
    · simp only [hAdm] at hq; cases hq

@[oasis_helper] theorem updatePciQueue_driverFeatures (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) :
    (updatePciQueue cfg st qIdx upd).driverFeatures = st.driverFeatures := by
  unfold updatePciQueue; split
  · rfl
  · split <;> rfl

@[oasis_helper] theorem updatePciQueue_featuresLocked (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) :
    (updatePciQueue cfg st qIdx upd).featuresLocked = st.featuresLocked := by
  unfold updatePciQueue; split
  · rfl
  · split <;> rfl

@[oasis_helper] theorem updatePciQueue_negotiated (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) (feature : Nat) :
    (updatePciQueue cfg st qIdx upd).negotiated feature = st.negotiated feature := by
  rw [PciState.negotiated, updatePciQueue_driverFeatures, updatePciQueue_featuresLocked]
  rfl

@[oasis_helper] theorem updatePciQueue_status (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) :
    (updatePciQueue cfg st qIdx upd).status = st.status := by
  unfold updatePciQueue; split
  · rfl
  · split <;> rfl


/-! ## 2. Target Theorem 1: Complete Reset & ISR Clear -/

/-- **Target Theorem 1 (PCI Complete Reset, §2.4, §4.1.4.3.1, §4.1.5.1.2)**:
    Writing `0` to `device_status` (`0x14`, width 1) from ANY PCI state restores status,
    feature negotiation, `isrStatus`, `configMsixVector`, all queue `enabled`/`resetting`/
    ring addresses/`msixVector` mappings, and `activated` to clean initial defaults. -/
@[model_check "pci.common.device_reset_and_sync",
  model_check "pci.msix.vector_mapping_and_delivery", oasis_helper]
theorem T_pci_reset_complete (cfg : PciDeviceConfig) (st : PciState) :
    let out := stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))
    out = .ok (resetPciState cfg st.configSpace) ∧
    out.state.status = 0#8 ∧
    out.state.driverFeatures = 0 ∧
    out.state.featuresLocked = false ∧
    out.state.isrStatus = 0#8 ∧
    out.state.configMsixVector = VIRTIO_MSI_NO_VECTOR ∧
    out.state.activated = false ∧
    (∀ (i : Nat) (q : QueueSlotConfig), out.state.queues[i]? = some q →
      q.enabled = false ∧ q.resetting = false ∧
      q.descAddr = 0#64 ∧ q.driverAreaAddr = 0#64 ∧ q.deviceAreaAddr = 0#64 ∧
      q.msixVector = VIRTIO_MSI_NO_VECTOR) ∧
    (∀ (j : Nat) (q : QueueSlotConfig), out.state.adminQueues[j]? = some q →
      q.enabled = false ∧ q.resetting = false ∧
      q.descAddr = 0#64 ∧ q.driverAreaAddr = 0#64 ∧ q.deviceAreaAddr = 0#64 ∧
      q.msixVector = VIRTIO_MSI_NO_VECTOR) := by
  have hStep : stepPci cfg st (.driver (.writeCommonField .deviceStatus 0)) =
      .ok (resetPciState cfg st.configSpace) := by
    simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, validateStatusWrite_zero_always_resets]
  refine ⟨hStep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hStep, PciStepOutcome.state, resetPciState, initPciState]
  · simp [hStep, PciStepOutcome.state, resetPciState, initPciState]
  · simp [hStep, PciStepOutcome.state, resetPciState, initPciState]
  · simp [hStep, PciStepOutcome.state, resetPciState, initPciState]
  · simp [hStep, PciStepOutcome.state, resetPciState, initPciState]
  · simp [hStep, PciStepOutcome.state, resetPciState, initPciState]
  · intro i q hq
    simp only [hStep, PciStepOutcome.state, resetPciState, initPciState] at hq
    have h := initQueueSlots_all_disabled .pci cfg.queueMaxSizes i hq
    refine ⟨h.1, h.2.1, ?_, ?_, ?_, h.2.2.2.2.2.2.2.2⟩
    · simp [QueueSlotConfig.descAddr, assembleAddr64, h.2.2.1, h.2.2.2.1]
    · simp [QueueSlotConfig.driverAreaAddr, assembleAddr64, h.2.2.2.2.1, h.2.2.2.2.2.1]
    · simp [QueueSlotConfig.deviceAreaAddr, assembleAddr64, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]
  · intro j q hq
    have hMem : q ∈ (stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))).state.adminQueues :=
      List.mem_of_getElem? hq
    simp only [hStep, PciStepOutcome.state, resetPciState, initPciState, List.mem_map] at hMem
    rcases hMem with ⟨k, _, rfl⟩
    have h0 : assembleAddr64 0#32 0#32 = 0#64 := by decide
    simp [QueueSlotConfig.initFor, QueueSlotConfig.descAddr, QueueSlotConfig.driverAreaAddr,
      QueueSlotConfig.deviceAreaAddr, h0]


/-! ## 5. Trace-Level Inductive Preservation (`PciInv`) & Resize Bounds -/

private theorem writePciQueueAddrHalf_preserves_inv
    (cfg : PciDeviceConfig) {st : PciState} (hInv : PciInv cfg st)
    (upd : QueueSlotConfig → QueueSlotConfig)
    (hPresEn : ∀ q, (upd q).enabled = q.enabled) :
    PciInv cfg (writePciQueueAddrHalf cfg st upd).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  unfold writePciQueueAddrHalf
  dsimp only
  cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none => exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  | some q0 =>
    by_cases hEn0 : q0.enabled = true
    · simp only [hEn0, ↓reduceIte, PciStepOutcome.state]
      exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
    · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_true, ↓reduceIte, PciStepOutcome.state]
        refine ⟨by rw [updatePciQueue_queues_length]; exact hLen,
          by rw [updatePciQueue_status, updatePciQueue_featuresLocked]; exact hFL,
          by rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]; exact hFV, ?_,
          by rw [updatePciQueue_adminQueues_length]; exact hAdmLen, ?_⟩
        · intro i q hqi hEn
          rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
          rcases updatePciQueue_queues_getElem? cfg st st.queueSelect.toNat i upd hqi with
            ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
          · have hEq := lookupPciQueue?_of_queues cfg st hPrev
            rw [hq0] at hEq; cases hEq
            rw [hPresEn] at hEn
            exact absurd hEn hEn0
          · exact hQ i q hOld hEn
        · intro j q hqj hEn
          rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
          rcases updatePciQueue_adminQueues_getElem? cfg st st.queueSelect.toNat j upd hqj with
            ⟨hge, hAdm, rfl, qPrev, hPrev, rfl⟩ | hOld
          · have hEq := lookupPciQueue?_of_admin cfg st hge hAdm hPrev
            rw [hq0] at hEq; cases hEq
            rw [hPresEn] at hEn
            exact absurd hEn hEn0
          · exact hAdmQ j q hOld hEn
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, PciStepOutcome.state]
        exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩

private theorem stepPciWriteCommon_preserves_inv
    (cfg : PciDeviceConfig) {st : PciState} (hInv : PciInv cfg st) (offset width val : Nat) :
    PciInv cfg (stepPciWriteCommon cfg st offset width val).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  have hInv0 : PciInv cfg st := ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  unfold stepPciWriteCommon
  dsimp only
  split
  all_goals try exact hInv0
  all_goals try exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  all_goals try (split <;> exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩)
  all_goals try exact writePciQueueAddrHalf_preserves_inv cfg hInv0 _ (fun _ => rfl)
  -- 0x0C, 4 (driver_feature)
  · by_cases hBlock : (!canWriteDriverFeatures st.status || st.featuresLocked) = true
    · simp only [hBlock, ↓reduceIte, PciStepOutcome.state]; exact hInv0
    · simp only [hBlock, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
      have hNotLock : st.featuresLocked = false := by
        cases hL : st.featuresLocked with
        | false => rfl
        | true => simp [hL] at hBlock
      refine ⟨hLen, ?_, ?_, ?_, hAdmLen, ?_⟩
      · intro hF; exact absurd (hFL hF) (by simp [hNotLock])
      · intro hL; simp [hNotLock] at hL
      · intro i q hqi hEn
        exact absurd (hQ i q hqi hEn).1 (by simp [hNotLock])
      · intro j q hqj hEn
        exact absurd (hAdmQ j q hqj hEn).1 (by simp [hNotLock])
  -- 0x14, 1 (device_status)
  · cases hVal : validateStatusWrite st.status val
        (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
         driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)
        (st.negotiated VIRTIO_F_SUSPEND) with
    | reset => exact resetPciState_inv cfg st.configSpace
    | advanced nextStatus =>
      dsimp only [PciStepOutcome.state]
      have ⟨hStep, _, hAcc⟩ := T_lifecycle_status_monotonic hVal
      refine ⟨hLen, ?_, ?_, ?_, hAdmLen, ?_⟩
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
      · intro j q hqj hEn
        have ⟨hL0, hSz0, hLay0⟩ := hAdmQ j q hqj hEn
        exact ⟨by simp [hL0], hSz0, hLay0⟩
    | suspendRequested nextStatus =>
      dsimp only [PciStepOutcome.state]
      have ⟨hCur, _, _⟩ := validateStatusWrite_suspendRequested_eq hVal
      have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
        rw [hCur]; decide
      exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ, hAdmLen, hAdmQ⟩
    | resumeRequested nextStatus =>
      dsimp only [PciStepOutcome.state]
      have ⟨hCur, _, _⟩ := validateStatusWrite_resumeRequested_eq hVal
      have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
        rw [hCur]; decide
      exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ, hAdmLen, hAdmQ⟩
    | failedLatched nextStatus =>
      dsimp only [PciStepOutcome.state]
      have hEq := validateStatusWrite_failedLatched_eq hVal
      refine ⟨hLen, ?_, hFV, hQ, hAdmLen, hAdmQ⟩
      intro hF
      rw [hEq] at hF
      have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
        simpa [statusHasBit, VIRTIO_STATUS_FAILED, VIRTIO_STATUS_FEATURES_OK, bv8_or_128_and_8] using hF
      exact hFL hOldF
    | featuresOkRejected nextStatus =>
      dsimp only [PciStepOutcome.state]
      rw [validateStatusWrite_featuresOkRejected_eq hVal]
      exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
    | rejected err => exact hInv0
  -- 0x18, 2 (queue_size)
  · cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
    | none => exact hInv0
    | some q0 =>
      by_cases hEn0 : q0.enabled = true
      · simp only [hEn0, ↓reduceIte, PciStepOutcome.state]; exact hInv0
      · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
        · by_cases hSz : q0.sizeValueValid st.driverFeatures val = true
          · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, ↓reduceIte, PciStepOutcome.state]
            refine ⟨by rw [updatePciQueue_queues_length]; exact hLen,
              by rw [updatePciQueue_status, updatePciQueue_featuresLocked]; exact hFL,
              by rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]; exact hFV, ?_,
              by rw [updatePciQueue_adminQueues_length]; exact hAdmLen, ?_⟩
            · intro i q hqi hEn
              rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
              rcases updatePciQueue_queues_getElem? cfg st st.queueSelect.toNat i (fun slot => { slot with size := val }) hqi with
                ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
              · have hEq := lookupPciQueue?_of_queues cfg st hPrev
                rw [hq0] at hEq; cases hEq
                exact absurd hEn hEn0
              · exact hQ i q hOld hEn
            · intro j q hqj hEn
              rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
              rcases updatePciQueue_adminQueues_getElem? cfg st st.queueSelect.toNat j (fun slot => { slot with size := val }) hqj with
                ⟨hge, hAdm, rfl, qPrev, hPrev, rfl⟩ | hOld
              · have hEq := lookupPciQueue?_of_admin cfg st hge hAdm hPrev
                rw [hq0] at hEq; cases hEq
                exact absurd hEn hEn0
              · exact hAdmQ j q hOld hEn
          · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, PciStepOutcome.state]
            exact hInv0
        · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, PciStepOutcome.state]
          exact hInv0
  -- 0x1A, 2 (queue_msix_vector)
  · split
    · exact hInv0
    · cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
      | none => exact hInv0
      | some q0 =>
        by_cases hZero : (q0.maxSize == 0) = true
        · simp only [hZero, ↓reduceIte, PciStepOutcome.state]; exact hInv0
        · simp only [hZero, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
          refine ⟨by rw [updatePciQueue_queues_length]; exact hLen,
            by rw [updatePciQueue_status, updatePciQueue_featuresLocked]; exact hFL,
            by rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]; exact hFV, ?_,
            by rw [updatePciQueue_adminQueues_length]; exact hAdmLen, ?_⟩
          · intro i q hqi hEn
            rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
            rcases updatePciQueue_queues_getElem? cfg st st.queueSelect.toNat i
                (fun slot => { slot with msixVector := mapMsixVector cfg (BitVec.ofNat 16 val) }) hqi with
              ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
            · have ⟨hL0, hSz0, hLay0⟩ := hQ st.queueSelect.toNat qPrev hPrev hEn
              exact ⟨hL0, hSz0, hLay0⟩
            · exact hQ i q hOld hEn
          · intro j q hqj hEn
            rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
            rcases updatePciQueue_adminQueues_getElem? cfg st st.queueSelect.toNat j
                (fun slot => { slot with msixVector := mapMsixVector cfg (BitVec.ofNat 16 val) }) hqj with
              ⟨_, _, rfl, qPrev, hPrev, rfl⟩ | hOld
            · have ⟨hL0, hSz0, hLay0⟩ := hAdmQ (st.queueSelect.toNat - cfg.adminQueueIndex.toNat) qPrev hPrev hEn
              exact ⟨hL0, hSz0, hLay0⟩
            · exact hAdmQ j q hOld hEn
  -- 0x1C, 2 (queue_enable)
  · by_cases hv0 : (val == 0) = true
    · simp only [hv0, ↓reduceIte, PciStepOutcome.state]; exact hInv0
    · by_cases hv1 : (val != 1) = true
      · simp only [hv0, hv1, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact hInv0
      · simp only [hv0, hv1, Bool.false_eq_true, ↓reduceIte]
        cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
        | none => exact hInv0
        | some q0 =>
          by_cases hEn0 : q0.enabled = true
          · simp only [hEn0, ↓reduceIte, PciStepOutcome.state]; exact hInv0
          · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
            · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
              split
              · exact hInv0
              · rename_i hCan
                simp only [PciStepOutcome.state, Bool.not_eq_true'] at hCan ⊢
                have hFStatus : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
                  unfold QueueSlotConfig.canMutateConfig at hMut
                  simp only [Bool.and_eq_true] at hMut
                  exact hMut.1.1.1.1.2
                have hLocked : st.featuresLocked = true := hFL hFStatus
                let effSize := pciPresentedQueueSize st q0
                have hCanTrue : ({ q0 with size := effSize, enabled := false }).canEnable st.driverFeatures cfg.ram = true := by
                  cases hB : ({ q0 with size := effSize, enabled := false }).canEnable st.driverFeatures cfg.ram
                  · simp only [effSize] at hB
                    exact absurd (by simp [hB]) hCan
                  · rfl
                unfold QueueSlotConfig.canEnable at hCanTrue
                simp only [Bool.and_eq_true] at hCanTrue
                refine ⟨by rw [updatePciQueue_queues_length]; exact hLen,
                  by rw [updatePciQueue_status, updatePciQueue_featuresLocked]; exact hFL,
                  by rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]; exact hFV, ?_,
                  by rw [updatePciQueue_adminQueues_length]; exact hAdmLen, ?_⟩
                · intro i q hqi hEn
                  rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
                  rcases updatePciQueue_queues_getElem? cfg st st.queueSelect.toNat i _ hqi with
                    ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
                  · have hEq := lookupPciQueue?_of_queues cfg st hPrev
                    rw [hq0] at hEq; cases hEq
                    exact ⟨hLocked, hCanTrue.1, hCanTrue.2⟩
                  · exact hQ i q hOld hEn
                · intro j q hqj hEn
                  rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
                  rcases updatePciQueue_adminQueues_getElem? cfg st st.queueSelect.toNat j _ hqj with
                    ⟨hge, hAdm, rfl, qPrev, hPrev, rfl⟩ | hOld
                  · have hEq := lookupPciQueue?_of_admin cfg st hge hAdm hPrev
                    rw [hq0] at hEq; cases hEq
                    exact ⟨hLocked, hCanTrue.1, hCanTrue.2⟩
                  · exact hAdmQ j q hOld hEn
            · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, PciStepOutcome.state]
              exact hInv0
  -- 0x3A, 2 (queue_reset)
  · by_cases hNoRst : (!st.negotiated VIRTIO_F_RING_RESET) = true
    · simp only [hNoRst, ↓reduceIte, PciStepOutcome.state]; exact hInv0
    · by_cases hv1 : (val != 1) = true
      · simp only [hNoRst, hv1, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact hInv0
      · by_cases hNoRstSt : (!canResetQueueStatus st.status) = true
        · simp only [hNoRst, hv1, hNoRstSt, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact hInv0
        · simp only [hNoRst, hv1, hNoRstSt, Bool.false_eq_true, ↓reduceIte]
          cases hq0 : lookupPciQueue? cfg st st.queueSelect.toNat with
          | none => exact hInv0
          | some q0 =>
            by_cases hZero : (q0.maxSize == 0) = true
            · simp only [hZero, ↓reduceIte, PciStepOutcome.state]; exact hInv0
            · simp only [hZero, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
              refine ⟨by rw [updatePciQueue_queues_length]; exact hLen,
                by rw [updatePciQueue_status, updatePciQueue_featuresLocked]; exact hFL,
                by rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]; exact hFV, ?_,
                by rw [updatePciQueue_adminQueues_length]; exact hAdmLen, ?_⟩
              · intro i q hqi hEn
                rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
                rcases updatePciQueue_queues_getElem? cfg st st.queueSelect.toNat i
                    (fun slot => { slot with resetting := true }) hqi with
                  ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
                · have ⟨hL0, hSz0, hLay0⟩ := hQ st.queueSelect.toNat qPrev hPrev hEn
                  exact ⟨hL0, hSz0, hLay0⟩
                · exact hQ i q hOld hEn
              · intro j q hqj hEn
                rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
                rcases updatePciQueue_adminQueues_getElem? cfg st st.queueSelect.toNat j
                    (fun slot => { slot with resetting := true }) hqj with
                  ⟨_, _, rfl, qPrev, hPrev, rfl⟩ | hOld
                · have ⟨hL0, hSz0, hLay0⟩ := hAdmQ (st.queueSelect.toNat - cfg.adminQueueIndex.toNat) qPrev hPrev hEn
                  exact ⟨hL0, hSz0, hLay0⟩
                · exact hAdmQ j q hOld hEn

@[model_check "config.access.pre_features_ok_read_only",
  model_check "lifecycle.notify.no_before_driver_ok",
  model_check "pci.common.feature_selectors",
  model_check "pci.isr.status_and_read_to_clear", oasis_helper]
theorem stepPci_preserves_inv (cfg : PciDeviceConfig) {st : PciState}
    (hInv : PciInv cfg st) (act : PciAction) :
    PciInv cfg (stepPci cfg st act).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  have hInv0 : PciInv cfg st := ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  have hFLOrNr :
      statusHasBit (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) VIRTIO_STATUS_FEATURES_OK = true →
      st.featuresLocked = true := by
    intro hF
    have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
      simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
    exact hFL hOldF
  rcases act with op | op <;> cases op
  case driver.readCommon offset width =>
    simp only [stepPci]
    unfold stepPciReadCommon
    repeat (first | exact hInv0 | split)
  case driver.writeCommon offset width val =>
    exact stepPciWriteCommon_preserves_inv cfg hInv0 offset width val
  case driver.readIsr => exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  case driver.notifyQueue width rawVal =>
    simp only [stepPci]
    repeat (first | exact hInv0 | split)
  case driver.readDeviceConfig offset width =>
    simp only [stepPci]
    repeat (first | exact hInv0 | split)
  case driver.writeDeviceConfig offset width val =>
    simp only [stepPci]
    split
    · exact hInv0
    · split
      · exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
      · exact hInv0
  case device.signalUsed queueIdx =>
    simp only [stepPci]
    split
    · exact hInv0
    · split
      · split
        · unfold deliverPciQueueIrq
          repeat (first | exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩ | split)
        · exact hInv0
      · exact hInv0
  case device.updateConfig offset newBytes =>
    simp only [stepPci]
    split
    · split
      · exact hInv0
      · exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
    · split
      · exact hInv0
      · split
        · unfold deliverPciConfigIrq
          repeat (first | exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩ | split)
        · exact ⟨hLen, hFL, hFV, hQ, hAdmLen, hAdmQ⟩
  case device.signalNeedsReset =>
    simp only [stepPci]
    split
    · unfold deliverPciConfigIrq
      repeat (first | exact ⟨hLen, hFLOrNr, hFV, hQ, hAdmLen, hAdmQ⟩ | split)
    · exact ⟨hLen, hFLOrNr, hFV, hQ, hAdmLen, hAdmQ⟩
  case device.completeQueueReset queueIdx =>
    simp only [stepPci]
    split
    · exact hInv0
    · split
      · split
        · simp only [PciStepOutcome.state]
          refine ⟨by rw [updatePciQueue_queues_length]; exact hLen,
            by rw [updatePciQueue_status, updatePciQueue_featuresLocked]; exact hFL,
            by rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]; exact hFV, ?_,
            by rw [updatePciQueue_adminQueues_length]; exact hAdmLen, ?_⟩
          · intro i q hqi hEn
            rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
            rcases updatePciQueue_queues_getElem? cfg st queueIdx i (QueueSlotConfig.resetQueueOnly .pci) hqi with
              ⟨rfl, _, _, rfl⟩ | ⟨_, hOld⟩
            · simp [QueueSlotConfig.resetQueueOnly] at hEn
            · exact hQ i q hOld hEn
          · intro j q hqj hEn
            rw [updatePciQueue_featuresLocked, updatePciQueue_driverFeatures]
            rcases updatePciQueue_adminQueues_getElem? cfg st queueIdx j (QueueSlotConfig.resetQueueOnly .pci) hqj with
              ⟨_, _, rfl, _, _, rfl⟩ | hOld
            · simp [QueueSlotConfig.resetQueueOnly] at hEn
            · exact hAdmQ j q hOld hEn
        · exact hInv0
      · exact hInv0
  case device.completeSuspend succeeded =>
    simp only [stepPci]
    split
    · rename_i hPend
      simp only [Bool.and_eq_true, beq_iff_eq] at hPend
      cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold deliverPciConfigIrq
        repeat (first | exact ⟨hLen, hFLOrNr, hFV, hQ, hAdmLen, hAdmQ⟩ | split)
      · simp only [↓reduceIte, PciStepOutcome.state]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ, hAdmLen, hAdmQ⟩
    · exact hInv0
  case device.completeResume succeeded =>
    simp only [stepPci]
    split
    · rename_i hPend
      simp only [Bool.and_eq_true, beq_iff_eq] at hPend
      cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold deliverPciConfigIrq
        repeat (first | exact ⟨hLen, hFLOrNr, hFV, hQ, hAdmLen, hAdmQ⟩ | split)
      · simp only [↓reduceIte]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        have hFL' : statusHasBit STATUS_INIT_DRIVER_OK VIRTIO_STATUS_FEATURES_OK = true →
            st.featuresLocked = true := fun _ => hFL hOldF
        split
        · unfold deliverPciConfigIrq
          repeat (first | exact ⟨hLen, hFL', hFV, hQ, hAdmLen, hAdmQ⟩ | split)
        · exact ⟨hLen, hFL', hFV, hQ, hAdmLen, hAdmQ⟩
    · exact hInv0

/-- **Trace-Level PCI Soundness & Resize Safety**:
    Across ANY sequence of PCI actions from `initPciState cfg`, every enabled queue satisfies
    Phase 1a `VqConfig.layoutWF` (`splitWF` or `packedWF`) and `0 < q.size ≤ q.maxSize ≤ MAX_QUEUE_SIZE`. -/
@[oasis_helper] theorem T_pci_trace_preserves_inv (cfg : PciDeviceConfig) (acts : List PciAction) :
    PciInv cfg (runPciTrace cfg (initPciState cfg) acts).1 := by
  suffices h : ∀ (st : PciState) (acc : List PciStepOutcome),
      PciInv cfg st →
      PciInv cfg (acts.foldl (fun (cur, a) act =>
        let out := stepPci cfg cur act
        (out.state, a ++ [out])) (st, acc)).1 from
    h (initPciState cfg) [] (initPciState_inv cfg)
  induction acts with
  | nil => intro st acc hInv; exact hInv
  | cons act rest ih =>
    intro st acc hInv
    exact ih (stepPci cfg st act).state (acc ++ [stepPci cfg st act]) (stepPci_preserves_inv cfg hInv act)


/-! ## 6. Bidirectional `exec ↔ decl` Equivalences & OASIS §4.1 Corner-Case Proofs -/

/-- Exact `exec ↔ decl` equivalence for `pciNotifyCapWF` (§4.1.4.4.1). -/
@[model_check "pci.notify.cap_layout", oasis_helper]
theorem pciNotifyCapWF_iff
    (offersNotifData : Bool) (capOffset capLength notifyOffMultiplier : Nat)
    (queueNotifyOffs : List Nat) :
    pciNotifyCapWF offersNotifData capOffset capLength notifyOffMultiplier queueNotifyOffs = true ↔
      PciNotifyCapOk offersNotifData capOffset capLength notifyOffMultiplier queueNotifyOffs := by
  unfold pciNotifyCapWF
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ => ⟨h1, h2, h3, h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

/-- Exact `exec ↔ decl` equivalence for `pciAdminVqConfigValid` (§4.1.4.3.1). -/
@[oasis_helper] theorem pciAdminVqConfigValid_iff
    (adminVqNegotiated : Bool) (numQueues adminIdx adminNum : Nat) :
    pciAdminVqConfigValid adminVqNegotiated numQueues adminIdx adminNum = true ↔
      PciAdminVqConfigOk adminVqNegotiated numQueues adminIdx adminNum := by
  unfold pciAdminVqConfigValid PciAdminVqConfigOk
  cases adminVqNegotiated <;> simp


end LeanVirtio.Transport
