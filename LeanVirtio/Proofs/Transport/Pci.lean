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
# VirtIO 1.4 PCI Transport Proofs (§4.1, §3.4)

Proves all Phase 2 target theorems for the VirtIO PCI transport:
1. **Lifecycle monotonicity and complete reset** (`T_pci_reset_complete`, `T_pci_isr_read_clears`)
2. **Split-write and activation soundness** (`T_pci_split_write_order_independent`,
   `T_pci_enable_implies_phase1a_layoutWF`, `T_pci_trace_preserves_inv`)
3. **Post-enable immutability and resize safety** (`T_pci_post_enable_immutable`,
   `T_pci_queue_enable_zero_rejected`, `T_pci_resize_safety_bounds`,
   `T_pci_queue_reset_requires_feature`)
-/

module

public import LeanVirtio.Proofs.Lifecycle
import LeanVirtio.Proofs.Virtqueue.Split.Layout
import LeanVirtio.Proofs.Virtqueue.Packed.Layout
meta import LeanVirtio.Spec.Transport.Pci
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

-- Normalize concrete offsets without unfolding layout lookup in subsequent proofs.
private theorem pciCommonRegisterABI :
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

private theorem updatePciQueue_negotiated (cfg : PciDeviceConfig) (st : PciState)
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

private theorem featureWord_testBit_lt_128 (mask sel b : Nat)
    (hMask : mask < 2 ^ 128) (hb : b < 32) :
    (featureWord mask sel).toNat.testBit b = mask.testBit (sel * 32 + b) := by
  unfold featureWord
  split
  · rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [hb]
  · rename_i hGe
    have hHi : mask < 2 ^ (sel * 32 + b) :=
      Nat.lt_of_lt_of_le hMask
        (Nat.pow_le_pow_right (by omega) (by simp [MAX_FEATURE_WORDS] at hGe; omega))
    simp [Nat.testBit_lt_two_pow hHi]

private theorem featureWord_writeFeatureWord_eq (mask sel : Nat) (word : BitVec 32) :
    featureWord (writeFeatureWord mask sel word) sel =
      if sel < MAX_FEATURE_WORDS then word else 0#32 := by
  unfold featureWord writeFeatureWord
  split
  · rename_i hLt
    apply BitVec.eq_of_toNat_eq
    have hPos : 0 < 2 ^ (sel * 32) := Nat.pow_pos (by omega)
    have hLo : mask % 2 ^ (sel * 32) < 2 ^ (sel * 32) := Nat.mod_lt _ hPos
    simp only [BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
      Nat.pow_add]
    have hSum :
        mask % 2 ^ (sel * 32) + word.toNat * 2 ^ (sel * 32) +
          mask / (2 ^ (sel * 32) * 2 ^ 32) * (2 ^ (sel * 32) * 2 ^ 32) =
        mask % 2 ^ (sel * 32) +
          2 ^ (sel * 32) * (word.toNat + mask / (2 ^ (sel * 32) * 2 ^ 32) * 2 ^ 32) := by
      rw [Nat.add_assoc, Nat.mul_add, Nat.mul_comm word.toNat (2 ^ (sel * 32))]
      congr 1
      rw [Nat.mul_left_comm]
    rw [hSum, Nat.add_mul_div_left _ _ hPos, Nat.div_eq_of_lt hLo, Nat.zero_add,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt word.isLt]
  · simp

/-- Writing any 32-bit page selector to `device_feature_select` and reading `device_feature`
    presents the offered feature bits starting at bit `sel * 32`, including zero on unsupported
    pages when offered features lie within the defined 128-bit range (§2.2, §4.1.4.3.1). -/
private theorem deviceFeature_select_read
    (cfg : PciDeviceConfig) (st : PciState) (sel : BitVec 32)
    (hNoSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = false)
    (hOfferedBound : cfg.offeredFeatures < 2 ^ 128) :
    ∃ st1 val,
      stepPci cfg st (.driver (.writeCommonField .deviceFeatureSelect sel.toNat)) = .ok st1 ∧
      stepPci cfg st1 (.driver (.readCommonField .deviceFeature)) = .readOk val st1 ∧
      val < 2 ^ 32 ∧
      ∀ b < 32, val.testBit b = cfg.offeredFeatures.testBit (sel.toNat * 32 + b) := by
  refine ⟨{ st with deviceFeatureSelect := sel },
    (featureWord cfg.offeredFeatures sel.toNat).toNat, ?_, ?_, ?_, ?_⟩
  · simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hNoSusp]
  · simp [stepPci, stepPciReadCommon, pciCommonRegisterABI]
  · exact (featureWord cfg.offeredFeatures sel.toNat).isLt
  · intro b hb
    exact featureWord_testBit_lt_128 cfg.offeredFeatures sel.toNat b hOfferedBound hb

/-- §4.1.4.3.1: `device_feature` presents the offered bits on the selected page. -/
theorem T_pci_device_feature_select_read
    (cfg : PciDeviceConfig) (st selected : PciState) (sel : BitVec 32)
    (hOfferedBound : cfg.offeredFeatures < 2 ^ 128)
    (hSelect : stepPci cfg st (.driver (.writeCommonField .deviceFeatureSelect sel.toNat)) =
      .ok selected) :
    ∃ val after,
      stepPci cfg selected (.driver (.readCommonField .deviceFeature)) = .readOk val after ∧
      ∀ b < 32, val.testBit b = cfg.offeredFeatures.testBit (sel.toNat * 32 + b) := by
  have hNoSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = false := by
    cases hs : statusHasBit st.status VIRTIO_STATUS_SUSPEND
    · rfl
    · simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hs] at hSelect
  obtain ⟨s, val, hSel, hRead, _, hBits⟩ := deviceFeature_select_read cfg st sel hNoSusp hOfferedBound
  rw [hSelect] at hSel
  cases hSel
  exact ⟨val, _, hRead, hBits⟩

private theorem writeFeatureWord_testBit_ne (mask writeSel readSel b : Nat) (word : BitVec 32)
    (hne : readSel ≠ writeSel) (hb : b < 32) :
    (writeFeatureWord mask writeSel word).testBit (readSel * 32 + b) =
      mask.testBit (readSel * 32 + b) := by
  unfold writeFeatureWord
  split
  · have hPosS : 0 < 2 ^ (writeSel * 32) := Nat.pow_pos (by omega)
    have hPosW : 0 < 2 ^ (writeSel * 32 + 32) := Nat.pow_pos (by omega)
    have hLo : mask % 2 ^ (writeSel * 32) < 2 ^ (writeSel * 32) := Nat.mod_lt _ hPosS
    simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow]
    by_cases hLt : readSel < writeSel
    · have hSplit : writeSel * 32 = (readSel * 32 + b) + (writeSel * 32 - (readSel * 32 + b)) := by
        omega
      have hSubPos : 1 ≤ writeSel * 32 - (readSel * 32 + b) := by omega
      have hPow : 2 ^ (writeSel * 32) =
          2 ^ (readSel * 32 + b) * 2 ^ (writeSel * 32 - (readSel * 32 + b)) := by
        rw [← Nat.pow_add, ← hSplit]
      let k := 2 ^ (writeSel * 32 - (readSel * 32 + b) - 1)
      have hk : 2 ^ (writeSel * 32 - (readSel * 32 + b)) = 2 * k := by
        have hEq : writeSel * 32 - (readSel * 32 + b) =
            (writeSel * 32 - (readSel * 32 + b) - 1) + 1 := by omega
        rw [hEq, Nat.pow_succ']
      let y := word.toNat + mask / 2 ^ (writeSel * 32 + 32) * 2 ^ 32
      have hSum :
          mask % 2 ^ (writeSel * 32) + word.toNat * 2 ^ (writeSel * 32) +
            mask / 2 ^ (writeSel * 32 + 32) * 2 ^ (writeSel * 32 + 32) =
          mask % 2 ^ (writeSel * 32) + y * 2 ^ (writeSel * 32) := by
        dsimp only [y]
        rw [Nat.add_assoc, Nat.pow_add 2 (writeSel * 32) 32, Nat.add_mul]
        congr 1
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 32)]
      have hTerm :
          y * 2 ^ (writeSel * 32) = (y * (2 * k)) * 2 ^ (readSel * 32 + b) := by
        rw [hPow, hk, Nat.mul_comm (2 ^ (readSel * 32 + b)), ← Nat.mul_assoc]
      have hMul2 : y * (2 * k) = 2 * (y * k) := by
        rw [← Nat.mul_assoc, Nat.mul_comm y 2, Nat.mul_assoc]
      have hRem : (mask % 2 ^ (writeSel * 32)) / 2 ^ (readSel * 32 + b) % 2 =
          mask / 2 ^ (readSel * 32 + b) % 2 := by
        rw [hPow, Nat.mod_mul_right_div_self, hk]
        exact Nat.mod_mod_of_dvd _ ⟨k, rfl⟩
      rw [hSum, hTerm, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)), hMul2, Nat.add_mul_mod_self_left, hRem]
    · let d := readSel * 32 + b - (writeSel * 32 + 32)
      have hIdx : readSel * 32 + b = (writeSel * 32 + 32) + d := by omega
      have hLowLt : mask % 2 ^ (writeSel * 32) + word.toNat * 2 ^ (writeSel * 32) <
          2 ^ (writeSel * 32 + 32) := by
        rw [Nat.pow_add 2 (writeSel * 32) 32, Nat.mul_comm (2 ^ (writeSel * 32)) (2 ^ 32)]
        have h1 : mask % 2 ^ (writeSel * 32) + word.toNat * 2 ^ (writeSel * 32) <
            (word.toNat + 1) * 2 ^ (writeSel * 32) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          exact Nat.add_lt_add_left hLo _
        exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ word.isLt)
      rw [hIdx, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq,
        Nat.pow_add 2 (writeSel * 32 + 32) d, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ hPosW, Nat.div_eq_of_lt hLowLt, Nat.zero_add]
  · rfl

/-- Selecting any 32-bit page `writeSel`, writing `word` to `driver_feature` while feature writes
    are permitted, reading `driver_feature` either directly (when `readSel = writeSel` and
    `reselect = false`) or after writing `readSel` to `driver_feature_select`, presents every valid
    (offered) bit for `readSel`—matching `word` when `readSel = writeSel` and preserving the prior
    `st.driverFeatures` bits when `readSel ≠ writeSel`—never sets unwritten bits, and permits
    invalid (unoffered) written bits to be mirrored or cleared (§2.2, §4.1.4.3.1). -/
private theorem driverFeature_select_write_read
    (cfg : PciDeviceConfig) (st : PciState) (writeSel readSel word : BitVec 32)
    (reselect : Bool)
    (hCanWrite : canWriteDriverFeatures st.status = true)
    (hUnlocked : st.featuresLocked = false)
    (hOfferedBound : cfg.offeredFeatures < 2 ^ 128)
    (hReselect : readSel ≠ writeSel → reselect = true) :
    ∃ st1 st2 st3 val,
      stepPci cfg st (.driver (.writeCommonField .driverFeatureSelect writeSel.toNat)) = .ok st1 ∧
      stepPci cfg st1 (.driver (.writeCommonField .driverFeature word.toNat)) = .ok st2 ∧
      (if reselect then
        stepPci cfg st2 (.driver (.writeCommonField .driverFeatureSelect readSel.toNat)) = .ok st3
      else
        st3 = st2) ∧
      stepPci cfg st3 (.driver (.readCommonField .driverFeature)) = .readOk val st3 ∧
      val < 2 ^ 32 ∧
      ∀ b < 32,
        let expected :=
          if readSel = writeSel then word.toNat.testBit b
          else st.driverFeatures.testBit (readSel.toNat * 32 + b)
        (cfg.offeredFeatures.testBit (readSel.toNat * 32 + b) = true →
          val.testBit b = expected) ∧
        (val.testBit b = true → expected = true) := by
  have hNoSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = false := by
    simp only [canWriteDriverFeatures, Bool.and_eq_true, Bool.not_eq_true'] at hCanWrite
    exact hCanWrite.1.1.2
  let st1 : PciState := { st with driverFeatureSelect := writeSel }
  let st2 : PciState := { st1 with driverFeatures := writeFeatureWord st.driverFeatures writeSel.toNat word }
  let st3 : PciState := if reselect then { st2 with driverFeatureSelect := readSel } else st2
  let val := (featureWord st2.driverFeatures readSel.toNat).toNat
  refine ⟨st1, st2, st3, val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [st1, stepPci, stepPciWriteCommon, pciCommonRegisterABI, hNoSusp]
  · simp [st1, st2, stepPci, stepPciWriteCommon, pciCommonRegisterABI, hCanWrite, hUnlocked]
  · cases reselect <;> simp [st1, st2, st3, stepPci, stepPciWriteCommon, pciCommonRegisterABI, hNoSusp]
  · cases hRes : reselect with
    | true =>
      simp [st1, st2, st3, hRes, val, stepPci, stepPciReadCommon, pciCommonRegisterABI]
    | false =>
      have hSame : readSel = writeSel := by
        by_cases h : readSel = writeSel
        · exact h
        · have := hReselect h
          simp [hRes] at this
      subst hSame
      simp [st1, st2, st3, val, stepPci, stepPciReadCommon, pciCommonRegisterABI]
  · exact (featureWord st2.driverFeatures readSel.toNat).isLt
  · intro b hb
    dsimp only
    by_cases hSame : readSel = writeSel
    · subst hSame
      have hEq := featureWord_writeFeatureWord_eq st.driverFeatures readSel.toNat word
      simp only [↓reduceIte]
      by_cases hLt : readSel.toNat < MAX_FEATURE_WORDS
      · simp [val, st2, hEq, hLt]
      · have hHi : cfg.offeredFeatures < 2 ^ (readSel.toNat * 32 + b) :=
          Nat.lt_of_lt_of_le hOfferedBound
            (Nat.pow_le_pow_right (by omega) (by simp [MAX_FEATURE_WORDS] at hLt; omega))
        simp [val, st2, hEq, hLt, Nat.testBit_lt_two_pow hHi]
    · have hNe : readSel.toNat ≠ writeSel.toNat := fun h => hSame (BitVec.eq_of_toNat_eq h)
      simp only [hSame, ↓reduceIte]
      by_cases hLt : readSel.toNat < MAX_FEATURE_WORDS
      · have hBit : val.testBit b = st.driverFeatures.testBit (readSel.toNat * 32 + b) := by
          simp only [val, st2, featureWord, hLt, ↓reduceIte]
          rw [BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
          simp only [hb, decide_true, Bool.true_and]
          exact writeFeatureWord_testBit_ne st.driverFeatures writeSel.toNat readSel.toNat b word hNe hb
        rw [hBit]
        exact ⟨fun _ => rfl, id⟩
      · have hHi : cfg.offeredFeatures < 2 ^ (readSel.toNat * 32 + b) :=
          Nat.lt_of_lt_of_le hOfferedBound
            (Nat.pow_le_pow_right (by omega) (by simp [MAX_FEATURE_WORDS] at hLt; omega))
        simp [val, featureWord, hLt, Nat.testBit_lt_two_pow hHi]

/-- §4.1.4.3.1: On the written page or a reselected page, `driver_feature` presents
    the valid bits written by the driver. Unoffered bits are unconstrained. -/
theorem T_pci_driver_feature_select_write_read
    (cfg : PciDeviceConfig) (st selected written reading : PciState)
    (writeSel readSel word : BitVec 32)
    (hOfferedBound : cfg.offeredFeatures < 2 ^ 128)
    (hSelect : stepPci cfg st (.driver (.writeCommonField .driverFeatureSelect writeSel.toNat)) =
      .ok selected)
    (hWrite : stepPci cfg selected (.driver (.writeCommonField .driverFeature word.toNat)) =
      .ok written)
    (hPage : (readSel = writeSel ∧ reading = written) ∨
      stepPci cfg written (.driver (.writeCommonField .driverFeatureSelect readSel.toNat)) =
        .ok reading) :
    ∃ val after,
      stepPci cfg reading (.driver (.readCommonField .driverFeature)) = .readOk val after ∧
      ∀ b < 32, cfg.offeredFeatures.testBit (readSel.toNat * 32 + b) = true →
        val.testBit b = if readSel = writeSel then word.toNat.testBit b
          else st.driverFeatures.testBit (readSel.toNat * 32 + b) := by
  have hAllowed : canWriteDriverFeatures st.status = true ∧ st.featuresLocked = false := by
    simp only [stepPci, stepPciWriteCommon, pciCommonRegisterABI] at hSelect hWrite
    split at hSelect <;> cases hSelect
    split at hWrite
    · cases hWrite
    · rename_i hGate
      simpa using hGate
  obtain ⟨reselect, hDiff, hReadSel⟩ : ∃ reselect : Bool,
      (readSel ≠ writeSel → reselect = true) ∧
      (if reselect then
        stepPci cfg written (.driver (.writeCommonField .driverFeatureSelect readSel.toNat)) =
          .ok reading
      else reading = written) := by
    rcases hPage with ⟨rfl, rfl⟩ | hSel
    · exact ⟨false, fun h => (h rfl).elim, rfl⟩
    · exact ⟨true, fun _ => rfl, hSel⟩
  obtain ⟨s1, s2, s3, val, hs, hw, hp, hr, _, hBits⟩ :=
    driverFeature_select_write_read cfg st writeSel readSel word reselect
      hAllowed.1 hAllowed.2 hOfferedBound hDiff
  rw [hSelect] at hs
  cases hs
  rw [hWrite] at hw
  cases hw
  have he : s3 = reading := by
    cases reselect <;> simp_all only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.ok.injEq]
  subst s3
  exact ⟨val, _, hr, fun b hb => (hBits b hb).1⟩

-- Nonvacuity: valid offered bit on page 1, invalid bit mirrored on page 1, page 0 preserved across
-- writes to page 1 and page 4, and unsupported page 4 zeroed on both feature registers.
private example :
    let cfg : PciDeviceConfig :=
      { offeredFeatures := featureBit 0 ||| featureBit VIRTIO_F_VERSION_1, queueMaxSizes := [16],
        ram := { ranges := [] } }
    let st := { (initPciState cfg) with status := STATUS_INIT_DRIVER }
    statusHasBit st.status VIRTIO_STATUS_SUSPEND = false ∧
    canWriteDriverFeatures st.status = true ∧
    st.featuresLocked = false ∧
    cfg.offeredFeatures < 2 ^ 128 ∧
    (let r := runPciTrace cfg st
       [ .driver (.writeCommonField .deviceFeatureSelect 1)
       , .driver (.readCommonField .deviceFeature)
       , .driver (.writeCommonField .deviceFeatureSelect 4)
       , .driver (.readCommonField .deviceFeature)
       , .driver (.writeCommonField .driverFeatureSelect 0)
       , .driver (.writeCommonField .driverFeature 1)
       , .driver (.writeCommonField .driverFeatureSelect 1)
       , .driver (.writeCommonField .driverFeature 5)
       , .driver (.readCommonField .driverFeature)
       , .driver (.writeCommonField .driverFeatureSelect 0)
       , .driver (.readCommonField .driverFeature)
       , .driver (.writeCommonField .driverFeatureSelect 4)
       , .driver (.writeCommonField .driverFeature 1)
       , .driver (.readCommonField .driverFeature)
       , .driver (.writeCommonField .driverFeatureSelect 0)
       , .driver (.readCommonField .driverFeature) ]
     r.2.all (fun | .ok _ | .readOk _ _ => true | _ => false) = true ∧
     r.2.filterMap (fun | .readOk v _ => some v | _ => none) = [1, 0, 5, 1, 0, 1]) := by
  decide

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

-- Track both arrays by PCI index, even before administration queues become visible.
private inductive QueueFlag where
  | enable
  | reset

private def QueueFlag.value (flag : QueueFlag) (q : QueueSlotConfig) : Bool :=
  match flag with
  | .enable => q.enabled
  | .reset => q.resetting

private def QueueFlag.write (flag : QueueFlag) : PciAction :=
  match flag with
  | .enable => .driver (.writeCommonField .queueEnable 1)
  | .reset => .driver (.writeCommonField .queueReset 1)

private def FlagClear (cfg : PciDeviceConfig) (idx : Nat) (flag : QueueFlag) (st : PciState) : Prop :=
  (∀ q, st.queues[idx]? = some q → flag.value q = false) ∧
  (∀ j q, cfg.adminQueueIndex.toNat + j = idx → st.adminQueues[j]? = some q → flag.value q = false)

private theorem reset_flagClear (cfg : PciDeviceConfig) (cs : ConfigSpaceState .pci)
    (idx : Nat) (flag : QueueFlag) : FlagClear cfg idx flag (resetPciState cfg cs) := by
  constructor
  · intro q hq
    have h := initQueueSlots_all_disabled .pci cfg.queueMaxSizes idx hq
    cases flag
    · exact h.1
    · exact h.2.1
  · intro j q _ hq
    have hMem : q ∈ (resetPciState cfg cs).adminQueues := List.mem_of_getElem? hq
    simp only [resetPciState, initPciState, List.mem_map] at hMem
    rcases hMem with ⟨k, _, rfl⟩
    cases flag <;> rfl

private theorem FlagClear.lookup {cfg : PciDeviceConfig} {idx : Nat} {flag : QueueFlag}
    {st : PciState} (h : FlagClear cfg idx flag st) {q : QueueSlotConfig}
    (hq : lookupPciQueue? cfg st idx = some q) : flag.value q = false := by
  unfold lookupPciQueue? at hq
  split at hq
  · cases hq; exact h.1 _ (by assumption)
  · split at hq
    · rename_i hActive
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hActive
      exact h.2 _ _ (by omega) hq
    · cases hq

private theorem FlagClear.update {cfg : PciDeviceConfig} {idx : Nat} {flag : QueueFlag}
    {st : PciState} (h : FlagClear cfg idx flag st) (i : Nat) (upd : QueueSlotConfig → QueueSlotConfig)
    (preserves : i = idx → ∀ q, flag.value q = false → flag.value (upd q) = false) :
    FlagClear cfg idx flag (updatePciQueue cfg st i upd) := by
  constructor
  · intro q hq
    rcases updatePciQueue_queues_getElem? cfg st i idx upd hq with
      ⟨rfl, prev, hp, rfl⟩ | ⟨_, hp⟩
    · exact preserves rfl prev (h.1 _ hp)
    · exact h.1 _ hp
  · intro j q hj hq
    rcases updatePciQueue_adminQueues_getElem? cfg st i j upd hq with
      ⟨_, hActive, rfl, prev, hp, rfl⟩ | hp
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hActive
      exact preserves (by omega) prev (h.2 _ _ hj hp)
    · exact h.2 _ _ hj hp

-- The only way to set a clear flag is an accepted write of 1 to its own register
-- while this queue is selected. A rejected write does not count.
private theorem FlagClear.step {cfg : PciDeviceConfig} {idx : Nat} {flag : QueueFlag}
    {st : PciState} (h : FlagClear cfg idx flag st) (act : PciAction) :
    let out := stepPci cfg st act
    FlagClear cfg idx flag out.state ∨
      (act = flag.write ∧ st.queueSelect.toNat = idx ∧ ∃ next, out = .ok next) := by
  rcases act with op | op <;> cases op
  case driver.writeCommon off width val =>
    simp only [stepPci, stepPciWriteCommon]
    split
    all_goals try (rename_i hAccess; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hAccess)
    all_goals try simp only [writePciQueueAddrHalf]
    all_goals repeat' first
      | exact Or.inl h
      | exact Or.inl (reset_flagClear cfg st.configSpace idx flag)
      | split
    -- Address, size and vector writes leave both flags untouched.
    all_goals try
      refine Or.inl (h.update _ _ ?_)
      intro _ q hq
      cases flag <;> exact hq
    -- Only accepted queue_enable and queue_reset writes remain.
    all_goals
      have hv : val = 1 := by
        have hOne : ¬(val != 1) = true := by assumption
        simpa using hOne
      subst val
      by_cases hi : st.queueSelect.toNat = idx
      · cases flag <;> first
          | (refine Or.inr ⟨?_, hi, _, rfl⟩; rfl)
          | (refine Or.inl (h.update _ _ ?_); intro _ q hq; first | exact hq | rfl)
      · exact Or.inl (h.update _ _ (fun he => (hi he).elim))
  case driver.readCommon _ _ =>
    simp only [stepPci, stepPciReadCommon]
    repeat' first | exact Or.inl h | split
  case device.completeQueueReset _ =>
    simp only [stepPci]
    repeat' first | exact Or.inl h | split
    exact Or.inl (h.update _ _ (by intros; cases flag <;> rfl))
  all_goals
    simp only [stepPci]
    try unfold deliverPciQueueIrq
    try unfold deliverPciConfigIrq
    repeat' first | exact Or.inl h | split

private theorem FlagClear.trace {cfg : PciDeviceConfig} {idx : Nat} {flag : QueueFlag}
    {st : PciState} (h : FlagClear cfg idx flag st) (acts : List PciAction)
    (hNoWrite : ∀ pre post next, acts = pre ++ flag.write :: post →
      let before := (runPciTrace cfg st pre).1
      before.queueSelect.toNat = idx → stepPci cfg before flag.write ≠ .ok next) :
    FlagClear cfg idx flag (runPciTrace cfg st acts).1 := by
  suffices ∀ pre rest, acts = pre ++ rest → FlagClear cfg idx flag (runPciTrace cfg st pre).1 →
      FlagClear cfg idx flag (runPciTrace cfg st acts).1 from this [] acts rfl h
  intro pre rest
  induction rest generalizing pre with
  | nil => intro he hp; simpa [he] using hp
  | cons act rest ih =>
    intro he hPre
    apply ih (pre ++ [act]) (by simp [he])
    rw [show (runPciTrace cfg st (pre ++ [act])).1 =
          (stepPci cfg (runPciTrace cfg st pre).1 act).state by
          simp only [runPciTrace, List.foldl_append, List.foldl_cons, List.foldl_nil]]
    rcases hPre.step act with hNext | ⟨rfl, hSel, next, hOk⟩
    · exact hNext
    · exact (hNoWrite pre rest next he hSel hOk).elim

/-- Writing `0` to `device_status` resets the device and presents `0` on readback (§4.1.4.3.1). -/
private theorem deviceReset_readback (cfg : PciDeviceConfig) (st : PciState) :
    let out := stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))
    out = .ok (resetPciState cfg st.configSpace) ∧
    stepPci cfg out.state (.driver (.readCommonField .deviceStatus)) = .readOk 0 out.state := by
  have hReset := (T_pci_reset_complete cfg st).1
  refine ⟨hReset, ?_⟩
  rw [hReset]
  simp [PciStepOutcome.state, stepPci, stepPciReadCommon,
    pciCommonRegisterABI, resetPciState, initPciState]

/-- §4.1.4.3.1: Writing zero resets the device, which signals completion by presenting
    zero in `device_status`. -/
theorem T_pci_device_reset_presents_status_zero (cfg : PciDeviceConfig) (st : PciState) :
    ∃ reset after,
      stepPci cfg st (.driver (.writeCommonField .deviceStatus 0)) = .ok reset ∧
      stepPci cfg reset (.driver (.readCommonField .deviceStatus)) = .readOk 0 after := by
  obtain ⟨hReset, hRead⟩ := deviceReset_readback cfg st
  rw [hReset] at hRead
  exact ⟨_, _, hReset, hRead⟩

private theorem FlagClear.readEnable {cfg : PciDeviceConfig} {st : PciState}
    (h : FlagClear cfg st.queueSelect.toNat .enable st) :
    stepPci cfg st (.driver (.readCommonField .queueEnable)) = .readOk 0 st := by
  simp only [stepPci, stepPciReadCommon, pciCommonRegisterABI]
  cases hq : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none => rfl
  | some q => simp [show q.enabled = false from h.lookup hq]

-- Persistence across unrelated actions is a property of the model, not a separate MUST.
private theorem queueEnable_zero_until_enabled
    (cfg : PciDeviceConfig) (st : PciState) (acts : List PciAction) :
    let start := (stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))).state
    let finish := (runPciTrace cfg start acts).1
    let enable := PciAction.driver (.writeCommonField .queueEnable 1)
    (∀ pre post next, acts = pre ++ enable :: post →
      let before := (runPciTrace cfg start pre).1
      before.queueSelect = finish.queueSelect → stepPci cfg before enable ≠ .ok next) →
    stepPci cfg finish (.driver (.readCommonField .queueEnable)) = .readOk 0 finish := by
  simp only [(T_pci_reset_complete cfg st).1, PciStepOutcome.state]
  intro hNoEnable
  apply FlagClear.readEnable
  exact (reset_flagClear cfg st.configSpace _ .enable).trace acts fun pre post next he hSel =>
    hNoEnable pre post next he (BitVec.eq_of_toNat_eq hSel)

private theorem queueReset_zero_until_requested
    (cfg : PciDeviceConfig) (st : PciState) (acts : List PciAction) :
    let start := (stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))).state
    let finish := (runPciTrace cfg start acts).1
    let reset := PciAction.driver (.writeCommonField .queueReset 1)
    finish.negotiated VIRTIO_F_RING_RESET = true →
    (∀ pre post next, acts = pre ++ reset :: post →
      let before := (runPciTrace cfg start pre).1
      before.queueSelect = finish.queueSelect → stepPci cfg before reset ≠ .ok next) →
    stepPci cfg finish (.driver (.readCommonField .queueReset)) = .readOk 0 finish := by
  simp only [(T_pci_reset_complete cfg st).1, PciStepOutcome.state]
  intro hFeat hNoReset
  let finish := (runPciTrace cfg (resetPciState cfg st.configSpace) acts).1
  have h : FlagClear cfg finish.queueSelect.toNat .reset finish :=
    (reset_flagClear cfg st.configSpace _ .reset).trace acts fun pre post next he hSel =>
      hNoReset pre post next he (BitVec.eq_of_toNat_eq hSel)
  simp only [stepPci, stepPciReadCommon, pciCommonRegisterABI, hFeat, ↓reduceIte]
  cases hq : lookupPciQueue? cfg finish finish.queueSelect.toNat with
  | none => rfl
  | some q => simp [show q.resetting = false from h.lookup hq]

/-- On device reset, the driver can select any queue and read `queue_enable = 0`
    (§4.1.4.3.1). -/
private theorem reset_select_readEnable
    (cfg : PciDeviceConfig) (st : PciState) (sel : Nat) :
    ∃ st1 st2,
      stepPci cfg st (.driver (.writeCommonField .deviceStatus 0)) = .ok st1 ∧
      stepPci cfg st1 (.driver (.writeCommonField .queueSelect sel)) = .ok st2 ∧
      stepPci cfg st2 (.driver (.readCommonField .queueEnable)) = .readOk 0 st2 := by
  let st1 := resetPciState cfg st.configSpace
  let st2 := { st1 with queueSelect := BitVec.ofNat 16 sel }
  let select := PciAction.driver (.writeCommonField .queueSelect sel)
  have hReset : stepPci cfg st (.driver (.writeCommonField .deviceStatus 0)) = .ok st1 :=
    (T_pci_reset_complete cfg st).1
  have hSelect : stepPci cfg st1 select = .ok st2 := by
    simp [select, st1, st2, stepPci, stepPciWriteCommon, pciCommonRegisterABI,
      resetPciState, initPciState, statusHasBit, VIRTIO_STATUS_SUSPEND]
  refine ⟨st1, st2, hReset, hSelect, ?_⟩
  have hRead := queueEnable_zero_until_enabled cfg st [select]
  simp only [hReset, PciStepOutcome.state, runPciTrace, List.foldl_cons, List.foldl_nil, hSelect] at hRead
  apply hRead
  intro pre post next he
  cases pre <;> simp [select, pciCommonRegisterABI] at he

/-- §4.1.4.3.1: The selected queue presents `queue_enable = 0` on device reset. -/
theorem T_pci_reset_presents_queue_enable_zero
    (cfg : PciDeviceConfig) (st selected : PciState) (sel : BitVec 16)
    (hSelect :
      let reset := (stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))).state
      stepPci cfg reset (.driver (.writeCommonField .queueSelect sel.toNat)) = .ok selected) :
    ∃ after, stepPci cfg selected (.driver (.readCommonField .queueEnable)) = .readOk 0 after := by
  obtain ⟨s, s', hReset, hSel, hRead⟩ := reset_select_readEnable cfg st sel.toNat
  simp only [hReset, PciStepOutcome.state, hSel, PciStepOutcome.ok.injEq] at hSelect
  subst selected
  exact ⟨_, hRead⟩

/-- Device reset clears feature negotiation. When `VIRTIO_F_RING_RESET` first makes
    `queue_reset` available again, the selected queue presents its reset value, zero
    (§4.1.4.3, §4.1.4.3.1). -/
theorem T_pci_reset_clears_queue_reset_and_reads_zero
    (cfg : PciDeviceConfig) (st : PciState) (acts : List PciAction) :
    let start := (stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))).state
    let (ready, _) := runPciTrace cfg start acts
    ready.negotiated VIRTIO_F_RING_RESET = true →
    (∀ n < acts.length,
      let (prior, _) := runPciTrace cfg start (acts.take n)
      prior.negotiated VIRTIO_F_RING_RESET = false) →
    ∃ after, stepPci cfg ready (.driver (.readCommonField .queueReset)) = .readOk 0 after := by
  dsimp only
  intro hReady hFirst
  refine ⟨_, queueReset_zero_until_requested cfg st acts hReady ?_⟩
  intro pre post next he before _
  have hPrior := hFirst pre.length (by simp [he])
  rw [he, List.take_left] at hPrior
  change before.negotiated VIRTIO_F_RING_RESET = false at hPrior
  simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hPrior]

-- Renegotiate page 1 before page 0 and check regular, unavailable and admin queues.
-- A rejected enable of queue 2 and a successful enable of queue 0 leave queue 2 disabled.
private example :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_RING_RESET |||
      featureBit VIRTIO_F_ADMIN_VQ
    let cfg : PciDeviceConfig :=
      { offeredFeatures := feats, queueMaxSizes := [16, 0],
        ram := { ranges := [{ addr := 0x1000, len := 0x10000 }] },
        configSpaceSize := 0, adminQueueIndex := 2#16, adminQueueNum := 1#16 }
    let st : PciState :=
      { (initPciState cfg) with
        status := STATUS_INIT_DRIVER_OK
        driverFeatures := feats
        featuresLocked := true
        queues := (initQueueSlots .pci [16, 0]).modify 0 fun q => { q with enabled := true, resetting := true }
        adminQueues := [ { QueueSlotConfig.initFor .pci 2 64 with enabled := true, resetting := true } ] }
    let r1 := stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))
    let select (i : Nat) := PciAction.driver (.writeCommonField .queueSelect i)
    let negotActs : List PciAction :=
      [ .driver (.readCommonField .deviceStatus)
      , .driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat)
      , .driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommonField .driverFeatureSelect 1)
      , .driver (.writeCommonField .driverFeature (featureWord feats 1).toNat)
      , .driver (.writeCommonField .driverFeatureSelect 0)
      , .driver (.writeCommonField .driverFeature (featureWord feats 0).toNat)
      , select 2
      , .driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat) ]
    let (reneg, _) := runPciTrace cfg r1.state negotActs
    let enable := PciAction.driver (.writeCommonField .queueEnable 1)
    let readEnable := PciAction.driver (.readCommonField .queueEnable)
    let rejected := stepPci cfg reneg enable
    let (configured, _) := runPciTrace cfg rejected.state
      [select 0, .driver (.writeCommonField .queueSize 8),
       .driver (.writeCommonField .queueDesc 0x1000),
       .driver (.writeCommonField .queueDriver 0x2000),
       .driver (.writeCommonField .queueDevice 0x3000)]
    let accepted := stepPci cfg configured enable
    let (selected, _) := runPciTrace cfg accepted.state [.driver .readIsr, select 2]
    (st.queues[0]?.map (·.resetting) = some true) ∧
    (st.adminQueues[0]?.map (·.resetting) = some true) ∧
    stepPci cfg r1.state (.driver (.readCommonField .deviceStatus)) = .readOk 0 r1.state ∧
    (List.range negotActs.length).all (fun n =>
      let (prior, _) := runPciTrace cfg r1.state (negotActs.take n)
      !prior.featuresLocked) = true ∧
    reneg.status = STATUS_INIT_FEATURES_OK ∧
    reneg.negotiated VIRTIO_F_RING_RESET = true ∧
    pciAdminVqActive cfg reneg = true ∧
    reneg.queueSelect = 2#16 ∧
    stepPci cfg reneg (.driver (.readCommonField .queueReset)) = .readOk 0 reneg ∧
    rejected = .rejected (.queueLayoutInvalid 2) reneg ∧
    accepted = .ok accepted.state ∧
    stepPci cfg accepted.state readEnable = .readOk 1 accepted.state ∧
    selected.queueSelect = 2#16 ∧
    stepPci cfg selected readEnable = .readOk 0 selected ∧
    (∀ sel ∈ [0, 1, 2],
      let r2 := stepPci cfg r1.state (.driver (.writeCommonField .queueSelect sel))
      let r3 := stepPci cfg reneg (.driver (.writeCommonField .queueSelect sel))
      stepPci cfg r2.state (.driver (.readCommonField .queueEnable)) = .readOk 0 r2.state ∧
      stepPci cfg r3.state (.driver (.readCommonField .queueEnable)) = .readOk 0 r3.state ∧
      stepPci cfg r3.state (.driver (.readCommonField .queueReset)) = .readOk 0 r3.state) := by
  decide

/-- **PCI Device Reset Unmaps `config_msix_vector` (§4.1.5.1.2)**:
    Writing `0` to `device_status` unmaps configuration-change notifications to `VIRTIO_MSI_NO_VECTOR`. -/
theorem T_pci_reset_unmaps_config_msix_vector (cfg : PciDeviceConfig) (st : PciState) :
    (stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))).state.configMsixVector =
      VIRTIO_MSI_NO_VECTOR :=
  (T_pci_reset_complete cfg st).2.2.2.2.2.1

/-- **PCI Device Reset Unmaps `queue_msix_vector` for All Queues (§4.1.5.1.2)**:
    Writing `0` to `device_status` unmaps every regular and administration virtqueue's MSI-X vector
    to `VIRTIO_MSI_NO_VECTOR`. -/
theorem T_pci_reset_unmaps_queue_msix_vector (cfg : PciDeviceConfig) (st : PciState)
    {q : QueueSlotConfig}
    (hq : q ∈ (stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))).state.queues ∨
          q ∈ (stepPci cfg st (.driver (.writeCommonField .deviceStatus 0))).state.adminQueues) :
    q.msixVector = VIRTIO_MSI_NO_VECTOR := by
  have hR := T_pci_reset_complete cfg st
  rcases hq with hReg | hAdm
  · rcases List.getElem?_of_mem hReg with ⟨i, hi⟩
    exact (hR.2.2.2.2.2.2.2.1 i q hi).2.2.2.2.2
  · rcases List.getElem?_of_mem hAdm with ⟨j, hj⟩
    exact (hR.2.2.2.2.2.2.2.2 j q hj).2.2.2.2.2

/-- Reading PCI ISR status returns the latched bits and atomically clears it to `0` (§4.1.4.5.1). -/
theorem T_pci_isr_read_clears (cfg : PciDeviceConfig) (st : PciState) :
    stepPci cfg st (.driver .readIsr) = .readOk st.isrStatus.toNat { st with isrStatus := 0#8 } := rfl

/-! ## 3. Target Theorem 2: Split-Write Order Independence & Activation Soundness -/

/-- **Target Theorem 2a (PCI Split-Write Order Independence, §4.1.3.1)**:
    Writing the low and high 32-bit halves of `queue_desc` in either order (Lo then Hi,
    or Hi then Lo) succeeds on any selected regular OR administration virtqueue without premature
    validation of intermediate partial addresses and yields the exact same 64-bit physical
    address `assembleAddr64 (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi)`. -/
@[model_check "bridge.addr64.split_32bit_reassembly", oasis_helper]
theorem T_pci_split_write_order_independent
    (cfg : PciDeviceConfig) (st : PciState) {q : QueueSlotConfig} (lo hi : Nat)
    (hq : lookupPciQueue? cfg st st.queueSelect.toNat = some q)
    (hMut : q.canMutateConfig st.status st.driverFeatures = true) :
    let r1 := runPciTrace cfg st
      [.driver (.writeCommonField .queueDesc lo), .driver (.writeCommonHigh .queueDesc hi)]
    let r2 := runPciTrace cfg st
      [.driver (.writeCommonHigh .queueDesc hi), .driver (.writeCommonField .queueDesc lo)]
    r1.1 = r2.1 ∧
    ∃ q', lookupPciQueue? cfg r1.1 st.queueSelect.toNat = some q' ∧
      q'.descAddr = assembleAddr64 (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) := by
  have hNotEn : q.enabled = false := by
    unfold QueueSlotConfig.canMutateConfig at hMut
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hMut
    exact hMut.1.1.1.1.1.1.2
  have hMutLo : ({ q with descLo := BitVec.ofNat 32 lo, enabled := false }).canMutateConfig st.status st.driverFeatures = true := by
    simpa [QueueSlotConfig.canMutateConfig, hNotEn] using hMut
  have hMutHi : ({ q with descHi := BitVec.ofNat 32 hi, enabled := false }).canMutateConfig st.status st.driverFeatures = true := by
    simpa [QueueSlotConfig.canMutateConfig, hNotEn] using hMut
  have hListComm : ∀ (xs : List QueueSlotConfig) (idx : Nat),
      updateListAt (updateListAt xs idx (fun s => { s with descLo := BitVec.ofNat 32 lo })) idx
        (fun s => { s with descHi := BitVec.ofNat 32 hi }) =
      updateListAt (updateListAt xs idx (fun s => { s with descHi := BitVec.ofNat 32 hi })) idx
        (fun s => { s with descLo := BitVec.ofNat 32 lo }) := by
    intro xs idx
    induction xs generalizing idx with
    | nil => simp [updateListAt]
    | cons x rest ih =>
      cases idx with
      | zero => simp [updateListAt]
      | succ n => simp [updateListAt, ih]
  have hSel : ∀ upd, (updatePciQueue cfg st st.queueSelect.toNat upd).queueSelect = st.queueSelect := by
    intro upd; unfold updatePciQueue; split
    · rfl
    · split <;> rfl
  have hLkp1 : lookupPciQueue? cfg
      (updatePciQueue cfg st st.queueSelect.toNat (fun slot => { slot with descLo := BitVec.ofNat 32 lo }))
      st.queueSelect.toNat = some { q with descLo := BitVec.ofNat 32 lo } :=
    updatePciQueue_lookup_eq cfg st hq _
  have hLkp2 : lookupPciQueue? cfg
      (updatePciQueue cfg st st.queueSelect.toNat (fun slot => { slot with descHi := BitVec.ofNat 32 hi }))
      st.queueSelect.toNat = some { q with descHi := BitVec.ofNat 32 hi } :=
    updatePciQueue_lookup_eq cfg st hq _
  have hLkp12 : lookupPciQueue? cfg
      (updatePciQueue cfg
        (updatePciQueue cfg st st.queueSelect.toNat (fun slot => { slot with descLo := BitVec.ofNat 32 lo }))
        st.queueSelect.toNat (fun slot => { slot with descHi := BitVec.ofNat 32 hi }))
      st.queueSelect.toNat = some { q with descLo := BitVec.ofNat 32 lo, descHi := BitVec.ofNat 32 hi } :=
    updatePciQueue_lookup_eq cfg _ hLkp1 _
  have hUpdComm :
      updatePciQueue cfg
        (updatePciQueue cfg st st.queueSelect.toNat (fun slot => { slot with descLo := BitVec.ofNat 32 lo }))
        st.queueSelect.toNat (fun slot => { slot with descHi := BitVec.ofNat 32 hi }) =
      updatePciQueue cfg
        (updatePciQueue cfg st st.queueSelect.toNat (fun slot => { slot with descHi := BitVec.ofNat 32 hi }))
        st.queueSelect.toNat (fun slot => { slot with descLo := BitVec.ofNat 32 lo }) := by
    unfold updatePciQueue
    by_cases hlt : st.queueSelect.toNat < st.queues.length
    · simp only [hlt, updateListAt_length, ↓reduceIte]
      congr 1
      exact hListComm st.queues st.queueSelect.toNat
    · simp only [hlt, ↓reduceIte]
      by_cases hAdm : (pciAdminVqActive cfg st &&
          decide (cfg.adminQueueIndex.toNat ≤ st.queueSelect.toNat) &&
          decide (st.queueSelect.toNat < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true
      · have hAdm' : ∀ xs, (pciAdminVqActive cfg { st with adminQueues := xs } &&
            decide (cfg.adminQueueIndex.toNat ≤ st.queueSelect.toNat) &&
            decide (st.queueSelect.toNat < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat)) = true := by
          intro xs; simpa [pciAdminVqActive, PciState.negotiated] using hAdm
        simp only [hAdm, hAdm', hlt, ↓reduceIte]
        congr 1
        exact hListComm st.adminQueues (st.queueSelect.toNat - cfg.adminQueueIndex.toNat)
      · simp only [hAdm, hlt, Bool.false_eq_true, ↓reduceIte]
  simp only [runPciTrace, List.foldl, PciDriverAction.writeCommonField, PciDriverAction.writeCommonHigh, pciCommonRegisterABI]
  simp only [stepPci, stepPciWriteCommon, writePciQueueAddrHalf]
  simp only [PciStepOutcome.state, hq, hNotEn, hMut, hSel,
    updatePciQueue_status, updatePciQueue_driverFeatures,
    hLkp1, hLkp2, hMutLo, hMutHi, Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  refine ⟨hUpdComm, { q with descLo := BitVec.ofNat 32 lo, descHi := BitVec.ofNat 32 hi }, hLkp12, ?_⟩
  rfl

/-- **PCI `queue_desc` Independent 32-Bit Low/High Writes (§4.1.3.1)**:
    Writing the low and high 32-bit halves of `queue_desc` in either order succeeds and yields
    the exact reassembled 64-bit physical address. -/
theorem T_pci_split_write_desc_order_independent
    (cfg : PciDeviceConfig) (st : PciState) {q : QueueSlotConfig} (lo hi : Nat)
    (hq : lookupPciQueue? cfg st st.queueSelect.toNat = some q)
    (hMut : q.canMutateConfig st.status st.driverFeatures = true) :
    let r1 := runPciTrace cfg st
      [.driver (.writeCommonField .queueDesc lo), .driver (.writeCommonHigh .queueDesc hi)]
    let r2 := runPciTrace cfg st
      [.driver (.writeCommonHigh .queueDesc hi), .driver (.writeCommonField .queueDesc lo)]
    (∃ q1, lookupPciQueue? cfg r1.1 st.queueSelect.toNat = some q1 ∧
      q1.descAddr = assembleAddr64 (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi)) ∧
    (∃ q2, lookupPciQueue? cfg r2.1 st.queueSelect.toNat = some q2 ∧
      q2.descAddr = assembleAddr64 (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi)) := by
  have ⟨hEq, hQ1⟩ := T_pci_split_write_order_independent cfg st lo hi hq hMut
  exact ⟨hQ1, by simpa [hEq] using hQ1⟩

/-- **Target Theorem 2b (PCI Activation Soundness → Phase 1a `layoutWF`, `splitWF`, `packedWF`)**:
    Any successful `queue_enable = 1` write guarantees that the enabled queue satisfies
    Phase 1a `VqConfig.layoutWF` (dispatching directly to `SplitQueueLayoutOk` via `splitWF`
    when `VIRTIO_F_RING_PACKED` is unset, or `PackedQueueLayoutOk` via `packedWF` when set),
    plus `0 < q.size ≤ q.maxSize ≤ MAX_QUEUE_SIZE`. -/
@[oasis_helper] theorem T_pci_enable_implies_phase1a_layoutWF
    (cfg : PciDeviceConfig) (st st' : PciState)
    (hOk : stepPci cfg st (.driver (.writeCommonField .queueEnable 1)) = .ok st') :
    ∃ q,
      lookupPciQueue? cfg st' st.queueSelect.toNat = some q ∧
      q.enabled = true ∧
      0 < q.size ∧ q.size ≤ q.maxSize ∧ q.maxSize ≤ MAX_QUEUE_SIZE ∧
      (q.toVqConfig st'.driverFeatures).layoutWF cfg.ram = true ∧
      (if hasFeatureBit st'.driverFeatures VIRTIO_F_RING_PACKED then
        (q.toVqConfig st'.driverFeatures).packedWF cfg.ram = true
      else
        (q.toVqConfig st'.driverFeatures).splitWF cfg.ram = true) := by
  simp only [stepPci, stepPciWriteCommon, pciCommonRegisterABI] at hOk
  cases hq : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none => simp [hq] at hOk
  | some q0 =>
    simp only [hq] at hOk
    by_cases hEn : q0.enabled = true
    · simp [hEn] at hOk
    · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
      · simp [hEn, hMut] at hOk
        split at hOk
        · cases hOk
        · rename_i hCan
          cases hOk
          let effSize := pciPresentedQueueSize st q0
          have hCanTrue : ({ q0 with size := effSize, enabled := false }).canEnable st.driverFeatures cfg.ram = true := by
            cases hB : ({ q0 with size := effSize, enabled := false }).canEnable st.driverFeatures cfg.ram
            · simp only [effSize] at hB
              exact absurd (by simp [hB]) hCan
            · rfl
          have hSz : ({ q0 with size := effSize, enabled := false }).sizeValueValid st.driverFeatures effSize = true := by
            unfold QueueSlotConfig.canEnable at hCanTrue
            exact (Bool.and_eq_true _ _ |>.mp hCanTrue).1
          have hLay : (({ q0 with size := effSize, enabled := false }).toVqConfig st.driverFeatures).layoutWF cfg.ram = true := by
            unfold QueueSlotConfig.canEnable at hCanTrue
            exact (Bool.and_eq_true _ _ |>.mp hCanTrue).2
          have hCfgEq :
              ({ q0 with size := effSize, enabled := true, resetting := false }).toVqConfig st.driverFeatures =
                ({ q0 with size := effSize, enabled := false }).toVqConfig st.driverFeatures := rfl
          unfold QueueSlotConfig.sizeValueValid at hSz
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hSz
          refine ⟨{ q0 with size := effSize, enabled := true, resetting := false }, ?_, rfl,
            hSz.1.1.1, hSz.1.1.2, hSz.1.2, ?_, ?_⟩
          · exact updatePciQueue_lookup_eq cfg st hq _
          · rw [updatePciQueue_driverFeatures, hCfgEq]; exact hLay
          · rw [updatePciQueue_driverFeatures, hCfgEq]
            unfold VqConfig.layoutWF at hLay
            cases hP : hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED <;>
              simpa [QueueSlotConfig.toVqConfig, toVqFeatures, hP] using hLay
      · simp [hEn, hMut] at hOk

/-- **Declarative Phase 1a Bridge Corollary (PCI)**:
    Any successful PCI `queue_enable = 1` directly yields the Phase 1a declarative
    `PackedQueueLayoutOk` (when `VIRTIO_F_RING_PACKED` is set) or `SplitQueueLayoutOk`
    (when unset) on `q.toVqConfig st'.driverFeatures`. -/
@[oasis_helper] theorem T_pci_enable_implies_declarative_layout
    (cfg : PciDeviceConfig) (st st' : PciState)
    (hOk : stepPci cfg st (.driver (.writeCommonField .queueEnable 1)) = .ok st') :
    ∃ q,
      lookupPciQueue? cfg st' st.queueSelect.toNat = some q ∧
      q.enabled = true ∧
      if hasFeatureBit st'.driverFeatures VIRTIO_F_RING_PACKED then
        PackedQueueLayoutOk (q.toVqConfig st'.driverFeatures) cfg.ram
      else
        SplitQueueLayoutOk (q.toVqConfig st'.driverFeatures) cfg.ram := by
  rcases T_pci_enable_implies_phase1a_layoutWF cfg st st' hOk with
    ⟨q, hq, hEn, _, _, _, _, hMode⟩
  refine ⟨q, hq, hEn, ?_⟩
  cases hP : hasFeatureBit st'.driverFeatures VIRTIO_F_RING_PACKED
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hMode ⊢
    exact (splitWF_iff_layoutOk _ _).mp hMode
  · simp only [hP, ↓reduceIte] at hMode ⊢
    exact (packedWF_iff_layoutOk _ _).mp hMode

/-! ## 4. Target Theorem 3: Post-Enable Immutability & Resize Safety -/

/-- Helper predicate identifying PCI common-config queue layout registers (`queue_size`,
    `queue_desc*`, `queue_driver*`, `queue_device*`). -/
@[expose] def isPciQueueLayoutReg (offset width : Nat) : Prop :=
  (offset, width) = pciCommonAccess .queueSize ∨
  (offset, width) = pciCommonAccess .queueDesc ∨
  (offset, width) = pciHighAccess .queueDesc ∨
  (offset, width) = pciCommonAccess .queueDriver ∨
  (offset, width) = pciHighAccess .queueDriver ∨
  (offset, width) = pciCommonAccess .queueDevice ∨
  (offset, width) = pciHighAccess .queueDevice

/-- **Target Theorem 3a (PCI Post-Enable Immutability, §4.1.4.3.2)**:
    Once the selected PCI queue (regular or administration) is enabled (`q.enabled = true`), any
    attempt to resize it (`queue_size`) or rewrite any 32-bit half of `queue_desc` / `queue_driver` /
    `queue_device` is rejected with `.queueAlreadyEnabled` and leaves the state unchanged. -/
@[oasis_helper] theorem T_pci_post_enable_immutable
    (cfg : PciDeviceConfig) (st : PciState) {q : QueueSlotConfig}
    (hq : lookupPciQueue? cfg st st.queueSelect.toNat = some q)
    (hEn : q.enabled = true)
    {offset width val : Nat} (hReg : isPciQueueLayoutReg offset width) :
    stepPci cfg st (.driver (.writeCommon offset width val)) =
      .rejected (.queueAlreadyEnabled st.queueSelect.toNat) st := by
  simp only [isPciQueueLayoutReg, pciCommonAccess, pciHighAccess, Prod.mk.injEq] at hReg
  rcases hReg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
                   ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [stepPci, stepPciWriteCommon, writePciQueueAddrHalf,
      pciCommonRegisterABI, hq, hEn]

/-- **PCI Post-Enable Queue Layout Writes Rejected (`AMB-15`, §4.1.4.3.2)**:
    Once the selected queue is enabled, writing `queue_size` or any 32-bit half of `queue_desc`,
    `queue_driver`, or `queue_device` is rejected without changing state. -/
theorem T_pci_post_enable_layout_write_rejected
    (cfg : PciDeviceConfig) (st : PciState) {q : QueueSlotConfig}
    (hq : lookupPciQueue? cfg st st.queueSelect.toNat = some q)
    (hEn : q.enabled = true)
    {offset width val : Nat} (hReg : isPciQueueLayoutReg offset width) :
    ∃ err, stepPci cfg st (.driver (.writeCommon offset width val)) = .rejected err st :=
  ⟨.queueAlreadyEnabled st.queueSelect.toNat,
    T_pci_post_enable_immutable cfg st hq hEn hReg⟩

/-- **Target Theorem 3b (PCI `queue_enable = 0` Prohibition, §4.1.4.3.2)**:
    Writing `0` to `queue_enable` is ALWAYS rejected from any state. -/
@[oasis_helper] theorem T_pci_queue_enable_zero_rejected (cfg : PciDeviceConfig) (st : PciState) :
    stepPci cfg st (.driver (.writeCommonField .queueEnable 0)) =
      .rejected (.queueEnableZeroForbidden st.queueSelect.toNat) st := by
  simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI]

/-- **PCI `queue_enable = 0` Write Forbidden (§4.1.4.3.2)**:
    The driver MUST NOT write `0` to `queue_enable`. -/
theorem pci_queue_enable_zero_forbidden (cfg : PciDeviceConfig) (st : PciState) :
    pciCommonWriteCheck cfg st (pciCommonOffset .queueEnable) (pciAccessWidth .queueEnable) 0 = false := by
  simp [pciCommonWriteCheck, pciCommonRegisterABI]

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

/-- §4.1.4.3.1: Reading `queue_size` returns `0` whenever the currently selected virtqueue
    is unavailable (`lookupPciQueue? = none` or `maxSize = 0`). -/
theorem T_pci_queue_size_unavailable_reads_zero
    (cfg : PciDeviceConfig) (st : PciState)
    (hUnavail : lookupPciQueue? cfg st st.queueSelect.toNat = none ∨
      ∃ q, lookupPciQueue? cfg st st.queueSelect.toNat = some q ∧ q.maxSize = 0) :
    ∃ after, stepPci cfg st (.driver (.readCommonField .queueSize)) = .readOk 0 after := by
  refine ⟨st, ?_⟩
  rcases hUnavail with hNone | ⟨q, hq, hZero⟩
  · simp [stepPci, stepPciReadCommon, pciCommonRegisterABI, hNone]
  · simp [stepPci, stepPciReadCommon, pciCommonRegisterABI, hq, pciPresentedQueueSize, hZero]

/-- §4.1.4.3.1: Whenever `VIRTIO_F_RING_PACKED` has not been negotiated (including
    pre-negotiation or when offered but declined), reading `queue_size` returns `0` or a
    power of 2. -/
theorem T_pci_queue_size_split_pow2_or_zero
    (cfg : PciDeviceConfig) (st : PciState)
    (hNotPacked : st.negotiated VIRTIO_F_RING_PACKED = false) :
    ∃ sz after,
      stepPci cfg st (.driver (.readCommonField .queueSize)) = .readOk sz after ∧
      (sz = 0 ∨ isPowerOfTwo sz = true) := by
  cases hq : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none =>
    exact ⟨0, st, by simp [stepPci, stepPciReadCommon, pciCommonRegisterABI, hq], Or.inl rfl⟩
  | some q =>
    refine ⟨pciPresentedQueueSize st q, st, ?_, ?_⟩
    · simp [stepPci, stepPciReadCommon, pciCommonRegisterABI, hq]
    · unfold pciPresentedQueueSize
      simp only [hNotPacked, Bool.false_eq_true, ↓reduceIte]
      cases hMax : (q.maxSize == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hEff : min q.size (min q.maxSize MAX_QUEUE_SIZE) with
        | zero => exact Or.inl rfl
        | succ m =>
          refine Or.inr ((LeanVirtio.Strong.isPowerOfTwo_iff_exists_pow _).mpr ⟨Nat.log2 (m + 1), ?_⟩)
          simp [Nat.shiftLeft_eq]
      · exact Or.inl (by simp)

/-- **Target Theorem 3c (PCI Resize Safety Bounds)**:
    For every enabled queue in any reachable PCI state, `0 < q.size ≤ q.maxSize ≤ MAX_QUEUE_SIZE`
    and its Phase 1a `VqConfig.layoutWF` holds (making OOB internal ring indexing unreachable). -/
@[model_check "pci.common.post_enable_immutability_and_max_size", oasis_helper]
theorem T_pci_resize_safety_bounds
    (cfg : PciDeviceConfig) (acts : List PciAction) {i : Nat} {q : QueueSlotConfig}
    (hq : (runPciTrace cfg (initPciState cfg) acts).1.queues[i]? = some q)
    (hEn : q.enabled = true) :
    0 < q.size ∧ q.size ≤ q.maxSize ∧ q.maxSize ≤ MAX_QUEUE_SIZE ∧
    (q.toVqConfig (runPciTrace cfg (initPciState cfg) acts).1.driverFeatures).layoutWF cfg.ram = true := by
  have ⟨_, _, _, hQ, _, _⟩ := T_pci_trace_preserves_inv cfg acts
  have ⟨_, hSz, hLay⟩ := hQ i q hq hEn
  unfold QueueSlotConfig.sizeValueValid at hSz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSz
  exact ⟨hSz.1.1.1, hSz.1.1.2, hSz.1.2, hLay⟩

/-- **PCI Enabled Regular Queue Has Positive Size (§4.1.4.3)**: -/
theorem T_pci_enabled_queue_size_pos
    (cfg : PciDeviceConfig) (acts : List PciAction) {i : Nat} {q : QueueSlotConfig}
    (hq : (runPciTrace cfg (initPciState cfg) acts).1.queues[i]? = some q)
    (hEn : q.enabled = true) :
    0 < q.size :=
  (T_pci_resize_safety_bounds cfg acts hq hEn).1

/-- **PCI Enabled Regular Queue Size Does Not Exceed `maxSize` (§4.1.4.3, `AMB-15`)**: -/
theorem T_pci_enabled_queue_size_le_max
    (cfg : PciDeviceConfig) (acts : List PciAction) {i : Nat} {q : QueueSlotConfig}
    (hq : (runPciTrace cfg (initPciState cfg) acts).1.queues[i]? = some q)
    (hEn : q.enabled = true) :
    q.size ≤ q.maxSize :=
  (T_pci_resize_safety_bounds cfg acts hq hEn).2.1

/-- **PCI Enabled Regular Queue Max Size Within Architectural Bound (`MAX_QUEUE_SIZE`, `AMB-15`)**: -/
theorem T_pci_enabled_queue_max_size_bounded
    (cfg : PciDeviceConfig) (acts : List PciAction) {i : Nat} {q : QueueSlotConfig}
    (hq : (runPciTrace cfg (initPciState cfg) acts).1.queues[i]? = some q)
    (hEn : q.enabled = true) :
    q.maxSize ≤ MAX_QUEUE_SIZE :=
  (T_pci_resize_safety_bounds cfg acts hq hEn).2.2.1

/-- **PCI Single-Queue Reset (`VIRTIO_F_RING_RESET`, §2.6.1, §4.1.4.3.1)**:
    Without `VIRTIO_F_RING_RESET` negotiated and locked, writing `queue_reset` is rejected. -/
@[model_check "pci.common.queue_reset", oasis_helper]
theorem T_pci_queue_reset_requires_feature
    (cfg : PciDeviceConfig) (st : PciState) (val : Nat)
    (hNoFeat : st.negotiated VIRTIO_F_RING_RESET = false) :
    stepPci cfg st (.driver (.writeCommonField .queueReset val)) =
      .rejected .ringResetNotNegotiated st := by
  simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hNoFeat]

private theorem updatePciQueue_queueSelect (cfg : PciDeviceConfig) (st : PciState)
    (qIdx : Nat) (upd : QueueSlotConfig → QueueSlotConfig) :
    (updatePciQueue cfg st qIdx upd).queueSelect = st.queueSelect := by
  unfold updatePciQueue
  split
  · rfl
  · split <;> rfl

private theorem validateStatusWrite_reset_eq_zero {cur : BitVec 8} {val : Nat}
    {acc suspNeg : Bool} (h : validateStatusWrite cur val acc suspNeg = .reset) :
    val = 0 := by
  have hRel := (validateStatusWrite_iff_rel cur val acc suspNeg .reset).mp h
  cases hRel
  rfl

private theorem deliverPciQueueIrq_queue_fields (cfg : PciDeviceConfig) (st : PciState)
    (qi : Nat) :
    (deliverPciQueueIrq cfg st qi).driverFeatures = st.driverFeatures ∧
    (deliverPciQueueIrq cfg st qi).featuresLocked = st.featuresLocked ∧
    (deliverPciQueueIrq cfg st qi).queues = st.queues ∧
    (deliverPciQueueIrq cfg st qi).adminQueues = st.adminQueues := by
  unfold deliverPciQueueIrq
  by_cases hM : cfg.msixEnabled = true
  · simp [hM]
    cases lookupPciQueue? cfg st qi with
    | none => simp
    | some q =>
      dsimp only
      split <;> simp
  · simp [hM]

private theorem deliverPciConfigIrq_queue_fields (cfg : PciDeviceConfig) (st : PciState) :
    (deliverPciConfigIrq cfg st).driverFeatures = st.driverFeatures ∧
    (deliverPciConfigIrq cfg st).featuresLocked = st.featuresLocked ∧
    (deliverPciConfigIrq cfg st).queues = st.queues ∧
    (deliverPciConfigIrq cfg st).adminQueues = st.adminQueues := by
  unfold deliverPciConfigIrq
  by_cases hM : cfg.msixEnabled = true
  · simp [hM]
    split <;> simp
  · simp [hM]

private theorem updatePciQueue_preserves_ring_reset_active
    (cfg : PciDeviceConfig) {st : PciState} {sel qIdx : Nat} {q : QueueSlotConfig}
    (upd : QueueSlotConfig → QueueSlotConfig)
    (hq : lookupPciQueue? cfg st qIdx = some q)
    (hResetting : q.resetting = true)
    (hPres : ∀ slot, slot.resetting = true → (upd slot).resetting = true) :
    ∃ q', lookupPciQueue? cfg (updatePciQueue cfg st sel upd) qIdx = some q' ∧
      q'.resetting = true := by
  by_cases hEq : qIdx = sel
  · subst hEq
    refine ⟨upd q, updatePciQueue_lookup_eq cfg st hq upd, hPres q hResetting⟩
  · refine ⟨q, ?_, hResetting⟩
    rw [updatePciQueue_lookup_ne cfg st sel qIdx upd hEq]
    exact hq

private theorem writePciQueueAddrHalf_preserves_ring_reset_active
    (cfg : PciDeviceConfig) {st : PciState} {qIdx : Nat} {q : QueueSlotConfig}
    (upd : QueueSlotConfig → QueueSlotConfig)
    (hq : lookupPciQueue? cfg st qIdx = some q)
    (hResetting : q.resetting = true) :
    let st' := (writePciQueueAddrHalf cfg st upd).state
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = st.featuresLocked ∧
    st'.queues.length = st.queues.length ∧
    ∃ q', lookupPciQueue? cfg st' qIdx = some q' ∧ q'.resetting = true := by
  unfold writePciQueueAddrHalf
  dsimp only
  cases hSel : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none =>
    exact ⟨rfl, rfl, rfl, q, hq, hResetting⟩
  | some q0 =>
    by_cases hEn0 : q0.enabled = true
    · simp only [hEn0, ↓reduceIte, PciStepOutcome.state]
      exact ⟨trivial, trivial, trivial, q, hq, hResetting⟩
    · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_true, ↓reduceIte, PciStepOutcome.state]
        have hNe : qIdx ≠ st.queueSelect.toNat := by
          intro hEq
          subst hEq
          rw [hq] at hSel
          cases hSel
          simp [QueueSlotConfig.canMutateConfig, hResetting] at hMut
        refine ⟨updatePciQueue_driverFeatures _ _ _ _,
          updatePciQueue_featuresLocked _ _ _ _,
          updatePciQueue_queues_length _ _ _ _,
          q, ?_, hResetting⟩
        rw [updatePciQueue_lookup_ne cfg st st.queueSelect.toNat qIdx upd hNe]
        exact hq
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, PciStepOutcome.state]
        exact ⟨trivial, trivial, trivial, q, hq, hResetting⟩

private theorem stepPciWriteCommon_preserves_ring_reset_active
    (cfg : PciDeviceConfig) {st : PciState} {qIdx : Nat} {q : QueueSlotConfig}
    (offset width val : Nat)
    (hLocked : st.featuresLocked = true)
    (hq : lookupPciQueue? cfg st qIdx = some q)
    (hResetting : q.resetting = true)
    (hNotDevReset : ¬ (offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧ val = 0)) :
    let st' := (stepPciWriteCommon cfg st offset width val).state
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = true ∧
    st'.queues.length = st.queues.length ∧
    ∃ q', lookupPciQueue? cfg st' qIdx = some q' ∧ q'.resetting = true := by
  have hSame :
      st.driverFeatures = st.driverFeatures ∧
      st.featuresLocked = true ∧
      st.queues.length = st.queues.length ∧
      ∃ q', lookupPciQueue? cfg st qIdx = some q' ∧ q'.resetting = true :=
    ⟨rfl, hLocked, rfl, q, hq, hResetting⟩
  have hWriteAddr : ∀ upd,
      let st' := (writePciQueueAddrHalf cfg st upd).state
      st'.driverFeatures = st.driverFeatures ∧
      st'.featuresLocked = true ∧
      st'.queues.length = st.queues.length ∧
      ∃ q', lookupPciQueue? cfg st' qIdx = some q' ∧ q'.resetting = true := by
    intro upd
    rcases writePciQueueAddrHalf_preserves_ring_reset_active cfg upd hq hResetting with
      ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2.trans hLocked, h3, h4⟩
  have hMutNe : ∀ q0, lookupPciQueue? cfg st st.queueSelect.toNat = some q0 →
      q0.canMutateConfig st.status st.driverFeatures = true → qIdx ≠ st.queueSelect.toNat := by
    intro q0 hSel hMut hEq
    subst hEq
    rw [hq] at hSel
    cases hSel
    simp [QueueSlotConfig.canMutateConfig, hResetting] at hMut
  unfold stepPciWriteCommon
  dsimp only
  split
  all_goals try exact hSame
  all_goals try (split <;> exact hSame)
  all_goals try exact hWriteAddr _
  -- 0x0C, 4 (driver_feature): blocked because featuresLocked = true
  · simp [hLocked, PciStepOutcome.state, hSame]
  -- 0x14, 1 (device_status): val ≠ 0 excludes .reset
  · cases hVal : validateStatusWrite st.status val
        (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
         driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)
        (st.negotiated VIRTIO_F_SUSPEND) with
    | reset =>
      rename_i hAccess
      obtain ⟨hOff, hWidth⟩ := Prod.mk.inj hAccess
      exact absurd ⟨hOff, hWidth, validateStatusWrite_reset_eq_zero hVal⟩ hNotDevReset
    | advanced _ =>
      refine ⟨rfl, by simp [PciStepOutcome.state, hLocked], rfl, q, ?_, hResetting⟩
      simpa [PciStepOutcome.state, lookupPciQueue?, pciAdminVqActive, PciState.negotiated, hLocked] using hq
    | suspendRequested _ => exact hSame
    | resumeRequested _ => exact hSame
    | failedLatched _ => exact hSame
    | featuresOkRejected _ => exact hSame
    | rejected _ => exact hSame
  -- 0x18, 2 (queue_size): rejected for qIdx because q.resetting = true
  · cases hSel : lookupPciQueue? cfg st st.queueSelect.toNat with
    | none => exact hSame
    | some q0 =>
      by_cases hEn0 : q0.enabled = true
      · simp [hEn0, PciStepOutcome.state, hSame]
      · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
        · by_cases hSz : q0.sizeValueValid st.driverFeatures val = true
          · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, ↓reduceIte, PciStepOutcome.state]
            have hNe := hMutNe q0 hSel hMut
            refine ⟨updatePciQueue_driverFeatures _ _ _ _,
              (updatePciQueue_featuresLocked _ _ _ _).trans hLocked,
              updatePciQueue_queues_length _ _ _ _,
              q, ?_, hResetting⟩
            rw [updatePciQueue_lookup_ne cfg st st.queueSelect.toNat qIdx _ hNe]
            exact hq
          · simp [hEn0, hMut, hSz, PciStepOutcome.state, hSame]
        · simp [hEn0, hMut, PciStepOutcome.state, hSame]
  -- 0x1A, 2 (queue_msix_vector): preserves resetting
  · split
    · exact hSame
    · cases lookupPciQueue? cfg st st.queueSelect.toNat with
      | none => exact hSame
      | some q0 =>
        by_cases hZero : (q0.maxSize == 0) = true
        · simp [hZero, PciStepOutcome.state, hSame]
        · simp only [hZero, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
          exact ⟨updatePciQueue_driverFeatures _ _ _ _,
            (updatePciQueue_featuresLocked _ _ _ _).trans hLocked,
            updatePciQueue_queues_length _ _ _ _,
            updatePciQueue_preserves_ring_reset_active cfg _ hq hResetting (fun _ h => h)⟩
  -- 0x1C, 2 (queue_enable): rejected for qIdx because q.resetting = true
  · by_cases hv0 : (val == 0) = true
    · simp [hv0, PciStepOutcome.state, hSame]
    · by_cases hv1 : (val != 1) = true
      · simp [hv0, hv1, PciStepOutcome.state, hSame]
      · simp only [hv0, hv1, Bool.false_eq_true, ↓reduceIte]
        cases hSel : lookupPciQueue? cfg st st.queueSelect.toNat with
        | none => exact hSame
        | some q0 =>
          by_cases hEn0 : q0.enabled = true
          · simp [hEn0, PciStepOutcome.state, hSame]
          · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
            · by_cases hCan :
                  ({ q0 with size := pciPresentedQueueSize st q0, enabled := false }).canEnable
                    st.driverFeatures cfg.ram = true
              · simp only [hEn0, hMut, hCan, Bool.false_eq_true, Bool.not_true, ↓reduceIte, PciStepOutcome.state]
                have hNe := hMutNe q0 hSel hMut
                refine ⟨updatePciQueue_driverFeatures _ _ _ _,
                  (updatePciQueue_featuresLocked _ _ _ _).trans hLocked,
                  updatePciQueue_queues_length _ _ _ _,
                  q, ?_, hResetting⟩
                rw [updatePciQueue_lookup_ne cfg st st.queueSelect.toNat qIdx _ hNe]
                exact hq
              · simp [hEn0, hMut, hCan, PciStepOutcome.state, hSame]
            · simp [hEn0, hMut, PciStepOutcome.state, hSame]
  -- 0x3A, 2 (queue_reset): keeps resetting = true
  · by_cases hNoRst : (!st.negotiated VIRTIO_F_RING_RESET) = true
    · simp only [hNoRst, ↓reduceIte, PciStepOutcome.state]; exact ⟨trivial, hLocked, trivial, q, hq, hResetting⟩
    · by_cases hv1 : (val != 1) = true
      · simp only [hNoRst, hv1, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact ⟨trivial, hLocked, trivial, q, hq, hResetting⟩
      · by_cases hNoRstSt : (!canResetQueueStatus st.status) = true
        · simp only [hNoRst, hv1, hNoRstSt, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]; exact ⟨trivial, hLocked, trivial, q, hq, hResetting⟩
        · simp only [hNoRst, hv1, hNoRstSt, Bool.false_eq_true, ↓reduceIte]
          cases lookupPciQueue? cfg st st.queueSelect.toNat with
          | none => dsimp only [PciStepOutcome.state]; exact ⟨rfl, hLocked, rfl, q, hq, hResetting⟩
          | some q0 =>
            by_cases hZero : (q0.maxSize == 0) = true
            · simp only [hZero, ↓reduceIte, PciStepOutcome.state]; exact ⟨trivial, hLocked, trivial, q, hq, hResetting⟩
            · simp only [hZero, Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
              exact ⟨updatePciQueue_driverFeatures _ _ _ _,
                (updatePciQueue_featuresLocked _ _ _ _).trans hLocked,
                updatePciQueue_queues_length _ _ _ _,
                updatePciQueue_preserves_ring_reset_active cfg _ hq hResetting (fun _ _ => rfl)⟩

private theorem stepPci_preserves_ring_reset_active
    (cfg : PciDeviceConfig) {st : PciState} {qIdx : Nat} {q : QueueSlotConfig}
    (act : PciAction)
    (hLocked : st.featuresLocked = true)
    (hq : lookupPciQueue? cfg st qIdx = some q)
    (hResetting : q.resetting = true)
    (hNotDevReset : act ≠ .driver (.writeCommonField .deviceStatus 0))
    (hNotComplete : act ≠ .device (.completeQueueReset qIdx)) :
    let st' := (stepPci cfg st act).state
    st'.driverFeatures = st.driverFeatures ∧
    st'.featuresLocked = true ∧
    st'.queues.length = st.queues.length ∧
    ∃ q', lookupPciQueue? cfg st' qIdx = some q' ∧ q'.resetting = true := by
  have hSame :
      st.driverFeatures = st.driverFeatures ∧
      st.featuresLocked = true ∧
      st.queues.length = st.queues.length ∧
      ∃ q', lookupPciQueue? cfg st qIdx = some q' ∧ q'.resetting = true :=
    ⟨rfl, hLocked, rfl, q, hq, hResetting⟩
  have hLookupIrq : ∀ s,
      s.driverFeatures = st.driverFeatures →
      s.featuresLocked = st.featuresLocked →
      s.queues = st.queues →
      s.adminQueues = st.adminQueues →
      lookupPciQueue? cfg s qIdx = some q := by
    intro s h1 h2 h3 h4
    unfold lookupPciQueue? pciAdminVqActive PciState.negotiated at hq ⊢
    rw [h1, h2, h3, h4]
    exact hq
  rcases act with op | op <;> cases op
  case driver.readCommon offset width =>
    simp only [stepPci]
    unfold stepPciReadCommon
    repeat (first | exact hSame | split)
  case driver.writeCommon offset width val =>
    apply stepPciWriteCommon_preserves_ring_reset_active cfg offset width val hLocked hq hResetting
    rintro ⟨rfl, rfl, rfl⟩
    exact hNotDevReset rfl
  case driver.readIsr => exact hSame
  case driver.notifyQueue width rawVal =>
    simp only [stepPci]
    repeat (first | exact hSame | split)
  case driver.readDeviceConfig offset width =>
    simp only [stepPci]
    repeat (first | exact hSame | split)
  case driver.writeDeviceConfig offset width val =>
    simp only [stepPci]
    repeat (first | exact hSame | split)
  case device.signalUsed queueIdx =>
    simp only [stepPci]
    split
    · exact hSame
    · split
      · split
        · simp only [PciStepOutcome.state]
          have ⟨h1, h2, h3, h4⟩ := deliverPciQueueIrq_queue_fields cfg st queueIdx
          exact ⟨h1, h2.trans hLocked, congrArg List.length h3, q, hLookupIrq _ h1 h2 h3 h4, hResetting⟩
        · exact hSame
      · exact hSame
  case device.updateConfig offset newBytes =>
    simp only [stepPci]
    split
    · split
      · exact hSame
      · exact hSame
    · cases hUpd : st.configSpace.deviceUpdate? offset newBytes with
      | none => exact hSame
      | some cs' =>
        dsimp only
        split
        · simp only [PciStepOutcome.state]
          have hIrq := deliverPciConfigIrq_queue_fields cfg { st with configSpace := cs' }
          exact ⟨hIrq.1, hIrq.2.1.trans hLocked, congrArg List.length hIrq.2.2.1,
            q, hLookupIrq _ hIrq.1 hIrq.2.1 hIrq.2.2.1 hIrq.2.2.2, hResetting⟩
        · exact hSame
  case device.signalNeedsReset =>
    simp only [stepPci]
    split
    · simp only [PciStepOutcome.state]
      have hIrq := deliverPciConfigIrq_queue_fields cfg { st with
        status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
        suspendTransition := .none
        deferredConfigChange := false
        pendingConfigSpace := none }
      exact ⟨hIrq.1, hIrq.2.1.trans hLocked, congrArg List.length hIrq.2.2.1,
        q, hLookupIrq _ hIrq.1 hIrq.2.1 hIrq.2.2.1 hIrq.2.2.2, hResetting⟩
    · exact hSame
  case device.completeQueueReset queueIdx =>
    have hNe : qIdx ≠ queueIdx := fun hEq => hNotComplete (hEq ▸ rfl)
    simp only [stepPci]
    split
    · exact hSame
    · split
      · split
        · simp only [PciStepOutcome.state]
          refine ⟨updatePciQueue_driverFeatures _ _ _ _,
            (updatePciQueue_featuresLocked _ _ _ _).trans hLocked,
            updatePciQueue_queues_length _ _ _ _,
            q, ?_, hResetting⟩
          rw [updatePciQueue_lookup_ne cfg st queueIdx qIdx _ hNe]
          exact hq
        · exact hSame
      · exact hSame
  case device.completeSuspend succeeded =>
    simp only [stepPci]
    split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
        have hIrq := deliverPciConfigIrq_queue_fields cfg { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }
        exact ⟨hIrq.1, hIrq.2.1.trans hLocked, congrArg List.length hIrq.2.2.1,
          q, hLookupIrq _ hIrq.1 hIrq.2.1 hIrq.2.2.1 hIrq.2.2.2, hResetting⟩
      · simp only [↓reduceIte, PciStepOutcome.state]
        exact ⟨trivial, hLocked, trivial, q, hLookupIrq _ rfl rfl rfl rfl, hResetting⟩
    · exact hSame
  case device.completeResume succeeded =>
    simp only [stepPci]
    split
    · cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, PciStepOutcome.state]
        have hIrq := deliverPciConfigIrq_queue_fields cfg { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }
        exact ⟨hIrq.1, hIrq.2.1.trans hLocked, congrArg List.length hIrq.2.2.1,
          q, hLookupIrq _ hIrq.1 hIrq.2.1 hIrq.2.2.1 hIrq.2.2.2, hResetting⟩
      · simp only [↓reduceIte]
        split
        · simp only [PciStepOutcome.state]
          have hIrq := deliverPciConfigIrq_queue_fields cfg { st with
            status := STATUS_INIT_DRIVER_OK
            configSpace := st.pendingConfigSpace.getD st.configSpace
            suspendTransition := .none
            deferredConfigChange := false
            pendingConfigSpace := none }
          exact ⟨hIrq.1, hIrq.2.1.trans hLocked, congrArg List.length hIrq.2.2.1,
            q, hLookupIrq _ hIrq.1 hIrq.2.1 hIrq.2.2.1 hIrq.2.2.2, hResetting⟩
        · simp only [PciStepOutcome.state]
          exact ⟨trivial, hLocked, trivial, q, hLookupIrq _ rfl rfl rfl rfl, hResetting⟩
    · exact hSame

private theorem runPciTrace_preserves_ring_reset_active
    (cfg : PciDeviceConfig) {st : PciState} {qIdx : Nat} {q : QueueSlotConfig}
    (acts : List PciAction)
    (hLocked : st.featuresLocked = true)
    (hq : lookupPciQueue? cfg st qIdx = some q)
    (hResetting : q.resetting = true)
    (hNoReset : .driver (.writeCommonField .deviceStatus 0) ∉ acts)
    (hPending : ∀ pre post next, acts = pre ++ .device (.completeQueueReset qIdx) :: post →
      stepPci cfg (runPciTrace cfg st pre).1 (.device (.completeQueueReset qIdx)) ≠ .ok next) :
    let current := (runPciTrace cfg st acts).1
    current.driverFeatures = st.driverFeatures ∧ current.featuresLocked = true ∧
      ∃ slot, lookupPciQueue? cfg current qIdx = some slot ∧ slot.resetting = true := by
  let pending (s : PciState) :=
    s.driverFeatures = st.driverFeatures ∧ s.featuresLocked = true ∧
      ∃ slot, lookupPciQueue? cfg s qIdx = some slot ∧ slot.resetting = true
  suffices ∀ pre rest, acts = pre ++ rest → pending (runPciTrace cfg st pre).1 →
      pending (runPciTrace cfg st acts).1 from
    this [] acts rfl ⟨rfl, hLocked, q, hq, hResetting⟩
  intro pre rest
  induction rest generalizing pre with
  | nil => intro he hp; simpa [he] using hp
  | cons act rest ih =>
    intro he hp
    apply ih (pre ++ [act]) (by simp [he])
    let before := (runPciTrace cfg st pre).1
    rw [show (runPciTrace cfg st (pre ++ [act])).1 = (stepPci cfg before act).state by
      simp only [before, runPciTrace, List.foldl_append, List.foldl_cons, List.foldl_nil]]
    obtain ⟨hFeatures, hLock, slot, hSlot, hActive⟩ := hp
    by_cases hDone : act = .device (.completeQueueReset qIdx)
    · subst act
      -- A rejected completion leaves the reset in progress.
      have hRejected := fun next => hPending pre rest next he
      change ∀ next, stepPci cfg before (.device (.completeQueueReset qIdx)) ≠ .ok next at hRejected
      change lookupPciQueue? cfg before qIdx = some slot at hSlot
      simp only [stepPci, hSlot, hActive, ↓reduceIte] at hRejected ⊢
      split
      · exact ⟨hFeatures, hLock, slot, hSlot, hActive⟩
      · rename_i hGate
        simp [hGate] at hRejected
    · have hNotDev : act ≠ .driver (.writeCommonField .deviceStatus 0) := by
        intro hAct
        exact hNoReset (by simp [he, hAct])
      obtain ⟨hSame, hLock', _, hSlot'⟩ :=
        stepPci_preserves_ring_reset_active cfg act hLock hSlot hActive hNotDev hDone
      exact ⟨hSame.trans hFeatures, hLock', hSlot'⟩

private theorem stepPci_readQueueReset_eq {cfg : PciDeviceConfig} {st : PciState}
    {q : QueueSlotConfig}
    (hFeat : st.negotiated VIRTIO_F_RING_RESET = true)
    (hq : lookupPciQueue? cfg st st.queueSelect.toNat = some q) :
    stepPci cfg st (.driver (.readCommonField .queueReset)) =
      .readOk (if q.resetting then 1 else 0) st := by
  unfold stepPci stepPciReadCommon
  rw [hq]
  simp [pciCommonRegisterABI, hFeat]

private theorem stepPci_select_and_observe {cfg : PciDeviceConfig} {st : PciState}
    {qIdx : Nat} {q : QueueSlotConfig}
    (hNoSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = false)
    (hU16 : qIdx < U16_MOD)
    (hq : lookupPciQueue? cfg st qIdx = some q) :
    ∃ sSel,
      stepPci cfg st (.driver (.writeCommonField .queueSelect qIdx)) = .ok sSel ∧
      stepPci cfg sSel (.driver (.readCommonField .queueEnable)) =
        .readOk (if q.enabled then 1 else 0) sSel ∧
      (st.negotiated VIRTIO_F_RING_RESET = true →
        stepPci cfg sSel (.driver (.readCommonField .queueReset)) =
          .readOk (if q.resetting then 1 else 0) sSel) := by
  have hMod : (BitVec.ofNat 16 qIdx).toNat = qIdx := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa [U16_MOD] using hU16)
  let sSel := { st with queueSelect := BitVec.ofNat 16 qIdx }
  have hSelStep : stepPci cfg st (.driver (.writeCommonField .queueSelect qIdx)) = .ok sSel := by
    unfold stepPci stepPciWriteCommon
    simp [pciCommonRegisterABI, hNoSusp, sSel]
  have hLkpS : lookupPciQueue? cfg sSel sSel.queueSelect.toNat = some q := by
    rw [show sSel.queueSelect.toNat = qIdx by simp [sSel, hMod]]
    simpa [lookupPciQueue?, pciAdminVqActive, PciState.negotiated, sSel] using hq
  refine ⟨sSel, hSelStep, ?_, ?_⟩
  · unfold stepPci stepPciReadCommon
    rw [hLkpS]
    simp [pciCommonRegisterABI]
  · intro hFeat
    exact stepPci_readQueueReset_eq hFeat hLkpS

/-- **PCI `queue_reset` Readback After Enable (§4.1.4.3.1)**:
    When `VIRTIO_F_RING_RESET` is negotiated and locked, any successful `queue_enable = 1`
    on a selected regular or administration queue presents `0` on `queue_reset` (`0x3A`). -/
private theorem queueReset_after_enable
    (cfg : PciDeviceConfig) (st st' : PciState)
    (hFeat : st.negotiated VIRTIO_F_RING_RESET = true)
    (hOk : stepPci cfg st (.driver (.writeCommonField .queueEnable 1)) = .ok st') :
    stepPci cfg st' (.driver (.readCommonField .queueReset)) = .readOk 0 st' := by
  simp only [stepPci, stepPciWriteCommon, pciCommonRegisterABI] at hOk
  cases hq : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none => simp [hq] at hOk
  | some q0 =>
    simp only [hq] at hOk
    by_cases hEn : q0.enabled = true
    · simp [hEn] at hOk
    · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
      · by_cases hCan :
            ({ q0 with size := pciPresentedQueueSize st q0, enabled := false }).canEnable
              st.driverFeatures cfg.ram = true
        · simp only [hEn, hMut, hCan, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOk
          cases hOk
          let effSize := pciPresentedQueueSize st q0
          let st' := updatePciQueue cfg st st.queueSelect.toNat (fun slot =>
            { slot with size := effSize, enabled := true, resetting := false })
          have hLkp : lookupPciQueue? cfg st' st'.queueSelect.toNat =
              some { q0 with size := effSize, enabled := true, resetting := false } := by
            rw [updatePciQueue_queueSelect]
            exact updatePciQueue_lookup_eq cfg st hq _
          exact stepPci_readQueueReset_eq
            (by rw [updatePciQueue_negotiated]; exact hFeat)
            hLkp
        · simp [hEn, hMut, hCan] at hOk
      · simp [hEn, hMut] at hOk

/-- §4.1.4.3.1: After enabling a queue, its negotiated `queue_reset` reads zero. -/
theorem T_pci_queue_reset_zero_after_enable
    (cfg : PciDeviceConfig) (st enabled : PciState)
    (hFeat : st.negotiated VIRTIO_F_RING_RESET = true)
    (hEnable : stepPci cfg st (.driver (.writeCommonField .queueEnable 1)) = .ok enabled) :
    ∃ after, stepPci cfg enabled (.driver (.readCommonField .queueReset)) = .readOk 0 after :=
  ⟨_, queueReset_after_enable cfg st enabled hFeat hEnable⟩

/-- **PCI Per-Queue Reset Start (§4.1.4.3.1)**:
    When `VIRTIO_F_RING_RESET` is negotiated and locked, status permits per-queue reset, and the
    selected regular or administration queue is available (`0 < q.maxSize`), writing `1` to
    `queue_reset` (`0x3A`) succeeds, reads back `1` from `queue_reset`, and leaves every other
    queue slot unchanged. -/
private theorem queueReset_start_and_isolation
    (cfg : PciDeviceConfig) (st : PciState) {q : QueueSlotConfig}
    (hFeat : st.negotiated VIRTIO_F_RING_RESET = true)
    (hStatus : canResetQueueStatus st.status = true)
    (hq : lookupPciQueue? cfg st st.queueSelect.toNat = some q)
    (hMax : 0 < q.maxSize) :
    ∃ st',
      stepPci cfg st (.driver (.writeCommonField .queueReset 1)) = .ok st' ∧
      (∃ slot, lookupPciQueue? cfg st' st.queueSelect.toNat = some slot ∧ slot.resetting = true) ∧
      stepPci cfg st' (.driver (.readCommonField .queueReset)) = .readOk 1 st' ∧
      (∀ i, i ≠ st.queueSelect.toNat → lookupPciQueue? cfg st' i = lookupPciQueue? cfg st i) := by
  have hNe0 : (q.maxSize == 0) = false := by simp [Nat.ne_of_gt hMax]
  let st' := updatePciQueue cfg st st.queueSelect.toNat (fun slot => { slot with resetting := true })
  have hLkp : lookupPciQueue? cfg st' st.queueSelect.toNat = some { q with resetting := true } :=
    updatePciQueue_lookup_eq cfg st hq _
  refine ⟨st', ?_, ⟨_, hLkp, rfl⟩, ?_, fun i hne => updatePciQueue_lookup_ne cfg st st.queueSelect.toNat i _ hne⟩
  · simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hFeat, hStatus, hq, hNe0, st']
  · have hLkpSel : lookupPciQueue? cfg st' st'.queueSelect.toNat = some { q with resetting := true } := by
      simpa [st', updatePciQueue_queueSelect] using hLkp
    exact stepPci_readQueueReset_eq
      (by rw [updatePciQueue_negotiated]; exact hFeat)
      hLkpSel

/-- §4.1.4.3.1: Writing one to `queue_reset` starts reset of the selected queue. -/
theorem T_pci_queue_reset_start_on_write_one
    (cfg : PciDeviceConfig) (st : PciState) {q : QueueSlotConfig}
    (hFeat : st.negotiated VIRTIO_F_RING_RESET = true)
    (hStatus : canResetQueueStatus st.status = true)
    (hq : lookupPciQueue? cfg st st.queueSelect.toNat = some q)
    (hMax : 0 < q.maxSize) :
    ∃ started slot,
      stepPci cfg st (.driver (.writeCommonField .queueReset 1)) = .ok started ∧
      lookupPciQueue? cfg started st.queueSelect.toNat = some slot ∧ slot.resetting = true := by
  obtain ⟨started, hWrite, ⟨slot, hSlot, hReset⟩, _⟩ :=
    queueReset_start_and_isolation cfg st hFeat hStatus hq hMax
  exact ⟨started, slot, hWrite, hSlot, hReset⟩

/-- **PCI Per-Queue Reset Persistence & Readback (`1` While Ongoing, §4.1.4.3.1)**:
    After writing `1` to `queue_reset` (`0x3A`) succeeds on a selected regular or administration
    queue, until device reset or successful completion of that queue's reset, `queue_reset` reads `1`
    whenever that queue is selected (and, while not suspended, after selecting it with
    `queue_select`). -/
private theorem queueReset_ongoing_and_reselect
    (cfg : PciDeviceConfig) (st st1 : PciState) (acts : List PciAction)
    (hStart : stepPci cfg st (.driver (.writeCommonField .queueReset 1)) = .ok st1)
    (hNoReset : .driver (.writeCommonField .deviceStatus 0) ∉ acts)
    (hPending : ∀ pre post next, acts = pre ++ .device (.completeQueueReset st.queueSelect.toNat) :: post →
      let before := (runPciTrace cfg st1 pre).1
      stepPci cfg before (.device (.completeQueueReset st.queueSelect.toNat)) ≠ .ok next) :
    let st' := (runPciTrace cfg st1 acts).1
    (st'.queueSelect = st.queueSelect →
      stepPci cfg st' (.driver (.readCommonField .queueReset)) = .readOk 1 st') ∧
    (statusHasBit st'.status VIRTIO_STATUS_SUSPEND = false →
      ∃ sSel,
        stepPci cfg st' (.driver (.writeCommonField .queueSelect st.queueSelect.toNat)) = .ok sSel ∧
        stepPci cfg sSel (.driver (.readCommonField .queueReset)) = .readOk 1 sSel) := by
  simp only [stepPci, stepPciWriteCommon, pciCommonRegisterABI] at hStart
  by_cases hNoRst : (!st.negotiated VIRTIO_F_RING_RESET) = true
  · simp [hNoRst] at hStart
  · by_cases hNoRstSt : (!canResetQueueStatus st.status) = true
    · simp [hNoRst, hNoRstSt] at hStart
    · simp only [hNoRst, hNoRstSt, Bool.false_eq_true, bne_self_eq_false, ↓reduceIte] at hStart
      cases hq : lookupPciQueue? cfg st st.queueSelect.toNat with
      | none => simp [hq] at hStart
      | some q0 =>
        by_cases hZero : (q0.maxSize == 0) = true
        · simp [hq, hZero] at hStart
        · simp only [hq, hZero, Bool.false_eq_true, ↓reduceIte] at hStart
          cases hStart
          let st1 := updatePciQueue cfg st st.queueSelect.toNat (fun slot => { slot with resetting := true })
          have hNeg : st.negotiated VIRTIO_F_RING_RESET = true := by simpa using hNoRst
          obtain ⟨hFeat, hLocked⟩ := (Bool.and_eq_true _ _).mp hNeg
          have hLkp1 : lookupPciQueue? cfg st1 st.queueSelect.toNat = some { q0 with resetting := true } :=
            updatePciQueue_lookup_eq cfg st hq (fun slot => { slot with resetting := true })
          rcases runPciTrace_preserves_ring_reset_active cfg acts
              ((updatePciQueue_featuresLocked cfg st _ _).trans hLocked) hLkp1 rfl hNoReset hPending with
            ⟨hFeatEq, hLocked', q', hq', hRst'⟩
          let st' := (runPciTrace cfg st1 acts).1
          have hNeg' : st'.negotiated VIRTIO_F_RING_RESET = true := by
            unfold PciState.negotiated
            rw [hFeatEq, updatePciQueue_driverFeatures, hFeat, hLocked']
            rfl
          have hq'' : lookupPciQueue? cfg st' st.queueSelect.toNat = some q' := hq'
          refine ⟨?_, ?_⟩
          · intro hSel
            have hRd := stepPci_readQueueReset_eq hNeg' (by rwa [hSel])
            simpa [hRst', st', st1] using hRd
          · intro hNoSusp
            have ⟨sSel, hSelStep, _, hRd⟩ :=
              stepPci_select_and_observe hNoSusp (by simpa [U16_MOD] using st.queueSelect.isLt) hq''
            exact ⟨sSel, hSelStep, by simpa [hRst'] using hRd hNeg'⟩

/-- §4.1.4.3.1: During a reset, `queue_reset` presents one whenever that queue is selected. -/
theorem T_pci_queue_reset_persists_until_complete_or_reset
    (cfg : PciDeviceConfig) (st started : PciState) (acts : List PciAction)
    (hStart : stepPci cfg st (.driver (.writeCommonField .queueReset 1)) = .ok started)
    (hNoReset : .driver (.writeCommonField .deviceStatus 0) ∉ acts)
    (hPending : ∀ pre post next, acts = pre ++ .device (.completeQueueReset st.queueSelect.toNat) :: post →
      let (before, _) := runPciTrace cfg started pre
      stepPci cfg before (.device (.completeQueueReset st.queueSelect.toNat)) ≠ .ok next) :
    let (current, _) := runPciTrace cfg started acts
    current.queueSelect = st.queueSelect →
    ∃ after, stepPci cfg current (.driver (.readCommonField .queueReset)) = .readOk 1 after := by
  dsimp only
  intro hSel
  exact ⟨_, (queueReset_ongoing_and_reselect cfg st started acts hStart hNoReset hPending).1 hSel⟩

/-- **PCI Per-Queue Reset Completion Readback (`0` in Both Registers, §4.1.4.3.1)**:
    When `.completeQueueReset queueIdx` succeeds on a regular or administration queue, both
    `queue_enable` (`0x1C`) and (when `VIRTIO_F_RING_RESET` is negotiated and locked)
    `queue_reset` (`0x3A`) read back `0` for `queueIdx` — directly when already selected, and
    after writing `queue_select = queueIdx` for any 16-bit queue index. -/
private theorem queueReset_complete_and_reselect
    (cfg : PciDeviceConfig) (st st' : PciState) (queueIdx : Nat)
    (hComplete : stepPci cfg st (.device (.completeQueueReset queueIdx)) = .ok st') :
    (st.queueSelect.toNat = queueIdx →
      stepPci cfg st' (.driver (.readCommonField .queueEnable)) = .readOk 0 st' ∧
      (st.negotiated VIRTIO_F_RING_RESET = true →
        stepPci cfg st' (.driver (.readCommonField .queueReset)) = .readOk 0 st')) ∧
    (queueIdx < U16_MOD →
      ∃ sSel,
        stepPci cfg st' (.driver (.writeCommonField .queueSelect queueIdx)) = .ok sSel ∧
        stepPci cfg sSel (.driver (.readCommonField .queueEnable)) = .readOk 0 sSel ∧
        (st.negotiated VIRTIO_F_RING_RESET = true →
          stepPci cfg sSel (.driver (.readCommonField .queueReset)) = .readOk 0 sSel)) := by
  simp only [stepPci] at hComplete
  by_cases hRstSt : canResetQueueStatus st.status = true
  · simp only [hRstSt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hComplete
    cases hq : lookupPciQueue? cfg st queueIdx with
    | none => simp [hq] at hComplete
    | some q0 =>
      by_cases hRes0 : q0.resetting = true
      · simp only [hq, hRes0, ↓reduceIte] at hComplete
        cases hComplete
        have hNoSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = false := by
          unfold canResetQueueStatus at hRstSt
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRstSt
          exact hRstSt.1.1
        let st' := updatePciQueue cfg st queueIdx (QueueSlotConfig.resetQueueOnly .pci)
        have hLkp : lookupPciQueue? cfg st' queueIdx = some (QueueSlotConfig.resetQueueOnly .pci q0) :=
          updatePciQueue_lookup_eq cfg st hq (QueueSlotConfig.resetQueueOnly .pci)
        refine ⟨?_, ?_⟩
        · intro hSel
          have hLkpSel : lookupPciQueue? cfg st' st'.queueSelect.toNat =
              some (QueueSlotConfig.resetQueueOnly .pci q0) := by
            simpa [st', updatePciQueue_queueSelect, hSel] using hLkp
          refine ⟨?_, fun hFeat =>
            stepPci_readQueueReset_eq
              (by rw [updatePciQueue_negotiated]; exact hFeat)
              hLkpSel⟩
          unfold stepPci stepPciReadCommon
          rw [hLkpSel]
          simp [pciCommonRegisterABI, QueueSlotConfig.resetQueueOnly]
        · intro hU16
          have ⟨sSel, hSelStep, hEn, hRst⟩ :=
            stepPci_select_and_observe (by rw [updatePciQueue_status]; exact hNoSusp) hU16 hLkp
          exact ⟨sSel, hSelStep, hEn, fun hFeat =>
            hRst (by rw [updatePciQueue_negotiated]; exact hFeat)⟩
      · simp [hq, hRes0] at hComplete
  · simp [hRstSt] at hComplete

/-- §4.1.4.3.1: On completion of a queue reset, both `queue_reset` and `queue_enable`
    present zero for the selected queue. -/
theorem T_pci_queue_reset_complete_reads_zero
    (cfg : PciDeviceConfig) (st done : PciState)
    (hFeat : st.negotiated VIRTIO_F_RING_RESET = true)
    (hComplete : stepPci cfg st (.device (.completeQueueReset st.queueSelect.toNat)) = .ok done) :
    ∃ afterReset afterEnable,
      stepPci cfg done (.driver (.readCommonField .queueReset)) = .readOk 0 afterReset ∧
      stepPci cfg done (.driver (.readCommonField .queueEnable)) = .readOk 0 afterEnable := by
  obtain ⟨hEnable, hReset⟩ :=
    (queueReset_complete_and_reselect cfg st done st.queueSelect.toNat hComplete).1 rfl
  exact ⟨_, _, hReset hFeat, hEnable⟩

-- Nonvacuity check for both regular (index 0) and admin (index 2) slots: enable reads 0,
-- write 1 starts reset and reads 1 across intervening actions, completion reads 0 in both.
#guard
  let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_RING_RESET ||| featureBit VIRTIO_F_ADMIN_VQ
  let cfg : PciDeviceConfig :=
    { offeredFeatures := feats, queueMaxSizes := [16],
      ram := { ranges := [{ addr := 0x1000, len := 0x10000 }] },
      adminQueueIndex := 2#16, adminQueueNum := 1#16, adminQueueMaxSize := 16 }
  [(0, 2), (2, 0)].all fun (sel, otherSel) =>
    let setup : List PciAction :=
      [ .driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat)
      , .driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommonField .driverFeatureSelect 1)
      , .driver (.writeCommonField .driverFeature (featureWord feats 1).toNat)
      , .driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommonField .queueSelect sel)
      , .driver (.writeCommonField .queueSize 8)
      , .driver (.writeCommonField .queueDesc 0x1000)
      , .driver (.writeCommonField .queueDriver 0x2000)
      , .driver (.writeCommonField .queueDevice 0x3000) ]
    let stPre := (runPciTrace cfg (initPciState cfg) setup).1
    let oEn := stepPci cfg stPre (.driver (.writeCommonField .queueEnable 1))
    let stLive := (stepPci cfg oEn.state (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER_OK.toNat))).state
    let oRst := stepPci cfg stLive (.driver (.writeCommonField .queueReset 1))
    let stMid := (runPciTrace cfg oRst.state
      [.driver (.writeCommonField .queueSelect otherSel), .driver (.notifyQueue 2 sel), .driver .readIsr,
       .driver (.writeCommonField .queueSelect sel)]).1
    let oDone := stepPci cfg stMid (.device (.completeQueueReset sel))
    decide (oEn = .ok oEn.state) &&
    decide (stepPci cfg oEn.state (.driver (.readCommonField .queueReset)) = .readOk 0 oEn.state) &&
    decide (oRst = .ok oRst.state) &&
    decide (stepPci cfg oRst.state (.driver (.readCommonField .queueReset)) = .readOk 1 oRst.state) &&
    decide (stepPci cfg stMid (.driver (.readCommonField .queueReset)) = .readOk 1 stMid) &&
    decide (oDone = .ok oDone.state) &&
    decide (stepPci cfg oDone.state (.driver (.readCommonField .queueEnable)) = .readOk 0 oDone.state) &&
    decide (stepPci cfg oDone.state (.driver (.readCommonField .queueReset)) = .readOk 0 oDone.state)

/-- **PCI `queue_reset` Rejected Without `VIRTIO_F_RING_RESET` (§4.1.4.3)**: -/
theorem T_pci_queue_reset_rejected_without_feature
    (cfg : PciDeviceConfig) (st : PciState) (val : Nat)
    (hNoFeat : st.negotiated VIRTIO_F_RING_RESET = false) :
    ∃ err, stepPci cfg st (.driver (.writeCommonField .queueReset val)) = .rejected err st :=
  ⟨.ringResetNotNegotiated, T_pci_queue_reset_requires_feature cfg st val hNoFeat⟩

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

/-- Exact `exec ↔ decl` equivalence for `pciQueueEnableCheck` (§4.1.4.3.2, §4.1.5.1.3). -/
@[oasis_helper] theorem pciQueueEnableCheck_iff (cfg : PciDeviceConfig) (st : PciState) :
    pciQueueEnableCheck cfg st = true ↔ PciQueueEnableOk cfg st := by
  unfold pciQueueEnableCheck PciQueueEnableOk
  cases hq : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left', QueueSlotConfig.canMutateConfig,
      QueueSlotConfig.canEnable, QueueSlotConfig.sizeValueValid,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hEn, ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hRst⟩, hFok⟩, hSusp⟩, hFail⟩, hNr⟩, hDok⟩⟩, ⟨⟨⟨⟨hPos, hLeMax⟩, hArch⟩, hPow⟩, hLay⟩⟩
      exact ⟨hEn, hRst, hFok, hSusp, hFail, hNr, hDok, hPos, hLeMax, hArch, hPow, hLay⟩
    · rintro ⟨hEn, hRst, hFok, hSusp, hFail, hNr, hDok, hPos, hLeMax, hArch, hPow, hLay⟩
      exact ⟨⟨hEn, ⟨⟨⟨⟨⟨⟨⟨Nat.lt_of_lt_of_le hPos hLeMax, hEn⟩, hRst⟩, hFok⟩, hSusp⟩, hFail⟩, hNr⟩, hDok⟩⟩, ⟨⟨⟨⟨hPos, hLeMax⟩, hArch⟩, hPow⟩, hLay⟩⟩

/-- Direct equivalence tying `stepPci` `queue_enable = 1` acceptance to `PciQueueEnableOk` (§4.1.4.3.2). -/
@[model_check "pci.common.queue_size_and_enable", oasis_helper]
theorem stepPci_queueEnable_ok_iff (cfg : PciDeviceConfig) (st : PciState) :
    (∃ st', stepPci cfg st (.driver (.writeCommonField .queueEnable 1)) = .ok st') ↔
      PciQueueEnableOk cfg st := by
  rw [← pciQueueEnableCheck_iff]
  unfold stepPci stepPciWriteCommon pciQueueEnableCheck
  simp only [pciCommonRegisterABI]
  cases hq : lookupPciQueue? cfg st st.queueSelect.toNat with
  | none => simp
  | some q =>
    simp only
    cases hEn : q.enabled <;> cases hMut : q.canMutateConfig st.status st.driverFeatures
    · simp
    · simp
      cases hC : ({ q with size := pciPresentedQueueSize st q, enabled := false }).canEnable st.driverFeatures cfg.ram <;> simp
    · simp
    · simp

/-- Exact `exec ↔ decl` equivalence for `pciCommonWriteCheck` (§4.1.3.1, §4.1.4.3.2, §4.1.5.1.3). -/
@[model_check "lifecycle.suspend.driver_preconditions_and_handshake",
  model_check "pci.common.device_reset_and_sync",
  model_check "pci.common.feature_selectors",
  model_check "pci.common.post_enable_immutability_and_max_size",
  model_check "pci.common.queue_reset",
  model_check "pci.common.queue_size_and_enable",
  model_check "pci.common.readonly_fields", oasis_helper]
theorem pciCommonWriteCheck_iff
    (cfg : PciDeviceConfig) (st : PciState) (offset width val : Nat) :
    pciCommonWriteCheck cfg st offset width val = true ↔
      PciCommonWriteValid cfg st offset width val := by
  have hSizeIff : ∀ (q : QueueSlotConfig),
      q.sizeValueValid st.driverFeatures val = true ↔
        (0 < val ∧ val ≤ q.maxSize ∧ q.maxSize ≤ MAX_QUEUE_SIZE ∧
          (hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED = true ∨ isPowerOfTwo val = true)) := by
    intro q
    unfold QueueSlotConfig.sizeValueValid
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, and_assoc]
  have hAccIff :
      (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
       driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap) = true ↔
      (DeviceOfferedFeaturesProp .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
       DriverAcceptedFeaturesProp .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap) := by
    simp only [Bool.and_eq_true, deviceOfferedFeaturesValid_iff, driverAcceptedFeaturesValid_iff]
  have hAccEq : ∀ (acc : Bool),
      (acc = true ↔
        (DeviceOfferedFeaturesProp .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)) →
      acc = (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
             driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap) := by
    intro acc hA
    exact Bool.eq_iff_iff.mpr (hA.trans hAccIff.symm)
  unfold pciCommonWriteCheck PciCommonWriteValid
  dsimp only
  simp only [pciCommonAccess, pciHighAccess, Prod.mk.injEq, pciCommonRegisterABI, and_assoc]
  split
  all_goals try (rename_i h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h)
  · simp
  · simp
  · simp
  · simp
  · simp [Bool.and_eq_true]
  · let acc0 := deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap
    let suspNeg0 := st.negotiated VIRTIO_F_SUSPEND
    constructor
    · intro h
      right; right; right; right; right; left
      refine ⟨rfl, rfl, ?_⟩
      cases hVal : validateStatusWrite st.status val acc0 suspNeg0 with
      | rejected err => simp [acc0, suspNeg0, hVal] at h
      | reset =>
        exact ⟨acc0, .reset, hAccIff, (validateStatusWrite_iff_rel _ _ _ _ _).mp hVal, fun _ hne => by cases hne⟩
      | advanced ns =>
        exact ⟨acc0, .advanced ns, hAccIff, (validateStatusWrite_iff_rel _ _ _ _ _).mp hVal, fun _ hne => by cases hne⟩
      | suspendRequested ns =>
        exact ⟨acc0, .suspendRequested ns, hAccIff, (validateStatusWrite_iff_rel _ _ _ _ _).mp hVal, fun _ hne => by cases hne⟩
      | resumeRequested ns =>
        exact ⟨acc0, .resumeRequested ns, hAccIff, (validateStatusWrite_iff_rel _ _ _ _ _).mp hVal, fun _ hne => by cases hne⟩
      | failedLatched ns =>
        exact ⟨acc0, .failedLatched ns, hAccIff, (validateStatusWrite_iff_rel _ _ _ _ _).mp hVal, fun _ hne => by cases hne⟩
      | featuresOkRejected ns =>
        exact ⟨acc0, .featuresOkRejected ns, hAccIff, (validateStatusWrite_iff_rel _ _ _ _ _).mp hVal, fun _ hne => by cases hne⟩
    · intro hP
      rcases hP with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ |
        ⟨_, _, acc, res, hA, hRel, hNotRej⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
      all_goals try omega
      · have hEq := hAccEq acc hA
        have hVal := (validateStatusWrite_iff_rel _ _ _ _ _).mpr hRel
        rw [hEq] at hVal
        rw [hVal]
        cases res with
        | rejected err => exact absurd rfl (hNotRej err)
        | reset => rfl
        | advanced _ => rfl
        | suspendRequested _ => rfl
        | resumeRequested _ => rfl
        | failedLatched _ => rfl
        | featuresOkRejected _ => rfl
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;>
      simp [Bool.and_eq_true, hSizeIff, and_assoc]
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;>
      simp [Bool.and_eq_true, decide_eq_true_eq]
  · simp [Bool.and_eq_true, beq_iff_eq, pciQueueEnableCheck_iff]
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;> simp [Bool.and_eq_true]
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;> simp [Bool.and_eq_true]
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;> simp [Bool.and_eq_true]
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;> simp [Bool.and_eq_true]
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;> simp [Bool.and_eq_true]
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;> simp [Bool.and_eq_true]
  · cases lookupPciQueue? cfg st st.queueSelect.toNat <;>
      simp [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]
  · simp only [Bool.false_eq_true, false_iff]
    intro hP
    rcases hP with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
      ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ |
      ⟨rfl, rfl, _⟩ | ⟨hOff, _⟩ | ⟨rfl, rfl, _⟩
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · simp_all
    · rcases hOff with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
    · simp_all

/-- **PCI SR-IOV Capability Gate Theorem (§6)**:
    Across ANY PCI trace on a device with `cfg.sriovCap = false`, once features are locked
    (`featuresLocked = true`), `VIRTIO_F_SR_IOV` can NEVER be negotiated. -/
theorem T_pci_sriov_cap_required_for_sriov
    (cfg : PciDeviceConfig) (acts : List PciAction)
    (hNoSriov : cfg.sriovCap = false)
    (hLocked : (runPciTrace cfg (initPciState cfg) acts).1.featuresLocked = true) :
    hasFeatureBit (runPciTrace cfg (initPciState cfg) acts).1.driverFeatures VIRTIO_F_SR_IOV = false := by
  have ⟨_, _, hFV, _⟩ := T_pci_trace_preserves_inv cfg acts
  have ⟨_, hAcc⟩ := hFV hLocked
  rw [hNoSriov, driverAcceptedFeaturesValid_iff] at hAcc
  exact (pci_without_sriov_cap_forbids_sriov _ _ _).2 hAcc

/-- **PCI `VIRTIO_F_ADMIN_VQ` Disjointness & Register Soundness (§4.1.4.3, §4.1.4.3.1)**:
    1. Whenever `PciAdminVqConfigOk true numQueues adminIdx adminNum` holds, every regular
       virtqueue `i < numQueues` is disjoint from every admin virtqueue `j ∈ [adminIdx, adminIdx + adminNum)`
       and every admin queue index fits in 16 bits (`j < U16_MOD`).
    2. Invalid overlapping (`adminIdx < numQueues`) and 16-bit overflowing configs are rejected.
    3. Reading `pciCommonOffset .adminQueueIndex` (`0x3C`) / `pciCommonOffset .adminQueueNum` (`0x3E`) succeeds iff
       `VIRTIO_F_ADMIN_VQ` is negotiated and locked, while writing ANY read-only PCI common
       register (`DF`, `NUM_QUEUES`, `CFGGENERATION`, `Q_NOFF`, `Q_NOTIF_DATA`, `ADMIN_Q_IDX`,
       `ADMIN_Q_NUM`) is rejected with `.readOnlyRegister`. -/
@[model_check "pci.common.admin_vq_bounds",
  model_check "pci.common.readonly_fields", oasis_helper]
theorem T_pci_admin_vq_bounds_and_readonly
    (cfg : PciDeviceConfig) (st : PciState) :
    (∀ numQueues adminIdx adminNum,
      PciAdminVqConfigOk true numQueues adminIdx adminNum →
      ∀ i j, i < numQueues → adminIdx ≤ j → j < adminIdx + adminNum → i ≠ j ∧ j < U16_MOD) ∧
    (¬ PciAdminVqConfigOk true 2 1 1) ∧
    (¬ PciAdminVqConfigOk true 2 0xFFFF 2) ∧
    (st.negotiated VIRTIO_F_ADMIN_VQ = true →
      stepPci cfg st (.driver (.readCommonField .adminQueueIndex)) = .readOk cfg.adminQueueIndex.toNat st ∧
      stepPci cfg st (.driver (.readCommonField .adminQueueNum)) = .readOk cfg.adminQueueNum.toNat st) ∧
    (st.negotiated VIRTIO_F_ADMIN_VQ = false →
      stepPci cfg st (.driver (.readCommonField .adminQueueIndex)) = .rejected (.invalidAccess (pciCommonOffset .adminQueueIndex) (pciAccessWidth .adminQueueIndex)) st ∧
      stepPci cfg st (.driver (.readCommonField .adminQueueNum)) = .rejected (.invalidAccess (pciCommonOffset .adminQueueNum) (pciAccessWidth .adminQueueNum)) st) ∧
    (∀ val,
      stepPci cfg st (.driver (.writeCommonField .deviceFeature val)) = .rejected (.readOnlyRegister (pciCommonOffset .deviceFeature)) st ∧
      stepPci cfg st (.driver (.writeCommonField .numQueues val)) = .rejected (.readOnlyRegister (pciCommonOffset .numQueues)) st ∧
      stepPci cfg st (.driver (.writeCommonField .configGeneration val)) = .rejected (.readOnlyRegister (pciCommonOffset .configGeneration)) st ∧
      stepPci cfg st (.driver (.writeCommonField .queueNotifyOff val)) = .rejected (.readOnlyRegister (pciCommonOffset .queueNotifyOff)) st ∧
      stepPci cfg st (.driver (.writeCommonField .queueNotifConfigData val)) = .rejected (.readOnlyRegister (pciCommonOffset .queueNotifConfigData)) st ∧
      stepPci cfg st (.driver (.writeCommonField .adminQueueIndex val)) = .rejected (.readOnlyRegister (pciCommonOffset .adminQueueIndex)) st ∧
      stepPci cfg st (.driver (.writeCommonField .adminQueueNum val)) = .rejected (.readOnlyRegister (pciCommonOffset .adminQueueNum)) st) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro numQueues adminIdx adminNum hOk i j hi hlo hhi
    have ⟨hGe, hBound⟩ := hOk rfl
    omega
  · intro h; have := (h rfl).1; omega
  · intro h; have := (h rfl).2; simp [U16_MOD] at this
  · intro hFeat
    simp [stepPci, stepPciReadCommon, pciCommonRegisterABI, hFeat]
  · intro hNoFeat
    simp [stepPci, stepPciReadCommon, pciCommonRegisterABI, hNoFeat]
  · intro val
    simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI]

/-- Helper predicate identifying the 5 explicitly read-only `virtio_pci_common_cfg` fields
    (§4.1.4.3.2). -/
@[expose] def isPciReadOnlyCommonReg (offset width : Nat) : Prop :=
  (offset, width) = pciCommonAccess .deviceFeature ∨
  (offset, width) = pciCommonAccess .numQueues ∨
  (offset, width) = pciCommonAccess .configGeneration ∨
  (offset, width) = pciCommonAccess .queueNotifyOff ∨
  (offset, width) = pciCommonAccess .queueNotifConfigData

/-- **PCI `admin_queue_index` Readable When `VIRTIO_F_ADMIN_VQ` Is Negotiated (§4.1.4.3)**: -/
theorem T_pci_admin_vq_index_readable_when_negotiated
    (cfg : PciDeviceConfig) (st : PciState)
    (hFeat : st.negotiated VIRTIO_F_ADMIN_VQ = true) :
    stepPci cfg st (.driver (.readCommonField .adminQueueIndex)) =
      .readOk cfg.adminQueueIndex.toNat st :=
  ((T_pci_admin_vq_bounds_and_readonly cfg st).2.2.2.1 hFeat).1

/-- **PCI `admin_queue_num` Readable When `VIRTIO_F_ADMIN_VQ` Is Negotiated (§4.1.4.3)**: -/
theorem T_pci_admin_vq_num_readable_when_negotiated
    (cfg : PciDeviceConfig) (st : PciState)
    (hFeat : st.negotiated VIRTIO_F_ADMIN_VQ = true) :
    stepPci cfg st (.driver (.readCommonField .adminQueueNum)) =
      .readOk cfg.adminQueueNum.toNat st :=
  ((T_pci_admin_vq_bounds_and_readonly cfg st).2.2.2.1 hFeat).2

/-- **PCI `admin_queue_index` Unavailable Without `VIRTIO_F_ADMIN_VQ` (§4.1.4.3)**: -/
theorem T_pci_admin_vq_index_unreadable_without_feature
    (cfg : PciDeviceConfig) (st : PciState)
    (hNoFeat : st.negotiated VIRTIO_F_ADMIN_VQ = false) :
    ∃ err, stepPci cfg st (.driver (.readCommonField .adminQueueIndex)) =
      .rejected err st :=
  ⟨.invalidAccess (pciCommonOffset .adminQueueIndex) (pciAccessWidth .adminQueueIndex),
    ((T_pci_admin_vq_bounds_and_readonly cfg st).2.2.2.2.1 hNoFeat).1⟩

/-- **PCI `admin_queue_num` Unavailable Without `VIRTIO_F_ADMIN_VQ` (§4.1.4.3)**: -/
theorem T_pci_admin_vq_num_unreadable_without_feature
    (cfg : PciDeviceConfig) (st : PciState)
    (hNoFeat : st.negotiated VIRTIO_F_ADMIN_VQ = false) :
    ∃ err, stepPci cfg st (.driver (.readCommonField .adminQueueNum)) =
      .rejected err st :=
  ⟨.invalidAccess (pciCommonOffset .adminQueueNum) (pciAccessWidth .adminQueueNum),
    ((T_pci_admin_vq_bounds_and_readonly cfg st).2.2.2.2.1 hNoFeat).2⟩

/-- **PCI Read-Only Common-Config Fields Reject Writes (§4.1.4.3.2)**: -/
theorem T_pci_readonly_common_reg_rejects_write
    (cfg : PciDeviceConfig) (st : PciState) {offset width val : Nat}
    (hRO : isPciReadOnlyCommonReg offset width) :
    ∃ err, stepPci cfg st (.driver (.writeCommon offset width val)) = .rejected err st := by
  refine ⟨.readOnlyRegister offset, ?_⟩
  simp only [isPciReadOnlyCommonReg, pciCommonAccess, Prod.mk.injEq] at hRO
  rcases hRO with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [stepPci, stepPciWriteCommon, pciCommonRegisterABI]

/-- **PCI Notification Capability `cap.offset` Alignment (§4.1.4.4.1)**: -/
theorem T_pci_notify_cap_offset_aligned
    {offersNotifData : Bool} {capOffset capLength notifyOffMultiplier : Nat}
    {queueNotifyOffs : List Nat}
    (hWf : pciNotifyCapWF offersNotifData capOffset capLength notifyOffMultiplier queueNotifyOffs = true) :
    capOffset % (if offersNotifData then 4 else 2) = 0 :=
  ((pciNotifyCapWF_iff _ _ _ _ _).mp hWf).offset_aligned

/-- **PCI Notification Capability `notify_off_multiplier` Validity (§4.1.4.4.1)**: -/
theorem T_pci_notify_cap_multiplier_valid
    {offersNotifData : Bool} {capOffset capLength notifyOffMultiplier : Nat}
    {queueNotifyOffs : List Nat}
    (hWf : pciNotifyCapWF offersNotifData capOffset capLength notifyOffMultiplier queueNotifyOffs = true) :
    notifyOffMultiplier = 0 ∨
      (isPowerOfTwo notifyOffMultiplier = true ∧
        notifyOffMultiplier % (if offersNotifData then 4 else 2) = 0) :=
  ((pciNotifyCapWF_iff _ _ _ _ _).mp hWf).multiplier_ok

/-- **PCI Notification Capability Minimum `cap.length` (§4.1.4.4.1)**: -/
theorem T_pci_notify_cap_min_length
    {offersNotifData : Bool} {capOffset capLength notifyOffMultiplier : Nat}
    {queueNotifyOffs : List Nat}
    (hWf : pciNotifyCapWF offersNotifData capOffset capLength notifyOffMultiplier queueNotifyOffs = true) :
    capLength ≥ (if offersNotifData then 4 else 2) :=
  ((pciNotifyCapWF_iff _ _ _ _ _).mp hWf).min_length

/-- **PCI Notification Capability Covers Every Queue Doorbell Offset (§4.1.4.4.1)**: -/
theorem T_pci_notify_cap_queue_offset_fits
    {offersNotifData : Bool} {capOffset capLength notifyOffMultiplier : Nat}
    {queueNotifyOffs : List Nat}
    (hWf : pciNotifyCapWF offersNotifData capOffset capLength notifyOffMultiplier queueNotifyOffs = true)
    {qOff : Nat} (hq : qOff ∈ queueNotifyOffs) :
    qOff * notifyOffMultiplier + (if offersNotifData then 4 else 2) ≤ capLength :=
  ((pciNotifyCapWF_iff _ _ _ _ _).mp hWf).queue_offsets_fit qOff hq

/-- **PCI Queue Notification Rejected Before `DRIVER_OK` (§3.1.1)**: -/
theorem T_pci_notify_rejected_before_driver_ok
    (cfg : PciDeviceConfig) (st : PciState) (width rawVal : Nat)
    (hNoDriverOk : statusHasBit st.status VIRTIO_STATUS_DRIVER_OK = false) :
    ∃ err, stepPci cfg st (.driver (.notifyQueue width rawVal)) = .rejected err st :=
  ⟨.notifyBeforeDriverOk st.status, by
    have hNotLive : isDeviceLive st.status = false := by simp [isDeviceLive, hNoDriverOk]
    simp [stepPci, hNotLive]⟩

/-- **PCI Device Config Read Allowed Before `FEATURES_OK` (§2.5.2)**: -/
theorem T_pci_config_read_allowed_pre_features_ok
    (cfg : PciDeviceConfig) (st : PciState)
    (hCanRead : canReadConfigSpace st.status = true)
    {offset width v : Nat}
    (hInBounds : st.configSpace.readLE? offset width = some v) :
    ∃ st', stepPci cfg st (.driver (.readDeviceConfig offset width)) = .readOk v st' := by
  simp [stepPci, hCanRead, hInBounds]

/-- **PCI Device Config Write Rejected Before `FEATURES_OK` (§3.1.1)**: -/
theorem T_pci_config_write_rejected_pre_features_ok
    (cfg : PciDeviceConfig) (st : PciState)
    (hNoFok : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = false)
    (offset width val : Nat) :
    ∃ err, stepPci cfg st (.driver (.writeDeviceConfig offset width val)) = .rejected err st := by
  have hNoWrite : canWriteConfigSpace st.status = false := by
    simp [canWriteConfigSpace, hNoFok]
  exact ⟨.configAccessNotAllowed st.status, by simp [stepPci, hNoWrite]⟩

/-- **Shared Doorbell Disambiguation (`notifyOffMultiplier == 0`, §4.1.4.4, §4.1.5.2)**:
    When `cfg.notifyOffMultiplier.toNat = 0`, every available queue (`q.maxSize > 0`) shares the exact
    same BAR offset `cfg.notifyCapOffset.toNat`, and `resolvePciNotifyTargetQueue` disambiguates the
    target queue cleanly by `vqToken` regardless of `q.notifyOff`. -/
@[model_check "pci.notify.cap_layout",
  model_check "pci.notify.notif_config_data_token", oasis_helper]
theorem resolvePciNotifyTargetQueue_shared_doorbell_zero_multiplier
    (cfg : PciDeviceConfig) (st : PciState) {qIdx widthBytes : Nat} {q : QueueSlotConfig}
    (hMult0 : cfg.notifyOffMultiplier.toNat = 0)
    (hLen : widthBytes ≤ cfg.notifyCapLength.toNat)
    (hNoCfgData : hasFeatureBit st.driverFeatures VIRTIO_F_NOTIF_CONFIG_DATA = false)
    (hU16 : qIdx < U16_MOD)
    (hq : st.queues[qIdx]? = some q)
    (hMax : 0 < q.maxSize) :
    resolvePciNotifyTargetQueue cfg st cfg.notifyCapOffset.toNat widthBytes qIdx = some (qIdx, q) := by
  unfold resolvePciNotifyTargetQueue pciQueueNotifyAddr
  have hMod : (BitVec.ofNat 16 qIdx).toNat = qIdx := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simpa [U16_MOD] using hU16)
  have hLkp := lookupPciQueue?_of_queues cfg st hq
  simp [hMod, hNoCfgData, hLkp, hMult0, hMax, hLen]

/-- Independent consequence theorems on `PciNotifyCapOk`, `PciQueueEnableOk`, `PciCommonWriteValid`,
    and MSI-X vs. INT#x interrupt isolation (§4.1.4.3, §4.1.4.4.1, §4.1.5.3–4). -/
@[oasis_helper] theorem T_pci_declarative_consequences
    (cfg : PciDeviceConfig) (st : PciState) :
    (¬ PciNotifyCapOk false 0 4096 1 [0]) ∧
    (¬ PciNotifyCapOk true 0 4096 2 [0]) ∧
    (¬ PciNotifyCapOk true 2 4096 4 [0]) ∧
    (¬ PciNotifyCapOk false 0 4 4 [1]) ∧
    (∀ val, ¬ PciCommonWriteValid cfg st (pciCommonOffset .deviceFeature) (pciAccessWidth .deviceFeature) val) ∧
    (∀ val, ¬ PciCommonWriteValid cfg st (pciCommonOffset .adminQueueIndex) (pciAccessWidth .adminQueueIndex) val) ∧
    (¬ PciCommonWriteValid cfg st (pciCommonOffset .queueEnable) (pciAccessWidth .queueEnable) 0) ∧
    (¬ PciCommonWriteValid cfg st (pciCommonOffset .queueEnable) (pciAccessWidth .queueEnable) 2) ∧
    (∀ q, st.queues[st.queueSelect.toNat]? = some q → q.enabled = true →
      ∀ val, ¬ PciCommonWriteValid cfg st (pciCommonOffset .queueSize) (pciAccessWidth .queueSize) val ∧
             ¬ PciCommonWriteValid cfg st (pciCommonOffset .queueDesc) (pciAccessWidth .queueDesc) val ∧
             ¬ PciQueueEnableOk cfg st) ∧
    (cfg.msixEnabled = true →
      ∀ qi, (deliverPciQueueIrq cfg st qi).isrStatus = st.isrStatus ∧
            (deliverPciConfigIrq cfg st).isrStatus = st.isrStatus) ∧
    (cfg.msixEnabled = false →
      ∀ qi, (deliverPciQueueIrq cfg st qi).isrStatus = (st.isrStatus ||| PCI_ISR_QUEUE) ∧
            (deliverPciConfigIrq cfg st).isrStatus = (st.isrStatus ||| PCI_ISR_CONFIG)) ∧
    (st.negotiated VIRTIO_F_RING_RESET = false →
      ∀ val, ¬ PciCommonWriteValid cfg st (pciCommonOffset .queueReset) (pciAccessWidth .queueReset) val) ∧
    (∀ val, val ≠ 1 → ¬ PciCommonWriteValid cfg st (pciCommonOffset .queueReset) (pciAccessWidth .queueReset) val) ∧
    (st.featuresLocked = true →
      ∀ val, ¬ PciCommonWriteValid cfg st (pciCommonOffset .driverFeature) (pciAccessWidth .driverFeature) val) ∧
    (canWriteDriverFeatures st.status = false →
      ∀ val, ¬ PciCommonWriteValid cfg st (pciCommonOffset .driverFeature) (pciAccessWidth .driverFeature) val) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; rcases h.multiplier_ok with h0 | ⟨_, hmod⟩
    · cases h0
    · simp at hmod
  · intro h; rcases h.multiplier_ok with h0 | ⟨_, hmod⟩
    · cases h0
    · simp at hmod
  · intro h; have := h.offset_aligned; simp at this
  · intro h; have := h.queue_offsets_fit 1 (by simp); simp at this
  · simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI]
  · simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI]
  · simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI]
  · simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI]
  · intro q hq hEn val
    have hLkp := lookupPciQueue?_of_queues cfg st hq
    refine ⟨?_, ?_, ?_⟩
    · simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI, hLkp, hEn]
    · simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI, hLkp, hEn]
    · intro h; rcases h with ⟨q', hq', hEn', _⟩
      rw [hLkp] at hq'; cases hq'; simp [hEn] at hEn'
  · intro hMsix qi
    constructor
    · unfold deliverPciQueueIrq
      simp only [hMsix, ↓reduceIte]
      cases lookupPciQueue? cfg st qi with
      | none => rfl
      | some q =>
        dsimp only
        split <;> rfl
    · unfold deliverPciConfigIrq
      simp only [hMsix, ↓reduceIte]
      split <;> rfl
  · intro hNoMsix qi
    constructor
    · simp [deliverPciQueueIrq, hNoMsix]
    · simp [deliverPciConfigIrq, hNoMsix]
  · intro hNoRst; simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI, hNoRst]
  · intro val hNe; simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI, hNe]
  · intro hLocked; simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI, hLocked]
  · intro hNoWr; simp [PciCommonWriteValid, pciCommonAccess, pciHighAccess, pciCommonRegisterABI, hNoWr]

/-- **PCI INT#x Sets Queue Interrupt Bit in ISR Status (§4.1.4.5.1)**: -/
theorem T_pci_intx_queue_irq_sets_isr_bit
    (cfg : PciDeviceConfig) (st : PciState)
    (hNoMsix : cfg.msixEnabled = false) (queueIdx : Nat) :
    (deliverPciQueueIrq cfg st queueIdx).isrStatus = (st.isrStatus ||| PCI_ISR_QUEUE) :=
  ((T_pci_declarative_consequences cfg st).2.2.2.2.2.2.2.2.2.2.1 hNoMsix queueIdx).1

/-- **PCI INT#x Sets Device Configuration Interrupt Bit in ISR Status (§4.1.4.5.1)**: -/
theorem T_pci_intx_config_irq_sets_isr_bit
    (cfg : PciDeviceConfig) (st : PciState)
    (hNoMsix : cfg.msixEnabled = false) :
    (deliverPciConfigIrq cfg st).isrStatus = (st.isrStatus ||| PCI_ISR_CONFIG) :=
  ((T_pci_declarative_consequences cfg st).2.2.2.2.2.2.2.2.2.2.1 hNoMsix 0).2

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

/-! ## PCI Common Configuration ABI Checks -/

#guard pciCommonLayout.map (·.bytes) == [4, 4, 4, 4, 2, 2, 1, 1, 2, 2, 2, 2, 2, 8, 8, 8, 2, 2, 2, 2]
#guard pciCommonLayout.size == 0x40
#guard (PciDriverAction.writeCommonField .deviceStatus 0) = .writeCommon 0x14 1 0
#guard (PciDriverAction.readCommonField .queueSize) = .readCommon 0x18 2
#guard (PciDriverAction.writeCommonField .queueDesc 7) = .writeCommon 0x20 4 7
#guard (PciDriverAction.writeCommonHigh .queueDesc 7) = .writeCommon 0x24 4 7

private def pciAbiConfig : PciDeviceConfig :=
  { offeredFeatures := 0x12345FFFFEEDBEEF, queueMaxSizes := [32, 64], ram := { ranges := [] },
    configSpaceSize := 0, adminQueueIndex := 64#16, adminQueueNum := 2#16 }

private def pciAbiState : PciState :=
  { (initPciState pciAbiConfig) with
    status := STATUS_INIT_FEATURES_OK
    deviceFeatureSelect := 1#32
    driverFeatures := 0x381FEEDBEEF
    featuresLocked := true
    configMsixVector := 13#16
    configSpace := { configGeneration := 5#8 }
    queueSelect := 1#16
    queues := [QueueSlotConfig.initFor .pci 0 32,
      { maxSize := 64, size := 16, msixVector := 11#16, notifyOff := 29#16,
        descLo := 0x12345678#32, descHi := 0xABCDEF00#32,
        driverLo := 0x11111111#32, driverHi := 0x22222222#32,
        deviceLo := 0x33333333#32, deviceHi := 0x44444444#32, notifConfigData := 31#16 }] }

private def pciAbiRejectsAccess (st : PciState) (offset width : Nat) : Bool :=
  decide (stepPciReadCommon pciAbiConfig st offset width = .rejected (.invalidAccess offset width) st) &&
  decide (stepPciWriteCommon pciAbiConfig st offset width 1 = .rejected (.invalidAccess offset width) st) &&
  !pciCommonWriteCheck pciAbiConfig st offset width 1

-- Literal byte offsets and access widths, independent of the derived layout.
#guard
  let reads : List (Nat × Nat × Nat) :=
    [(0x00, 4, 1), (0x04, 4, 0x12345FFF), (0x08, 4, 0), (0x0C, 4, 0xFEEDBEEF),
     (0x10, 2, 13), (0x12, 2, 2), (0x14, 1, 11), (0x15, 1, 5),
     (0x16, 2, 1), (0x18, 2, 16), (0x1A, 2, 11), (0x1C, 2, 0), (0x1E, 2, 29),
     (0x20, 4, 0x12345678), (0x24, 4, 0xABCDEF00), (0x28, 4, 0x11111111),
     (0x2C, 4, 0x22222222), (0x30, 4, 0x33333333), (0x34, 4, 0x44444444),
     (0x38, 2, 31), (0x3A, 2, 0), (0x3C, 2, 64), (0x3E, 2, 2)]
  reads.all fun (offset, width, expected) =>
    decide (stepPciReadCommon pciAbiConfig pciAbiState offset width = .readOk expected pciAbiState) &&
    ([1, 2, 4, 8].filter (· != width)).all (pciAbiRejectsAccess pciAbiState offset)

#guard [0x01, 0x21, 0x3F, 0x40].all fun offset =>
  [1, 2, 4, 8].all (pciAbiRejectsAccess pciAbiState offset)

#guard
  let readOnly : List (Nat × Nat) := [(0x04, 4), (0x12, 2), (0x15, 1), (0x1E, 2),
    (0x38, 2), (0x3C, 2), (0x3E, 2)]
  readOnly.all fun (offset, width) =>
    decide (stepPciWriteCommon pciAbiConfig pciAbiState offset width 1 =
      .rejected (.readOnlyRegister offset) pciAbiState) &&
    !pciCommonWriteCheck pciAbiConfig pciAbiState offset width 1

-- Writes for each half change only their own field, without waiting for the other half.
#guard
  let val : BitVec 32 := 0xDEADBEEF#32
  let writes : List (Nat × ((slot : QueueSlotConfig) → QueueSlotConfig)) :=
    [(0x20, fun slot => { slot with descLo := val }), (0x24, fun slot => { slot with descHi := val }),
     (0x28, fun slot => { slot with driverLo := val }), (0x2C, fun slot => { slot with driverHi := val }),
     (0x30, fun slot => { slot with deviceLo := val }), (0x34, fun slot => { slot with deviceHi := val })]
  writes.all fun (offset, update) =>
    let next := { pciAbiState with queues := pciAbiState.queues.modify 1 update }
    pciCommonWriteCheck pciAbiConfig pciAbiState offset 4 val.toNat &&
    decide (stepPciWriteCommon pciAbiConfig pciAbiState offset 4 val.toNat = .ok next) &&
    decide (stepPciReadCommon pciAbiConfig next offset 4 = .readOk val.toNat next)

-- Feature bits without completed negotiation (or offered but not accepted) do not expose the optional fields.
#guard
  [{ pciAbiState with featuresLocked := false }, { pciAbiState with driverFeatures := 0 }].all fun st =>
    ([0x38, 0x3A, 0x3C, 0x3E].all fun offset =>
      decide (stepPciReadCommon pciAbiConfig st offset 2 = .rejected (.invalidAccess offset 2) st)) &&
    decide (stepPciWriteCommon pciAbiConfig st 0x3A 2 1 = .rejected .ringResetNotNegotiated st) &&
    !pciCommonWriteCheck pciAbiConfig st 0x3A 2 1

#guard
  let next := { pciAbiState with queues := pciAbiState.queues.modify 1 (fun q => { q with resetting := true }) }
  pciCommonWriteCheck pciAbiConfig pciAbiState 0x3A 2 1 &&
  decide (stepPciWriteCommon pciAbiConfig pciAbiState 0x3A 2 1 = .ok next) &&
  decide (stepPciReadCommon pciAbiConfig next 0x3A 2 = .readOk 1 next)

-- §4.1.4.3.1: Cases not parameterized by the oracle CLI (non-pow2 adminQueueMaxSize,
-- maxSize > MAX_QUEUE_SIZE, and tampered unavailable slot with nonzero size).
#guard
  let featsPacked := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_RING_PACKED
  let featsAdm := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_ADMIN_VQ
  let cfg : PciDeviceConfig :=
    { offeredFeatures := featsPacked ||| featureBit VIRTIO_F_ADMIN_VQ
      queueMaxSizes := [3, 0, 40000]
      ram := { ranges := [⟨0x100000, 0x100000⟩] }
      adminQueueIndex := 3#16
      adminQueueNum := 1#16
      adminQueueMaxSize := 3 }
  let negotiate := fun (word1 sel : Nat) =>
    (runPciTrace cfg (initPciState cfg)
      [ .driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat)
      , .driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommonField .driverFeatureSelect 1)
      , .driver (.writeCommonField .driverFeature word1)
      , .driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)
      , .driver (.writeCommonField .queueSelect sel) ]).1
  let readQ := fun st => stepPci cfg st (.driver (.readCommonField .queueSize))
  let stSplitAdm := negotiate (featureWord featsAdm 1).toNat 3
  let stPackedAdm := negotiate (featureWord (featsPacked ||| featureBit VIRTIO_F_ADMIN_VQ) 1).toNat 3
  let stSplitHuge := negotiate (featureWord featsAdm 1).toNat 2
  let stUnavail0 := negotiate (featureWord featsAdm 1).toNat 1
  let stTampered := { stUnavail0 with queues := stUnavail0.queues.modify 1 (fun q => { q with size := 5 }) }
  decide (readQ stSplitAdm = .readOk 2 stSplitAdm) &&
  decide (readQ stPackedAdm = .readOk 3 stPackedAdm) &&
  decide (readQ stSplitHuge = .readOk 32768 stSplitHuge) &&
  decide (readQ stTampered = .readOk 0 stTampered)

/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.features.sriov_pci_cap_gate" obligation] T_pci_sriov_cap_required_for_sriov
attribute [oasis "lifecycle.notify.no_before_driver_ok" obligation] T_pci_notify_rejected_before_driver_ok
attribute [oasis "config.access.pre_features_ok_read_only" obligation] T_pci_config_read_allowed_pre_features_ok
attribute [oasis "config.access.pre_features_ok_read_only" obligation] T_pci_config_write_rejected_pre_features_ok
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
attribute [oasis "bridge.addr64.split_32bit_reassembly" obligation] T_pci_split_write_desc_order_independent
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_rejected_without_feature
attribute [oasis "pci.common.queue_reset" witness] T_pci_queue_reset_requires_feature
attribute [oasis "pci.common.queue_size_and_enable" obligation] pci_queue_enable_zero_forbidden
attribute [oasis "pci.common.queue_size_and_enable" obligation] T_pci_enabled_queue_size_pos
attribute [oasis "pci.common.post_enable_immutability_and_max_size" obligation] T_pci_post_enable_layout_write_rejected
attribute [oasis "pci.common.post_enable_immutability_and_max_size" obligation] T_pci_enabled_queue_size_le_max
attribute [oasis "pci.common.post_enable_immutability_and_max_size" obligation] T_pci_enabled_queue_max_size_bounded
attribute [oasis "pci.common.readonly_fields" obligation] T_pci_readonly_common_reg_rejects_write
attribute [oasis "pci.common.admin_vq_bounds" obligation] T_pci_admin_vq_index_readable_when_negotiated
attribute [oasis "pci.common.admin_vq_bounds" obligation] T_pci_admin_vq_num_readable_when_negotiated
attribute [oasis "pci.common.admin_vq_bounds" obligation] T_pci_admin_vq_index_unreadable_without_feature
attribute [oasis "pci.common.admin_vq_bounds" obligation] T_pci_admin_vq_num_unreadable_without_feature
attribute [oasis "pci.notify.cap_layout" obligation] T_pci_notify_cap_offset_aligned
attribute [oasis "pci.notify.cap_layout" obligation] T_pci_notify_cap_multiplier_valid
attribute [oasis "pci.notify.cap_layout" obligation] T_pci_notify_cap_min_length
attribute [oasis "pci.notify.cap_layout" obligation] T_pci_notify_cap_queue_offset_fits
attribute [oasis "pci.isr.status_and_read_to_clear" obligation] T_pci_isr_read_clears
attribute [oasis "pci.isr.status_and_read_to_clear" obligation] T_pci_intx_queue_irq_sets_isr_bit
attribute [oasis "pci.isr.status_and_read_to_clear" obligation] T_pci_intx_config_irq_sets_isr_bit
attribute [oasis "pci.msix.vector_mapping_and_delivery" obligation] T_pci_reset_unmaps_config_msix_vector
attribute [oasis "pci.msix.vector_mapping_and_delivery" obligation] T_pci_reset_unmaps_queue_msix_vector

attribute [oasis "pci.common.feature_selectors" obligation] T_pci_device_feature_select_read
attribute [oasis "pci.common.feature_selectors" obligation] T_pci_driver_feature_select_write_read
attribute [oasis "pci.common.device_reset_and_sync" obligation] T_pci_device_reset_presents_status_zero
attribute [oasis "pci.common.device_reset_and_sync" obligation] T_pci_reset_presents_queue_enable_zero
attribute [oasis "pci.common.queue_reset" obligation] T_pci_reset_clears_queue_reset_and_reads_zero
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_zero_after_enable
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_start_on_write_one
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_persists_until_complete_or_reset
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_complete_reads_zero
attribute [oasis "pci.common.queue_size_and_enable" obligation] T_pci_queue_size_unavailable_reads_zero
attribute [oasis "pci.common.queue_size_and_enable" obligation] T_pci_queue_size_split_pow2_or_zero

end LeanVirtio.Transport
