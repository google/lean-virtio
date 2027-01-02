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
# VirtIO 1.4 PCI Single-Queue Reset (`VIRTIO_F_RING_RESET`) Proofs (§2.6.1, §4.1.4.3)
-/

module

public import LeanVirtio.Proofs.Transport.Pci.Inv
import LeanVirtio.Proofs.Lifecycle
meta import LeanVirtio.Spec.Transport.Pci
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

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


/-! ## OASIS Traceability Bindings -/

attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_rejected_without_feature
attribute [oasis "pci.common.queue_reset" witness] T_pci_queue_reset_requires_feature
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_zero_after_enable
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_start_on_write_one
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_persists_until_complete_or_reset
attribute [oasis "pci.common.queue_reset" obligation] T_pci_queue_reset_complete_reads_zero

end LeanVirtio.Transport
