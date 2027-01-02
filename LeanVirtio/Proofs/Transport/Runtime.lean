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
# Transport-to-Virtqueue Bridged Runtime Proofs & Witnesses (Phase 2c)

Proves all bridged safety, lifecycle-isolation, fault-propagation, and reset theorems
connecting Phase 2 transports (`Pci`, `Mmio`) to Phase 1a executable Virtqueue state
machines (`SplitDevState`, `PackedDevState`) with `0 sorry` and `0 native_decide`.
-/

module

public import LeanVirtio.Proofs.Transport.Runtime.Common
public import LeanVirtio.Proofs.Transport.Runtime.Pci
public import LeanVirtio.Proofs.Transport.Runtime.Mmio
import LeanVirtio.Proofs.Lifecycle
import Std.Tactic.BVDecide
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

open LeanVirtio

/-! ## 1. Bidirectional `iff` Equivalences, Dispatch, Slot Reset & Map Laws -/

/-- `exec ↔ decl` equivalence for `BridgedQueueOp.isRawReset`: raw `.resetQueue` is forbidden
    in steady-state `BridgedQueueOp` and MUST go through transport reset / `VIRTIO_F_RING_RESET`. -/
@[oasis_helper] theorem BridgedQueueOp.isRawReset_iff (op : BridgedQueueOp) :
    op.isRawReset = true ↔ (op = .split .resetQueue ∨ op = .packed .resetQueue) := by
  cases op with
  | split act => cases act <;> simp [BridgedQueueOp.isRawReset]
  | packed act => cases act <;> simp [BridgedQueueOp.isRawReset]

/-- `exec ↔ decl` equivalence for `ActiveQueueRuntime.needsReset` across Split and Packed modes. -/
@[oasis_helper] theorem ActiveQueueRuntime.needsReset_iff (aq : ActiveQueueRuntime) :
    aq.needsReset = true ↔
      ((∃ st, aq = .split st ∧ st.needsReset = true) ∨
       (∃ st, aq = .packed st ∧ st.needsReset = true)) := by
  cases aq with
  | split st => simp [ActiveQueueRuntime.needsReset]
  | packed st => simp [ActiveQueueRuntime.needsReset]

/-- `exec ↔ decl` equivalence for `ActiveQueueRuntime.isPacked`. -/
@[oasis_helper] theorem ActiveQueueRuntime.isPacked_iff (aq : ActiveQueueRuntime) :
    aq.isPacked = true ↔ ∃ st, aq = .packed st := by
  cases aq with
  | split st => simp [ActiveQueueRuntime.isPacked]
  | packed st => simp [ActiveQueueRuntime.isPacked]

/-- `exec ↔ decl` equivalence between executable `canStepBridgedQueue` and independent declarative
    `CanStepBridgedQueue` (§2.1, §2.6.1, §3.1.1, §3.4, §4.1.4.3, §4.2.2.1). -/
@[model_check "bridge.cleanup.device_reset_wipes_live_queues",
  model_check "bridge.queue.reset_and_state_isolation",
  model_check "lifecycle.status.device_operational_and_needs_reset",
  model_check "lifecycle.suspend.driver_quiescence", oasis_helper]
theorem canStepBridgedQueue_iff
    (status : BitVec 8) (q : QueueSlotConfig) (op : BridgedQueueOp)
    (suspendTransition : SuspendTransition := .none) :
    canStepBridgedQueue status q op suspendTransition = true ↔
      CanStepBridgedQueue status q op suspendTransition := by
  constructor
  · intro h
    unfold canStepBridgedQueue isDeviceLive isDeviceSuspendingDrain at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      beq_iff_eq] at h
    have hNotRaw : op ≠ .split .resetQueue ∧ op ≠ .packed .resetQueue := by
      have hFalse := h.2
      constructor <;> intro hEq <;> subst hEq <;> simp [BridgedQueueOp.isRawReset] at hFalse
    rcases h.1.1.1.1 with ⟨⟨⟨hDok, hNoSusp⟩, hNoFail⟩, hNoNr⟩ | ⟨⟨⟨⟨⟨hDok, _⟩, hNoFail⟩, hNoNr⟩, hTr⟩, hDrain⟩
    · exact ⟨hDok, Or.inl hNoSusp, hNoFail, hNoNr, h.1.1.1.2, h.1.1.2, h.1.2, hNotRaw⟩
    · exact ⟨hDok, Or.inr ⟨hTr, hDrain⟩, hNoFail, hNoNr, h.1.1.1.2, h.1.1.2, h.1.2, hNotRaw⟩
  · intro h
    unfold canStepBridgedQueue isDeviceLive isDeviceSuspendingDrain
    have hRawFalse : op.isRawReset = false := by
      cases hR : op.isRawReset with
      | false => rfl
      | true =>
        rcases (BridgedQueueOp.isRawReset_iff op).mp hR with rfl | rfl
        · exact absurd rfl h.not_raw_reset.1
        · exact absurd rfl h.not_raw_reset.2
    rcases h.not_suspended with hNoSusp | ⟨hTr, hDrain⟩
    · simp [h.driver_ok, hNoSusp, h.not_failed, h.not_needs_rst, h.slot_present,
        h.slot_enabled, h.not_resetting, hRawFalse]
    · cases hSusp : statusHasBit status VIRTIO_STATUS_SUSPEND
      · simp [h.driver_ok, h.not_failed, h.not_needs_rst, h.slot_present,
          h.slot_enabled, h.not_resetting, hRawFalse]
      · simp [h.driver_ok, hTr, hDrain, h.not_failed, h.not_needs_rst, h.slot_present,
          h.slot_enabled, h.not_resetting, hRawFalse]

/-- §3.4.2: Exact `exec ↔ decl` equivalence for `bridgedSuspendDrainReady`. -/
@[model_check "lifecycle.suspend.device_drain_before_suspended", oasis_helper]
theorem bridgedSuspendDrainReady_iff (aqs : List (Nat × ActiveQueueRuntime)) :
    bridgedSuspendDrainReady aqs = true ↔ BridgedSuspendDrainReady aqs := by
  unfold bridgedSuspendDrainReady BridgedSuspendDrainReady
  simp only [List.all_eq_true]
  constructor
  · intro h p hp
    have hD := h p hp
    cases hAq : p.2 with
    | split st =>
      rw [hAq] at hD
      simp only [activeQueueDrained, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hD
      exact ⟨(fun st' hEq => by cases hEq; exact hD), (fun _ hEq => by cases hEq)⟩
    | packed st =>
      rw [hAq] at hD
      simp only [activeQueueDrained, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hD
      exact ⟨(fun _ hEq => by cases hEq), (fun st' hEq => by cases hEq; exact hD)⟩
  · intro h p hp
    have ⟨hS, hP⟩ := h p hp
    cases hAq : p.2 with
    | split st =>
      have ⟨h1, h2⟩ := hS st hAq
      simp [activeQueueDrained, h1, h2]
    | packed st =>
      have ⟨h1, h2⟩ := hP st hAq
      simp [activeQueueDrained, h1, h2]

/-- §3.4.2: Exact `exec ↔ decl` equivalence for `bridgedSuspendDrainReadyFor`. -/
@[model_check "lifecycle.suspend.device_drain_before_suspended", oasis_helper]
theorem bridgedSuspendDrainReadyFor_iff
    (lookupSlot : Nat → Option QueueSlotConfig)
    (aqs : List (Nat × ActiveQueueRuntime)) :
    bridgedSuspendDrainReadyFor lookupSlot aqs = true ↔
      BridgedSuspendDrainReadyFor lookupSlot aqs := by
  unfold bridgedSuspendDrainReadyFor BridgedSuspendDrainReadyFor
  simp only [List.all_eq_true]
  constructor
  · intro h p hp
    have hD := h p hp
    constructor
    · intro q hLkp hMax hEn hNRst
      rw [hLkp] at hD
      have hRun : (decide (0 < q.maxSize) && q.enabled && !q.resetting) = true := by
        simp [hMax, hEn, hNRst]
      simp only [hRun, ↓reduceIte] at hD
      cases hAq : p.2 with
      | split st =>
        rw [hAq] at hD
        simp only [activeQueueDrained, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hD
        constructor
        · intro st' hEq; cases hEq; exact hD
        · intro _ hEq; cases hEq
      | packed st =>
        rw [hAq] at hD
        simp only [activeQueueDrained, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hD
        constructor
        · intro _ hEq; cases hEq
        · intro st' hEq; cases hEq; exact hD
    · intro hNone
      rw [hNone] at hD
      cases hAq : p.2 with
      | split st =>
        rw [hAq] at hD
        simp only [activeQueueDrained, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hD
        constructor
        · intro st' hEq; cases hEq; exact hD
        · intro _ hEq; cases hEq
      | packed st =>
        rw [hAq] at hD
        simp only [activeQueueDrained, Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at hD
        constructor
        · intro _ hEq; cases hEq
        · intro st' hEq; cases hEq; exact hD
  · intro h p hp
    have ⟨hSome, hNone⟩ := h p hp
    cases hLkp : lookupSlot p.1 with
    | none =>
      have ⟨hS, hP⟩ := hNone hLkp
      cases hAq : p.2 with
      | split st => have ⟨h1, h2⟩ := hS st hAq; simp [activeQueueDrained, h1, h2]
      | packed st => have ⟨h1, h2⟩ := hP st hAq; simp [activeQueueDrained, h1, h2]
    | some q =>
      dsimp only
      by_cases hRun : (decide (0 < q.maxSize) && q.enabled && !q.resetting) = true
      · simp only [hRun, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hRun
        have ⟨hS, hP⟩ := hSome q hLkp hRun.1.1 hRun.1.2 hRun.2
        cases hAq : p.2 with
        | split st => have ⟨h1, h2⟩ := hS st hAq; simp [activeQueueDrained, h1, h2]
        | packed st => have ⟨h1, h2⟩ := hP st hAq; simp [activeQueueDrained, h1, h2]
      · simp [hRun]


/-- **Virtqueue Feature Projection Selects Split vs. Packed Runtime (§6)**:
    `initActiveQueueRuntime` instantiates a Packed virtqueue runtime iff `VIRTIO_F_RING_PACKED`
    is set in the negotiated feature mask. -/
theorem T_vq_feature_projection_selects_mode (q : QueueSlotConfig) (features : Nat) :
    (initActiveQueueRuntime q features).isPacked = hasFeatureBit features VIRTIO_F_RING_PACKED :=
  (initActiveQueueRuntime_dispatch q features).2.2.1

/-- **Virtqueue Re-Enable Observes Programmed Configuration (§2.6.1.2)**:
    `initActiveQueueRuntime` initializes the runtime using the exact `VqConfig` projected from
    the configured queue slot. -/
theorem T_vq_reenable_observes_programmed_config (q : QueueSlotConfig) (features : Nat) :
    (initActiveQueueRuntime q features).vqConfig = q.toVqConfig features :=
  (initActiveQueueRuntime_dispatch q features).1

/-- Full-device `QueueSlotConfig.resetSlot` clears `msixVector` to `VIRTIO_MSI_NO_VECTOR`, whereas
    per-queue `QueueSlotConfig.resetQueueOnly` (`VIRTIO_F_RING_RESET`) preserves `msixVector`
    while resetting `size`, ring GPAs, `enabled`, and `resetting` (§2.4, §2.6.1). -/
@[oasis_helper] theorem QueueSlotConfig.resetSlot_vs_resetQueueOnly (kind : TransportKind) (q : QueueSlotConfig) :
    (q.resetSlot kind).enabled = false ∧
    (q.resetSlot kind).resetting = false ∧
    (q.resetSlot kind).descAddr = 0 ∧
    (q.resetSlot kind).driverAreaAddr = 0 ∧
    (q.resetSlot kind).deviceAreaAddr = 0 ∧
    (q.resetSlot kind).msixVector = VIRTIO_MSI_NO_VECTOR ∧
    (q.resetSlot kind).maxSize = q.maxSize ∧
    (q.resetQueueOnly kind).enabled = false ∧
    (q.resetQueueOnly kind).resetting = false ∧
    (q.resetQueueOnly kind).descAddr = 0 ∧
    (q.resetQueueOnly kind).driverAreaAddr = 0 ∧
    (q.resetQueueOnly kind).deviceAreaAddr = 0 ∧
    (q.resetQueueOnly kind).msixVector = q.msixVector ∧
    (q.resetQueueOnly kind).maxSize = q.maxSize := by
  have h0 : assembleAddr64 0#32 0#32 = 0#64 := by decide
  simp [QueueSlotConfig.resetSlot, QueueSlotConfig.resetQueueOnly, QueueSlotConfig.descAddr,
    QueueSlotConfig.driverAreaAddr, QueueSlotConfig.deviceAreaAddr, h0]


/-! ## 4. Semantic Consequence Theorems -/

/-- **Complete Bridged PCI Reset (§2.4, §4.1.4.3.1)**:
    Writing `0` to PCI `device_status` from ANY bridged state resets the PCI transport,
    wipes ALL active Phase 1a runtimes (`activeQueues = []`), and establishes `PciBridgedInv`. -/
@[model_check "bridge.cleanup.device_reset_wipes_live_queues", oasis_helper]
theorem bridged_pci_status_zero_wipes_all_activeQueues
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) :
    let (bs', tOut, kOut) := stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus 0))
    tOut = .ok (resetPciState cfg bs.transport.configSpace) ∧
    kOut = none ∧
    bs'.activeQueues = [] ∧
    bs'.transport.status = 0 ∧
    PciBridgedInv cfg bs' := by
  have hStep := (T_pci_reset_complete cfg bs.transport).1
  unfold stepPciBridged
  rw [hStep]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, resetPciState_inv cfg bs.transport.configSpace, (fun _ hp => by cases hp), ?_⟩
  intro i q hqi hEn
  have hInv0 := resetPciState_inv cfg bs.transport.configSpace
  have hL := (pciInv_lookup_enabled hInv0 hqi hEn).1
  simp [resetPciState, initPciState] at hL

/-- **PCI Device Reset Wipes All Active Queue Runtimes (§2.4, §4.1.4.3.1)**: -/
theorem T_pci_bridged_reset_wipes_active_queues
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) :
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus 0))).1.activeQueues = [] :=
  (bridged_pci_status_zero_wipes_all_activeQueues cfg pol bs).2.2.1

/-- **Complete Bridged MMIO Reset (§2.4, §4.2.2.1, §4.2.3.1)**:
    On any non-placeholder MMIO device (`cfg.deviceId ≠ 0`), writing `0` to MMIO `Status`
    from ANY bridged state resets the MMIO transport, wipes ALL active Phase 1a runtimes
    (`activeQueues = []`), and establishes `MmioBridgedInv`. -/
@[model_check "bridge.cleanup.device_reset_wipes_live_queues", oasis_helper]
theorem bridged_mmio_status_zero_wipes_all_activeQueues
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
    let (bs', tOut, kOut) := stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 0))
    tOut = .ok (resetMmioState cfg bs.transport.configSpace) ∧
    kOut = none ∧
    bs'.activeQueues = [] ∧
    bs'.transport.status = 0 ∧
    MmioBridgedInv cfg bs' := by
  have hStep := (T_mmio_reset_complete cfg bs.transport hDev).1
  unfold stepMmioBridged
  rw [hStep]
  dsimp only
  refine ⟨rfl, rfl, rfl, rfl, resetMmioState_inv cfg bs.transport.configSpace, (fun _ hp => by cases hp), ?_⟩
  intro i q hqi hEn
  have hDis := (initQueueSlots_all_disabled .mmio cfg.queueMaxSizes i hqi).1
  simp [hDis] at hEn

/-- **MMIO Device Reset Wipes All Active Queue Runtimes (§2.4, §4.2.2.1)**: -/
theorem T_mmio_bridged_reset_wipes_active_queues
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 0))).1.activeQueues = [] :=
  (bridged_mmio_status_zero_wipes_all_activeQueues cfg pol bs hDev).2.2.1

/-- **Post-Enable Active-Queue Immutability on PCI (§4.1.4.3.2)**:
    For any already-enabled PCI queue `i`, ANY `writeCommon` register write with
    `offset ≠ pciCommonOffset .deviceStatus` (including illegal `queue_size`, `queue_desc/driver/device`,
    `queue_enable = 0`, `queue_enable = 1`, `queue_msix_vector`, or `queue_reset`) preserves
    `lookupActiveQueue bs'.activeQueues i = lookupActiveQueue bs.activeQueues i`. -/
@[oasis_helper] theorem bridged_pci_post_enable_preserves_activeQueue
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    {i : Nat} {q : QueueSlotConfig}
    (hq : lookupPciQueue? cfg bs.transport i = some q)
    (hEn : q.enabled = true)
    (offset width val : Nat)
    (hNotStatus : offset ≠ pciCommonOffset .deviceStatus) :
    let (bs', _, _) := stepPciBridged cfg pol bs (.driver (.writeCommon offset width val))
    lookupActiveQueue bs'.activeQueues i = lookupActiveQueue bs.activeQueues i := by
  unfold stepPciBridged
  cases hOut : stepPci cfg bs.transport (.driver (.writeCommon offset width val)) with
  | readOk _ _ => rfl
  | featuresRejected _ => rfl
  | rejected _ _ => rfl
  | ok t' =>
    dsimp only
    have hNotRst : ((offset, width) == pciCommonAccess .deviceStatus && val == 0) = false := by
      simp [pciCommonAccess, hNotStatus]
    simp only [hNotRst, Bool.false_eq_true, ↓reduceIte]
    by_cases hEnW : ((offset, width) == pciCommonAccess .queueEnable && val == 1) = true
    · simp only [hEnW, ↓reduceIte]
      simp only [Bool.and_eq_true, beq_iff_eq, pciCommonAccess, Prod.mk.injEq] at hEnW
      rcases hEnW with ⟨⟨rfl, rfl⟩, rfl⟩
      have hne : i ≠ bs.transport.queueSelect.toNat := by
        intro hEq; subst hEq
        simp only [stepPci, stepPciWriteCommon, pciCommonRegisterABI, hq, hEn, ↓reduceIte] at hOut
        cases hOut
      cases lookupPciQueue? cfg t' bs.transport.queueSelect.toNat with
      | none => rfl
      | some qNew => exact lookupActiveQueue_upsert_ne _ _ _ _ hne
    · simp only [hEnW, Bool.false_eq_true, ↓reduceIte]

/-- **MMIO `QueueReady = 0` Stop/Resume Cursor Preservation vs. `VIRTIO_F_RING_RESET` Sibling Isolation**
    (§2.6.1, §4.2.2.1, §4.2.2.2):
    1. Writing `QueueReady = 0` pauses `qIdx` (`stepMmioBridgedQueueOp` returns `.blockedQueueDisabled`)
       WITHOUT wiping `activeQueues`, and re-writing `QueueReady = 1` resumes the EXACT paused
       `ActiveQueueRuntime` (preserving `nextAvail`/`nextUsed`/`inFlight` or Packed cursors!).
    2. Completing `completeQueueReset qIdx` on PCI or MMIO erases `qIdx` (`lookupActiveQueue = none`)
       while preserving `lookupActiveQueue ... j` for EVERY sibling queue `j ≠ qIdx`. -/
@[model_check "bridge.queue.reenable_new_config",
  model_check "bridge.queue.reset_and_state_isolation",
  model_check "mmio.queue.stop_vs_ring_reset", oasis_helper]
theorem bridged_mmio_queueReady_stop_preserves_cursor_vs_ringReset_isolates_siblings
    (pol : QueuePolicy) :
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (q : QueueSlotConfig)
        (aq : ActiveQueueRuntime) (op : BridgedQueueOp),
      cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER →
      op.isRawReset = false →
      isDeviceLive bs.transport.status = true →
      statusHasBit bs.transport.status VIRTIO_STATUS_FEATURES_OK = true →
      bs.transport.queues[bs.transport.queueSelect.toNat]? = some q →
      0 < q.maxSize → q.enabled = true → q.resetting = false →
      lookupActiveQueue bs.activeQueues bs.transport.queueSelect.toNat = some aq →
      aq.vqConfig = q.toVqConfig bs.transport.driverFeatures →
      aq.isPacked = hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_PACKED →
      let (bsStopped, tStop, kStop) := stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .queueReady) 4 0))
      kStop = none ∧
      bsStopped.activeQueues = bs.activeQueues ∧
      stepMmioBridgedQueueOp cfg pol bsStopped bs.transport.queueSelect.toNat op =
        (bsStopped, .blockedQueueDisabled) ∧
      (hasFeatureBit bs.transport.driverFeatures VIRTIO_F_RING_RESET = true →
       q.canEnable bs.transport.driverFeatures cfg.ram = true →
       let (bsResumed, _, _) := stepMmioBridged cfg pol bsStopped (.driver (.writeReg (mmioOffset .queueReady) 4 1))
       lookupActiveQueue bsResumed.activeQueues bs.transport.queueSelect.toNat = some aq) ∧
      tStop = .ok bsStopped.transport) ∧
    (∀ (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) (q : QueueSlotConfig),
      canResetQueueStatus bs.transport.status = true →
      bs.transport.queues[qIdx]? = some q → q.resetting = true →
      let (bsRst, _, _) := stepPciBridged cfg pol bs (.device (.completeQueueReset qIdx))
      lookupActiveQueue bsRst.activeQueues qIdx = none ∧
      ∀ j, j ≠ qIdx → lookupActiveQueue bsRst.activeQueues j = lookupActiveQueue bs.activeQueues j) ∧
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) (q : QueueSlotConfig),
      canResetQueueStatus bs.transport.status = true →
      bs.transport.queues[qIdx]? = some q → q.resetting = true →
      let (bsRst, _, _) := stepMmioBridged cfg pol bs (.device (.completeQueueReset qIdx))
      lookupActiveQueue bsRst.activeQueues qIdx = none ∧
      ∀ j, j ≠ qIdx → lookupActiveQueue bsRst.activeQueues j = lookupActiveQueue bs.activeQueues j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro cfg bs q aq op hDev hNoRaw hLive hFok hq hMax hEn hNRst hLook hCfg hPack
    have hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
    have hLiveParts : statusHasBit bs.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
        statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = false ∧
        statusHasBit bs.transport.status VIRTIO_STATUS_FAILED = false ∧
        statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
      unfold isDeviceLive at hLive
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLive
      exact ⟨hLive.1.1.1, hLive.1.1.2, hLive.1.2, hLive.2⟩
    have hStep0 : stepMmio cfg bs.transport (.driver (.writeReg (mmioOffset .queueReady) 4 0)) =
        .ok { bs.transport with
          queues := updateListAt bs.transport.queues bs.transport.queueSelect.toNat
            (fun slot => { slot with enabled := false }) } := by
      simp [stepMmio, stepMmioWrite, hPh, mmioRegisterABI,
        hq, hNRst, hFok, hLiveParts.2.1, hLiveParts.2.2.1, hLiveParts.2.2.2, Nat.ne_of_gt hMax]
    have hStopEq : stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .queueReady) 4 0)) =
        ({ transport := { bs.transport with
             queues := updateListAt bs.transport.queues bs.transport.queueSelect.toNat
               (fun slot => { slot with enabled := false }) }
           activeQueues := bs.activeQueues },
         .ok { bs.transport with
           queues := updateListAt bs.transport.queues bs.transport.queueSelect.toNat
             (fun slot => { slot with enabled := false }) },
         none) := by
      unfold stepMmioBridged
      rw [hStep0]
      simp [mmioRegisterABI, U32_MOD]
    rw [hStopEq]
    dsimp only
    have hqStopped : (updateListAt bs.transport.queues bs.transport.queueSelect.toNat
        (fun slot => { slot with enabled := false }))[bs.transport.queueSelect.toNat]? =
        some { q with enabled := false } := by
      rw [updateListAt_getElem?_eq, hq]; rfl
    refine ⟨rfl, rfl, ?_, ?_, rfl⟩
    · unfold stepMmioBridgedQueueOp
      simp [hqStopped, canStepBridgedQueue, hNoRaw, hLive]
    · intro hRstFeat hCanEn
      have hMutStopped : ({ q with enabled := false }).canMutateConfig bs.transport.status
          bs.transport.driverFeatures = true := by
        simp [QueueSlotConfig.canMutateConfig, hMax, hNRst, hFok, hLiveParts.2.1, hLiveParts.2.2.1, hLiveParts.2.2.2, hRstFeat]
      have hCanStopped : ({ q with enabled := false }).canEnable bs.transport.driverFeatures cfg.ram = true :=
        hCanEn
      have hStep1 : stepMmio cfg
          { bs.transport with
            queues := updateListAt bs.transport.queues bs.transport.queueSelect.toNat
              (fun slot => { slot with enabled := false }) }
          (.driver (.writeReg (mmioOffset .queueReady) 4 1)) =
          .ok { bs.transport with
            queues := updateListAt
              (updateListAt bs.transport.queues bs.transport.queueSelect.toNat
                (fun slot => { slot with enabled := false }))
              bs.transport.queueSelect.toNat
              (fun slot => { slot with enabled := true, resetting := false }) } := by
        simp [stepMmio, stepMmioWrite, hPh, mmioRegisterABI, hqStopped, hMutStopped, hCanStopped]
      have hqResumed : (updateListAt
          (updateListAt bs.transport.queues bs.transport.queueSelect.toNat
            (fun slot => { slot with enabled := false }))
          bs.transport.queueSelect.toNat
          (fun slot => { slot with enabled := true, resetting := false }))[bs.transport.queueSelect.toNat]? =
          some { q with enabled := true, resetting := false } := by
        rw [updateListAt_getElem?_eq, hqStopped]; rfl
      have hVqEq : ({ q with enabled := true, resetting := false }).toVqConfig bs.transport.driverFeatures =
          q.toVqConfig bs.transport.driverFeatures := rfl
      unfold stepMmioBridged
      rw [hStep1]
      simp [mmioRegisterABI, U32_MOD, hqResumed, hLook,
        hVqEq, hCfg, hPack, lookupActiveQueue_upsert_eq]
  · intro cfg bs qIdx q hCanRst hq hRst
    have hL := lookupPciQueue?_of_queues cfg bs.transport hq
    have hUpd := updatePciQueue_of_queues cfg bs.transport hq (QueueSlotConfig.resetQueueOnly .pci)
    have hStep : stepPci cfg bs.transport (.device (.completeQueueReset qIdx)) =
        .ok { bs.transport with queues := updateListAt bs.transport.queues qIdx (QueueSlotConfig.resetQueueOnly .pci) } := by
      simp [stepPci, hCanRst, hL, hRst, hUpd]
    unfold stepPciBridged
    rw [hStep]
    exact ⟨lookupActiveQueue_erase_eq _ _, fun j hj => lookupActiveQueue_erase_ne _ _ _ hj⟩
  · intro cfg bs qIdx q hCanRst hq hRst
    have hStep : stepMmio cfg bs.transport (.device (.completeQueueReset qIdx)) =
        .ok { bs.transport with queues := updateListAt bs.transport.queues qIdx (QueueSlotConfig.resetQueueOnly .mmio) } := by
      simp [stepMmio, hCanRst, hq, hRst]
    unfold stepMmioBridged
    rw [hStep]
    exact ⟨lookupActiveQueue_erase_eq _ _, fun j hj => lookupActiveQueue_erase_ne _ _ _ hj⟩

/-- **MMIO `QueueReady = 0` Blocks Queue Execution (§4.2.2.1)**: -/
theorem T_mmio_queueReady_zero_blocks_queue_ops
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    {q : QueueSlotConfig} (op : BridgedQueueOp)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hNoRaw : op.isRawReset = false)
    (hLive : isDeviceLive bs.transport.status = true)
    (hFok : statusHasBit bs.transport.status VIRTIO_STATUS_FEATURES_OK = true)
    (hq : bs.transport.queues[bs.transport.queueSelect.toNat]? = some q)
    (hMax : 0 < q.maxSize) (hNRst : q.resetting = false) :
    let bsStopped := (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .queueReady) 4 0))).1
    stepMmioBridgedQueueOp cfg pol bsStopped bs.transport.queueSelect.toNat op =
      (bsStopped, .blockedQueueDisabled) := by
  have hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hLiveParts : statusHasBit bs.transport.status VIRTIO_STATUS_DRIVER_OK = true ∧
      statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = false ∧
      statusHasBit bs.transport.status VIRTIO_STATUS_FAILED = false ∧
      statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
    unfold isDeviceLive at hLive
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLive
    exact ⟨hLive.1.1.1, hLive.1.1.2, hLive.1.2, hLive.2⟩
  have hStep0 : stepMmio cfg bs.transport (.driver (.writeReg (mmioOffset .queueReady) 4 0)) =
      .ok { bs.transport with
        queues := updateListAt bs.transport.queues bs.transport.queueSelect.toNat
          (fun slot => { slot with enabled := false }) } := by
    simp [stepMmio, stepMmioWrite, hPh, mmioRegisterABI,
      hq, hNRst, hFok, hLiveParts.2.1, hLiveParts.2.2.1, hLiveParts.2.2.2, Nat.ne_of_gt hMax]
  have hStopEq : stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .queueReady) 4 0)) =
      ({ transport := { bs.transport with
           queues := updateListAt bs.transport.queues bs.transport.queueSelect.toNat
             (fun slot => { slot with enabled := false }) }
         activeQueues := bs.activeQueues },
       .ok { bs.transport with
         queues := updateListAt bs.transport.queues bs.transport.queueSelect.toNat
           (fun slot => { slot with enabled := false }) },
       none) := by
    unfold stepMmioBridged
    rw [hStep0]
    simp [mmioRegisterABI, U32_MOD]
  rw [hStopEq]
  dsimp only
  have hqStopped : (updateListAt bs.transport.queues bs.transport.queueSelect.toNat
      (fun slot => { slot with enabled := false }))[bs.transport.queueSelect.toNat]? =
      some { q with enabled := false } := by
    rw [updateListAt_getElem?_eq, hq]; rfl
  unfold stepMmioBridgedQueueOp
  simp [hqStopped, canStepBridgedQueue, hNoRaw, hLive]

/-- **PCI Regular Per-Queue Reset Clears Target Queue Runtime (§2.6.1.1.1)**: -/
theorem T_pci_ring_reset_clears_target_queue
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus bs.transport.status = true)
    (hq : bs.transport.queues[qIdx]? = some q) (hRst : q.resetting = true) :
    lookupActiveQueue (stepPciBridged cfg pol bs (.device (.completeQueueReset qIdx))).1.activeQueues qIdx = none :=
  ((bridged_mmio_queueReady_stop_preserves_cursor_vs_ringReset_isolates_siblings pol).2.1
    cfg bs qIdx q hCanRst hq hRst).1

/-- **PCI Regular Per-Queue Reset Preserves Sibling Queue Runtimes (§2.6.1.1.1)**: -/
theorem T_pci_ring_reset_preserves_sibling_queues
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus bs.transport.status = true)
    (hq : bs.transport.queues[qIdx]? = some q) (hRst : q.resetting = true)
    {j : Nat} (hj : j ≠ qIdx) :
    lookupActiveQueue (stepPciBridged cfg pol bs (.device (.completeQueueReset qIdx))).1.activeQueues j =
      lookupActiveQueue bs.activeQueues j :=
  ((bridged_mmio_queueReady_stop_preserves_cursor_vs_ringReset_isolates_siblings pol).2.1
    cfg bs qIdx q hCanRst hq hRst).2 j hj

/-- **MMIO Per-Queue Reset Clears Target Queue Runtime (§2.6.1.1.1)**: -/
theorem T_mmio_ring_reset_clears_target_queue
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus bs.transport.status = true)
    (hq : bs.transport.queues[qIdx]? = some q) (hRst : q.resetting = true) :
    lookupActiveQueue (stepMmioBridged cfg pol bs (.device (.completeQueueReset qIdx))).1.activeQueues qIdx = none :=
  ((bridged_mmio_queueReady_stop_preserves_cursor_vs_ringReset_isolates_siblings pol).2.2
    cfg bs qIdx q hCanRst hq hRst).1

/-- **MMIO Per-Queue Reset Preserves Sibling Queue Runtimes (§2.6.1.1.1)**: -/
theorem T_mmio_ring_reset_preserves_sibling_queues
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus bs.transport.status = true)
    (hq : bs.transport.queues[qIdx]? = some q) (hRst : q.resetting = true)
    {j : Nat} (hj : j ≠ qIdx) :
    lookupActiveQueue (stepMmioBridged cfg pol bs (.device (.completeQueueReset qIdx))).1.activeQueues j =
      lookupActiveQueue bs.activeQueues j :=
  ((bridged_mmio_queueReady_stop_preserves_cursor_vs_ringReset_isolates_siblings pol).2.2
    cfg bs qIdx q hCanRst hq hRst).2 j hj

/-- **Operational Gate, Raw Reset Ban, & Inactive Queue Rejection (§2.6.1, §3.1.1, §3.4, §4.1, §4.2)**:
    1. Raw `.split .resetQueue` and `.packed .resetQueue` are ALWAYS rejected with `.invalidQueueOrMode`.
    2. When `isDeviceLive = false` and NOT an in-flight suspending drain op, any
       non-raw-reset `op` returns `.blockedNotOperational` without mutating state.
    3. When `isDeviceLive = true` and slot `q` has `q.enabled = false ∨ q.resetting = true ∨ q.maxSize = 0`,
       any non-raw-reset `op` returns `.blockedQueueDisabled` without mutating state. -/
@[model_check "bridge.cleanup.device_reset_wipes_live_queues", oasis_helper]
theorem bridged_operational_gate_forbids_rawReset_and_inactive_queue
    (pciCfg : PciDeviceConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (pciBs : PciBridgedState) (mmioBs : MmioBridgedState) :
    (∀ qIdx, stepPciBridgedQueueOp pciCfg pol pciBs qIdx (.split .resetQueue) = (pciBs, .invalidQueueOrMode)) ∧
    (∀ qIdx, stepPciBridgedQueueOp pciCfg pol pciBs qIdx (.packed .resetQueue) = (pciBs, .invalidQueueOrMode)) ∧
    (∀ qIdx, stepMmioBridgedQueueOp mmioCfg pol mmioBs qIdx (.split .resetQueue) = (mmioBs, .invalidQueueOrMode)) ∧
    (∀ qIdx, stepMmioBridgedQueueOp mmioCfg pol mmioBs qIdx (.packed .resetQueue) = (mmioBs, .invalidQueueOrMode)) ∧
    (isDeviceLive pciBs.transport.status = false →
      ∀ qIdx op, op.isRawReset = false →
        (isDeviceSuspendingDrain pciBs.transport.status pciBs.transport.suspendTransition && op.isSuspendDrainOp) = false →
        stepPciBridgedQueueOp pciCfg pol pciBs qIdx op = (pciBs, .blockedNotOperational)) ∧
    (isDeviceLive mmioBs.transport.status = false →
      ∀ qIdx op, op.isRawReset = false →
        (isDeviceSuspendingDrain mmioBs.transport.status mmioBs.transport.suspendTransition && op.isSuspendDrainOp) = false →
        stepMmioBridgedQueueOp mmioCfg pol mmioBs qIdx op = (mmioBs, .blockedNotOperational)) ∧
    (∀ qIdx q op, op.isRawReset = false → isDeviceLive pciBs.transport.status = true →
      lookupPciQueue? pciCfg pciBs.transport qIdx = some q →
      (q.enabled = false ∨ q.resetting = true ∨ q.maxSize = 0) →
      stepPciBridgedQueueOp pciCfg pol pciBs qIdx op = (pciBs, .blockedQueueDisabled)) ∧
    (∀ qIdx q op, op.isRawReset = false → isDeviceLive mmioBs.transport.status = true →
      mmioBs.transport.queues[qIdx]? = some q →
      (q.enabled = false ∨ q.resetting = true ∨ q.maxSize = 0) →
      stepMmioBridgedQueueOp mmioCfg pol mmioBs qIdx op = (mmioBs, .blockedQueueDisabled)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro qIdx; unfold stepPciBridgedQueueOp; cases lookupPciQueue? pciCfg pciBs.transport qIdx <;> simp [canStepBridgedQueue, BridgedQueueOp.isRawReset]
  · intro qIdx; unfold stepPciBridgedQueueOp; cases lookupPciQueue? pciCfg pciBs.transport qIdx <;> simp [canStepBridgedQueue, BridgedQueueOp.isRawReset]
  · intro qIdx; unfold stepMmioBridgedQueueOp; cases mmioBs.transport.queues[qIdx]? <;> simp [canStepBridgedQueue, BridgedQueueOp.isRawReset]
  · intro qIdx; unfold stepMmioBridgedQueueOp; cases mmioBs.transport.queues[qIdx]? <;> simp [canStepBridgedQueue, BridgedQueueOp.isRawReset]
  · intro hNoLive qIdx op hNoRaw hNoDrain
    unfold stepPciBridgedQueueOp
    cases lookupPciQueue? pciCfg pciBs.transport qIdx <;> simp [canStepBridgedQueue, hNoLive, hNoDrain, hNoRaw]
  · intro hNoLive qIdx op hNoRaw hNoDrain
    unfold stepMmioBridgedQueueOp
    cases mmioBs.transport.queues[qIdx]? <;> simp [canStepBridgedQueue, hNoLive, hNoDrain, hNoRaw]
  · intro qIdx q op hNoRaw hLive hq hBad
    unfold stepPciBridgedQueueOp
    rcases hBad with hDis | hRst | hZero
    · simp [hq, canStepBridgedQueue, hNoRaw, hLive, hDis]
    · simp [hq, canStepBridgedQueue, hNoRaw, hLive, hRst]
    · simp [hq, canStepBridgedQueue, hNoRaw, hLive, hZero]
  · intro qIdx q op hNoRaw hLive hq hBad
    unfold stepMmioBridgedQueueOp
    rcases hBad with hDis | hRst | hZero
    · simp [hq, canStepBridgedQueue, hNoRaw, hLive, hDis]
    · simp [hq, canStepBridgedQueue, hNoRaw, hLive, hRst]
    · simp [hq, canStepBridgedQueue, hNoRaw, hLive, hZero]

/-- **PCI Bridged Runtime Blocks Queue Ops Before `DRIVER_OK` (§2.1.2)**: -/
theorem T_pci_bridged_blocks_queue_op_before_driver_ok
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (hNoDok : statusHasBit bs.transport.status VIRTIO_STATUS_DRIVER_OK = false)
    (qIdx : Nat) (op : BridgedQueueOp) (hNoRaw : op.isRawReset = false) :
    stepPciBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedNotOperational) :=
  (bridged_operational_gate_forbids_rawReset_and_inactive_queue cfg
    { offeredFeatures := 0, queueMaxSizes := [], ram := { ranges := [] } } pol bs
    (initMmioBridgedState { offeredFeatures := 0, queueMaxSizes := [], ram := { ranges := [] } })).2.2.2.2.1
    (by simp [isDeviceLive, hNoDok]) qIdx op hNoRaw
    (by simp [isDeviceSuspendingDrain, hNoDok])

/-- **MMIO Bridged Runtime Blocks Queue Ops Before `DRIVER_OK` (§2.1.2)**: -/
theorem T_mmio_bridged_blocks_queue_op_before_driver_ok
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (hNoDok : statusHasBit bs.transport.status VIRTIO_STATUS_DRIVER_OK = false)
    (qIdx : Nat) (op : BridgedQueueOp) (hNoRaw : op.isRawReset = false) :
    stepMmioBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedNotOperational) :=
  (bridged_operational_gate_forbids_rawReset_and_inactive_queue
    { offeredFeatures := 0, queueMaxSizes := [], ram := { ranges := [] } } cfg pol
    (initPciBridgedState { offeredFeatures := 0, queueMaxSizes := [], ram := { ranges := [] } }) bs).2.2.2.2.2.1
    (by simp [isDeviceLive, hNoDok]) qIdx op hNoRaw
    (by simp [isDeviceSuspendingDrain, hNoDok])

/-- **PCI Bridged Runtime Blocks Ops on Disabled, Resetting, or Absent Queues (§2.6.1.1)**: -/
theorem T_pci_bridged_blocks_inactive_slot_op
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig} (op : BridgedQueueOp)
    (hNoRaw : op.isRawReset = false) (hLive : isDeviceLive bs.transport.status = true)
    (hq : lookupPciQueue? cfg bs.transport qIdx = some q)
    (hBad : q.enabled = false ∨ q.resetting = true ∨ q.maxSize = 0) :
    stepPciBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedQueueDisabled) :=
  (bridged_operational_gate_forbids_rawReset_and_inactive_queue cfg
    { offeredFeatures := 0, queueMaxSizes := [], ram := { ranges := [] } } pol bs
    (initMmioBridgedState { offeredFeatures := 0, queueMaxSizes := [], ram := { ranges := [] } })).2.2.2.2.2.2.1
    qIdx q op hNoRaw hLive hq hBad

/-- **MMIO Bridged Runtime Blocks Ops on Disabled, Resetting, or Absent Queues (§2.6.1.1, §4.2.2.1)**: -/
theorem T_mmio_bridged_blocks_inactive_slot_op
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig} (op : BridgedQueueOp)
    (hNoRaw : op.isRawReset = false) (hLive : isDeviceLive bs.transport.status = true)
    (hq : bs.transport.queues[qIdx]? = some q)
    (hBad : q.enabled = false ∨ q.resetting = true ∨ q.maxSize = 0) :
    stepMmioBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedQueueDisabled) :=
  (bridged_operational_gate_forbids_rawReset_and_inactive_queue
    { offeredFeatures := 0, queueMaxSizes := [], ram := { ranges := [] } } cfg pol
    (initPciBridgedState { offeredFeatures := 0, queueMaxSizes := [], ram := { ranges := [] } }) bs).2.2.2.2.2.2.2
    qIdx q op hNoRaw hLive hq hBad

private theorem statusHasBit_or_needsReset (s : BitVec 8) :
    statusHasBit (s ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by
  simp only [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, bv8_or_64_and_64]
  decide

private theorem isDeviceLive_or_needsReset (s : BitVec 8) :
    isDeviceLive (s ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
  simp [isDeviceLive, statusHasBit_or_needsReset]

private theorem isDeviceSuspendingDrain_or_needsReset (s : BitVec 8) (tr : SuspendTransition) :
    isDeviceSuspendingDrain (s ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) tr = false := by
  simp [isDeviceSuspendingDrain, statusHasBit_or_needsReset]

private theorem or_bit1_nonzero (x : BitVec 32) :
    ((x ||| MMIO_INT_CONFIG_CHANGE) &&& MMIO_INT_CONFIG_CHANGE) ≠ 0 := by
  intro h
  have := congrArg (fun v => v.getLsbD 1) h
  simp [MMIO_INT_CONFIG_CHANGE] at this

private theorem stepPciBridgedQueueOp_blocked_not_live
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hNoLive : isDeviceLive bs.transport.status = false)
    (hNoDrain : (isDeviceSuspendingDrain bs.transport.status bs.transport.suspendTransition && op.isSuspendDrainOp) = false)
    (hNoRaw : op.isRawReset = false) :
    stepPciBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedNotOperational) := by
  unfold stepPciBridgedQueueOp
  cases lookupPciQueue? cfg bs.transport qIdx <;> simp [canStepBridgedQueue, hNoLive, hNoDrain, hNoRaw]

private theorem stepMmioBridgedQueueOp_blocked_not_live
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hNoLive : isDeviceLive bs.transport.status = false)
    (hNoDrain : (isDeviceSuspendingDrain bs.transport.status bs.transport.suspendTransition && op.isSuspendDrainOp) = false)
    (hNoRaw : op.isRawReset = false) :
    stepMmioBridgedQueueOp cfg pol bs qIdx op = (bs, .blockedNotOperational) := by
  unfold stepMmioBridgedQueueOp
  cases bs.transport.queues[qIdx]? <;> simp [canStepBridgedQueue, hNoLive, hNoDrain, hNoRaw]

/-- **Phase 1a Split Fault → Transport `DEVICE_NEEDS_RESET` + Config-Change IRQ & Halt (PCI & MMIO)**
    (§2.1.2, §2.7, §3.2.1):
    Whenever an operational Split queue hits a Phase 1a protocol fault (`needsReset = true`),
    BOTH `stepPciBridgedQueueOp` and `stepMmioBridgedQueueOp` latch `VIRTIO_STATUS_DEVICE_NEEDS_RESET`,
    trigger the `DRIVER_OK`-gated configuration-change interrupt, and halt EVERY subsequent
    steady-state queue operation across ALL queues with `.blockedNotOperational`. -/
@[model_check "lifecycle.status.device_operational_and_needs_reset", oasis_helper]
theorem bridged_split_fault_latches_deviceNeedsReset_and_halts
    (pol : QueuePolicy) :
    (∀ (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) (q : QueueSlotConfig)
        (st : SplitDevState) (act : SplitQueueAction),
      lookupPciQueue? cfg bs.transport qIdx = some q →
      canStepBridgedQueue bs.transport.status q (.split act) bs.transport.suspendTransition = true →
      lookupActiveQueue bs.activeQueues qIdx = some (.split st) →
      (stepSplitQueue pol cfg.ram st act).1.needsReset = true →
      let (bs', out) := stepPciBridgedQueueOp cfg pol bs qIdx (.split act)
      statusHasBit bs'.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      (∃ sOut uSent, out = .splitStep sOut uSent true (pciConfigIrqWillDeliver cfg bs.transport)) ∧
      (∀ q2 op2, op2.isRawReset = false →
        stepPciBridgedQueueOp cfg pol bs' q2 op2 = (bs', .blockedNotOperational))) ∧
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) (q : QueueSlotConfig)
        (st : SplitDevState) (act : SplitQueueAction),
      bs.transport.queues[qIdx]? = some q →
      canStepBridgedQueue bs.transport.status q (.split act) bs.transport.suspendTransition = true →
      lookupActiveQueue bs.activeQueues qIdx = some (.split st) →
      (stepSplitQueue pol cfg.ram st act).1.needsReset = true →
      let (bs', out) := stepMmioBridgedQueueOp cfg pol bs qIdx (.split act)
      statusHasBit bs'.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      (bs'.transport.interruptStatus &&& MMIO_INT_CONFIG_CHANGE) ≠ 0 ∧
      (∃ sOut uSent, out = .splitStep sOut uSent true true) ∧
      (∀ q2 op2, op2.isRawReset = false →
        stepMmioBridgedQueueOp cfg pol bs' q2 op2 = (bs', .blockedNotOperational))) := by
  constructor
  · intro cfg bs qIdx q st act hq hGate hLook hFault
    have hDecl := (canStepBridgedQueue_iff _ _ _ _).mp hGate
    generalize hCall : stepPciBridgedQueueOp cfg pol bs qIdx (.split act) = res
    rcases res with ⟨bs', out⟩
    dsimp only
    unfold stepPciBridgedQueueOp at hCall
    simp only [hq, hGate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook] at hCall
    rcases hStep : stepSplitQueue pol cfg.ram st act with ⟨st', sOut⟩
    rw [hStep] at hFault hCall
    dsimp only at hFault hCall
    have hDelivCore : (deliverPciQueueIrq cfg bs.transport qIdx).status = bs.transport.status ∧
        (deliverPciQueueIrq cfg bs.transport qIdx).configMsixVector = bs.transport.configMsixVector := by
      unfold deliverPciQueueIrq
      repeat (first | exact ⟨rfl, rfl⟩ | split)
    cases sOut
    case notified b =>
      cases b
      · simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
          Bool.true_and, ↓reduceIte] at hCall
        cases hCall
        have hSt := (stepPci_deviceSignalNeedsReset_core cfg bs.transport).1
        refine ⟨by rw [hSt]; exact statusHasBit_or_needsReset _, ⟨_, _, rfl⟩, ?_⟩
        intro q2 op2 hnr
        apply stepPciBridgedQueueOp_blocked_not_live
        · dsimp only; rw [hSt]; exact isDeviceLive_or_needsReset _
        · dsimp only; rw [hSt, isDeviceSuspendingDrain_or_needsReset]; rfl
        · exact hnr
      · simp only [hFault, hDelivCore.1, hDelivCore.2, hDecl.not_needs_rst, hDecl.driver_ok,
          pciConfigIrqWillDeliver, Bool.not_false, Bool.and_true, Bool.true_and, ↓reduceIte] at hCall
        cases hCall
        have hSt := (stepPci_deviceSignalNeedsReset_core cfg (deliverPciQueueIrq cfg bs.transport qIdx)).1
        rw [hDelivCore.1] at hSt
        refine ⟨by rw [hSt]; exact statusHasBit_or_needsReset _, ⟨_, _, rfl⟩, ?_⟩
        intro q2 op2 hnr
        apply stepPciBridgedQueueOp_blocked_not_live
        · dsimp only; rw [hSt]; exact isDeviceLive_or_needsReset _
        · dsimp only; rw [hSt, isDeviceSuspendingDrain_or_needsReset]; rfl
        · exact hnr
    all_goals
      simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
        Bool.true_and, ↓reduceIte] at hCall
      cases hCall
      have hSt := (stepPci_deviceSignalNeedsReset_core cfg bs.transport).1
      refine ⟨by rw [hSt]; exact statusHasBit_or_needsReset _, ⟨_, _, rfl⟩, ?_⟩
      intro q2 op2 hnr
      apply stepPciBridgedQueueOp_blocked_not_live
      · dsimp only; rw [hSt]; exact isDeviceLive_or_needsReset _
      · dsimp only; rw [hSt, isDeviceSuspendingDrain_or_needsReset]; rfl
      · exact hnr
  · intro cfg bs qIdx q st act hq hGate hLook hFault
    have hDecl := (canStepBridgedQueue_iff _ _ _ _).mp hGate
    generalize hCall : stepMmioBridgedQueueOp cfg pol bs qIdx (.split act) = res
    rcases res with ⟨bs', out⟩
    dsimp only
    unfold stepMmioBridgedQueueOp at hCall
    simp only [hq, hGate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook] at hCall
    rcases hStep : stepSplitQueue pol cfg.ram st act with ⟨st', sOut⟩
    rw [hStep] at hFault hCall
    dsimp only at hFault hCall
    cases sOut
    case notified b =>
      cases b
      · simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
          ↓reduceIte, stepMmio, MmioStepOutcome.state] at hCall
        cases hCall
        refine ⟨statusHasBit_or_needsReset _, or_bit1_nonzero _, ⟨_, _, rfl⟩, ?_⟩
        intro q2 op2 hnr
        apply stepMmioBridgedQueueOp_blocked_not_live
        · exact isDeviceLive_or_needsReset _
        · dsimp only; rw [isDeviceSuspendingDrain_or_needsReset]; rfl
        · exact hnr
      · simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
          ↓reduceIte, stepMmio, MmioStepOutcome.state] at hCall
        cases hCall
        refine ⟨statusHasBit_or_needsReset _, or_bit1_nonzero _, ⟨_, _, rfl⟩, ?_⟩
        intro q2 op2 hnr
        apply stepMmioBridgedQueueOp_blocked_not_live
        · exact isDeviceLive_or_needsReset _
        · dsimp only; rw [isDeviceSuspendingDrain_or_needsReset]; rfl
        · exact hnr
    all_goals
      simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
        ↓reduceIte, stepMmio, MmioStepOutcome.state] at hCall
      cases hCall
      refine ⟨statusHasBit_or_needsReset _, or_bit1_nonzero _, ⟨_, _, rfl⟩, ?_⟩
      intro q2 op2 hnr
      apply stepMmioBridgedQueueOp_blocked_not_live
      · exact isDeviceLive_or_needsReset _
      · dsimp only; rw [isDeviceSuspendingDrain_or_needsReset]; rfl
      · exact hnr

/-- **PCI Split Queue Fault Sets `DEVICE_NEEDS_RESET` (§2.1.2, SHOULD)**: -/
theorem T_pci_bridged_split_fault_sets_needs_reset
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig} (st : SplitDevState) (act : SplitQueueAction)
    (hq : lookupPciQueue? cfg bs.transport qIdx = some q)
    (hGate : canStepBridgedQueue bs.transport.status q (.split act) bs.transport.suspendTransition = true)
    (hLook : lookupActiveQueue bs.activeQueues qIdx = some (.split st))
    (hFault : (stepSplitQueue pol cfg.ram st act).1.needsReset = true) :
    statusHasBit (stepPciBridgedQueueOp cfg pol bs qIdx (.split act)).1.transport.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true :=
  ((bridged_split_fault_latches_deviceNeedsReset_and_halts pol).1
    cfg bs qIdx q st act hq hGate hLook hFault).1

/-- **MMIO Split Queue Fault Sets `DEVICE_NEEDS_RESET` (§2.1.2, SHOULD)**: -/
theorem T_mmio_bridged_split_fault_sets_needs_reset
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig} (st : SplitDevState) (act : SplitQueueAction)
    (hq : bs.transport.queues[qIdx]? = some q)
    (hGate : canStepBridgedQueue bs.transport.status q (.split act) bs.transport.suspendTransition = true)
    (hLook : lookupActiveQueue bs.activeQueues qIdx = some (.split st))
    (hFault : (stepSplitQueue pol cfg.ram st act).1.needsReset = true) :
    statusHasBit (stepMmioBridgedQueueOp cfg pol bs qIdx (.split act)).1.transport.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true :=
  ((bridged_split_fault_latches_deviceNeedsReset_and_halts pol).2
    cfg bs qIdx q st act hq hGate hLook hFault).1

/-- **MMIO Split Queue Fault Sends Config-Change Notification (§2.1.2)**: -/
theorem T_mmio_bridged_split_fault_sends_config_irq
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig} (st : SplitDevState) (act : SplitQueueAction)
    (hq : bs.transport.queues[qIdx]? = some q)
    (hGate : canStepBridgedQueue bs.transport.status q (.split act) bs.transport.suspendTransition = true)
    (hLook : lookupActiveQueue bs.activeQueues qIdx = some (.split st))
    (hFault : (stepSplitQueue pol cfg.ram st act).1.needsReset = true) :
    ((stepMmioBridgedQueueOp cfg pol bs qIdx (.split act)).1.transport.interruptStatus &&&
      MMIO_INT_CONFIG_CHANGE) ≠ 0 :=
  ((bridged_split_fault_latches_deviceNeedsReset_and_halts pol).2
    cfg bs qIdx q st act hq hGate hLook hFault).2.1

/-- **Phase 1a Packed Fault → Transport `DEVICE_NEEDS_RESET` + Config-Change IRQ & Halt (PCI & MMIO)**
    (§2.1.2, §2.8, §3.2.1):
    Whenever an operational Packed queue hits a Phase 1a protocol fault (`needsReset = true`),
    BOTH `stepPciBridgedQueueOp` and `stepMmioBridgedQueueOp` latch `VIRTIO_STATUS_DEVICE_NEEDS_RESET`,
    trigger the `DRIVER_OK`-gated configuration-change interrupt, and halt EVERY subsequent
    steady-state queue operation across ALL queues with `.blockedNotOperational`. -/
@[oasis_helper] theorem bridged_packed_fault_latches_deviceNeedsReset_and_halts
    (pol : QueuePolicy) :
    (∀ (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) (q : QueueSlotConfig)
        (st : PackedDevState) (act : PackedQueueAction),
      lookupPciQueue? cfg bs.transport qIdx = some q →
      canStepBridgedQueue bs.transport.status q (.packed act) bs.transport.suspendTransition = true →
      lookupActiveQueue bs.activeQueues qIdx = some (.packed st) →
      (stepPackedQueue pol cfg.ram st act).1.needsReset = true →
      let (bs', out) := stepPciBridgedQueueOp cfg pol bs qIdx (.packed act)
      statusHasBit bs'.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      (∃ pOut uSent, out = .packedStep pOut uSent true (pciConfigIrqWillDeliver cfg bs.transport)) ∧
      (∀ q2 op2, op2.isRawReset = false →
        stepPciBridgedQueueOp cfg pol bs' q2 op2 = (bs', .blockedNotOperational))) ∧
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) (q : QueueSlotConfig)
        (st : PackedDevState) (act : PackedQueueAction),
      bs.transport.queues[qIdx]? = some q →
      canStepBridgedQueue bs.transport.status q (.packed act) bs.transport.suspendTransition = true →
      lookupActiveQueue bs.activeQueues qIdx = some (.packed st) →
      (stepPackedQueue pol cfg.ram st act).1.needsReset = true →
      let (bs', out) := stepMmioBridgedQueueOp cfg pol bs qIdx (.packed act)
      statusHasBit bs'.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      (bs'.transport.interruptStatus &&& MMIO_INT_CONFIG_CHANGE) ≠ 0 ∧
      (∃ pOut uSent, out = .packedStep pOut uSent true true) ∧
      (∀ q2 op2, op2.isRawReset = false →
        stepMmioBridgedQueueOp cfg pol bs' q2 op2 = (bs', .blockedNotOperational))) := by
  constructor
  · intro cfg bs qIdx q st act hq hGate hLook hFault
    have hDecl := (canStepBridgedQueue_iff _ _ _ _).mp hGate
    generalize hCall : stepPciBridgedQueueOp cfg pol bs qIdx (.packed act) = res
    rcases res with ⟨bs', out⟩
    dsimp only
    unfold stepPciBridgedQueueOp at hCall
    simp only [hq, hGate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook] at hCall
    rcases hStep : stepPackedQueue pol cfg.ram st act with ⟨st', pOut⟩
    rw [hStep] at hFault hCall
    dsimp only at hFault hCall
    have hDelivCore : (deliverPciQueueIrq cfg bs.transport qIdx).status = bs.transport.status ∧
        (deliverPciQueueIrq cfg bs.transport qIdx).configMsixVector = bs.transport.configMsixVector := by
      unfold deliverPciQueueIrq
      repeat (first | exact ⟨rfl, rfl⟩ | split)
    cases pOut
    case notified b =>
      cases b
      · simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
          Bool.true_and, ↓reduceIte] at hCall
        cases hCall
        have hSt := (stepPci_deviceSignalNeedsReset_core cfg bs.transport).1
        refine ⟨by rw [hSt]; exact statusHasBit_or_needsReset _, ⟨_, _, rfl⟩, ?_⟩
        intro q2 op2 hnr
        apply stepPciBridgedQueueOp_blocked_not_live
        · dsimp only; rw [hSt]; exact isDeviceLive_or_needsReset _
        · dsimp only; rw [hSt, isDeviceSuspendingDrain_or_needsReset]; rfl
        · exact hnr
      · simp only [hFault, hDelivCore.1, hDelivCore.2, hDecl.not_needs_rst, hDecl.driver_ok,
          pciConfigIrqWillDeliver, Bool.not_false, Bool.and_true, Bool.true_and, ↓reduceIte] at hCall
        cases hCall
        have hSt := (stepPci_deviceSignalNeedsReset_core cfg (deliverPciQueueIrq cfg bs.transport qIdx)).1
        rw [hDelivCore.1] at hSt
        refine ⟨by rw [hSt]; exact statusHasBit_or_needsReset _, ⟨_, _, rfl⟩, ?_⟩
        intro q2 op2 hnr
        apply stepPciBridgedQueueOp_blocked_not_live
        · dsimp only; rw [hSt]; exact isDeviceLive_or_needsReset _
        · dsimp only; rw [hSt, isDeviceSuspendingDrain_or_needsReset]; rfl
        · exact hnr
    all_goals
      simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
        Bool.true_and, ↓reduceIte] at hCall
      cases hCall
      have hSt := (stepPci_deviceSignalNeedsReset_core cfg bs.transport).1
      refine ⟨by rw [hSt]; exact statusHasBit_or_needsReset _, ⟨_, _, rfl⟩, ?_⟩
      intro q2 op2 hnr
      apply stepPciBridgedQueueOp_blocked_not_live
      · dsimp only; rw [hSt]; exact isDeviceLive_or_needsReset _
      · dsimp only; rw [hSt, isDeviceSuspendingDrain_or_needsReset]; rfl
      · exact hnr
  · intro cfg bs qIdx q st act hq hGate hLook hFault
    have hDecl := (canStepBridgedQueue_iff _ _ _ _).mp hGate
    generalize hCall : stepMmioBridgedQueueOp cfg pol bs qIdx (.packed act) = res
    rcases res with ⟨bs', out⟩
    dsimp only
    unfold stepMmioBridgedQueueOp at hCall
    simp only [hq, hGate, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLook] at hCall
    rcases hStep : stepPackedQueue pol cfg.ram st act with ⟨st', pOut⟩
    rw [hStep] at hFault hCall
    dsimp only at hFault hCall
    cases pOut
    case notified b =>
      cases b
      · simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
          ↓reduceIte, stepMmio, MmioStepOutcome.state] at hCall
        cases hCall
        refine ⟨statusHasBit_or_needsReset _, or_bit1_nonzero _, ⟨_, _, rfl⟩, ?_⟩
        intro q2 op2 hnr
        apply stepMmioBridgedQueueOp_blocked_not_live
        · exact isDeviceLive_or_needsReset _
        · dsimp only; rw [isDeviceSuspendingDrain_or_needsReset]; rfl
        · exact hnr
      · simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
          ↓reduceIte, stepMmio, MmioStepOutcome.state] at hCall
        cases hCall
        refine ⟨statusHasBit_or_needsReset _, or_bit1_nonzero _, ⟨_, _, rfl⟩, ?_⟩
        intro q2 op2 hnr
        apply stepMmioBridgedQueueOp_blocked_not_live
        · exact isDeviceLive_or_needsReset _
        · dsimp only; rw [isDeviceSuspendingDrain_or_needsReset]; rfl
        · exact hnr
    all_goals
      simp only [hFault, hDecl.not_needs_rst, hDecl.driver_ok, Bool.not_false, Bool.and_true,
        ↓reduceIte, stepMmio, MmioStepOutcome.state] at hCall
      cases hCall
      refine ⟨statusHasBit_or_needsReset _, or_bit1_nonzero _, ⟨_, _, rfl⟩, ?_⟩
      intro q2 op2 hnr
      apply stepMmioBridgedQueueOp_blocked_not_live
      · exact isDeviceLive_or_needsReset _
      · dsimp only; rw [isDeviceSuspendingDrain_or_needsReset]; rfl
      · exact hnr

/-- **PCI Packed Queue Fault Sets `DEVICE_NEEDS_RESET` (§2.1.2, SHOULD)**: -/
theorem T_pci_bridged_packed_fault_sets_needs_reset
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig} (st : PackedDevState) (act : PackedQueueAction)
    (hq : lookupPciQueue? cfg bs.transport qIdx = some q)
    (hGate : canStepBridgedQueue bs.transport.status q (.packed act) bs.transport.suspendTransition = true)
    (hLook : lookupActiveQueue bs.activeQueues qIdx = some (.packed st))
    (hFault : (stepPackedQueue pol cfg.ram st act).1.needsReset = true) :
    statusHasBit (stepPciBridgedQueueOp cfg pol bs qIdx (.packed act)).1.transport.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true :=
  ((bridged_packed_fault_latches_deviceNeedsReset_and_halts pol).1
    cfg bs qIdx q st act hq hGate hLook hFault).1

/-- **MMIO Packed Queue Fault Sets `DEVICE_NEEDS_RESET` (§2.1.2, SHOULD)**: -/
theorem T_mmio_bridged_packed_fault_sets_needs_reset
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig} (st : PackedDevState) (act : PackedQueueAction)
    (hq : bs.transport.queues[qIdx]? = some q)
    (hGate : canStepBridgedQueue bs.transport.status q (.packed act) bs.transport.suspendTransition = true)
    (hLook : lookupActiveQueue bs.activeQueues qIdx = some (.packed st))
    (hFault : (stepPackedQueue pol cfg.ram st act).1.needsReset = true) :
    statusHasBit (stepMmioBridgedQueueOp cfg pol bs qIdx (.packed act)).1.transport.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true :=
  ((bridged_packed_fault_latches_deviceNeedsReset_and_halts pol).2
    cfg bs qIdx q st act hq hGate hLook hFault).1

/-- **MMIO Packed Queue Fault Sends Config-Change Notification (§2.1.2)**: -/
theorem T_mmio_bridged_packed_fault_sends_config_irq
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) {q : QueueSlotConfig} (st : PackedDevState) (act : PackedQueueAction)
    (hq : bs.transport.queues[qIdx]? = some q)
    (hGate : canStepBridgedQueue bs.transport.status q (.packed act) bs.transport.suspendTransition = true)
    (hLook : lookupActiveQueue bs.activeQueues qIdx = some (.packed st))
    (hFault : (stepPackedQueue pol cfg.ram st act).1.needsReset = true) :
    ((stepMmioBridgedQueueOp cfg pol bs qIdx (.packed act)).1.transport.interruptStatus &&&
      MMIO_INT_CONFIG_CHANGE) ≠ 0 :=
  ((bridged_packed_fault_latches_deviceNeedsReset_and_halts pol).2
    cfg bs qIdx q st act hq hGate hLook hFault).2.1

/-- **Wrap-Safe & §2.9 Payload Kick Translation**:
    Without `VIRTIO_F_NOTIFICATION_DATA`, Split falls back to `memAvailIdx` or `st.nextAvail` and
    Packed falls back to `st.usedCursor` (distance `0`), avoiding false wrap-jump faults; with
    `VIRTIO_F_NOTIFICATION_DATA`, both forward the exact §2.9 decoded payload. -/
@[oasis_helper] theorem bridged_notify_kick_wrap_safe_and_payload
    (rawVal : Nat) (sSt : SplitDevState) (pSt : PackedDevState) (shmIdx : BitVec 16) :
    let p := decodeDriverNotify32 (BitVec.ofNat 32 rawVal)
    splitKickActionFromNotify false rawVal sSt none = .kick sSt.nextAvail ∧
    splitKickActionFromNotify false rawVal sSt (some shmIdx) = .kick shmIdx ∧
    splitKickActionFromNotify true rawVal sSt none = .kick ((BitVec.ofNat 32 rawVal).extractLsb' 16 16) ∧
    packedKickActionFromNotify false rawVal pSt = .kick pSt.usedCursor.index pSt.usedCursor.wrapCounter ∧
    packedKickActionFromNotify true rawVal pSt = .kick p.nextOff.toNat p.nextWrap := by
  refine ⟨rfl, rfl, ?_, rfl, rfl⟩
  simp only [splitKickActionFromNotify, decodeDriverNotify32, ↓reduceIte, SplitQueueAction.kick.injEq]
  bv_normalize

/-- **Universally-Quantified PCI MSI-X Vector Mapping & Interrupt Delivery Theorem (§4.1.4.3, §4.1.5.3–4)**:
    For every PCI configuration `cfg`, state `st`, and queue `(qIdx, q)`:
    1. `mapMsixVector` maps `v < min cfg.msixTableSize 0x800` to `v` and any out-of-range vector
       or `VIRTIO_MSI_NO_VECTOR` to `VIRTIO_MSI_NO_VECTOR`.
    2. When MSI-X is disabled (`cfg.msixEnabled = false`), `deliverPciQueueIrq` / `deliverPciConfigIrq`
       latch `PCI_ISR_QUEUE` / `PCI_ISR_CONFIG` and `pciQueueIrqWillDeliver` / `pciConfigIrqWillDeliver` hold.
    3. When MSI-X is enabled and the queue/config vector equals `VIRTIO_MSI_NO_VECTOR`, MSI-X delivery
       is suppressed (`msixDelivered` unchanged, `*WillDeliver = false`).
    4. When MSI-X is enabled and the queue/config vector `v ≠ VIRTIO_MSI_NO_VECTOR`, `deliverPciQueueIrq` /
       `deliverPciConfigIrq` append `[v]` to `msixDelivered` and `*WillDeliver = true`. -/
@[model_check "pci.msix.vector_mapping_and_delivery", oasis_helper]
theorem T_pci_msix_vector_mapping_and_irq_delivery
    (cfg : PciDeviceConfig) (st : PciState) (qIdx : Nat) (q : QueueSlotConfig)
    (hq : lookupPciQueue? cfg st qIdx = some q) :
    (∀ v : BitVec 16, v.toNat < min cfg.msixTableSize 0x800 →
      mapMsixVector cfg v = v) ∧
    (∀ v : BitVec 16, v = VIRTIO_MSI_NO_VECTOR ∨ min cfg.msixTableSize 0x800 ≤ v.toNat →
      mapMsixVector cfg v = VIRTIO_MSI_NO_VECTOR) ∧
    (cfg.msixEnabled = false →
      (deliverPciQueueIrq cfg st qIdx).isrStatus = (st.isrStatus ||| PCI_ISR_QUEUE) ∧
      (deliverPciConfigIrq cfg st).isrStatus = (st.isrStatus ||| PCI_ISR_CONFIG) ∧
      pciQueueIrqWillDeliver cfg q = true ∧
      pciConfigIrqWillDeliver cfg st = true) ∧
    (cfg.msixEnabled = true → q.msixVector = VIRTIO_MSI_NO_VECTOR →
      (deliverPciQueueIrq cfg st qIdx).msixDelivered = st.msixDelivered ∧
      pciQueueIrqWillDeliver cfg q = false) ∧
    (cfg.msixEnabled = true → q.msixVector ≠ VIRTIO_MSI_NO_VECTOR →
      (deliverPciQueueIrq cfg st qIdx).msixDelivered = st.msixDelivered ++ [q.msixVector] ∧
      pciQueueIrqWillDeliver cfg q = true) ∧
    (cfg.msixEnabled = true → st.configMsixVector = VIRTIO_MSI_NO_VECTOR →
      (deliverPciConfigIrq cfg st).msixDelivered = st.msixDelivered ∧
      pciConfigIrqWillDeliver cfg st = false) ∧
    (cfg.msixEnabled = true → st.configMsixVector ≠ VIRTIO_MSI_NO_VECTOR →
      (deliverPciConfigIrq cfg st).msixDelivered = st.msixDelivered ++ [st.configMsixVector] ∧
      pciConfigIrqWillDeliver cfg st = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    have hLt : v.toNat < cfg.msixTableSize ∧ v.toNat < 0x800 := by omega
    simp [mapMsixVector, hLt]
    intro h
    exact h.symm
  · intro v hv
    rcases hv with rfl | hGe
    · simp [mapMsixVector]
    · have hNotBoth : ¬ (v.toNat < cfg.msixTableSize ∧ v.toNat < 0x800) := by omega
      simp [mapMsixVector, hNotBoth]
  · intro hDis
    simp [deliverPciQueueIrq, deliverPciConfigIrq, pciQueueIrqWillDeliver,
      pciConfigIrqWillDeliver, hDis]
  · intro hEn hNo
    simp [deliverPciQueueIrq, pciQueueIrqWillDeliver, hEn, hq, hNo]
  · intro hEn hNe
    have hBne : (q.msixVector != VIRTIO_MSI_NO_VECTOR) = true := bne_iff_ne.mpr hNe
    simp [deliverPciQueueIrq, pciQueueIrqWillDeliver, hEn, hq, hBne]
  · intro hEn hNo
    simp [deliverPciConfigIrq, pciConfigIrqWillDeliver, hEn, hNo]
  · intro hEn hNe
    have hBne : (st.configMsixVector != VIRTIO_MSI_NO_VECTOR) = true := bne_iff_ne.mpr hNe
    simp [deliverPciConfigIrq, pciConfigIrqWillDeliver, hEn, hBne]

/-- **PCI MSI-X Unmapping Returns `VIRTIO_MSI_NO_VECTOR` (§4.1.5.1.2)**: -/
theorem T_pci_msix_unmap_returns_no_vector (cfg : PciDeviceConfig) :
    mapMsixVector cfg VIRTIO_MSI_NO_VECTOR = VIRTIO_MSI_NO_VECTOR := by
  simp [mapMsixVector]

/-- **PCI MSI-X Out-of-Range Vector Reports `VIRTIO_MSI_NO_VECTOR` (§4.1.5.1.2)**: -/
theorem T_pci_msix_out_of_range_returns_no_vector
    (cfg : PciDeviceConfig) {v : BitVec 16}
    (hOor : min cfg.msixTableSize 0x800 ≤ v.toNat) :
    mapMsixVector cfg v = VIRTIO_MSI_NO_VECTOR := by
  have hNotBoth : ¬ (v.toNat < cfg.msixTableSize ∧ v.toNat < 0x800) := by omega
  simp [mapMsixVector, hNotBoth]

/-- **PCI MSI-X Queue Interrupt Suppressed When Vector Is `VIRTIO_MSI_NO_VECTOR` (§4.1.5.3.1)**: -/
theorem T_pci_msix_queue_no_vector_suppresses_irq
    (cfg : PciDeviceConfig) (st : PciState) {qIdx : Nat} {q : QueueSlotConfig}
    (hq : lookupPciQueue? cfg st qIdx = some q)
    (hEn : cfg.msixEnabled = true)
    (hNoVec : q.msixVector = VIRTIO_MSI_NO_VECTOR) :
    (deliverPciQueueIrq cfg st qIdx).msixDelivered = st.msixDelivered :=
  ((T_pci_msix_vector_mapping_and_irq_delivery cfg st qIdx q hq).2.2.2.1 hEn hNoVec).1

/-- **PCI MSI-X Config Interrupt Suppressed When Vector Is `VIRTIO_MSI_NO_VECTOR` (§4.1.5.4.1)**: -/
theorem T_pci_msix_config_no_vector_suppresses_irq
    (cfg : PciDeviceConfig) (st : PciState)
    (hEn : cfg.msixEnabled = true)
    (hNoVec : st.configMsixVector = VIRTIO_MSI_NO_VECTOR) :
    (deliverPciConfigIrq cfg st).msixDelivered = st.msixDelivered := by
  simp [deliverPciConfigIrq, hEn, hNoVec]

/-- **Concrete Witness for PCI Notification Queue Index Resolution & IRQ Delivery Helpers (§2.9, §4.1.5.2–4)**:
    Exercises `resolvePciNotifyQueueIdx` (standard vqId, `VIRTIO_F_NOTIF_CONFIG_DATA` token lookup,
    and out-of-range rejection) and `pciQueueIrqWillDeliver` / `pciConfigIrqWillDeliver`. -/
@[oasis_helper] theorem bridged_pci_notify_and_irq_helpers_spec :
    let q0 : QueueSlotConfig := { maxSize := 16, size := 16, notifConfigData := 0x11, msixVector := 2 }
    let q1 : QueueSlotConfig := { maxSize := 16, size := 16, notifConfigData := 0x42, msixVector := VIRTIO_MSI_NO_VECTOR }
    let qAdm : QueueSlotConfig := { maxSize := 64, size := 16, notifConfigData := 0x77, msixVector := 3 }
    let ram0 : RamLayout := { ranges := [⟨0x100000000, 0x100000⟩] }
    let cfgMsix : PciDeviceConfig :=
      { offeredFeatures := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_ADMIN_VQ,
        queueMaxSizes := [16, 16], adminQueueIndex := 2, adminQueueNum := 1, ram := ram0,
        msixEnabled := true, msixTableSize := 4 }
    let cfgIntx : PciDeviceConfig :=
      { offeredFeatures := featureBit VIRTIO_F_VERSION_1, queueMaxSizes := [16, 16], ram := ram0,
        msixEnabled := false, msixTableSize := 0 }
    let stStd : PciState :=
      { queues := [q0, q1], adminQueues := [qAdm], featuresLocked := true,
        driverFeatures := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_ADMIN_VQ,
        configMsixVector := 0 }
    let stTok : PciState :=
      { queues := [q0, q1], adminQueues := [qAdm], featuresLocked := true,
        driverFeatures := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_NOTIF_CONFIG_DATA ||| featureBit VIRTIO_F_ADMIN_VQ,
        configMsixVector := VIRTIO_MSI_NO_VECTOR }
    let stNotif : PciState :=
      { queues := [q0, q1], adminQueues := [qAdm], featuresLocked := true,
        driverFeatures := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_NOTIFICATION_DATA ||| featureBit VIRTIO_F_ADMIN_VQ,
        configMsixVector := 0 }
    resolvePciNotifyQueueIdx cfgMsix stStd 1 = some 1 ∧
    resolvePciNotifyQueueIdx cfgMsix stStd 2 = some 2 ∧
    resolvePciNotifyQueueIdx cfgMsix stStd 3 = none ∧
    resolvePciNotifyQueueIdx cfgMsix stStd (U16_MOD + 1) = none ∧
    resolvePciNotifyQueueIdx cfgMsix stTok 0x42 = some 1 ∧
    resolvePciNotifyQueueIdx cfgMsix stTok 0x77 = some 2 ∧
    resolvePciNotifyQueueIdx cfgMsix stTok 0x99 = none ∧
    resolvePciNotifyQueueIdx cfgMsix stNotif ((1 <<< 16) ||| 1) = some 1 ∧
    resolvePciNotifyQueueIdx cfgMsix stNotif U32_MOD = none ∧
    pciQueueIrqWillDeliver cfgMsix q0 = true ∧
    pciQueueIrqWillDeliver cfgMsix q1 = false ∧
    pciQueueIrqWillDeliver cfgIntx q1 = true ∧
    pciConfigIrqWillDeliver cfgMsix stStd = true ∧
    pciConfigIrqWillDeliver cfgMsix stTok = false ∧
    pciConfigIrqWillDeliver cfgIntx stTok = true := by
  decide

/-! ## 5. Paired Pure Positive & Minimal Single-Violation Negative Ground Witnesses -/

@[expose] def bridgeWitnessRam : RamLayout :=
  { ranges := [⟨0x100000000, 0x100000⟩] }

@[expose] def bridgeSplitNotifFeatures : Nat :=
  featureBit VIRTIO_F_VERSION_1 |||
  featureBit VIRTIO_F_NOTIFICATION_DATA |||
  featureBit VIRTIO_F_NOTIF_CONFIG_DATA |||
  featureBit VIRTIO_F_RING_RESET

@[expose] def bridgePackedResetFeatures : Nat :=
  featureBit VIRTIO_F_VERSION_1 |||
  featureBit VIRTIO_F_RING_PACKED |||
  featureBit VIRTIO_F_RING_RESET

@[expose] def bridgePciCfgMsix : PciDeviceConfig :=
  { offeredFeatures := bridgeSplitNotifFeatures ||| featureBit VIRTIO_F_RING_PACKED
    queueMaxSizes   := [16, 16]
    ram             := bridgeWitnessRam
    msixEnabled     := true
    msixTableSize   := 4 }

@[expose] def bridgePciCfgIntx : PciDeviceConfig :=
  { offeredFeatures := bridgeSplitNotifFeatures ||| featureBit VIRTIO_F_RING_PACKED
    queueMaxSizes   := [16, 16]
    ram             := bridgeWitnessRam
    msixEnabled     := false
    msixTableSize   := 0 }

@[expose] def bridgeMmioCfg : MmioDeviceConfig :=
  { deviceId        := 2
    vendorId        := 0x554D4551
    offeredFeatures := featureBit VIRTIO_F_VERSION_1 |||
                       featureBit VIRTIO_F_NOTIFICATION_DATA |||
                       featureBit VIRTIO_F_RING_PACKED |||
                       featureBit VIRTIO_F_RING_RESET
    queueMaxSizes   := [16, 16]
    ram             := bridgeWitnessRam }

set_option maxRecDepth 4096 in
/-- Pure positive witness 1 (PCI Split end-to-end + `NOTIFICATION_DATA` + `NOTIF_CONFIG_DATA` +
    MSI-X Used IRQ + `VIRTIO_F_RING_RESET` sibling isolation + `Status = 0` full wipe):
    exercises `initPciBridgedState`, `stepPciBridged`, `stepPciBridgedQueueOp`,
    `stepPciBridgedAction`, `PciBridgedOutcome.state`, and `runPciBridgedTrace`. -/
@[oasis_helper] theorem pos_bridged_pci_split_end_to_end_and_ring_reset :
    let desc0 : SplitDesc := { addr := 0x100020000, len := 64, flags := 0, next := 0 }
    let kickWord := encodeDriverNotify32 { vqId := 0, nextOff := 1, nextWrap := false }
    let acts : List PciBridgedAction :=
      [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
      , .transport (.driver (.writeCommonField .driverFeature (featureWord bridgeSplitNotifFeatures 1).toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat))
      , .transport (.driver (.writeCommonField .configMsixVector 0))
      -- Queue 0 setup & enable
      , .transport (.driver (.writeCommonField .queueSelect 0))
      , .transport (.driver (.writeCommonField .queueSize 8))
      , .transport (.driver (.writeCommonField .queueMsixVector 2))
      , .transport (.driver (.writeCommonField .queueDesc 0x1000))
      , .transport (.driver (.writeCommonHigh .queueDesc 1))
      , .transport (.driver (.writeCommonField .queueDriver 0x2000))
      , .transport (.driver (.writeCommonHigh .queueDriver 1))
      , .transport (.driver (.writeCommonField .queueDevice 0x3000))
      , .transport (.driver (.writeCommonHigh .queueDevice 1))
      , .transport (.driver (.writeCommonField .queueEnable 1))
      -- Queue 1 sibling setup & enable
      , .transport (.driver (.writeCommonField .queueSelect 1))
      , .transport (.driver (.writeCommonField .queueSize 8))
      , .transport (.driver (.writeCommonField .queueDesc 0x5000))
      , .transport (.driver (.writeCommonHigh .queueDesc 1))
      , .transport (.driver (.writeCommonField .queueDriver 0x6000))
      , .transport (.driver (.writeCommonHigh .queueDriver 1))
      , .transport (.driver (.writeCommonField .queueDevice 0x7000))
      , .transport (.driver (.writeCommonHigh .queueDevice 1))
      , .transport (.driver (.writeCommonField .queueEnable 1))
      -- Go live & execute Split doorbell + pop + complete + used-notify IRQ on queue 0
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER_OK.toNat))
      , .transport (.driver (.notifyQueue 4 kickWord.toNat))
      , .queueOp 0 (.split (.popAvail 1 0 [(0, desc0)] []))
      , .queueOp 0 (.split (.completeUsed 0 0))
      , .queueOp 0 (.split (.checkUsedNotify 0 0)) ]
    let bsLive := (runPciBridgedTrace bridgePciCfgMsix QueuePolicy.oasisStrict
      (initPciBridgedState bridgePciCfgMsix) acts).1
    let bsRstInit := (stepPciBridgedAction bridgePciCfgMsix QueuePolicy.oasisStrict bsLive
      (.transport (.driver (.writeCommonField .queueSelect 0)))).state
    let bsRstReq := (stepPciBridgedAction bridgePciCfgMsix QueuePolicy.oasisStrict bsRstInit
      (.transport (.driver (.writeCommonField .queueReset 1)))).state
    let (bsAfterQ0Rst, _, _) := stepPciBridged bridgePciCfgMsix QueuePolicy.oasisStrict bsRstReq
      (.device (.completeQueueReset 0))
    let (bsFullRst, _, _) := stepPciBridged bridgePciCfgMsix QueuePolicy.oasisStrict bsAfterQ0Rst
      (.driver (.writeCommonField .deviceStatus 0))
    bsLive.transport.msixDelivered = [2] ∧
    (lookupActiveQueue bsLive.activeQueues 0).isSome = true ∧
    (lookupActiveQueue bsLive.activeQueues 1).isSome = true ∧
    lookupActiveQueue bsAfterQ0Rst.activeQueues 0 = none ∧
    lookupActiveQueue bsAfterQ0Rst.activeQueues 1 = lookupActiveQueue bsLive.activeQueues 1 ∧
    bsFullRst.activeQueues = [] := by
  decide

set_option maxRecDepth 4096 in
/-- Pure positive witness 2 (PCI Packed non-power-of-two `size = 7` + INT#x Used IRQ):
    exercises `initActiveQueueRuntime` Packed branch, `.notifyQueue` wrap-safe kick,
    `popAvail`/`completeUsed`/`checkUsedNotify`, and INT#x `PCI_ISR_QUEUE` assertion. -/
@[oasis_helper] theorem pos_bridged_pci_packed_end_to_end :
    let pDesc0 : PackedDesc := { addr := 0x100030000#64, len := 32#32, id := 4#16, flags := VIRTQ_DESC_F_AVAIL }
    let acts : List PciBridgedAction :=
      [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
      , .transport (.driver (.writeCommonField .driverFeature (featureWord bridgePackedResetFeatures 1).toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat))
      , .transport (.driver (.writeCommonField .queueSelect 0))
      , .transport (.driver (.writeCommonField .queueSize 7))
      , .transport (.driver (.writeCommonField .queueDesc 0x4000))
      , .transport (.driver (.writeCommonHigh .queueDesc 1))
      , .transport (.driver (.writeCommonField .queueDriver 0x5000))
      , .transport (.driver (.writeCommonHigh .queueDriver 1))
      , .transport (.driver (.writeCommonField .queueDevice 0x6000))
      , .transport (.driver (.writeCommonHigh .queueDevice 1))
      , .transport (.driver (.writeCommonField .queueEnable 1))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER_OK.toNat))
      , .transport (.driver (.notifyQueue 2 0))
      , .queueOp 0 (.packed (.popAvail [(0, pDesc0)] []))
      , .queueOp 0 (.packed (.completeUsed 4 0))
      , .queueOp 0 (.packed (.checkUsedNotify .Enable { index := 0, wrapCounter := true })) ]
    let bs := (runPciBridgedTrace bridgePciCfgIntx QueuePolicy.oasisStrict
      (initPciBridgedState bridgePciCfgIntx) acts).1
    bs.transport.isrStatus = PCI_ISR_QUEUE ∧
    (lookupActiveQueue bs.activeQueues 0).map ActiveQueueRuntime.isPacked = some true ∧
    (lookupActiveQueue bs.activeQueues 0).map ActiveQueueRuntime.needsReset = some false := by
  decide

set_option maxRecDepth 4096 in
/-- Pure positive witness 3 (MMIO Packed execution + `QueueReady = 0` stop preserving cursor +
    `QueueReady = 1` resume with exact advanced cursor + `VIRTIO_F_RING_RESET` sibling isolation):
    exercises `initMmioBridgedState`, `stepMmioBridged`, `stepMmioBridgedQueueOp`,
    `stepMmioBridgedAction`, `MmioBridgedOutcome.state`, and `runMmioBridgedTrace`. -/
@[oasis_helper] theorem pos_bridged_mmio_packed_stop_resume_and_ring_reset :
    let pDesc0 : PackedDesc := { addr := 0x100030000#64, len := 32#32, id := 4#16, flags := VIRTQ_DESC_F_AVAIL }
    let acts : List MmioBridgedAction :=
      [ .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord bridgePackedResetFeatures 1).toNat))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat))
      -- Queue 0 setup & ready
      , .transport (.driver (.writeReg (mmioOffset .queueSel) 4 0))
      , .transport (.driver (.writeReg (mmioOffset .queueSize) 4 7))
      , .transport (.driver (.writeReg (mmioOffset .queueDescLow) 4 0x4000))
      , .transport (.driver (.writeReg (mmioOffset .queueDescHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverLow) 4 0x5000))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceLow) 4 0x6000))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueReady) 4 1))
      -- Queue 1 sibling setup & ready
      , .transport (.driver (.writeReg (mmioOffset .queueSel) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueSize) 4 7))
      , .transport (.driver (.writeReg (mmioOffset .queueDescLow) 4 0x8000))
      , .transport (.driver (.writeReg (mmioOffset .queueDescHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverLow) 4 0x9000))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceLow) 4 0xA000))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueReady) 4 1))
      -- Go live & execute on queue 0
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat))
      , .transport (.driver (.writeReg (mmioOffset .queueNotify) 4 0))
      , .queueOp 0 (.packed (.popAvail [(0, pDesc0)] []))
      , .queueOp 0 (.packed (.completeUsed 4 0))
      , .queueOp 0 (.packed (.checkUsedNotify .Enable { index := 0, wrapCounter := true }))
      , .transport (.driver (.writeReg (mmioOffset .queueSel) 4 0)) ]
    let bsRun := (runMmioBridgedTrace bridgeMmioCfg QueuePolicy.oasisStrict
      (initMmioBridgedState bridgeMmioCfg) acts).1
    let (bsStopped, _, _) := stepMmioBridged bridgeMmioCfg QueuePolicy.oasisStrict bsRun
      (.driver (.writeReg (mmioOffset .queueReady) 4 0))
    let (bsResumed, _, _) := stepMmioBridged bridgeMmioCfg QueuePolicy.oasisStrict bsStopped
      (.driver (.writeReg (mmioOffset .queueReady) 4 1))
    let bsRstReq := (stepMmioBridgedAction bridgeMmioCfg QueuePolicy.oasisStrict bsResumed
      (.transport (.driver (.writeReg (mmioOffset .queueReset) 4 1)))).state
    let (bsAfterRst, _, _) := stepMmioBridged bridgeMmioCfg QueuePolicy.oasisStrict bsRstReq
      (.device (.completeQueueReset 0))
    bsRun.transport.interruptStatus = MMIO_INT_USED_BUFFER ∧
    bsStopped.activeQueues = bsRun.activeQueues ∧
    (stepMmioBridgedQueueOp bridgeMmioCfg QueuePolicy.oasisStrict bsStopped 0
      (.packed (.kick 0 true))).2 = .blockedQueueDisabled ∧
    lookupActiveQueue bsResumed.activeQueues 0 = lookupActiveQueue bsRun.activeQueues 0 ∧
    lookupActiveQueue bsAfterRst.activeQueues 0 = none ∧
    lookupActiveQueue bsAfterRst.activeQueues 1 = lookupActiveQueue bsRun.activeQueues 1 := by
  decide

set_option maxRecDepth 4096 in
/-- Minimal single-violation negative witnesses across PCI & MMIO bridged transitions:
    1. Pre-`DRIVER_OK` queue op blocked (`.blockedNotOperational`)
    2. Raw `.split .resetQueue` and `.packed .resetQueue` rejected (`.invalidQueueOrMode`)
    3. Split/Packed mode mismatch rejected (`.invalidQueueOrMode`)
    4. Resetting queue (`queue_reset = 1`) blocked (`.blockedQueueDisabled`)
    5. Split fault (`availJumpBeyondQueueSize`) on PCI & MMIO latches `DEVICE_NEEDS_RESET` +
       config IRQ and halts subsequent ops with `.blockedNotOperational`
    6. Packed fault (`invalidNotificationPayload`) on PCI & MMIO latches `DEVICE_NEEDS_RESET` +
       config IRQ and halts subsequent ops with `.blockedNotOperational`
    7. Unmapped MSI-X `VIRTIO_MSI_NO_VECTOR` suppresses queue IRQ delivery (`usedIrqDelivered = false`). -/
@[oasis_helper] theorem neg_bridged_single_violations_pci_and_mmio :
    let pciPreActs : List PciBridgedAction :=
      [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
      , .transport (.driver (.writeCommonField .driverFeature (featureWord bridgeSplitNotifFeatures 1).toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat))
      , .transport (.driver (.writeCommonField .queueSelect 0))
      , .transport (.driver (.writeCommonField .queueSize 8))
      , .transport (.driver (.writeCommonField .queueDesc 0x1000))
      , .transport (.driver (.writeCommonHigh .queueDesc 1))
      , .transport (.driver (.writeCommonField .queueDriver 0x2000))
      , .transport (.driver (.writeCommonHigh .queueDriver 1))
      , .transport (.driver (.writeCommonField .queueDevice 0x3000))
      , .transport (.driver (.writeCommonHigh .queueDevice 1))
      , .transport (.driver (.writeCommonField .queueEnable 1)) ]
    let bsPciPre := (runPciBridgedTrace bridgePciCfgMsix QueuePolicy.oasisStrict
      (initPciBridgedState bridgePciCfgMsix) pciPreActs).1
    let bsPciLive := (stepPciBridged bridgePciCfgMsix QueuePolicy.oasisStrict bsPciPre
      (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER_OK.toNat))).1
    let bsPciResetting := (stepPciBridged bridgePciCfgMsix QueuePolicy.oasisStrict bsPciLive
      (.driver (.writeCommonField .queueReset 1))).1
    let desc0 : SplitDesc := { addr := 0x100020000, len := 64, flags := 0, next := 0 }
    let bsPciNoVec1 := (stepPciBridgedQueueOp bridgePciCfgMsix QueuePolicy.oasisStrict bsPciLive 0
      (.split (.popAvail 1 0 [(0, desc0)] []))).1
    let bsPciNoVec2 := (stepPciBridgedQueueOp bridgePciCfgMsix QueuePolicy.oasisStrict bsPciNoVec1 0
      (.split (.completeUsed 0 0))).1
    let (bsPciNoVec3, oNoVec) := stepPciBridgedQueueOp bridgePciCfgMsix QueuePolicy.oasisStrict bsPciNoVec2 0
      (.split (.checkUsedNotify 0 0))
    let (bsPciSplitFault, oPciSplitFault) := stepPciBridgedQueueOp bridgePciCfgIntx QueuePolicy.oasisStrict
      bsPciLive 0 (.split (.kick 99))
    let mmioPackedActs : List MmioBridgedAction :=
      [ .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord bridgePackedResetFeatures 1).toNat))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat))
      , .transport (.driver (.writeReg (mmioOffset .queueSel) 4 0))
      , .transport (.driver (.writeReg (mmioOffset .queueSize) 4 7))
      , .transport (.driver (.writeReg (mmioOffset .queueDescLow) 4 0x4000))
      , .transport (.driver (.writeReg (mmioOffset .queueDescHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverLow) 4 0x5000))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceLow) 4 0x6000))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueReady) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat)) ]
    let bsMmioPacked := (runMmioBridgedTrace bridgeMmioCfg QueuePolicy.oasisStrict
      (initMmioBridgedState bridgeMmioCfg) mmioPackedActs).1
    let (bsMmioPackedFault, oMmioPackedFault) := stepMmioBridgedQueueOp bridgeMmioCfg QueuePolicy.oasisStrict
      bsMmioPacked 0 (.packed (.kick 99 true))
    -- Single-violation assertions
    (stepPciBridgedQueueOp bridgePciCfgMsix QueuePolicy.oasisStrict bsPciPre 0 (.split (.kick 0))).2 =
      .blockedNotOperational ∧
    (stepPciBridgedQueueOp bridgePciCfgMsix QueuePolicy.oasisStrict bsPciLive 0 (.split .resetQueue)).2 =
      .invalidQueueOrMode ∧
    (stepMmioBridgedQueueOp bridgeMmioCfg QueuePolicy.oasisStrict bsMmioPacked 0 (.packed .resetQueue)).2 =
      .invalidQueueOrMode ∧
    (stepPciBridgedQueueOp bridgePciCfgMsix QueuePolicy.oasisStrict bsPciLive 0 (.packed (.kick 0 true))).2 =
      .invalidQueueOrMode ∧
    (stepPciBridgedQueueOp bridgePciCfgMsix QueuePolicy.oasisStrict bsPciResetting 0 (.split (.kick 0))).2 =
      .blockedQueueDisabled ∧
    oNoVec = .splitStep (.notified true) false false false ∧
    bsPciNoVec3.transport.msixDelivered = [] ∧
    oPciSplitFault = .splitStep (.faultTriggered (.availJumpBeyondQueueSize 99 0 8)) false true true ∧
    bsPciSplitFault.transport.isrStatus = PCI_ISR_CONFIG ∧
    (stepPciBridgedQueueOp bridgePciCfgIntx QueuePolicy.oasisStrict bsPciSplitFault 0 (.split (.kick 0))).2 =
      .blockedNotOperational ∧
    oMmioPackedFault = .packedStep (.faultTriggered (.invalidNotificationPayload 99 7)) false true true ∧
    bsMmioPackedFault.transport.interruptStatus = MMIO_INT_CONFIG_CHANGE ∧
    (stepMmioBridgedQueueOp bridgeMmioCfg QueuePolicy.oasisStrict bsMmioPackedFault 0 (.packed (.kick 0 true))).2 =
      .blockedNotOperational := by
  decide

/-! ## 6. OASIS VIRTIO 1.4 Bridged Device Suspend & Drain Theorems and Witnesses (§3.4) -/

/-- §3.4.1 / §3.4.2:
    1. Whenever `SUSPEND = 1`, every non-raw-reset non-drain bridged queue operation (e.g., `popAvail`,
       `kick`, `updateAvailEvent`) is blocked with `.blockedNotOperational` on both PCI and MMIO.
    2. Whenever `isDeviceSuspended = true` (`STATUS_SUSPENDED`) OR `SUSPEND = 1 ∧ suspendTransition = .resuming`,
       EVERY non-raw-reset bridged queue operation (including `completeUsed` and `checkUsedNotify`) is
       blocked with `.blockedNotOperational`.
    3. Completing suspend (`deviceCompleteSuspend true`) while `bridgedSuspendDrainReadyFor` is `false`
       is rejected with `.suspendDrainIncomplete` on both PCI and MMIO without mutating state.
    4. Completing suspend or resume preserves `activeQueues` untouched on both PCI and MMIO. -/
@[model_check "lifecycle.suspend.device_drain_before_suspended",
  model_check "lifecycle.suspend.device_quiescence_and_deferred_config_irq",
  model_check "lifecycle.suspend.driver_quiescence", oasis_helper]
theorem T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues
    (pol : QueuePolicy) :
    (∀ (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) (op : BridgedQueueOp),
      statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true →
      op.isRawReset = false →
      op.isSuspendDrainOp = false →
      (stepPciBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational) ∧
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) (op : BridgedQueueOp),
      statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true →
      op.isRawReset = false →
      op.isSuspendDrainOp = false →
      (stepMmioBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational) ∧
    (∀ (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) (op : BridgedQueueOp),
      isDeviceSuspended bs.transport.status = true →
      op.isRawReset = false →
      (stepPciBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational) ∧
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) (op : BridgedQueueOp),
      isDeviceSuspended bs.transport.status = true →
      op.isRawReset = false →
      (stepMmioBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational) ∧
    (∀ (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) (op : BridgedQueueOp),
      statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true →
      bs.transport.suspendTransition = .resuming →
      op.isRawReset = false →
      (stepPciBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational) ∧
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) (op : BridgedQueueOp),
      statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true →
      bs.transport.suspendTransition = .resuming →
      op.isRawReset = false →
      (stepMmioBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational) ∧
    (∀ (cfg : PciDeviceConfig) (bs : PciBridgedState) (t' : PciState),
      stepPci cfg bs.transport (.device (.completeSuspend true)) = .ok t' →
      bridgedSuspendDrainReadyFor (lookupPciQueue? cfg bs.transport) bs.activeQueues = false →
      stepPciBridged cfg pol bs (.device (.completeSuspend true)) =
        (bs, .rejected (.suspendDrainIncomplete bs.transport.status) bs.transport, none)) ∧
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (t' : MmioState),
      stepMmio cfg bs.transport (.device (.completeSuspend true)) = .ok t' →
      bridgedSuspendDrainReadyFor (fun idx => bs.transport.queues[idx]?) bs.activeQueues = false →
      stepMmioBridged cfg pol bs (.device (.completeSuspend true)) =
        (bs, .rejected (.suspendDrainIncomplete bs.transport.status) bs.transport, none)) ∧
    (∀ (cfg : PciDeviceConfig) (bs : PciBridgedState) (ok : Bool),
      (stepPciBridged cfg pol bs (.device (.completeSuspend ok))).1.activeQueues = bs.activeQueues ∧
      (stepPciBridged cfg pol bs (.device (.completeResume ok))).1.activeQueues = bs.activeQueues) ∧
    (∀ (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (ok : Bool),
      (stepMmioBridged cfg pol bs (.device (.completeSuspend ok))).1.activeQueues = bs.activeQueues ∧
      (stepMmioBridged cfg pol bs (.device (.completeResume ok))).1.activeQueues = bs.activeQueues) := by
  have hSuspNotDrain : ∀ (s : BitVec 8) (tr : SuspendTransition),
      isDeviceSuspended s = true → isDeviceSuspendingDrain s tr = false := by
    intro s tr hS
    unfold isDeviceSuspended at hS
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hS
    simp [isDeviceSuspendingDrain, hS.1.1.2]
  have hSuspNotLive : ∀ (s : BitVec 8), isDeviceSuspended s = true → isDeviceLive s = false := by
    intro s hS
    unfold isDeviceSuspended at hS
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hS
    simp [isDeviceLive, hS.1.1.2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cfg bs qIdx op hSusp hNotRaw hNotDrain
    exact congrArg Prod.snd (stepPciBridgedQueueOp_blocked_not_live cfg pol bs qIdx op
      (T_lifecycle_suspend_blocks_live_and_config_writes hSusp).1
      (by simp [hNotDrain]) hNotRaw)
  · intro cfg bs qIdx op hSusp hNotRaw hNotDrain
    exact congrArg Prod.snd (stepMmioBridgedQueueOp_blocked_not_live cfg pol bs qIdx op
      (T_lifecycle_suspend_blocks_live_and_config_writes hSusp).1
      (by simp [hNotDrain]) hNotRaw)
  · intro cfg bs qIdx op hSusp hNotRaw
    exact congrArg Prod.snd (stepPciBridgedQueueOp_blocked_not_live cfg pol bs qIdx op
      (hSuspNotLive _ hSusp)
      (by simp [hSuspNotDrain _ _ hSusp]) hNotRaw)
  · intro cfg bs qIdx op hSusp hNotRaw
    exact congrArg Prod.snd (stepMmioBridgedQueueOp_blocked_not_live cfg pol bs qIdx op
      (hSuspNotLive _ hSusp)
      (by simp [hSuspNotDrain _ _ hSusp]) hNotRaw)
  · intro cfg bs qIdx op hSusp hRes hNotRaw
    exact congrArg Prod.snd (stepPciBridgedQueueOp_blocked_not_live cfg pol bs qIdx op
      (T_lifecycle_suspend_blocks_live_and_config_writes hSusp).1
      (by simp [isDeviceSuspendingDrain, hRes]) hNotRaw)
  · intro cfg bs qIdx op hSusp hRes hNotRaw
    exact congrArg Prod.snd (stepMmioBridgedQueueOp_blocked_not_live cfg pol bs qIdx op
      (T_lifecycle_suspend_blocks_live_and_config_writes hSusp).1
      (by simp [isDeviceSuspendingDrain, hRes]) hNotRaw)
  · intro cfg bs t' hOk hNotDrained
    unfold stepPciBridged
    rw [hOk]
    simp [hNotDrained]
  · intro cfg bs t' hOk hNotDrained
    unfold stepMmioBridged
    rw [hOk]
    simp [hNotDrained]
  · intro cfg bs ok
    constructor
    · unfold stepPciBridged
      cases stepPci cfg bs.transport (.device (.completeSuspend ok)) with
      | ok _ => dsimp only; split <;> rfl
      | readOk _ _ | featuresRejected _ | rejected _ _ => rfl
    · unfold stepPciBridged; cases stepPci cfg bs.transport _ <;> rfl
  · intro cfg bs ok
    constructor
    · unfold stepMmioBridged
      cases stepMmio cfg bs.transport (.device (.completeSuspend ok)) with
      | ok _ => dsimp only; split <;> rfl
      | readOk _ _ | featuresRejected _ | rejected _ _ => rfl
    · unfold stepMmioBridged; cases stepMmio cfg bs.transport _ <;> rfl

/-- **PCI Bridged `SUSPEND` Blocks Driver Queue Notifications (§3.4.1, MUST NOT)**: -/
theorem T_pci_bridged_suspend_blocks_kick
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hSusp : statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true)
    (hKick : (∃ i, op = .split (.kick i)) ∨ (∃ o w, op = .packed (.kick o w))) :
    (stepPciBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational := by
  rcases hKick with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).1
      cfg bs qIdx _ hSusp rfl rfl

/-- **MMIO Bridged `SUSPEND` Blocks Driver Queue Notifications (§3.4.1, MUST NOT)**: -/
theorem T_mmio_bridged_suspend_blocks_kick
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hSusp : statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true)
    (hKick : (∃ i, op = .split (.kick i)) ∨ (∃ o w, op = .packed (.kick o w))) :
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational := by
  rcases hKick with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).2.1
      cfg bs qIdx _ hSusp rfl rfl

/-- **PCI Bridged `SUSPEND` Stops Consuming New Buffers (§3.4.2, SHOULD)**: -/
theorem T_pci_bridged_suspend_blocks_pop_avail
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hSusp : statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true)
    (hPop : (∃ a h d i, op = .split (.popAvail a h d i)) ∨
      (∃ d i, op = .packed (.popAvail d i))) :
    (stepPciBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational := by
  rcases hPop with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).1
      cfg bs qIdx _ hSusp rfl rfl

/-- **MMIO Bridged `SUSPEND` Stops Consuming New Buffers (§3.4.2, SHOULD)**: -/
theorem T_mmio_bridged_suspend_blocks_pop_avail
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hSusp : statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true)
    (hPop : (∃ a h d i, op = .split (.popAvail a h d i)) ∨
      (∃ d i, op = .packed (.popAvail d i))) :
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational := by
  rcases hPop with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    exact (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).2.1
      cfg bs qIdx _ hSusp rfl rfl

/-- **PCI Suspended Device Blocks All Queue Operations (§3.4.2)**: -/
theorem T_pci_bridged_suspended_blocks_all_ops
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hSusp : isDeviceSuspended bs.transport.status = true)
    (hNoRaw : op.isRawReset = false) :
    (stepPciBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational :=
  (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).2.2.1
    cfg bs qIdx op hSusp hNoRaw

/-- **MMIO Suspended Device Blocks All Queue Operations (§3.4.2)**: -/
theorem T_mmio_bridged_suspended_blocks_all_ops
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hSusp : isDeviceSuspended bs.transport.status = true)
    (hNoRaw : op.isRawReset = false) :
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational :=
  (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).2.2.2.1
    cfg bs qIdx op hSusp hNoRaw

/-- **PCI Resuming Device Blocks All Queue Operations (§3.4.1, §3.4.2)**: -/
theorem T_pci_bridged_resuming_blocks_all_ops
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hSusp : statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true)
    (hRes : bs.transport.suspendTransition = .resuming)
    (hNoRaw : op.isRawReset = false) :
    (stepPciBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational :=
  (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).2.2.2.2.1
    cfg bs qIdx op hSusp hRes hNoRaw

/-- **MMIO Resuming Device Blocks All Queue Operations (§3.4.1, §3.4.2)**: -/
theorem T_mmio_bridged_resuming_blocks_all_ops
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState)
    (qIdx : Nat) (op : BridgedQueueOp)
    (hSusp : statusHasBit bs.transport.status VIRTIO_STATUS_SUSPEND = true)
    (hRes : bs.transport.suspendTransition = .resuming)
    (hNoRaw : op.isRawReset = false) :
    (stepMmioBridgedQueueOp cfg pol bs qIdx op).2 = .blockedNotOperational :=
  (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).2.2.2.2.2.1
    cfg bs qIdx op hSusp hRes hNoRaw

/-- **PCI Suspend Completion Should Drain Runnable Active Queues (§3.4.2, SHOULD)**: -/
theorem T_pci_bridged_suspend_should_drain
    (pol : QueuePolicy) (cfg : PciDeviceConfig) (bs : PciBridgedState) {t' : PciState}
    (hOk : stepPci cfg bs.transport (.device (.completeSuspend true)) = .ok t')
    (hNotDrained : bridgedSuspendDrainReadyFor (lookupPciQueue? cfg bs.transport) bs.activeQueues = false) :
    ∃ err, (stepPciBridged cfg pol bs (.device (.completeSuspend true))).2.1 = .rejected err bs.transport :=
  ⟨.suspendDrainIncomplete bs.transport.status, by
    have h := (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).2.2.2.2.2.2.1
      cfg bs t' hOk hNotDrained
    simp [h]⟩

/-- **MMIO Suspend Completion Should Drain Runnable Active Queues (§3.4.2, SHOULD)**: -/
theorem T_mmio_bridged_suspend_should_drain
    (pol : QueuePolicy) (cfg : MmioDeviceConfig) (bs : MmioBridgedState) {t' : MmioState}
    (hOk : stepMmio cfg bs.transport (.device (.completeSuspend true)) = .ok t')
    (hNotDrained : bridgedSuspendDrainReadyFor (fun idx => bs.transport.queues[idx]?) bs.activeQueues = false) :
    ∃ err, (stepMmioBridged cfg pol bs (.device (.completeSuspend true))).2.1 = .rejected err bs.transport :=
  ⟨.suspendDrainIncomplete bs.transport.status, by
    have h := (T_bridged_suspend_blocks_queue_ops_and_preserves_active_queues pol).2.2.2.2.2.2.2.1
      cfg bs t' hOk hNotDrained
    simp [h]⟩

set_option maxRecDepth 4096 in
/-- Pure positive witness (VIRTIO 1.4 §3.4): PCI Split bridged queue pops a buffer while live,
    transitions to `STATUS_SUSPENDING` with an in-flight buffer, drains the in-flight buffer
    (`completeUsed` + `checkUsedNotify` delivering used IRQ) while in `STATUS_SUSPENDING`,
    satisfies `bridgedSuspendDrainReady`, completes suspend to `STATUS_SUSPENDED`, preserves
    active queue state across suspend/resume, and resumes cleanly (`STATUS_INIT_DRIVER_OK`). -/
@[oasis_helper] theorem pos_bridged_suspend_drain_and_resume :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND
    let cfg : PciDeviceConfig :=
      { bridgePciCfgIntx with offeredFeatures := feats }
    let desc0 : SplitDesc := { addr := 0x100020000, len := 64, flags := 0, next := 0 }
    let initAndPop : List PciBridgedAction :=
      [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
      , .transport (.driver (.writeCommonField .driverFeature (featureWord feats 1).toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat))
      , .transport (.driver (.writeCommonField .queueSelect 0))
      , .transport (.driver (.writeCommonField .queueSize 8))
      , .transport (.driver (.writeCommonField .queueDesc 0x1000))
      , .transport (.driver (.writeCommonHigh .queueDesc 1))
      , .transport (.driver (.writeCommonField .queueDriver 0x2000))
      , .transport (.driver (.writeCommonHigh .queueDriver 1))
      , .transport (.driver (.writeCommonField .queueDevice 0x3000))
      , .transport (.driver (.writeCommonHigh .queueDevice 1))
      , .transport (.driver (.writeCommonField .queueEnable 1))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER_OK.toNat))
      , .queueOp 0 (.split (.popAvail 1 0 [(0, desc0)] [])) ]
    let bsInFlight := (runPciBridgedTrace cfg QueuePolicy.oasisStrict (initPciBridgedState cfg) initAndPop).1
    let bsSuspReq := (stepPciBridged cfg QueuePolicy.oasisStrict bsInFlight
      (.driver (.writeCommonField .deviceStatus STATUS_SUSPENDING.toNat))).1
    let bsDrain1 := (stepPciBridgedQueueOp cfg QueuePolicy.oasisStrict bsSuspReq 0
      (.split (.completeUsed 0 0))).1
    let bsDrained := (stepPciBridgedQueueOp cfg QueuePolicy.oasisStrict bsDrain1 0
      (.split (.checkUsedNotify 0 0))).1
    let bsSuspended := (stepPciBridged cfg QueuePolicy.oasisStrict bsDrained
      (.device (.completeSuspend true))).1
    let bsResReq := (stepPciBridged cfg QueuePolicy.oasisStrict bsSuspended
      (.driver (.writeCommonField .deviceStatus STATUS_SUSPENDING.toNat))).1
    let bsResumed := (stepPciBridged cfg QueuePolicy.oasisStrict bsResReq
      (.device (.completeResume true))).1
    bridgedSuspendDrainReady bsDrained.activeQueues = true ∧
    bsDrained.transport.isrStatus = PCI_ISR_QUEUE ∧
    bsSuspended.transport.status = STATUS_SUSPENDED ∧
    bsSuspended.activeQueues = bsDrained.activeQueues ∧
    bsResumed.transport.status = STATUS_INIT_DRIVER_OK ∧
    bsResumed.activeQueues = bsDrained.activeQueues := by
  decide

set_option maxRecDepth 4096 in
/-- Negative witness (VIRTIO 1.4 §3.4):
    1. Undrained active queues (in-flight or unnotified) fail `bridgedSuspendDrainReady` and
       reject `.deviceCompleteSuspend true` with `.suspendDrainIncomplete` on BOTH PCI and MMIO,
       while `.deviceCompleteSuspend false` still latches `DEVICE_NEEDS_RESET`.
    2. During `STATUS_SUSPENDING`, non-drain ops (`kick`) are blocked with `.blockedNotOperational`.
    3. While `STATUS_SUSPENDED`, BOTH non-drain (`kick`) AND drain (`completeUsed`, `checkUsedNotify`)
       queue ops are blocked with `.blockedNotOperational`. -/
@[oasis_helper] theorem neg_bridged_suspend_blocks_ops_and_undrained_queue :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND
    let pcfg : PciDeviceConfig :=
      { bridgePciCfgIntx with offeredFeatures := feats }
    let mcfg : MmioDeviceConfig :=
      { bridgeMmioCfg with offeredFeatures := feats }
    let desc0 : SplitDesc := { addr := 0x100020000, len := 64, flags := 0, next := 0 }
    let livePciActs : List PciBridgedAction :=
      [ .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeCommonField .driverFeatureSelect 1))
      , .transport (.driver (.writeCommonField .driverFeature (featureWord feats 1).toNat))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat))
      , .transport (.driver (.writeCommonField .queueSelect 0))
      , .transport (.driver (.writeCommonField .queueSize 8))
      , .transport (.driver (.writeCommonField .queueDesc 0x1000))
      , .transport (.driver (.writeCommonHigh .queueDesc 1))
      , .transport (.driver (.writeCommonField .queueDriver 0x2000))
      , .transport (.driver (.writeCommonHigh .queueDriver 1))
      , .transport (.driver (.writeCommonField .queueDevice 0x3000))
      , .transport (.driver (.writeCommonHigh .queueDevice 1))
      , .transport (.driver (.writeCommonField .queueEnable 1))
      , .transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_DRIVER_OK.toNat)) ]
    let bsLive := (runPciBridgedTrace pcfg QueuePolicy.oasisStrict (initPciBridgedState pcfg) livePciActs).1
    let bsInFlight := (stepPciBridgedQueueOp pcfg QueuePolicy.oasisStrict bsLive 0
      (.split (.popAvail 1 0 [(0, desc0)] []))).1
    let bsUnnotified := (stepPciBridgedQueueOp pcfg QueuePolicy.oasisStrict bsInFlight 0
      (.split (.completeUsed 0 0))).1
    let bsInFlightSusp := (stepPciBridged pcfg QueuePolicy.oasisStrict bsInFlight
      (.driver (.writeCommonField .deviceStatus STATUS_SUSPENDING.toNat))).1
    let bsUnnotifiedSusp := (stepPciBridgedQueueOp pcfg QueuePolicy.oasisStrict bsInFlightSusp 0
      (.split (.completeUsed 0 0))).1
    let bsInFlightFail := (stepPciBridged pcfg QueuePolicy.oasisStrict bsInFlightSusp
      (.device (.completeSuspend false))).1
    let bsSuspReq := (stepPciBridged pcfg QueuePolicy.oasisStrict bsLive
      (.driver (.writeCommonField .deviceStatus STATUS_SUSPENDING.toNat))).1
    let bsSuspended := (stepPciBridged pcfg QueuePolicy.oasisStrict bsSuspReq
      (.device (.completeSuspend true))).1
    let liveMmioActs : List MmioBridgedAction :=
      [ .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_ACK.toNat))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER.toNat))
      , .transport (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .driverFeatures) 4 (featureWord feats 1).toNat))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat))
      , .transport (.driver (.writeReg (mmioOffset .queueSel) 4 0))
      , .transport (.driver (.writeReg (mmioOffset .queueSize) 4 8))
      , .transport (.driver (.writeReg (mmioOffset .queueDescLow) 4 0x1000))
      , .transport (.driver (.writeReg (mmioOffset .queueDescHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverLow) 4 0x2000))
      , .transport (.driver (.writeReg (mmioOffset .queueDriverHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceLow) 4 0x3000))
      , .transport (.driver (.writeReg (mmioOffset .queueDeviceHigh) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .queueReady) 4 1))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_DRIVER_OK.toNat))
      , .queueOp 0 (.split (.popAvail 1 0 [(0, desc0)] []))
      , .transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_SUSPENDING.toNat)) ]
    let bsMmioUndrained := (runMmioBridgedTrace mcfg QueuePolicy.oasisStrict
      (initMmioBridgedState mcfg) liveMmioActs).1
    bridgedSuspendDrainReady bsInFlight.activeQueues = false ∧
    bridgedSuspendDrainReady bsUnnotified.activeQueues = false ∧
    (stepPciBridged pcfg QueuePolicy.oasisStrict bsInFlightSusp (.device (.completeSuspend true))).2.1 =
      .rejected (.suspendDrainIncomplete STATUS_SUSPENDING) bsInFlightSusp.transport ∧
    (stepPciBridgedQueueOp pcfg QueuePolicy.oasisStrict bsInFlightSusp 0 (.split (.kick 1))).2 =
      .blockedNotOperational ∧
    (stepPciBridged pcfg QueuePolicy.oasisStrict bsUnnotifiedSusp (.device (.completeSuspend true))).2.1 =
      .rejected (.suspendDrainIncomplete STATUS_SUSPENDING) bsUnnotifiedSusp.transport ∧
    statusHasBit bsInFlightFail.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
    (stepMmioBridged mcfg QueuePolicy.oasisStrict bsMmioUndrained (.device (.completeSuspend true))).2.1 =
      .rejected (.suspendDrainIncomplete STATUS_SUSPENDING) bsMmioUndrained.transport ∧
    (stepPciBridgedQueueOp pcfg QueuePolicy.oasisStrict bsSuspended 0 (.split (.kick 0))).2 =
      .blockedNotOperational ∧
    (stepPciBridgedQueueOp pcfg QueuePolicy.oasisStrict bsSuspended 0 (.split (.completeUsed 0 0))).2 =
      .blockedNotOperational ∧
    (stepPciBridgedQueueOp pcfg QueuePolicy.oasisStrict bsSuspended 0 (.split (.checkUsedNotify 0 0))).2 =
      .blockedNotOperational := by
  decide



/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_pci_bridged_blocks_queue_op_before_driver_ok
attribute [oasis "packed.feature.ring_packed" obligation] T_vq_feature_projection_selects_mode
attribute [oasis "bridge.queue.reenable_new_config" obligation] T_vq_reenable_observes_programmed_config
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_mmio_bridged_blocks_queue_op_before_driver_ok
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_pci_bridged_split_fault_sets_needs_reset
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_mmio_bridged_split_fault_sets_needs_reset
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_mmio_bridged_split_fault_sends_config_irq
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_pci_bridged_packed_fault_sets_needs_reset
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_mmio_bridged_packed_fault_sets_needs_reset
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] T_mmio_bridged_packed_fault_sends_config_irq
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] T_pci_bridged_suspend_blocks_kick
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] T_mmio_bridged_suspend_blocks_kick
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" obligation] T_pci_bridged_suspend_blocks_pop_avail
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" obligation] T_mmio_bridged_suspend_blocks_pop_avail
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] T_pci_bridged_resuming_blocks_all_ops
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] T_mmio_bridged_resuming_blocks_all_ops
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] T_pci_bridged_suspended_blocks_all_ops
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] T_mmio_bridged_suspended_blocks_all_ops
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" obligation] T_pci_bridged_suspend_should_drain
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" obligation] T_mmio_bridged_suspend_should_drain
attribute [oasis "lifecycle.suspend.driver_quiescence" witness] pos_bridged_suspend_drain_and_resume
attribute [oasis "lifecycle.suspend.driver_quiescence" witness] neg_bridged_suspend_blocks_ops_and_undrained_queue
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" witness] pos_bridged_suspend_drain_and_resume
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" witness] neg_bridged_suspend_blocks_ops_and_undrained_queue
attribute [oasis "bridge.queue.reset_and_state_isolation" obligation] T_pci_ring_reset_clears_target_queue
attribute [oasis "bridge.queue.reset_and_state_isolation" obligation] T_pci_ring_reset_preserves_sibling_queues
attribute [oasis "bridge.queue.reset_and_state_isolation" obligation] T_mmio_ring_reset_clears_target_queue
attribute [oasis "bridge.queue.reset_and_state_isolation" obligation] T_mmio_ring_reset_preserves_sibling_queues
attribute [oasis "bridge.queue.reset_and_state_isolation" obligation] T_pci_bridged_blocks_inactive_slot_op
attribute [oasis "bridge.queue.reset_and_state_isolation" obligation] T_mmio_bridged_blocks_inactive_slot_op
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" obligation] T_pci_bridged_reset_wipes_active_queues
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" obligation] T_mmio_bridged_reset_wipes_active_queues
attribute [oasis "pci.msix.vector_mapping_and_delivery" obligation] T_pci_msix_unmap_returns_no_vector
attribute [oasis "pci.msix.vector_mapping_and_delivery" obligation] T_pci_msix_out_of_range_returns_no_vector
attribute [oasis "pci.msix.vector_mapping_and_delivery" obligation] T_pci_msix_queue_no_vector_suppresses_irq
attribute [oasis "pci.msix.vector_mapping_and_delivery" obligation] T_pci_msix_config_no_vector_suppresses_irq
attribute [oasis "pci.msix.vector_mapping_and_delivery" witness] bridged_pci_notify_and_irq_helpers_spec
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" obligation] T_mmio_queueReady_zero_blocks_queue_ops
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" witness] neg_bridged_single_violations_pci_and_mmio
attribute [oasis "lifecycle.features.vq_feature_projection" witness] pos_bridged_pci_packed_end_to_end
attribute [oasis "lifecycle.features.vq_feature_projection" witness] neg_bridged_single_violations_pci_and_mmio
attribute [oasis "bridge.queue.reset_and_state_isolation" witness] pos_bridged_pci_split_end_to_end_and_ring_reset
attribute [oasis "bridge.queue.reset_and_state_isolation" witness] pos_bridged_mmio_packed_stop_resume_and_ring_reset
attribute [oasis "bridge.queue.reset_and_state_isolation" witness] neg_bridged_single_violations_pci_and_mmio
attribute [oasis "bridge.queue.reenable_new_config" witness] pos_bridged_pci_split_end_to_end_and_ring_reset
attribute [oasis "bridge.queue.reenable_new_config" witness] neg_bridged_single_violations_pci_and_mmio
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" witness] pos_bridged_pci_split_end_to_end_and_ring_reset
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" witness] neg_bridged_single_violations_pci_and_mmio
attribute [oasis "pci.isr.status_and_read_to_clear" witness] pos_bridged_pci_packed_end_to_end
attribute [oasis "pci.isr.status_and_read_to_clear" witness] neg_bridged_single_violations_pci_and_mmio
attribute [oasis "pci.msix.vector_mapping_and_delivery" witness] pos_bridged_pci_split_end_to_end_and_ring_reset
attribute [oasis "pci.msix.vector_mapping_and_delivery" witness] neg_bridged_single_violations_pci_and_mmio
attribute [oasis "mmio.queue.stop_vs_ring_reset" witness] pos_bridged_mmio_packed_stop_resume_and_ring_reset
attribute [oasis "mmio.queue.stop_vs_ring_reset" witness] neg_bridged_single_violations_pci_and_mmio
attribute [oasis "mmio.queue.reset_and_reenable" witness] pos_bridged_mmio_packed_stop_resume_and_ring_reset
attribute [oasis "mmio.queue.reset_and_reenable" witness] neg_bridged_single_violations_pci_and_mmio

end LeanVirtio.Transport
