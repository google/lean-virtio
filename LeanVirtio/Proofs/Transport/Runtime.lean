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
# Closed-Loop Transport-to-Virtqueue Bridge Proofs & Witnesses (§2.1.2, §2.4, §2.6.1, §2.7, §2.8, §2.9, §4.1, §4.2)

Proves:
1. Bidirectional `iff` equivalences (`BridgedQueueOp.isRawReset_iff`,
   `ActiveQueueRuntime.needsReset_iff`, `ActiveQueueRuntime.isPacked_iff`,
   `canStepBridgedQueue_iff`), `initActiveQueueRuntime` dispatch, `QueueSlotConfig.resetSlot`
   vs `resetQueueOnly`, association-map sibling-isolation laws, and Phase 1a `.cfg` preservation;
2. Full inductive trace invariants `PciBridgedInv` & `MmioBridgedInv`
   (`initPciBridgedState_inv`, `stepPciBridged_preserves_inv`, `T_pciBridged_trace_preserves_inv`,
    `initMmioBridgedState_inv`, `stepMmioBridged_preserves_inv`, `T_mmioBridged_trace_preserves_inv`);
3. Semantic consequence theorems:
   - Complete device reset wipes ALL `activeQueues` on PCI & MMIO
   - Post-enable active-queue immutability on PCI
   - MMIO `QueueReady = 0` stop/resume cursor preservation vs `VIRTIO_F_RING_RESET` sibling isolation
   - Operational gating forbidding raw `.resetQueue`, non-live states, disabled/resetting slots
   - Phase 1a Split & Packed protocol faults latching `DEVICE_NEEDS_RESET` + config-change IRQ
     and halting all subsequent queue operations on both PCI and MMIO
   - Used-buffer notification IRQ delivery and wrap-safe §2.9 doorbell kick translation;
4. Paired pure positive (`pos_*`) and minimal single-violation negative (`neg_*`) ground witnesses
   exercising every bridged transition across Split and Packed modes.
-/

module

public import LeanVirtio.Proofs.Transport.Pci
import all LeanVirtio.Proofs.Transport.Pci
public import LeanVirtio.Proofs.Transport.Mmio
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Proofs.Transport.Mmio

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

/-- `initActiveQueueRuntime` dispatches to `initSplitDevState` when `!ringPacked` and to
    `initPackedDevState` (with initial wrap counters `true`) when `ringPacked` (§2.7, §2.8.1, §2.8.13). -/
@[model_check "lifecycle.features.vq_feature_projection",
  model_check "packed.feature.ring_packed", oasis_helper]
theorem initActiveQueueRuntime_dispatch (q : QueueSlotConfig) (features : Nat) :
    (initActiveQueueRuntime q features).vqConfig = q.toVqConfig features ∧
    (initActiveQueueRuntime q features).needsReset = false ∧
    (initActiveQueueRuntime q features).isPacked = hasFeatureBit features VIRTIO_F_RING_PACKED ∧
    (hasFeatureBit features VIRTIO_F_RING_PACKED = false →
      initActiveQueueRuntime q features = .split (initSplitDevState (q.toVqConfig features))) ∧
    (hasFeatureBit features VIRTIO_F_RING_PACKED = true →
      initActiveQueueRuntime q features = .packed (initPackedDevState (q.toVqConfig features)) ∧
      (initPackedDevState (q.toVqConfig features)).availCursor = { index := 0, wrapCounter := true } ∧
      (initPackedDevState (q.toVqConfig features)).usedCursor = { index := 0, wrapCounter := true }) := by
  unfold initActiveQueueRuntime
  cases hP : hasFeatureBit features VIRTIO_F_RING_PACKED
  · simp [ActiveQueueRuntime.vqConfig, ActiveQueueRuntime.needsReset, ActiveQueueRuntime.isPacked,
      initSplitDevState]
  · simp [ActiveQueueRuntime.vqConfig, ActiveQueueRuntime.needsReset, ActiveQueueRuntime.isPacked,
      initPackedDevState]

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

private theorem find_filter_ne_key
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx j : Nat) (hj : j ≠ qIdx) :
    (qs.filter (fun p => p.1 != qIdx)).find? (fun p => p.1 == j) =
      qs.find? (fun p => p.1 == j) := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.filter_cons, List.find?_cons]
    by_cases h1 : hd.1 = qIdx
    · subst h1
      have hne : (hd.1 == j) = false := beq_eq_false_iff_ne.mpr hj.symm
      simp [hne, ih]
    · have hb : (hd.1 != qIdx) = true := bne_iff_ne.mpr h1
      simp only [hb, ↓reduceIte, List.find?_cons]
      cases (hd.1 == j)
      · exact ih
      · rfl

private theorem find_filter_self_key
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) :
    (qs.filter (fun p => p.1 != qIdx)).find? (fun p => p.1 == qIdx) = none := by
  rw [List.find?_eq_none]
  intro p hp
  rw [List.mem_filter] at hp
  have hne : p.1 ≠ qIdx := bne_iff_ne.mp hp.2
  have hbf : (p.1 == qIdx) = false := beq_eq_false_iff_ne.mpr hne
  simp [hbf]

@[oasis_helper] theorem lookupActiveQueue_mem
    {qs : List (Nat × ActiveQueueRuntime)} {qIdx : Nat} {aq : ActiveQueueRuntime}
    (h : lookupActiveQueue qs qIdx = some aq) :
    (qIdx, aq) ∈ qs := by
  unfold lookupActiveQueue at h
  cases hf : qs.find? (fun p => p.1 == qIdx) with
  | none => simp [hf] at h
  | some p =>
    simp only [hf, Option.map_some, Option.some.injEq] at h
    have hMem : p ∈ qs := List.mem_of_find?_eq_some hf
    have hKeyB := List.find?_some hf
    have hKey : p.1 = qIdx := beq_iff_eq.mp hKeyB
    cases p with
    | mk k v =>
      dsimp only at hKey h
      subst hKey; subst h
      exact hMem

@[oasis_helper] theorem mem_upsertActiveQueue
    {qs : List (Nat × ActiveQueueRuntime)} {qIdx : Nat} {aq : ActiveQueueRuntime}
    {p : Nat × ActiveQueueRuntime}
    (h : p ∈ upsertActiveQueue qs qIdx aq) :
    p = (qIdx, aq) ∨ (p.1 ≠ qIdx ∧ p ∈ qs) := by
  unfold upsertActiveQueue at h
  simp only [List.mem_cons, List.mem_filter, bne_iff_ne] at h
  rcases h with rfl | ⟨hMem, hNe⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hNe, hMem⟩

@[oasis_helper] theorem mem_eraseActiveQueue
    {qs : List (Nat × ActiveQueueRuntime)} {qIdx : Nat}
    {p : Nat × ActiveQueueRuntime}
    (h : p ∈ eraseActiveQueue qs qIdx) :
    p.1 ≠ qIdx ∧ p ∈ qs := by
  unfold eraseActiveQueue at h
  simp only [List.mem_filter, bne_iff_ne] at h
  exact ⟨h.2, h.1⟩

@[oasis_helper] theorem lookupActiveQueue_upsert_eq
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (aq : ActiveQueueRuntime) :
    lookupActiveQueue (upsertActiveQueue qs qIdx aq) qIdx = some aq := by
  simp [lookupActiveQueue, upsertActiveQueue]

@[oasis_helper] theorem lookupActiveQueue_upsert_ne
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx j : Nat) (aq : ActiveQueueRuntime)
    (hj : j ≠ qIdx) :
    lookupActiveQueue (upsertActiveQueue qs qIdx aq) j = lookupActiveQueue qs j := by
  have hneq : (qIdx == j) = false := beq_eq_false_iff_ne.mpr hj.symm
  unfold lookupActiveQueue upsertActiveQueue
  simp only [List.find?_cons, hneq]
  rw [find_filter_ne_key qs qIdx j hj]

@[oasis_helper] theorem lookupActiveQueue_erase_eq
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) :
    lookupActiveQueue (eraseActiveQueue qs qIdx) qIdx = none := by
  unfold lookupActiveQueue eraseActiveQueue
  rw [find_filter_self_key]
  rfl

@[oasis_helper] theorem lookupActiveQueue_erase_ne
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx j : Nat) (hj : j ≠ qIdx) :
    lookupActiveQueue (eraseActiveQueue qs qIdx) j = lookupActiveQueue qs j := by
  unfold lookupActiveQueue eraseActiveQueue
  rw [find_filter_ne_key qs qIdx j hj]

/-- Exact lookup/upsert/erase laws for `lookupActiveQueue`, `upsertActiveQueue`, and
    `eraseActiveQueue`, guaranteeing sibling-queue state isolation. -/
@[oasis_helper] theorem activeQueue_map_laws
    (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (aq : ActiveQueueRuntime) :
    lookupActiveQueue (upsertActiveQueue qs qIdx aq) qIdx = some aq ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue (upsertActiveQueue qs qIdx aq) j = lookupActiveQueue qs j) ∧
    lookupActiveQueue (eraseActiveQueue qs qIdx) qIdx = none ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue (eraseActiveQueue qs qIdx) j = lookupActiveQueue qs j) :=
  ⟨lookupActiveQueue_upsert_eq qs qIdx aq,
   fun j hj => lookupActiveQueue_upsert_ne qs qIdx j aq hj,
   lookupActiveQueue_erase_eq qs qIdx,
   fun j hj => lookupActiveQueue_erase_ne qs qIdx j hj⟩

/-- Phase 1a `stepSplitQueue` ALWAYS preserves `st.cfg`. -/
@[oasis_helper] theorem stepSplitQueue_preserves_cfg
    (pol : QueuePolicy) (ram : RamLayout) (st : SplitDevState) (act : SplitQueueAction) :
    (stepSplitQueue pol ram st act).1.cfg = st.cfg := by
  unfold stepSplitQueue
  split
  · rfl
  · cases act with
    | resetQueue => rfl
    | kick availIdx =>
      dsimp only
      split <;> rfl
    | popAvail availIdx availHead directDescs indDescs =>
      dsimp only
      repeat (first | rfl | split)
    | completeUsed headIdx bytesWritten =>
      dsimp only
      repeat (first | rfl | split)
    | checkUsedNotify availFlags usedEvent =>
      dsimp only
      repeat (first | rfl | split)
    | updateAvailEvent newUsedFlags newAvailEvent =>
      dsimp only
      repeat (first | rfl | split)

/-- Phase 1a `stepPackedQueue` ALWAYS preserves `st.cfg`. -/
@[oasis_helper] theorem stepPackedQueue_preserves_cfg
    (pol : QueuePolicy) (ram : RamLayout) (st : PackedDevState) (act : PackedQueueAction) :
    (stepPackedQueue pol ram st act).1.cfg = st.cfg := by
  unfold stepPackedQueue
  split
  · rfl
  · cases act with
    | resetQueue => rfl
    | kick notifOff notifWrap =>
      dsimp only
      repeat (first | rfl | split)
    | popAvail directDescs indDescs =>
      dsimp only
      repeat (first | rfl | split)
    | completeUsed bufferId bytesWritten =>
      dsimp only
      repeat (first | rfl | split)
    | checkUsedNotify mode eventOff =>
      dsimp only
      repeat (first | rfl | split)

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

private theorem pciInv_lookup_enabled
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

private theorem stepPci_deviceSignalNeedsReset_core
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
