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
# Closed-Loop Transport-to-Virtqueue Bridged Runtime (§2.1.2, §2.4, §2.6.1, §2.7, §2.8, §2.9, §4.1, §4.2)

Connects activated PCI (`Pci.lean`) and MMIO (`Mmio.lean`) transport virtqueues directly to the
Phase 1a stateful Split (`SplitDevState`, `stepSplitQueue`) and Packed (`PackedDevState`,
`stepPackedQueue`) transition machines via `ActiveQueueRuntime` (`QueueSlot.lean`):
1. Queue activation (`queue_enable = 1` on PCI; `QueueReady = 1` on MMIO) instantiates
   `initActiveQueueRuntime` (or resumes suspended cursors on MMIO after `QueueReady = 0`).
2. Steady-state execution is gated by `canStepBridgedQueue` (`isDeviceLive`, `0 < q.maxSize`,
   `q.enabled`, `!q.resetting`, and `!op.isRawReset`), forbidding raw `.resetQueue` bypasses.
3. Device reset (`Status = 0`) wipes all `activeQueues`; `VIRTIO_F_RING_RESET` completion
   (`completeQueueReset qIdx`) erases only `qIdx`, isolating all sibling queues; MMIO
   `QueueReady = 0` pauses execution without wiping active cursors.
4. Driver notifications (PCI `.notifyQueue` and MMIO `QueueNotify`) route into Phase 1a
   `.kick` using §2.9 payload decoding (`VIRTIO_F_NOTIFICATION_DATA`) or wrap-safe anchors.
5. Used-buffer notifications (`.notified true`) deliver PCI (`deliverPciQueueIrq`) or MMIO
   (`MMIO_INT_USED_BUFFER`) interrupts, and any Phase 1a protocol fault (`needsReset = true`)
   propagates directly to transport `VIRTIO_STATUS_DEVICE_NEEDS_RESET` + `DRIVER_OK`-gated
   config-change IRQ and halts all subsequent queue operations until device reset.
-/

module

public import LeanVirtio.Spec.Transport.Pci
public import LeanVirtio.Spec.Transport.Mmio
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Transport

open LeanVirtio

/-! ## 1. Active Queue Map Helpers -/

/-- Look up the active Phase 1a `ActiveQueueRuntime` for queue index `qIdx`. -/
def lookupActiveQueue (qs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) :
    Option ActiveQueueRuntime :=
  (qs.find? (fun p => p.1 == qIdx)).map Prod.snd

/-- Insert or replace the active Phase 1a `ActiveQueueRuntime` for queue index `qIdx`. -/
def upsertActiveQueue
    (qs : List (Nat × ActiveQueueRuntime))
    (qIdx : Nat)
    (aq : ActiveQueueRuntime) : List (Nat × ActiveQueueRuntime) :=
  (qIdx, aq) :: qs.filter (fun p => p.1 != qIdx)

/-- Remove queue index `qIdx` from the active queue map (used by `VIRTIO_F_RING_RESET`). -/
def eraseActiveQueue
    (qs : List (Nat × ActiveQueueRuntime))
    (qIdx : Nat) : List (Nat × ActiveQueueRuntime) :=
  qs.filter (fun p => p.1 != qIdx)

/-! ## 2. Bridged Queue Operations, Operational Gate & Kick Translation -/

/-- Steady-state Phase 1a virtqueue operation dispatched through the transport bridge (§2.7, §2.8).
    Queue resets MUST go through transport `Status = 0` (§2.4) or `VIRTIO_F_RING_RESET` (§2.6.1),
    never raw `.resetQueue`. -/
inductive BridgedQueueOp where
  | split (act : SplitQueueAction)
  | packed (act : PackedQueueAction)
  deriving DecidableEq, Repr

/-- True iff `op` invokes raw Phase 1a `.resetQueue`, bypassing transport reset / `VIRTIO_F_RING_RESET`. -/
def BridgedQueueOp.isRawReset : BridgedQueueOp → Bool
  | .split .resetQueue  => true
  | .packed .resetQueue => true
  | .split (.kick _) | .split (.popAvail _ _ _ _) | .split (.completeUsed _ _) -- §2.7: steady-state Split ops
  | .split (.checkUsedNotify _ _) | .split (.updateAvailEvent _ _) => false    -- §2.7: steady-state Split ops
  | .packed (.kick _ _) | .packed (.popAvail _ _) | .packed (.completeUsed _ _) -- §2.8: steady-state Packed ops
  | .packed (.checkUsedNotify _ _) => false                                     -- §2.8: steady-state Packed ops

/-- True iff `op` is a device-side drain operation (completing an already in-flight buffer
    or checking/sending used-buffer notifications) permitted during the §3.4.2 `.suspending`
    drain phase before presenting `STATUS_SUSPENDED`.
    New buffer consumption (`.popAvail`), kicks (`.kick`), and `.updateAvailEvent` are NOT
    drain operations and remain strictly forbidden once `SUSPEND = 1` (§3.4.1, §3.4.2). -/
def BridgedQueueOp.isSuspendDrainOp : BridgedQueueOp → Bool
  | .split (.completeUsed _ _)     => true -- §3.4.2: draining already in-flight Split buffer
  | .split (.checkUsedNotify _ _)  => true -- §3.4.2: delivering pending Split used-buffer notification
  | .packed (.completeUsed _ _)    => true -- §3.4.2: draining already in-flight Packed buffer
  | .packed (.checkUsedNotify _ _) => true -- §3.4.2: delivering pending Packed used-buffer notification
  | .split .resetQueue | .split (.kick _) | .split (.popAvail _ _ _ _) | .split (.updateAvailEvent _ _) -- §3.4.1/§3.4.2: non-drain Split ops blocked once SUSPEND=1
  | .packed .resetQueue | .packed (.kick _ _) | .packed (.popAvail _ _) => false                         -- §3.4.1/§3.4.2: non-drain Packed ops blocked once SUSPEND=1

/-- Executable operational gate for dispatching a steady-state `BridgedQueueOp` on slot `q` under
    device `status` and optional `suspendTransition` (§2.1, §2.6.1, §3.1.1, §3.4, §4.1.4.3, §4.2.2.1):
    - Live (`isDeviceLive status`): permits all non-raw-reset queue operations.
    - Suspending drain (`isDeviceSuspendingDrain status suspendTransition`): permits ONLY
      device-side drain operations (`op.isSuspendDrainOp`: `.completeUsed`, `.checkUsedNotify`),
      blocking any new buffer consumption (`.popAvail`, `.kick`, `.updateAvailEvent`).
    - Suspended / resuming / pre-`DRIVER_OK` / `FAILED` / `DEVICE_NEEDS_RESET`: blocks all ops. -/
def canStepBridgedQueue
    (status : BitVec 8)
    (q : QueueSlotConfig)
    (op : BridgedQueueOp)
    (suspendTransition : SuspendTransition := .none) : Bool :=
  (isDeviceLive status ||
    (isDeviceSuspendingDrain status suspendTransition && op.isSuspendDrainOp)) &&
  decide (0 < q.maxSize) &&
  q.enabled &&
  !q.resetting &&
  !op.isRawReset

/-- Independent declarative specification of the bridged queue operational gate (§2.1, §2.6.1, §3.1.1, §3.4):
    expands status bits, §3.4.2 suspending drain permission, slot availability/activation, and
    raw-reset prohibition without delegating to `canStepBridgedQueue`. -/
structure CanStepBridgedQueue
    (status : BitVec 8)
    (q : QueueSlotConfig)
    (op : BridgedQueueOp)
    (suspendTransition : SuspendTransition := .none) : Prop where
  driver_ok     : statusHasBit status VIRTIO_STATUS_DRIVER_OK = true
  not_suspended : statusHasBit status VIRTIO_STATUS_SUSPEND = false ∨
    (suspendTransition = .suspending ∧ op.isSuspendDrainOp = true)
  not_failed    : statusHasBit status VIRTIO_STATUS_FAILED = false
  not_needs_rst : statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false
  slot_present  : 0 < q.maxSize
  slot_enabled  : q.enabled = true
  not_resetting : q.resetting = false
  not_raw_reset : op ≠ .split .resetQueue ∧ op ≠ .packed .resetQueue

/-- §3.4.2: Executable check that an active Split or Packed virtqueue has drained all
    in-flight buffers and delivered all pending used-buffer notifications prior to completing
    Device Suspend (`SUSPEND = 1, DRIVER_OK = 0`). -/
def activeQueueDrained : ActiveQueueRuntime → Bool
  | .split st  => st.inFlight.isEmpty && (st.completedSinceCheck == 0)
  | .packed st => st.inFlight.isEmpty && (st.completedSinceCheck == 0)

/-- §3.4.2: Executable check that every active virtqueue has drained in-flight buffers and
    sent used-buffer notifications before presenting `STATUS_SUSPENDED`. -/
def bridgedSuspendDrainReady (aqs : List (Nat × ActiveQueueRuntime)) : Bool :=
  aqs.all (fun p => activeQueueDrained p.2)

/-- §3.4.2: Independent declarative specification matching `bridgedSuspendDrainReady`. -/
def BridgedSuspendDrainReady (aqs : List (Nat × ActiveQueueRuntime)) : Prop :=
  ∀ p ∈ aqs,
    (∀ st, p.2 = .split st → st.inFlight = [] ∧ st.completedSinceCheck = 0) ∧
    (∀ st, p.2 = .packed st → st.inFlight = [] ∧ st.completedSinceCheck = 0)

/-- §3.4.2: Slot-aware suspend-drain check matching `canStepBridgedQueue` exactly:
    every active virtqueue whose transport slot is currently runnable (`0 < q.maxSize`,
    `q.enabled = true`, `q.resetting = false`) MUST be drained (`inFlight = []` and
    `completedSinceCheck = 0`) before `STATUS_SUSPENDED`. Queues already stopped by MMIO
    `QueueReady = 0` (`!q.enabled`) or `queue_reset = 1` (`q.resetting`) cannot be stepped
    and therefore do not deadlock suspend completion. -/
def bridgedSuspendDrainReadyFor
    (lookupSlot : Nat → Option QueueSlotConfig)
    (aqs : List (Nat × ActiveQueueRuntime)) : Bool :=
  aqs.all fun p =>
    match lookupSlot p.1 with
    | some q =>
      if decide (0 < q.maxSize) && q.enabled && !q.resetting then
        activeQueueDrained p.2
      else
        true
    | none => activeQueueDrained p.2

/-- §3.4.2: Independent declarative specification matching `bridgedSuspendDrainReadyFor`. -/
def BridgedSuspendDrainReadyFor
    (lookupSlot : Nat → Option QueueSlotConfig)
    (aqs : List (Nat × ActiveQueueRuntime)) : Prop :=
  ∀ p ∈ aqs,
    (∀ q, lookupSlot p.1 = some q → 0 < q.maxSize → q.enabled = true → q.resetting = false →
      (∀ st, p.2 = .split st → st.inFlight = [] ∧ st.completedSinceCheck = 0) ∧
      (∀ st, p.2 = .packed st → st.inFlight = [] ∧ st.completedSinceCheck = 0)) ∧
    (lookupSlot p.1 = none →
      (∀ st, p.2 = .split st → st.inFlight = [] ∧ st.completedSinceCheck = 0) ∧
      (∀ st, p.2 = .packed st → st.inFlight = [] ∧ st.completedSinceCheck = 0))

/-- Outcome of stepping a bridged Phase 1a queue operation or notification doorbell kick. -/
inductive BridgeStepOutcome where
  | splitStep
      (out : SplitStepOutcome)
      (usedIrqDelivered : Bool)
      (needsResetLatched : Bool)
      (cfgIrqDelivered : Bool)
  | packedStep
      (out : PackedStepOutcome)
      (usedIrqDelivered : Bool)
      (needsResetLatched : Bool)
      (cfgIrqDelivered : Bool)
  | blockedNotOperational
  | blockedQueueDisabled
  | invalidQueueOrMode
  deriving DecidableEq, Repr

/-- Build a Phase 1a `SplitQueueAction.kick` from a driver notification write (§2.9):
    - With `VIRTIO_F_NOTIFICATION_DATA`: decodes the 16-bit `avail.idx` (`next_off` + `next_wrap`)
      from bits `31:16` of `rawVal`.
    - Without `VIRTIO_F_NOTIFICATION_DATA`: uses guest-RAM `memAvailIdx` when provided, or the
      wrap-safe anchor `st.nextAvail` otherwise (preventing false jump faults after wraparound). -/
def splitKickActionFromNotify
    (notifData : Bool)
    (rawVal : Nat)
    (st : SplitDevState)
    (memAvailIdx : Option (BitVec 16) := none) : SplitQueueAction :=
  if notifData then
    let p := decodeDriverNotify32 (BitVec.ofNat 32 rawVal)
    .kick (BitVec.ofBool p.nextWrap ++ p.nextOff)
  else
    match memAvailIdx with
    | some idx => .kick idx
    | none     => .kick st.nextAvail

/-- Build a Phase 1a `PackedQueueAction.kick` from a driver notification write (§2.9, §2.8.16):
    - With `VIRTIO_F_NOTIFICATION_DATA`: passes `(nextOff, nextWrap)` decoded from bits `31:16`.
    - Without `VIRTIO_F_NOTIFICATION_DATA`: uses the wrap-safe anchor
      `(st.usedCursor.index, st.usedCursor.wrapCounter)` (distance `0`, preventing false wrap faults). -/
def packedKickActionFromNotify
    (notifData : Bool)
    (rawVal : Nat)
    (st : PackedDevState) : PackedQueueAction :=
  if notifData then
    let p := decodeDriverNotify32 (BitVec.ofNat 32 rawVal)
    .kick p.nextOff.toNat p.nextWrap
  else
    .kick st.usedCursor.index st.usedCursor.wrapCounter

/-- Resolve the PCI queue index (regular or active administration virtqueue) targeted by a
    driver notification write `rawVal` (§2.9, §4.1.4.3, §4.1.5.2). -/
def resolvePciNotifyQueueIdx (cfg : PciDeviceConfig) (st : PciState) (rawVal : Nat) : Option Nat :=
  let notifData := hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA
  if (!notifData && rawVal ≥ U16_MOD) || rawVal ≥ U32_MOD then
    none
  else
    let vqId := if notifData then (decodeDriverNotify32 (BitVec.ofNat 32 rawVal)).vqId.toNat else rawVal
    (lookupPciNotifyToken? cfg st vqId).map Prod.fst

/-- True iff `deliverPciQueueIrq` actually delivers an interrupt (INT#x or mapped MSI-X vector ≠ `0xFFFF`, §4.1.5.3.1). -/
def pciQueueIrqWillDeliver (cfg : PciDeviceConfig) (q : QueueSlotConfig) : Bool :=
  !cfg.msixEnabled || (q.msixVector != VIRTIO_MSI_NO_VECTOR)

/-- True iff `deliverPciConfigIrq` actually delivers a config interrupt (INT#x or mapped MSI-X vector ≠ `0xFFFF`, §4.1.5.4.1). -/
def pciConfigIrqWillDeliver (cfg : PciDeviceConfig) (st : PciState) : Bool :=
  !cfg.msixEnabled || (st.configMsixVector != VIRTIO_MSI_NO_VECTOR)

/-- True iff `offset` is an MMIO per-queue layout register (`QueueSize` or `Queue{Desc,Driver,Device}{Low,High}`). -/
def isMmioQueueConfigOffset (offset : Nat) : Bool :=
  offset == mmioOffset .queueSize ||
  offset == mmioOffset .queueDescLow ||
  offset == mmioOffset .queueDescHigh ||
  offset == mmioOffset .queueDriverLow ||
  offset == mmioOffset .queueDriverHigh ||
  offset == mmioOffset .queueDeviceLow ||
  offset == mmioOffset .queueDeviceHigh

/-! ## 3. Bridged PCI Transport + Phase 1a Virtqueue Runtime -/

/-- Coupled VirtIO 1.4 PCI transport state and active Phase 1a virtqueue runtimes (§2.7, §2.8, §4.1). -/
structure PciBridgedState where
  transport    : PciState
  activeQueues : List (Nat × ActiveQueueRuntime) := []
  deriving DecidableEq, Repr, Inhabited

/-- Initial clean post-reset bridged PCI state (`activeQueues = []`). -/
def initPciBridgedState (cfg : PciDeviceConfig) : PciBridgedState :=
  { transport := initPciState cfg, activeQueues := [] }

/-- Execute a Phase 1a `BridgedQueueOp` on queue `qIdx` of `bs : PciBridgedState`:
    - Gated by `canStepBridgedQueue` (`isDeviceLive`, `0 < q.maxSize`, `q.enabled`, `!q.resetting`, `!op.isRawReset`).
    - On `.notified true`, delivers a PCI queue interrupt via `deliverPciQueueIrq`.
    - When Phase 1a latches `needsReset = true`, propagates directly to PCI
      `VIRTIO_STATUS_DEVICE_NEEDS_RESET` + `DRIVER_OK`-gated config-change IRQ and halts further ops. -/
def stepPciBridgedQueueOp
    (cfg : PciDeviceConfig)
    (pol : QueuePolicy)
    (bs : PciBridgedState)
    (qIdx : Nat)
    (op : BridgedQueueOp) : PciBridgedState × BridgeStepOutcome :=
  let statusOk :=
    isDeviceLive bs.transport.status ||
    (isDeviceSuspendingDrain bs.transport.status bs.transport.suspendTransition && op.isSuspendDrainOp)
  match lookupPciQueue? cfg bs.transport qIdx with
  | none =>
    if op.isRawReset then
      (bs, .invalidQueueOrMode)
    else if !statusOk then
      (bs, .blockedNotOperational)
    else
      (bs, .invalidQueueOrMode)
  | some q =>
    if !canStepBridgedQueue bs.transport.status q op bs.transport.suspendTransition then
      if op.isRawReset then
        (bs, .invalidQueueOrMode)
      else if !statusOk then
        (bs, .blockedNotOperational)
      else
        (bs, .blockedQueueDisabled)
    else
      match lookupActiveQueue bs.activeQueues qIdx, op with
      | some (.split st), .split act =>
        let (st', out) := stepSplitQueue pol cfg.ram st act
        let aqs' := upsertActiveQueue bs.activeQueues qIdx (.split st')
        let (t1, usedSent) :=
          match out with
          | .notified true =>
            (deliverPciQueueIrq cfg bs.transport qIdx, pciQueueIrqWillDeliver cfg q)
          | .haltedNeedsReset | .spuriousKick | .popped _ | .completed _ _ -- §2.7.7: non-notifying Split outcomes
          | .notified false | .eventIdxUpdated | .resetDone | .faultTriggered _ => (bs.transport, false) -- §2.1.2: fault latched below
        let doFault := st'.needsReset && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET
        let t2 := if doFault then (stepPci cfg t1 (.device .signalNeedsReset)).state else t1
        let cfgSent := doFault && statusHasBit t1.status VIRTIO_STATUS_DRIVER_OK && pciConfigIrqWillDeliver cfg t1
        ({ transport := t2, activeQueues := aqs' }, .splitStep out usedSent doFault cfgSent)
      | some (.packed st), .packed act =>
        let (st', out) := stepPackedQueue pol cfg.ram st act
        let aqs' := upsertActiveQueue bs.activeQueues qIdx (.packed st')
        let (t1, usedSent) :=
          match out with
          | .notified true =>
            (deliverPciQueueIrq cfg bs.transport qIdx, pciQueueIrqWillDeliver cfg q)
          | .haltedNeedsReset | .spuriousKick | .noAvail | .popped _ | .completed _ _ _ -- §2.8.10: non-notifying Packed outcomes
          | .notified false | .resetDone | .faultTriggered _ => (bs.transport, false) -- §2.1.2: fault latched below
        let doFault := st'.needsReset && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET
        let t2 := if doFault then (stepPci cfg t1 (.device .signalNeedsReset)).state else t1
        let cfgSent := doFault && statusHasBit t1.status VIRTIO_STATUS_DRIVER_OK && pciConfigIrqWillDeliver cfg t1
        ({ transport := t2, activeQueues := aqs' }, .packedStep out usedSent doFault cfgSent)
      | _, _ => -- §2.7/§2.8: missing active runtime or Split/Packed mode mismatch
        (bs, .invalidQueueOrMode)

/-- Step a PCI transport action `act` on `bs : PciBridgedState`:
    - `device_status = 0`: wipes ALL `activeQueues`.
    - `queue_enable = 1`: instantiates `initActiveQueueRuntime` for the selected queue.
    - `completeQueueReset qIdx`: erases ONLY `qIdx`, preserving all sibling queues.
    - `.notifyQueue`: routes accepted doorbell kicks into Phase 1a `.kick`. -/
def stepPciBridged
    (cfg : PciDeviceConfig)
    (pol : QueuePolicy)
    (bs : PciBridgedState)
    (act : PciAction)
    (memAvailIdx : Option (BitVec 16) := none) :
    PciBridgedState × PciStepOutcome × Option BridgeStepOutcome :=
  let tOut := stepPci cfg bs.transport act
  match tOut with
  | .ok t' =>
    match act with
    | .driver (.writeCommon offset width val) =>
      if offset == pciCommonOffset .deviceStatus && width == 1 && val == 0 then
        ({ transport := t', activeQueues := [] }, .ok t', none)
      else if offset == pciCommonOffset .queueEnable && width == 2 && val == 1 then
        let qIdx := bs.transport.queueSelect.toNat
        match lookupPciQueue? cfg t' qIdx with
        | some q =>
          let aq := initActiveQueueRuntime q t'.driverFeatures
          ({ transport := t', activeQueues := upsertActiveQueue bs.activeQueues qIdx aq }, .ok t', none)
        | none =>
          ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
      else
        ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
    | .device (.completeQueueReset qIdx) =>
      ({ transport := t', activeQueues := eraseActiveQueue bs.activeQueues qIdx }, .ok t', none)
    | .driver (.notifyQueue _width rawVal) => -- §4.1.5.2: width already validated by stepPci
      let bsMid : PciBridgedState := { transport := t', activeQueues := bs.activeQueues }
      match resolvePciNotifyQueueIdx cfg t' rawVal with
      | none => (bsMid, .ok t', some .invalidQueueOrMode)
      | some qIdx =>
        let notifData := hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA
        match lookupActiveQueue bsMid.activeQueues qIdx with
        | some (.split st) =>
          let kickAct := splitKickActionFromNotify notifData rawVal st memAvailIdx
          let (bs', bOut) := stepPciBridgedQueueOp cfg pol bsMid qIdx (.split kickAct)
          (bs', .ok t', some bOut)
        | some (.packed st) =>
          let kickAct := packedKickActionFromNotify notifData rawVal st
          let (bs', bOut) := stepPciBridgedQueueOp cfg pol bsMid qIdx (.packed kickAct)
          (bs', .ok t', some bOut)
        | none =>
          (bsMid, .ok t', some .invalidQueueOrMode)
    | .driver (.readCommon _ _) | .driver .readIsr | .driver (.readDeviceConfig _ _) | .driver (.writeDeviceConfig _ _ _) -- §4.1: non-lifecycle actions keep activeQueues
    | .device (.signalUsed _) | .device (.updateConfig _ _) | .device .signalNeedsReset       -- §4.1: interrupt/config/fault actions keep activeQueues
    | .device (.completeResume _) =>                                                     -- §3.4: resume preserves active queue cursors
      ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
    | .device (.completeSuspend succeeded) =>                                            -- §3.4.2: require drain before presenting STATUS_SUSPENDED
      if succeeded && !bridgedSuspendDrainReadyFor (lookupPciQueue? cfg bs.transport) bs.activeQueues then
        (bs, .rejected (.suspendDrainIncomplete bs.transport.status) bs.transport, none)
      else
        ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
  | .readOk _ t' | .featuresRejected t' | .rejected _ t' => -- §4.1: read/rejected outcomes leave activeQueues unchanged
    ({ transport := t', activeQueues := bs.activeQueues }, tOut, none)

/-- Unified action on a bridged PCI device (transport action or steady-state Phase 1a queue op). -/
inductive PciBridgedAction where
  | transport (act : PciAction) (memAvailIdx : Option (BitVec 16) := none)
  | queueOp (qIdx : Nat) (op : BridgedQueueOp)
  deriving DecidableEq, Repr

/-- Unified outcome of a single bridged PCI action (`stepPciBridgedAction`). -/
inductive PciBridgedOutcome where
  | transportStep (tOut : PciStepOutcome) (kickOut : Option BridgeStepOutcome) (st : PciBridgedState)
  | queueStep (qOut : BridgeStepOutcome) (st : PciBridgedState)
  deriving DecidableEq, Repr

/-- Extract the post-step `PciBridgedState` from any `PciBridgedOutcome`. -/
def PciBridgedOutcome.state : PciBridgedOutcome → PciBridgedState
  | .transportStep _ _ st => st -- §4.1: ignore outcomes, project state
  | .queueStep _ st       => st -- §2.7/§2.8: ignore outcome, project state

/-- Execute one unified `PciBridgedAction` on `bs`. -/
def stepPciBridgedAction
    (cfg : PciDeviceConfig)
    (pol : QueuePolicy)
    (bs : PciBridgedState) : PciBridgedAction → PciBridgedOutcome
  | .transport act memAvailIdx =>
    let (bs', tOut, kOut) := stepPciBridged cfg pol bs act memAvailIdx
    .transportStep tOut kOut bs'
  | .queueOp qIdx op =>
    let (bs', qOut) := stepPciBridgedQueueOp cfg pol bs qIdx op
    .queueStep qOut bs'

/-- Execute a trace of unified `PciBridgedAction`s starting from `bs`. -/
def runPciBridgedTrace
    (cfg : PciDeviceConfig)
    (pol : QueuePolicy)
    (bs : PciBridgedState)
    (acts : List PciBridgedAction) : PciBridgedState × List PciBridgedOutcome :=
  acts.foldl (fun (cur, acc) act =>
    let out := stepPciBridgedAction cfg pol cur act
    (out.state, acc ++ [out])) (bs, [])

/-! ## 4. Bridged MMIO Transport + Phase 1a Virtqueue Runtime -/

/-- Coupled VirtIO 1.4 MMIO transport state and active Phase 1a virtqueue runtimes (§2.7, §2.8, §4.2). -/
structure MmioBridgedState where
  transport    : MmioState
  activeQueues : List (Nat × ActiveQueueRuntime) := []
  deriving DecidableEq, Repr, Inhabited

/-- Initial clean post-reset bridged MMIO state (`activeQueues = []`). -/
def initMmioBridgedState (cfg : MmioDeviceConfig) : MmioBridgedState :=
  { transport := initMmioState cfg, activeQueues := [] }

/-- Execute a Phase 1a `BridgedQueueOp` on queue `qIdx` of `bs : MmioBridgedState`:
    - Gated by `canStepBridgedQueue` (`isDeviceLive`, `0 < q.maxSize`, `q.enabled` (`QueueReady = 1`),
      `!q.resetting`, and `!op.isRawReset`).
    - On `.notified true`, sets `MMIO_INT_USED_BUFFER` on `interruptStatus`.
    - When Phase 1a latches `needsReset = true`, propagates directly to MMIO
      `VIRTIO_STATUS_DEVICE_NEEDS_RESET` + `DRIVER_OK`-gated `MMIO_INT_CONFIG_CHANGE` and halts
      further ops. -/
def stepMmioBridgedQueueOp
    (cfg : MmioDeviceConfig)
    (pol : QueuePolicy)
    (bs : MmioBridgedState)
    (qIdx : Nat)
    (op : BridgedQueueOp) : MmioBridgedState × BridgeStepOutcome :=
  let statusOk :=
    isDeviceLive bs.transport.status ||
    (isDeviceSuspendingDrain bs.transport.status bs.transport.suspendTransition && op.isSuspendDrainOp)
  match bs.transport.queues[qIdx]? with
  | none =>
    if op.isRawReset then
      (bs, .invalidQueueOrMode)
    else if !statusOk then
      (bs, .blockedNotOperational)
    else
      (bs, .invalidQueueOrMode)
  | some q =>
    if !canStepBridgedQueue bs.transport.status q op bs.transport.suspendTransition then
      if op.isRawReset then
        (bs, .invalidQueueOrMode)
      else if !statusOk then
        (bs, .blockedNotOperational)
      else
        (bs, .blockedQueueDisabled)
    else
      match lookupActiveQueue bs.activeQueues qIdx, op with
      | some (.split st), .split act =>
        let (st', out) := stepSplitQueue pol cfg.ram st act
        let aqs' := upsertActiveQueue bs.activeQueues qIdx (.split st')
        let (t1, usedSent) :=
          match out with
          | .notified true =>
            ({ bs.transport with interruptStatus := bs.transport.interruptStatus ||| MMIO_INT_USED_BUFFER }, true)
          | .haltedNeedsReset | .spuriousKick | .popped _ | .completed _ _ -- §2.7.7: non-notifying Split outcomes
          | .notified false | .eventIdxUpdated | .resetDone | .faultTriggered _ => (bs.transport, false) -- §2.1.2: fault latched below
        let doFault := st'.needsReset && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET
        let t2 := if doFault then (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1
        let cfgSent := doFault && statusHasBit t1.status VIRTIO_STATUS_DRIVER_OK
        ({ transport := t2, activeQueues := aqs' }, .splitStep out usedSent doFault cfgSent)
      | some (.packed st), .packed act =>
        let (st', out) := stepPackedQueue pol cfg.ram st act
        let aqs' := upsertActiveQueue bs.activeQueues qIdx (.packed st')
        let (t1, usedSent) :=
          match out with
          | .notified true =>
            ({ bs.transport with interruptStatus := bs.transport.interruptStatus ||| MMIO_INT_USED_BUFFER }, true)
          | .haltedNeedsReset | .spuriousKick | .noAvail | .popped _ | .completed _ _ _ -- §2.8.10: non-notifying Packed outcomes
          | .notified false | .resetDone | .faultTriggered _ => (bs.transport, false) -- §2.1.2: fault latched below
        let doFault := st'.needsReset && !statusHasBit t1.status VIRTIO_STATUS_DEVICE_NEEDS_RESET
        let t2 := if doFault then (stepMmio cfg t1 (.device .signalNeedsReset)).state else t1
        let cfgSent := doFault && statusHasBit t1.status VIRTIO_STATUS_DRIVER_OK
        ({ transport := t2, activeQueues := aqs' }, .packedStep out usedSent doFault cfgSent)
      | _, _ => -- §2.7/§2.8: missing active runtime or Split/Packed mode mismatch
        (bs, .invalidQueueOrMode)

/-- Step an MMIO transport action `act` on `bs : MmioBridgedState`:
    - `Status = 0`: wipes ALL `activeQueues`.
    - `QueueReady = 1`: preserves existing `ActiveQueueRuntime` cursor if previously paused by
      `QueueReady = 0` with unchanged `VqConfig`/mode, and instantiates fresh
      `initActiveQueueRuntime` otherwise.
    - `QueueReady = 0`: stops execution WITHOUT wiping active cursors.
    - Mutating a stopped queue's size/ring GPA invalidates that queue's paused entry.
    - `completeQueueReset qIdx`: erases ONLY `qIdx`, preserving all sibling queues.
    - `QueueNotify`: routes accepted kicks into Phase 1a `.kick`. -/
def stepMmioBridged
    (cfg : MmioDeviceConfig)
    (pol : QueuePolicy)
    (bs : MmioBridgedState)
    (act : MmioAction)
    (memAvailIdx : Option (BitVec 16) := none) :
    MmioBridgedState × MmioStepOutcome × Option BridgeStepOutcome :=
  let tOut := stepMmio cfg bs.transport act
  match tOut with
  | .ok t' =>
    match act with
    | .driver (.writeReg offset width val) =>
      let word := val % U32_MOD
      if offset == mmioOffset .status && width == 4 && word == 0 then
        ({ transport := t', activeQueues := [] }, .ok t', none)
      else if offset == mmioOffset .queueReady && width == 4 && word == 1 then
        let qIdx := bs.transport.queueSelect.toNat
        match t'.queues[qIdx]? with
        | some q =>
          let aq :=
            match lookupActiveQueue bs.activeQueues qIdx with
            | some existing =>
              if existing.vqConfig == q.toVqConfig t'.driverFeatures &&
                 existing.isPacked == hasFeatureBit t'.driverFeatures VIRTIO_F_RING_PACKED then
                existing
              else
                initActiveQueueRuntime q t'.driverFeatures
            | none =>
              initActiveQueueRuntime q t'.driverFeatures
          ({ transport := t', activeQueues := upsertActiveQueue bs.activeQueues qIdx aq }, .ok t', none)
        | none =>
          ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
      else if offset == mmioOffset .queueReady && width == 4 && word == 0 then
        -- §4.2.2.2: QueueReady = 0 pauses execution without wiping active cursors
        ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
      else if isMmioQueueConfigOffset offset && width == 4 then
        ({ transport := t', activeQueues := eraseActiveQueue bs.activeQueues bs.transport.queueSelect.toNat }, .ok t', none)
      else if offset == mmioOffset .queueNotify && width == 4 then
        let notifData := hasFeatureBit t'.driverFeatures VIRTIO_F_NOTIFICATION_DATA
        let qIdx := if notifData then (decodeDriverNotify32 (BitVec.ofNat 32 word)).vqId.toNat else word
        let bsMid : MmioBridgedState := { transport := t', activeQueues := bs.activeQueues }
        match lookupActiveQueue bsMid.activeQueues qIdx with
        | some (.split st) =>
          let kickAct := splitKickActionFromNotify notifData word st memAvailIdx
          let (bs', bOut) := stepMmioBridgedQueueOp cfg pol bsMid qIdx (.split kickAct)
          (bs', .ok t', some bOut)
        | some (.packed st) =>
          let kickAct := packedKickActionFromNotify notifData word st
          let (bs', bOut) := stepMmioBridgedQueueOp cfg pol bsMid qIdx (.packed kickAct)
          (bs', .ok t', some bOut)
        | none =>
          (bsMid, .ok t', some .invalidQueueOrMode)
      else
        ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
    | .device (.completeQueueReset qIdx) =>
      ({ transport := t', activeQueues := eraseActiveQueue bs.activeQueues qIdx }, .ok t', none)
    | .driver (.readReg _ _) | .device (.signalUsed _) | .device (.updateConfig _ _) | .device .signalNeedsReset -- §4.2: non-lifecycle actions keep activeQueues
    | .device (.completeResume _) =>                                                              -- §3.4: resume preserves active queue cursors
      ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
    | .device (.completeSuspend succeeded) =>                                                     -- §3.4.2: require drain before presenting STATUS_SUSPENDED
      if succeeded && !bridgedSuspendDrainReadyFor (fun idx => bs.transport.queues[idx]?) bs.activeQueues then
        (bs, .rejected (.suspendDrainIncomplete bs.transport.status) bs.transport, none)
      else
        ({ transport := t', activeQueues := bs.activeQueues }, .ok t', none)
  | .readOk _ t' | .featuresRejected t' | .rejected _ t' => -- §4.2: read/rejected outcomes leave activeQueues unchanged
    ({ transport := t', activeQueues := bs.activeQueues }, tOut, none)

/-- Unified action on a bridged MMIO device (transport action or steady-state Phase 1a queue op). -/
inductive MmioBridgedAction where
  | transport (act : MmioAction) (memAvailIdx : Option (BitVec 16) := none)
  | queueOp (qIdx : Nat) (op : BridgedQueueOp)
  deriving DecidableEq, Repr

/-- Unified outcome of a single bridged MMIO action (`stepMmioBridgedAction`). -/
inductive MmioBridgedOutcome where
  | transportStep (tOut : MmioStepOutcome) (kickOut : Option BridgeStepOutcome) (st : MmioBridgedState)
  | queueStep (qOut : BridgeStepOutcome) (st : MmioBridgedState)
  deriving DecidableEq, Repr

/-- Extract the post-step `MmioBridgedState` from any `MmioBridgedOutcome`. -/
def MmioBridgedOutcome.state : MmioBridgedOutcome → MmioBridgedState
  | .transportStep _ _ st => st -- §4.2: ignore outcomes, project state
  | .queueStep _ st       => st -- §2.7/§2.8: ignore outcome, project state

/-- Execute one unified `MmioBridgedAction` on `bs`. -/
def stepMmioBridgedAction
    (cfg : MmioDeviceConfig)
    (pol : QueuePolicy)
    (bs : MmioBridgedState) : MmioBridgedAction → MmioBridgedOutcome
  | .transport act memAvailIdx =>
    let (bs', tOut, kOut) := stepMmioBridged cfg pol bs act memAvailIdx
    .transportStep tOut kOut bs'
  | .queueOp qIdx op =>
    let (bs', qOut) := stepMmioBridgedQueueOp cfg pol bs qIdx op
    .queueStep qOut bs'

/-- Execute a trace of unified `MmioBridgedAction`s starting from `bs`. -/
def runMmioBridgedTrace
    (cfg : MmioDeviceConfig)
    (pol : QueuePolicy)
    (bs : MmioBridgedState)
    (acts : List MmioBridgedAction) : MmioBridgedState × List MmioBridgedOutcome :=
  acts.foldl (fun (cur, acc) act =>
    let out := stepMmioBridgedAction cfg pol cur act
    (out.state, acc ++ [out])) (bs, [])


/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.status.device_operational_and_needs_reset" definition] CanStepBridgedQueue
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" decision] canStepBridgedQueue
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" decision] stepPciBridgedQueueOp
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" decision] stepMmioBridgedQueueOp
attribute [oasis "bridge.queue.reset_and_state_isolation" definition] CanStepBridgedQueue
attribute [oasis "bridge.queue.reset_and_state_isolation" decision] canStepBridgedQueue
attribute [oasis "bridge.queue.reset_and_state_isolation" decision] eraseActiveQueue
attribute [oasis "bridge.queue.reset_and_state_isolation" decision] stepPciBridged
attribute [oasis "bridge.queue.reset_and_state_isolation" decision] stepMmioBridged
attribute [oasis "bridge.queue.reset_and_state_isolation" decision] stepPciBridgedQueueOp
attribute [oasis "bridge.queue.reset_and_state_isolation" decision] stepMmioBridgedQueueOp
attribute [oasis "bridge.queue.reenable_new_config" decision] stepPciBridged
attribute [oasis "bridge.queue.reenable_new_config" decision] stepMmioBridged
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" definition] CanStepBridgedQueue
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" decision] canStepBridgedQueue
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" decision] stepPciBridged
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" decision] stepMmioBridged
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" decision] stepPciBridgedQueueOp
attribute [oasis "bridge.cleanup.device_reset_wipes_live_queues" decision] stepMmioBridgedQueueOp
attribute [oasis "pci.msix.vector_mapping_and_delivery" decision] pciQueueIrqWillDeliver
attribute [oasis "pci.msix.vector_mapping_and_delivery" decision] pciConfigIrqWillDeliver
attribute [oasis "mmio.queue.stop_vs_ring_reset" interpretation] stepMmioBridged
attribute [oasis "mmio.queue.stop_vs_ring_reset" decision] stepMmioBridgedQueueOp
attribute [oasis "lifecycle.suspend.driver_quiescence" definition] CanStepBridgedQueue
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] canStepBridgedQueue
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] stepPciBridgedQueueOp
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] stepMmioBridgedQueueOp
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] CanStepBridgedQueue
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] canStepBridgedQueue
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] stepPciBridgedQueueOp
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] stepMmioBridgedQueueOp
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" definition] BridgedSuspendDrainReady
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" definition] BridgedSuspendDrainReadyFor
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] activeQueueDrained
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] bridgedSuspendDrainReady
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] bridgedSuspendDrainReadyFor
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] BridgedQueueOp.isSuspendDrainOp
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] canStepBridgedQueue
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] stepPciBridged
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] stepMmioBridged
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] stepPciBridgedQueueOp
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] stepMmioBridgedQueueOp

end LeanVirtio.Transport
