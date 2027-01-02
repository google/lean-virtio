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
# Generic Transport-Bridged Device Execution Runtime (§2.1, §2.4, §2.6.1, §2.7, §2.8, §4.1, §4.2, §5)

Couples Phase 2 PCI (`PciBridgedState`) and MMIO (`MmioBridgedState`) transport-bridged
virtqueue runtimes with guest physical byte memory (`ByteMem`) and any Chapter 5
`DeviceProtocol σ`:
- Transport actions delegate to `stepPciBridged` / `stepMmioBridged`, enforcing `DeviceProfile`
  feature rules (`definedDeviceFeatures`, `deviceFeatureDeps`) at `FEATURES_OK`, rejecting
  `deviceUpdateConfig` on 0-byte config spaces (`!profile.hasConfigSpace`), triggering
  `proto.onEvent .reset` on full device reset (`Status = 0`, §2.4), and triggering `.queueReset`
  on per-queue reset completion (`VIRTIO_F_RING_RESET`, §2.6.1) or MMIO queue reconfiguration
  while preserving sibling queues.
- Supports both granular two-phase queue execution (`popSplit`/`completeSplit`/`checkSplitNotify`
  and `popPacked`/`completePacked`/`checkPackedNotify` — exercising in-flight reset wiping and
  `VIRTIO_F_IN_ORDER` FIFO enforcement) and atomic 1-step service (`serveSplit`, `servePacked`).
- Any Phase 1a pop/completion fault or Chapter 5 device-protocol fault leaves guest `ByteMem`
  untouched, latches `needsReset = true` on the active queue runtime, sets transport
  `DEVICE_NEEDS_RESET` + `DRIVER_OK`-gated config-change IRQ (§2.1.2, §3.2.1), and halts
  subsequent operations until reset. (In atomic `serveSplit`/`servePacked`, a post-commit
  `checkUsedNotify` fault latches `DEVICE_NEEDS_RESET` after the already-committed completion.)
-/

module

public import LeanVirtio.Spec.Device.Framework
public import LeanVirtio.Spec.Transport.Runtime
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Shared Active-Queue Helpers & Device Fault Latching -/

/-- Latch `needsReset := true` on an active Split or Packed virtqueue runtime while preserving
    `vqConfig` and `isPacked` (§2.1.2). -/
def markActiveQueueNeedsReset : ActiveQueueRuntime → ActiveQueueRuntime
  | .split st  => .split { st with needsReset := true }
  | .packed st => .packed { st with needsReset := true }

/-- Return the number of currently in-flight requests on queue `qIdx` (`0` if inactive). -/
def activeQueueInFlightCount (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) : Nat :=
  match lookupActiveQueue aqs qIdx with
  | some (.split st)  => st.inFlight.length
  | some (.packed st) => st.inFlight.length
  | none              => 0

/-- Least-privilege post-`FEATURES_OK` queue-availability mask (§3.1.1, §5):
    marks slots with `allow idx = false` unavailable (`maxSize := 0, size := 0`) while leaving
    allowed slots completely unchanged. Preserves list length, `enabled`, and `maxSize` monotonicity
    by construction. -/
def applyQueueFeatureMask (allow : Nat → Bool) (qs : List QueueSlotConfig) :
    List QueueSlotConfig :=
  qs.mapIdx fun idx q =>
    if allow idx then q else { q with maxSize := 0, size := 0 }

/-- Look up an in-flight Split request by `headIdx` on active queue `qIdx`. -/
def lookupSplitInFlight
    (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (headIdx : BitVec 16) :
    Option SplitInFlightReq :=
  match lookupActiveQueue aqs qIdx with
  | some (.split st) => st.inFlight.find? (fun r => r.headIdx == headIdx)
  | some (.packed _) => none -- §2.7: Split in-flight lookup on Packed queue returns none
  | none             => none -- §2.7: inactive queue has no in-flight requests

/-- Look up an in-flight Packed request by `bufferId` on active queue `qIdx`. -/
def lookupPackedInFlight
    (aqs : List (Nat × ActiveQueueRuntime)) (qIdx : Nat) (bufferId : Nat) :
    Option PackedInFlightReq :=
  match lookupActiveQueue aqs qIdx with
  | some (.packed st) => st.inFlight.find? (fun r => r.bufferId == bufferId)
  | some (.split _)   => none -- §2.8: Packed in-flight lookup on Split queue returns none
  | none              => none -- §2.8: inactive queue has no in-flight requests

/-- Propagate a device-protocol fault on PCI queue `qIdx` into the active queue runtime and PCI
    transport (`VIRTIO_STATUS_DEVICE_NEEDS_RESET` + `DRIVER_OK`-gated config-change IRQ, §2.1.2). -/
def latchPciDeviceFault
    (cfg : PciDeviceConfig) (bs : PciBridgedState) (qIdx : Nat) :
    PciBridgedState × Bool :=
  let aqs' :=
    match lookupActiveQueue bs.activeQueues qIdx with
    | some aq => upsertActiveQueue bs.activeQueues qIdx (markActiveQueueNeedsReset aq)
    | none    => bs.activeQueues
  let doFault := !statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET
  let t' := if doFault then (stepPci cfg bs.transport (.device .signalNeedsReset)).state else bs.transport
  let cfgIrq := doFault && statusHasBit bs.transport.status VIRTIO_STATUS_DRIVER_OK &&
                pciConfigIrqWillDeliver cfg bs.transport
  ({ transport := t', activeQueues := aqs' }, cfgIrq)

/-- Propagate a device-protocol fault on MMIO queue `qIdx` into the active queue runtime and MMIO
    transport (`VIRTIO_STATUS_DEVICE_NEEDS_RESET` + `DRIVER_OK`-gated `MMIO_INT_CONFIG_CHANGE`, §2.1.2). -/
def latchMmioDeviceFault
    (cfg : MmioDeviceConfig) (bs : MmioBridgedState) (qIdx : Nat) :
    MmioBridgedState × Bool :=
  let aqs' :=
    match lookupActiveQueue bs.activeQueues qIdx with
    | some aq => upsertActiveQueue bs.activeQueues qIdx (markActiveQueueNeedsReset aq)
    | none    => bs.activeQueues
  let doFault := !statusHasBit bs.transport.status VIRTIO_STATUS_DEVICE_NEEDS_RESET
  let t' := if doFault then (stepMmio cfg bs.transport (.device .signalNeedsReset)).state else bs.transport
  let cfgIrq := doFault && statusHasBit bs.transport.status VIRTIO_STATUS_DRIVER_OK
  ({ transport := t', activeQueues := aqs' }, cfgIrq)

/-! ## 2. Transport-Independent Device Queue Actions & Outcomes -/

/-- Steady-state device-level virtqueue action dispatched through a bridged transport (§2.7, §2.8, §5). -/
inductive DeviceQueueAction where
  /-- Pop one Split descriptor chain into `inFlight` without completing it yet. -/
  | popSplit (qIdx : Nat) (availIdx availHead : BitVec 16)
      (directDescs indDescs : List (Nat × SplitDesc))
  /-- Execute `DeviceProtocol` on an in-flight Split request `headIdx` and commit to the Used Ring. -/
  | completeSplit (qIdx : Nat) (headIdx : BitVec 16)
  /-- Evaluate Split used-buffer notification suppression and deliver IRQ if warranted. -/
  | checkSplitNotify (qIdx : Nat) (availFlags usedEvent : BitVec 16)
  /-- Atomic 1-step Split service: `popSplit` → `completeSplit` → `checkSplitNotify`. -/
  | serveSplit (qIdx : Nat) (availIdx availHead : BitVec 16)
      (directDescs indDescs : List (Nat × SplitDesc)) (availFlags usedEvent : BitVec 16)
  /-- Pop one Packed descriptor chain into `inFlight` without completing it yet. -/
  | popPacked (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc))
  /-- Execute `DeviceProtocol` on an in-flight Packed request `bufferId` and commit used descriptor. -/
  | completePacked (qIdx : Nat) (bufferId : Nat)
  /-- Evaluate Packed used-buffer notification suppression and deliver IRQ if warranted. -/
  | checkPackedNotify (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex)
  /-- Atomic 1-step Packed service: `popPacked` → `completePacked` → `checkPackedNotify`. -/
  | servePacked (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc))
      (mode : RingEventMode) (eventOff : PackedIndex)
  deriving DecidableEq, Repr

/-- Observable outcome of a single `DeviceQueueAction` (derives `DecidableEq` for kernel witnesses). -/
inductive DeviceQueueOutcome where
  | blockedNotOperational
  | blockedQueueDisabled
  | invalidQueueOrMode
  | idle
  | deferred
  | poppedSplit (req : SplitInFlightReq)
  | poppedPacked (req : PackedInFlightReq)
  | completedSplit (elem : UsedElem) (usedLen : Nat)
  | completedPacked (bufferId : Nat) (usedLen : Nat) (usedIdx : PackedIndex)
  | notified (sent : Bool) (irqDelivered : Bool)
  | servedSplit (elem : UsedElem) (usedLen : Nat) (usedIrqDelivered : Bool)
  | servedPacked (bufferId : Nat) (usedLen : Nat) (usedIdx : PackedIndex) (usedIrqDelivered : Bool)
  | queueFaulted (reason : QueueFaultReason) (cfgIrqDelivered : Bool)
  | deviceFaulted (reason : DeviceFaultReason) (cfgIrqDelivered : Bool)
  deriving DecidableEq, Repr

/-- Classify the outcome of a `step*BridgedQueueOp` pop step into a `DeviceQueueOutcome`. -/
def classifyPopBridgeOutcome : BridgeStepOutcome → DeviceQueueOutcome
  | .blockedNotOperational => .blockedNotOperational
  | .blockedQueueDisabled  => .blockedQueueDisabled
  | .invalidQueueOrMode    => .invalidQueueOrMode
  | .splitStep (.popped req) _ _ _ => .poppedSplit req -- §2.7: Split pop never delivers IRQ or faults
  | .splitStep (.faultTriggered reason) _ _ cfgIrq => .queueFaulted reason cfgIrq -- §2.1.2: Split fault latched
  | .splitStep .spuriousKick _ _ _ => .idle -- §2.7.10.2: no pending available buffer
  | .splitStep .haltedNeedsReset _ _ _ => .blockedNotOperational -- §2.1.2: queue halted
  | .splitStep (.completed _ _) _ _ _ | .splitStep (.notified _) _ _ _ -- §2.7: unreachable for .popAvail
  | .splitStep .eventIdxUpdated _ _ _ | .splitStep .resetDone _ _ _ => .invalidQueueOrMode -- §2.7: unreachable for .popAvail
  | .packedStep (.popped req) _ _ _ => .poppedPacked req -- §2.8: Packed pop never delivers IRQ or faults
  | .packedStep (.faultTriggered reason) _ _ cfgIrq => .queueFaulted reason cfgIrq -- §2.1.2: Packed fault latched
  | .packedStep .noAvail _ _ _ | .packedStep .spuriousKick _ _ _ => .idle -- §2.8: no available descriptor
  | .packedStep .haltedNeedsReset _ _ _ => .blockedNotOperational -- §2.1.2: queue halted
  | .packedStep (.completed _ _ _) _ _ _ | .packedStep (.notified _) _ _ _ -- §2.8: unreachable for .popAvail
  | .packedStep .resetDone _ _ _ => .invalidQueueOrMode -- §2.8: unreachable for .popAvail

/-- Classify the outcome of a `step*BridgedQueueOp` `checkUsedNotify` step into a `DeviceQueueOutcome`. -/
def classifyNotifyBridgeOutcome : BridgeStepOutcome → DeviceQueueOutcome
  | .blockedNotOperational => .blockedNotOperational
  | .blockedQueueDisabled  => .blockedQueueDisabled
  | .invalidQueueOrMode    => .invalidQueueOrMode
  | .splitStep (.notified sent) irq _ _ => .notified sent irq -- §2.7.7: used-buffer notification evaluated
  | .splitStep (.faultTriggered reason) _ _ cfgIrq => .queueFaulted reason cfgIrq -- §2.7.7.1: invalid avail flags
  | .splitStep .haltedNeedsReset _ _ _ => .blockedNotOperational -- §2.1.2: queue halted
  | .splitStep .spuriousKick _ _ _ | .splitStep (.popped _) _ _ _ -- §2.7: unreachable for .checkUsedNotify
  | .splitStep (.completed _ _) _ _ _ | .splitStep .eventIdxUpdated _ _ _ -- §2.7: unreachable for .checkUsedNotify
  | .splitStep .resetDone _ _ _ => .invalidQueueOrMode -- §2.7: unreachable for .checkUsedNotify
  | .packedStep (.notified sent) irq _ _ => .notified sent irq -- §2.8.10: used-buffer notification evaluated
  | .packedStep (.faultTriggered reason) _ _ cfgIrq => .queueFaulted reason cfgIrq -- §2.8.10.1: invalid event params
  | .packedStep .haltedNeedsReset _ _ _ => .blockedNotOperational -- §2.1.2: queue halted
  | .packedStep .spuriousKick _ _ _ | .packedStep .noAvail _ _ _ -- §2.8: unreachable for .checkUsedNotify
  | .packedStep (.popped _) _ _ _ | .packedStep (.completed _ _ _) _ _ _ -- §2.8: unreachable for .checkUsedNotify
  | .packedStep .resetDone _ _ _ => .invalidQueueOrMode -- §2.8: unreachable for .checkUsedNotify

/-! ## 3. Bridged PCI Device Runtime (`PciDeviceState`) -/

/-- Complete state of a VirtIO 1.4 PCI device coupling transport, active virtqueues, guest byte
    memory, and Chapter 5 device state `σ` (§4.1, §5). -/
structure PciDeviceState (σ : Type) where
  bridged  : PciBridgedState
  mem      : ByteMem
  devState : σ

/-- Clean post-reset PCI device state (`activeQueues = []`, `devState = proto.initState`,
    and `configSpace.deviceConfig = proto.initConfigBytes cfg.configSpaceSize`, §2.4, §2.5, §4.1). -/
def initPciDeviceState {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0) :
    PciDeviceState σ :=
  let b0 := initPciBridgedState cfg
  let initBytes := proto.initConfigBytes cfg.configSpaceSize
  let b :=
    if initBytes == b0.transport.configSpace.deviceConfig then b0
    else { b0 with transport := { b0.transport with
      configSpace := { b0.transport.configSpace with deviceConfig := initBytes } } }
  { bridged  := b
    mem      := mem
    devState := proto.initState }

/-- True iff PCI queue `qIdx` is currently operational, enabled, mode-matched, and not halted,
    so a `pop` / `serve` action would proceed to descriptor consumption unless deferred by `canStart`. -/
def isPciQueueReadyForPop {σ : Type}
    (ds : PciDeviceState σ) (qIdx : Nat) (isPacked : Bool) : Bool :=
  match ds.bridged.transport.queues[qIdx]? with
  | none => false
  | some q =>
    let op := if isPacked then BridgedQueueOp.packed (.popAvail [] [])
              else BridgedQueueOp.split (.popAvail 0 0 [] [])
    canStepBridgedQueue ds.bridged.transport.status q op ds.bridged.transport.suspendTransition &&
    match lookupActiveQueue ds.bridged.activeQueues qIdx with
    | some (.split st)  => !isPacked && !st.needsReset
    | some (.packed st) => isPacked && !st.needsReset
    | none              => false

/-- Unified action on a bridged VirtIO 1.4 PCI device. -/
inductive PciDeviceAction where
  | transport (act : PciAction) (memAvailIdx : Option (BitVec 16) := none)
  | queue (act : DeviceQueueAction)
  deriving DecidableEq, Repr

/-- Decidable observable result of stepping a bridged VirtIO 1.4 PCI device. -/
inductive PciDeviceStepResult where
  | transportStep (tOut : PciStepOutcome) (kickOut : Option BridgeStepOutcome)
  | queueStep (qOut : DeviceQueueOutcome)
  deriving DecidableEq, Repr

/-- Pop one Split descriptor chain on regular PCI queue `qIdx` (§2.7, §4.1);
    non-regular (e.g., admin) queues are rejected at the device layer without consuming descriptors. -/
def stepPciDevicePopSplit {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (availIdx availHead : BitVec 16)
    (directDescs indDescs : List (Nat × SplitDesc)) :
    PciDeviceState σ × DeviceQueueOutcome :=
  match ds.bridged.transport.queues[qIdx]? with
  | none =>
    if !isDeviceLive ds.bridged.transport.status then
      (ds, .blockedNotOperational)
    else
      (ds, .invalidQueueOrMode)
  | some _ => -- §2.7, §4.1: regular slot validated and stepped by stepPciBridgedQueueOp
    let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx
      (.split (.popAvail availIdx availHead directDescs indDescs))
    ({ ds with bridged := b' }, classifyPopBridgeOutcome out)

/-- Complete an in-flight Split request `headIdx` on PCI queue `qIdx` via `proto` (§2.7, §4.1, §5). -/
def stepPciDeviceCompleteSplit {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16) :
    PciDeviceState σ × DeviceQueueOutcome :=
  let statusOk :=
    isDeviceLive ds.bridged.transport.status ||
    isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition
  match ds.bridged.transport.queues[qIdx]? with
  | none =>
    if !statusOk then
      (ds, .blockedNotOperational)
    else
      (ds, .invalidQueueOrMode)
  | some q =>
    if !canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0))
        ds.bridged.transport.suspendTransition then
      if !statusOk then
        (ds, .blockedNotOperational)
      else
        (ds, .blockedQueueDisabled)
    else
      match lookupActiveQueue ds.bridged.activeQueues qIdx with
      | some (.split st) =>
        if st.needsReset then
          (ds, .blockedNotOperational)
        else
          match lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
          | none =>
            -- §2.7: delegate unknown completion ID to Phase 1a so queue fault & DEVICE_NEEDS_RESET latch cleanly
            let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
            match out with
            | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: fault ignores used-IRQ and needsReset flags
              ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
            | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.7: fallback for unexpected non-fault outcome
          | some req =>
            -- §2.7.9, §6.2: enforce VIRTIO_F_IN_ORDER prior to mutating guest ByteMem
            if st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some headIdx) then
              let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
              match out with
              | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.7.9: in-order fault ignores used-IRQ flag
                ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
              | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.7.9: fallback for unexpected non-fault outcome
            else
              match execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
              | .deferred _ _ =>
                (ds, .deferred)
              | .faulted devState' mem' reason =>
                let (b', cfgIrq) := latchPciDeviceFault cfg ds.bridged qIdx
                ({ bridged := b', mem := mem', devState := devState' }, .deviceFaulted reason cfgIrq)
              | .completed devState' mem' usedLen =>
                let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))
                match out with
                | .splitStep (.completed elem _) _ _ _ => -- §2.7.8.2: commit ignores non-fault bridge flags
                  ({ bridged := b', mem := mem', devState := devState' }, .completedSplit elem usedLen)
                | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: completion fault discards guest ByteMem mutation
                  ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
                | _ => -- §2.7: fallback leaves guest ByteMem untouched
                  ({ ds with bridged := b' }, .invalidQueueOrMode)
      | some (.packed _) | none => -- §2.7: mode mismatch or inactive queue
        (ds, .invalidQueueOrMode)

/-- Evaluate Split used-buffer notification suppression on PCI queue `qIdx` (§2.7.7, §4.1). -/
def stepPciDeviceCheckSplitNotify {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (availFlags usedEvent : BitVec 16) :
    PciDeviceState σ × DeviceQueueOutcome :=
  let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx
    (.split (.checkUsedNotify availFlags usedEvent))
  ({ ds with bridged := b' }, classifyNotifyBridgeOutcome out)

/-- Pop one Packed descriptor chain on regular PCI queue `qIdx` (§2.8, §4.1);
    non-regular (e.g., admin) queues are rejected at the device layer without consuming descriptors. -/
def stepPciDevicePopPacked {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc)) :
    PciDeviceState σ × DeviceQueueOutcome :=
  match ds.bridged.transport.queues[qIdx]? with
  | none =>
    if !isDeviceLive ds.bridged.transport.status then
      (ds, .blockedNotOperational)
    else
      (ds, .invalidQueueOrMode)
  | some _ => -- §2.8, §4.1: regular slot validated and stepped by stepPciBridgedQueueOp
    let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx
      (.packed (.popAvail directDescs indDescs))
    ({ ds with bridged := b' }, classifyPopBridgeOutcome out)

/-- Complete an in-flight Packed request `bufferId` on PCI queue `qIdx` via `proto` (§2.8, §4.1, §5). -/
def stepPciDeviceCompletePacked {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (bufferId : Nat) :
    PciDeviceState σ × DeviceQueueOutcome :=
  let statusOk :=
    isDeviceLive ds.bridged.transport.status ||
    isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition
  match ds.bridged.transport.queues[qIdx]? with
  | none =>
    if !statusOk then
      (ds, .blockedNotOperational)
    else
      (ds, .invalidQueueOrMode)
  | some q =>
    if !canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0))
        ds.bridged.transport.suspendTransition then
      if !statusOk then
        (ds, .blockedNotOperational)
      else
        (ds, .blockedQueueDisabled)
    else
      match lookupActiveQueue ds.bridged.activeQueues qIdx with
      | some (.packed st) =>
        if st.needsReset then
          (ds, .blockedNotOperational)
        else
          match lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
          | none =>
            -- §2.8: delegate unknown bufferId to Phase 1a so queue fault & DEVICE_NEEDS_RESET latch cleanly
            let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
            match out with
            | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: fault ignores used-IRQ and needsReset flags
              ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
            | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.8: fallback for unexpected non-fault outcome
          | some req =>
            -- §2.8.8, §6.2: enforce VIRTIO_F_IN_ORDER prior to mutating guest ByteMem
            if st.cfg.features.inOrder && (st.inFlight.head?.map PackedInFlightReq.bufferId != some bufferId) then
              let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
              match out with
              | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.8.8: in-order fault ignores used-IRQ flag
                ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
              | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.8.8: fallback for unexpected non-fault outcome
            else
              match execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
              | .deferred _ _ =>
                (ds, .deferred)
              | .faulted devState' mem' reason =>
                let (b', cfgIrq) := latchPciDeviceFault cfg ds.bridged qIdx
                ({ bridged := b', mem := mem', devState := devState' }, .deviceFaulted reason cfgIrq)
              | .completed devState' mem' usedLen =>
                let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))
                match out with
                | .packedStep (.completed bid written usedIdx) _ _ _ => -- §2.8.4: commit ignores non-fault bridge flags
                  ({ bridged := b', mem := mem', devState := devState' }, .completedPacked bid written usedIdx)
                | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: completion fault discards guest ByteMem mutation
                  ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
                | _ => -- §2.8: fallback leaves guest ByteMem untouched
                  ({ ds with bridged := b' }, .invalidQueueOrMode)
      | some (.split _) | none => -- §2.8: mode mismatch or inactive queue
        (ds, .invalidQueueOrMode)

/-- Evaluate Packed used-buffer notification suppression on PCI queue `qIdx` (§2.8.10, §4.1). -/
def stepPciDeviceCheckPackedNotify {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex) :
    PciDeviceState σ × DeviceQueueOutcome :=
  let (b', out) := stepPciBridgedQueueOp cfg pol ds.bridged qIdx
    (.packed (.checkUsedNotify mode eventOff))
  ({ ds with bridged := b' }, classifyNotifyBridgeOutcome out)

/-- Execute one `DeviceQueueAction` on `ds : PciDeviceState σ` (§2.1.2, §2.7, §2.8, §4.1, §5). -/
def stepPciDeviceQueue {σ : Type}
    (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig)
    (pol : QueuePolicy)
    (ds : PciDeviceState σ) : DeviceQueueAction → PciDeviceState σ × DeviceQueueOutcome
  | .popSplit qIdx availIdx availHead directDescs indDescs =>
    if isPciQueueReadyForPop ds qIdx false && !proto.canStart ds.devState qIdx then
      (ds, .deferred)
    else
      stepPciDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs
  | .completeSplit qIdx headIdx =>
    stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx
  | .checkSplitNotify qIdx availFlags usedEvent =>
    stepPciDeviceCheckSplitNotify cfg pol ds qIdx availFlags usedEvent
  | .serveSplit qIdx availIdx availHead directDescs indDescs availFlags usedEvent =>
    if isPciQueueReadyForPop ds qIdx false && !proto.canStart ds.devState qIdx then
      (ds, .deferred)
    else
      let (ds1, popOut) := stepPciDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs
      match popOut with
      | .poppedSplit req =>
        let (ds2, compOut) := stepPciDeviceCompleteSplit proto cfg pol ds1 qIdx req.headIdx
        match compOut with
        | .completedSplit elem usedLen =>
          let (ds3, notifOut) := stepPciDeviceCheckSplitNotify cfg pol ds2 qIdx availFlags usedEvent
          match notifOut with
          | .notified _ irq => (ds3, .servedSplit elem usedLen irq) -- §2.7.7: report actual PCI IRQ delivery
          | .queueFaulted reason cfgIrq => (ds3, .queueFaulted reason cfgIrq)
          | _ => (ds3, .servedSplit elem usedLen false) -- §2.7.7: non-notifying fallback preserves completed request
        | _ => (ds2, compOut) -- §2.1.2: propagate device or queue fault without notify
      | _ => (ds1, popOut) -- §2.7: propagate idle, blocked, or pop fault
  | .popPacked qIdx directDescs indDescs =>
    if isPciQueueReadyForPop ds qIdx true && !proto.canStart ds.devState qIdx then
      (ds, .deferred)
    else
      stepPciDevicePopPacked cfg pol ds qIdx directDescs indDescs
  | .completePacked qIdx bufferId =>
    stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId
  | .checkPackedNotify qIdx mode eventOff =>
    stepPciDeviceCheckPackedNotify cfg pol ds qIdx mode eventOff
  | .servePacked qIdx directDescs indDescs mode eventOff =>
    if isPciQueueReadyForPop ds qIdx true && !proto.canStart ds.devState qIdx then
      (ds, .deferred)
    else
      let (ds1, popOut) := stepPciDevicePopPacked cfg pol ds qIdx directDescs indDescs
      match popOut with
      | .poppedPacked req =>
        let (ds2, compOut) := stepPciDeviceCompletePacked proto cfg pol ds1 qIdx req.bufferId
        match compOut with
        | .completedPacked bid written usedIdx =>
          let (ds3, notifOut) := stepPciDeviceCheckPackedNotify cfg pol ds2 qIdx mode eventOff
          match notifOut with
          | .notified _ irq => (ds3, .servedPacked bid written usedIdx irq) -- §2.8.10: report actual PCI IRQ delivery
          | .queueFaulted reason cfgIrq => (ds3, .queueFaulted reason cfgIrq)
          | _ => (ds3, .servedPacked bid written usedIdx false) -- §2.8.10: non-notifying fallback preserves completed request
        | _ => (ds2, compOut) -- §2.1.2: propagate device or queue fault without notify
      | _ => (ds1, popOut) -- §2.8: propagate idle, blocked, or pop fault

/-- Execute one unified `PciDeviceAction` on `ds : PciDeviceState σ`
    (§2.2, §2.4, §2.5, §2.6.1, §3.1.1, §3.4.1, §4.1, §5):
    - Routes `.writeDeviceConfig` through `.configWrite`, centrally enforcing
      `hasConfigSpace`, `ConfigSpaceState.accessValid`, `!VIRTIO_STATUS_SUSPEND`, and exact
      `configSpace.bytes.length` preservation before accepting `.handled`.
    - Rejects `.deviceUpdateConfig` on 0-byte config spaces (`!profile.hasConfigSpace`
      or empty `configSpace.deviceConfig`), preventing spurious `config_generation` bumps & IRQs.
    - Enforces `profile` feature rules (`definedDeviceFeatures` & `deviceFeatureDeps`)
      at `FEATURES_OK` before delegating to Phase 2 `stepPciBridged`, then applies
      `proto.queueAllowedAfterFeatures` via `applyQueueFeatureMask`.
    - Invokes `proto.onEvent .reset` and restores `proto.initConfigBytes` on `device_status = 0`, and
      invokes `.queueReset` on `completeQueueReset`. -/
def stepPciDevice {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig)
    (pol : QueuePolicy)
    (ds : PciDeviceState σ) : PciDeviceAction → PciDeviceState σ × PciDeviceStepResult
  | .transport act memAvailIdx =>
    let handledCfgWrite? : Option (PciDeviceState σ × PciDeviceStepResult) :=
      match act with
      | .driver (.writeDeviceConfig offset width val) =>
        match proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
        | .delegateTransport => none
        | outcome =>
          if !profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width then
            some (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)
          else
            match outcome with
            | .handled dev' none =>
              if statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND then
                some (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
              else
                some ({ ds with devState := dev' }, .transportStep (.ok ds.bridged.transport) none)
            | .handled dev' (some newBytes) =>
              if statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND then
                some (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
              else if newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length then
                some (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)
              else
                let cs' := { ds.bridged.transport.configSpace with deviceConfig := newBytes }
                let t' := { ds.bridged.transport with configSpace := cs' }
                some ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
                  .transportStep (.ok t') none)
            | .rejectReadOnly =>
              some (ds, .transportStep (.rejected (.readOnlyRegister offset) ds.bridged.transport) none)
            | .rejectNotAllowed =>
              some (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
            | .delegateTransport => none -- §2.5: unreachable after outer match
      | _ => none
    match handledCfgWrite? with
    | some res => res
    | none =>
      let blockedZeroCfg :=
        match act with
        | .device (.updateConfig _ _) => -- §2.5, §5.4.4: zero-size config space forbids all device config updates
          !profile.hasConfigSpace || ds.bridged.transport.configSpace.deviceConfig.isEmpty
        | _ => false -- §4.1: non-config-update actions proceed
      let blockedProfileFeatures :=
        match act with
        | .driver (.writeCommon offset width val) =>
          (offset, width) == pciCommonAccess .deviceStatus &&
          ds.bridged.transport.status == STATUS_INIT_DRIVER &&
          val == STATUS_INIT_FEATURES_OK.toNat &&
          !(profile.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
            profile.acceptedFeaturesValid .pci cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps cfg.sriovCap)
        | _ => false -- §2.2: non-status writes do not negotiate FEATURES_OK
      if blockedZeroCfg then
        match act with
        | .device (.updateConfig offset newBytes) =>
          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)
        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback
      else if blockedProfileFeatures then
        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)
      else
        let (b', tOut, kOut) := stepPciBridged cfg pol ds.bridged act memAvailIdx
        let devState' :=
          match tOut, act with
          | .ok _, .driver (.writeCommon offset width val) => -- §2.4, §3.1.1: status = 0 resets device; FEATURES_OK commits negotiated features
            if (offset, width) == pciCommonAccess .deviceStatus && val == 0 then
              proto.onEvent .reset ds.devState
            else if (offset, width) == pciCommonAccess .deviceStatus &&
                ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                val == STATUS_INIT_FEATURES_OK.toNat then
              proto.onEvent (.featuresLocked b'.transport.driverFeatures) ds.devState
            else
              ds.devState
          | .ok _, .device (.completeQueueReset qIdx) => -- §2.6.1: per-queue reset invokes device hook, ignoring transport snapshot
            proto.onEvent (.queueReset qIdx) ds.devState
          | _, _ => -- §4.1: non-reset transport steps preserve device protocol state
            ds.devState
        let (bFinal, tOutFinal) :=
          match act, tOut with
          | .driver (.writeCommon offset width val), .ok _ => -- §2.4, §3.1.1: ok status write ignores prior snapshot when updating config bytes or queue masks
            if (offset, width) == pciCommonAccess .deviceStatus && val == 0 then
              let initBytes := proto.initConfigBytes cfg.configSpaceSize
              if initBytes == b'.transport.configSpace.deviceConfig then
                (b', tOut)
              else
                let cs' := { b'.transport.configSpace with deviceConfig := initBytes }
                let t' := { b'.transport with configSpace := cs' }
                ({ b' with transport := t' }, .ok t')
            else if (offset, width) == pciCommonAccess .deviceStatus &&
                ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                !ds.bridged.transport.featuresLocked &&
                val == STATUS_INIT_FEATURES_OK.toNat then
              let qs' := applyQueueFeatureMask
                (proto.queueAllowedAfterFeatures b'.transport.driverFeatures) b'.transport.queues
              if qs' == b'.transport.queues then
                (b', tOut)
              else
                let t' := { b'.transport with queues := qs' }
                ({ b' with transport := t' }, .ok t')
            else
              (b', tOut)
          | _, _ => (b', tOut) -- §4.1: non-status or rejected transport outcomes leave bridged state untouched
        ({ bridged := bFinal, mem := ds.mem, devState := devState' }, .transportStep tOutFinal kOut)
  | .queue qAct =>
    let (ds', qOut) := stepPciDeviceQueue proto cfg pol ds qAct
    (ds', .queueStep qOut)

/-- Execute a multi-step trace of `PciDeviceAction`s starting from `ds`. -/
def runPciDeviceTrace {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : PciDeviceConfig)
    (pol : QueuePolicy)
    (ds : PciDeviceState σ)
    (acts : List PciDeviceAction) : PciDeviceState σ × List PciDeviceStepResult :=
  acts.foldl (fun (cur, acc) act =>
    let (cur', res) := stepPciDevice profile proto cfg pol cur act
    (cur', acc ++ [res])) (ds, [])

/-! ## 4. Bridged MMIO Device Runtime (`MmioDeviceState`) -/

/-- Complete state of a VirtIO 1.4 MMIO device coupling transport, active virtqueues, guest byte
    memory, and Chapter 5 device state `σ` (§4.2, §5). -/
structure MmioDeviceState (σ : Type) where
  bridged  : MmioBridgedState
  mem      : ByteMem
  devState : σ

/-- Clean post-reset MMIO device state (`activeQueues = []`, `devState = proto.initState`,
    and `configSpace.deviceConfig = proto.initConfigBytes cfg.configSpaceSize`, §2.4, §2.5, §4.2). -/
def initMmioDeviceState {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0) :
    MmioDeviceState σ :=
  let b0 := initMmioBridgedState cfg
  let initBytes := proto.initConfigBytes cfg.configSpaceSize
  let b :=
    if initBytes == b0.transport.configSpace.deviceConfig then b0
    else { b0 with transport := { b0.transport with
      configSpace := { b0.transport.configSpace with deviceConfig := initBytes } } }
  { bridged  := b
    mem      := mem
    devState := proto.initState }

/-- True iff MMIO queue `qIdx` is currently operational, enabled, mode-matched, and not halted,
    so a `pop` / `serve` action would proceed to descriptor consumption unless deferred by `canStart`. -/
def isMmioQueueReadyForPop {σ : Type}
    (ds : MmioDeviceState σ) (qIdx : Nat) (isPacked : Bool) : Bool :=
  match ds.bridged.transport.queues[qIdx]? with
  | none => false
  | some q =>
    let op := if isPacked then BridgedQueueOp.packed (.popAvail [] [])
              else BridgedQueueOp.split (.popAvail 0 0 [] [])
    canStepBridgedQueue ds.bridged.transport.status q op ds.bridged.transport.suspendTransition &&
    match lookupActiveQueue ds.bridged.activeQueues qIdx with
    | some (.split st)  => !isPacked && !st.needsReset
    | some (.packed st) => isPacked && !st.needsReset
    | none              => false

/-- Unified action on a bridged VirtIO 1.4 MMIO device. -/
inductive MmioDeviceAction where
  | transport (act : MmioAction) (memAvailIdx : Option (BitVec 16) := none)
  | queue (act : DeviceQueueAction)
  deriving DecidableEq, Repr

/-- Decidable observable result of stepping a bridged VirtIO 1.4 MMIO device. -/
inductive MmioDeviceStepResult where
  | transportStep (tOut : MmioStepOutcome) (kickOut : Option BridgeStepOutcome)
  | queueStep (qOut : DeviceQueueOutcome)
  deriving DecidableEq, Repr

/-- Pop one Split descriptor chain on MMIO queue `qIdx` (§2.7, §4.2). -/
def stepMmioDevicePopSplit {σ : Type}
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (qIdx : Nat) (availIdx availHead : BitVec 16)
    (directDescs indDescs : List (Nat × SplitDesc)) :
    MmioDeviceState σ × DeviceQueueOutcome :=
  let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx
    (.split (.popAvail availIdx availHead directDescs indDescs))
  ({ ds with bridged := b' }, classifyPopBridgeOutcome out)

/-- Complete an in-flight Split request `headIdx` on MMIO queue `qIdx` via `proto` (§2.7, §4.2, §5). -/
def stepMmioDeviceCompleteSplit {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16) :
    MmioDeviceState σ × DeviceQueueOutcome :=
  let statusOk :=
    isDeviceLive ds.bridged.transport.status ||
    isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition
  match ds.bridged.transport.queues[qIdx]? with
  | none =>
    if !statusOk then
      (ds, .blockedNotOperational)
    else
      (ds, .invalidQueueOrMode)
  | some q =>
    if !canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed headIdx 0))
        ds.bridged.transport.suspendTransition then
      if !statusOk then
        (ds, .blockedNotOperational)
      else
        (ds, .blockedQueueDisabled)
    else
      match lookupActiveQueue ds.bridged.activeQueues qIdx with
      | some (.split st) =>
        if st.needsReset then
          (ds, .blockedNotOperational)
        else
          match lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
          | none =>
            -- §2.7: delegate unknown completion ID to Phase 1a so queue fault & DEVICE_NEEDS_RESET latch cleanly
            let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
            match out with
            | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: fault ignores used-IRQ and needsReset flags
              ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
            | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.7: fallback for unexpected non-fault outcome
          | some req =>
            -- §2.7.9, §6.2: enforce VIRTIO_F_IN_ORDER prior to mutating guest ByteMem
            if st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some headIdx) then
              let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
              match out with
              | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.7.9: in-order fault ignores used-IRQ flag
                ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
              | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.7.9: fallback for unexpected non-fault outcome
            else
              match execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
              | .deferred _ _ =>
                (ds, .deferred)
              | .faulted devState' mem' reason =>
                let (b', cfgIrq) := latchMmioDeviceFault cfg ds.bridged qIdx
                ({ bridged := b', mem := mem', devState := devState' }, .deviceFaulted reason cfgIrq)
              | .completed devState' mem' usedLen =>
                let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))
                match out with
                | .splitStep (.completed elem _) _ _ _ => -- §2.7.8.2: commit ignores non-fault bridge flags
                  ({ bridged := b', mem := mem', devState := devState' }, .completedSplit elem usedLen)
                | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: completion fault discards guest ByteMem mutation
                  ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
                | _ => -- §2.7: fallback leaves guest ByteMem untouched
                  ({ ds with bridged := b' }, .invalidQueueOrMode)
      | some (.packed _) | none => -- §2.7: mode mismatch or inactive queue
        (ds, .invalidQueueOrMode)

/-- Evaluate Split used-buffer notification suppression on MMIO queue `qIdx` (§2.7.7, §4.2). -/
def stepMmioDeviceCheckSplitNotify {σ : Type}
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (qIdx : Nat) (availFlags usedEvent : BitVec 16) :
    MmioDeviceState σ × DeviceQueueOutcome :=
  let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx
    (.split (.checkUsedNotify availFlags usedEvent))
  ({ ds with bridged := b' }, classifyNotifyBridgeOutcome out)

/-- Pop one Packed descriptor chain on MMIO queue `qIdx` (§2.8, §4.2). -/
def stepMmioDevicePopPacked {σ : Type}
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (qIdx : Nat) (directDescs indDescs : List (Nat × PackedDesc)) :
    MmioDeviceState σ × DeviceQueueOutcome :=
  let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx
    (.packed (.popAvail directDescs indDescs))
  ({ ds with bridged := b' }, classifyPopBridgeOutcome out)

/-- Complete an in-flight Packed request `bufferId` on MMIO queue `qIdx` via `proto` (§2.8, §4.2, §5). -/
def stepMmioDeviceCompletePacked {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (bufferId : Nat) :
    MmioDeviceState σ × DeviceQueueOutcome :=
  let statusOk :=
    isDeviceLive ds.bridged.transport.status ||
    isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition
  match ds.bridged.transport.queues[qIdx]? with
  | none =>
    if !statusOk then
      (ds, .blockedNotOperational)
    else
      (ds, .invalidQueueOrMode)
  | some q =>
    if !canStepBridgedQueue ds.bridged.transport.status q (.packed (.completeUsed bufferId 0))
        ds.bridged.transport.suspendTransition then
      if !statusOk then
        (ds, .blockedNotOperational)
      else
        (ds, .blockedQueueDisabled)
    else
      match lookupActiveQueue ds.bridged.activeQueues qIdx with
      | some (.packed st) =>
        if st.needsReset then
          (ds, .blockedNotOperational)
        else
          match lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
          | none =>
            -- §2.8: delegate unknown bufferId to Phase 1a so queue fault & DEVICE_NEEDS_RESET latch cleanly
            let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
            match out with
            | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: fault ignores used-IRQ and needsReset flags
              ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
            | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.8: fallback for unexpected non-fault outcome
          | some req =>
            -- §2.8.8, §6.2: enforce VIRTIO_F_IN_ORDER prior to mutating guest ByteMem
            if st.cfg.features.inOrder && (st.inFlight.head?.map PackedInFlightReq.bufferId != some bufferId) then
              let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
              match out with
              | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.8.8: in-order fault ignores used-IRQ flag
                ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
              | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.8.8: fallback for unexpected non-fault outcome
            else
              match execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
              | .deferred _ _ =>
                (ds, .deferred)
              | .faulted devState' mem' reason =>
                let (b', cfgIrq) := latchMmioDeviceFault cfg ds.bridged qIdx
                ({ bridged := b', mem := mem', devState := devState' }, .deviceFaulted reason cfgIrq)
              | .completed devState' mem' usedLen =>
                let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))
                match out with
                | .packedStep (.completed bid written usedIdx) _ _ _ => -- §2.8.4: commit ignores non-fault bridge flags
                  ({ bridged := b', mem := mem', devState := devState' }, .completedPacked bid written usedIdx)
                | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: completion fault discards guest ByteMem mutation
                  ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
                | _ => -- §2.8: fallback leaves guest ByteMem untouched
                  ({ ds with bridged := b' }, .invalidQueueOrMode)
      | some (.split _) | none => -- §2.8: mode mismatch or inactive queue
        (ds, .invalidQueueOrMode)

/-- Evaluate Packed used-buffer notification suppression on MMIO queue `qIdx` (§2.8.10, §4.2). -/
def stepMmioDeviceCheckPackedNotify {σ : Type}
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (qIdx : Nat) (mode : RingEventMode) (eventOff : PackedIndex) :
    MmioDeviceState σ × DeviceQueueOutcome :=
  let (b', out) := stepMmioBridgedQueueOp cfg pol ds.bridged qIdx
    (.packed (.checkUsedNotify mode eventOff))
  ({ ds with bridged := b' }, classifyNotifyBridgeOutcome out)

/-- Execute one `DeviceQueueAction` on `ds : MmioDeviceState σ` (§2.1.2, §2.7, §2.8, §4.2, §5). -/
def stepMmioDeviceQueue {σ : Type}
    (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig)
    (pol : QueuePolicy)
    (ds : MmioDeviceState σ) : DeviceQueueAction → MmioDeviceState σ × DeviceQueueOutcome
  | .popSplit qIdx availIdx availHead directDescs indDescs =>
    if isMmioQueueReadyForPop ds qIdx false && !proto.canStart ds.devState qIdx then
      (ds, .deferred)
    else
      stepMmioDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs
  | .completeSplit qIdx headIdx =>
    stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx
  | .checkSplitNotify qIdx availFlags usedEvent =>
    stepMmioDeviceCheckSplitNotify cfg pol ds qIdx availFlags usedEvent
  | .serveSplit qIdx availIdx availHead directDescs indDescs availFlags usedEvent =>
    if isMmioQueueReadyForPop ds qIdx false && !proto.canStart ds.devState qIdx then
      (ds, .deferred)
    else
      let (ds1, popOut) := stepMmioDevicePopSplit cfg pol ds qIdx availIdx availHead directDescs indDescs
      match popOut with
      | .poppedSplit req =>
        let (ds2, compOut) := stepMmioDeviceCompleteSplit proto cfg pol ds1 qIdx req.headIdx
        match compOut with
        | .completedSplit elem usedLen =>
          let (ds3, notifOut) := stepMmioDeviceCheckSplitNotify cfg pol ds2 qIdx availFlags usedEvent
          match notifOut with
          | .notified _ irq => (ds3, .servedSplit elem usedLen irq) -- §2.7.7: report MMIO IRQ delivery
          | .queueFaulted reason cfgIrq => (ds3, .queueFaulted reason cfgIrq)
          | _ => (ds3, .servedSplit elem usedLen false) -- §2.7.7: non-notifying fallback preserves completed request
        | _ => (ds2, compOut) -- §2.1.2: propagate device or queue fault without notify
      | _ => (ds1, popOut) -- §2.7: propagate idle, blocked, or pop fault
  | .popPacked qIdx directDescs indDescs =>
    if isMmioQueueReadyForPop ds qIdx true && !proto.canStart ds.devState qIdx then
      (ds, .deferred)
    else
      stepMmioDevicePopPacked cfg pol ds qIdx directDescs indDescs
  | .completePacked qIdx bufferId =>
    stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId
  | .checkPackedNotify qIdx mode eventOff =>
    stepMmioDeviceCheckPackedNotify cfg pol ds qIdx mode eventOff
  | .servePacked qIdx directDescs indDescs mode eventOff =>
    if isMmioQueueReadyForPop ds qIdx true && !proto.canStart ds.devState qIdx then
      (ds, .deferred)
    else
      let (ds1, popOut) := stepMmioDevicePopPacked cfg pol ds qIdx directDescs indDescs
      match popOut with
      | .poppedPacked req =>
        let (ds2, compOut) := stepMmioDeviceCompletePacked proto cfg pol ds1 qIdx req.bufferId
        match compOut with
        | .completedPacked bid written usedIdx =>
          let (ds3, notifOut) := stepMmioDeviceCheckPackedNotify cfg pol ds2 qIdx mode eventOff
          match notifOut with
          | .notified _ irq => (ds3, .servedPacked bid written usedIdx irq) -- §2.8.10: report MMIO IRQ delivery
          | .queueFaulted reason cfgIrq => (ds3, .queueFaulted reason cfgIrq)
          | _ => (ds3, .servedPacked bid written usedIdx false) -- §2.8.10: non-notifying fallback preserves completed request
        | _ => (ds2, compOut) -- §2.1.2: propagate device or queue fault without notify
      | _ => (ds1, popOut) -- §2.8: propagate idle, blocked, or pop fault

/-- Execute one unified `MmioDeviceAction` on `ds : MmioDeviceState σ`
    (§2.2, §2.4, §2.5, §2.6.1, §3.1.1, §3.4.1, §4.2, §5):
    - Routes `.writeReg` at `offset ≥ 0x100` through `.configWrite`, centrally enforcing
      placeholder rejection, `hasConfigSpace`, `ConfigSpaceState.accessValid`,
      `!VIRTIO_STATUS_SUSPEND`, and exact `configSpace.bytes.length` preservation before `.handled`.
    - Rejects `.deviceUpdateConfig` on 0-byte config spaces (`!profile.hasConfigSpace`
      or empty `configSpace.deviceConfig`), preventing spurious `ConfigGeneration` bumps & IRQs.
    - Enforces `profile` feature rules (`definedDeviceFeatures` & `deviceFeatureDeps`)
      at `FEATURES_OK` (when `cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER`) before delegating
      to Phase 2 `stepMmioBridged`, then applies `proto.queueAllowedAfterFeatures` via
      `applyQueueFeatureMask`.
    - Invokes `proto.onEvent .reset` and restores `proto.initConfigBytes` on `Status = 0`, and invokes
      `.queueReset` on both `completeQueueReset` and stopped-queue MMIO ring/size
      reconfiguration (`isMmioQueueConfigOffset`). -/
def stepMmioDevice {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig)
    (pol : QueuePolicy)
    (ds : MmioDeviceState σ) : MmioDeviceAction → MmioDeviceState σ × MmioDeviceStepResult
  | .transport act memAvailIdx =>
    let handledCfgWrite? : Option (MmioDeviceState σ × MmioDeviceStepResult) :=
      match act with
      | .driver (.writeReg offset width val) =>
        if offset ≥ mmioRegisterLayout.size then
          let cfgOff := offset - mmioRegisterLayout.size
          match proto.onEvent (.configWrite cfg.offeredFeatures ds.bridged.transport.driverFeatures
              ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig cfgOff width val) ds.devState with
          | .delegateTransport => none
          | outcome =>
            if cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
              some (ds, .transportStep (.rejected .placeholderDevice ds.bridged.transport) none)
            else if !profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid cfgOff width then
              some (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)
            else
              match outcome with
              | .handled dev' none =>
                if statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND then
                  some (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
                else
                  some ({ ds with devState := dev' }, .transportStep (.ok ds.bridged.transport) none)
              | .handled dev' (some newBytes) =>
                if statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND then
                  some (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
                else if newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length then
                  some (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)
                else
                  let cs' := { ds.bridged.transport.configSpace with deviceConfig := newBytes }
                  let t' := { ds.bridged.transport with configSpace := cs' }
                  some ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
                    .transportStep (.ok t') none)
              | .rejectReadOnly =>
                some (ds, .transportStep (.rejected (.writeToReadOnlyRegister offset) ds.bridged.transport) none)
              | .rejectNotAllowed =>
                some (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
              | .delegateTransport => none -- §2.5: unreachable after outer match
        else none
      | _ => none
    match handledCfgWrite? with
    | some res => res
    | none =>
      let blockedZeroCfg :=
        match act with
        | .device (.updateConfig _ _) => -- §2.5, §5.4.4: zero-size config space forbids all device config updates
          !profile.hasConfigSpace || ds.bridged.transport.configSpace.deviceConfig.isEmpty
        | _ => false -- §4.2: non-config-update actions proceed
      let blockedProfileFeatures :=
        match act with
        | .driver (.writeReg offset width val) =>
          cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER &&
          offset == mmioOffset .status && width == 4 &&
          ds.bridged.transport.status == STATUS_INIT_DRIVER &&
          (val % U32_MOD) == STATUS_INIT_FEATURES_OK.toNat &&
          !(profile.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
            profile.acceptedFeaturesValid .mmio cfg.offeredFeatures
              ds.bridged.transport.driverFeatures cfg.featureDeps false)
        | _ => false -- §2.2: non-status writes do not negotiate FEATURES_OK
      if blockedZeroCfg then
        match act with
        | .device (.updateConfig offset newBytes) =>
          (ds, .transportStep (.rejected (.configOutOfBounds offset newBytes.length) ds.bridged.transport) none)
        | _ => (ds, .transportStep (.rejected (.configOutOfBounds 0 0) ds.bridged.transport) none) -- §2.5: unreachable fallback
      else if blockedProfileFeatures then
        (ds, .transportStep (.featuresRejected ds.bridged.transport) none)
      else
        let (b', tOut, kOut) := stepMmioBridged cfg pol ds.bridged act memAvailIdx
        let devState' :=
          match tOut, act with
          | .ok _, .driver (.writeReg offset width val) => -- §2.4, §3.1.1, §4.2.2.2: status = 0 resets device; FEATURES_OK commits negotiated features; paused-queue reconfig resets queue state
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
          | .ok _, .device (.completeQueueReset qIdx) => -- §2.6.1: per-queue reset invokes device hook, ignoring transport snapshot
            proto.onEvent (.queueReset qIdx) ds.devState
          | _, _ => -- §4.2: non-reset transport steps preserve device protocol state
            ds.devState
        let (bFinal, tOutFinal) :=
          match act, tOut with
          | .driver (.writeReg offset width val), .ok _ => -- §2.4, §3.1.1: ok status write ignores prior snapshot when updating config bytes or queue masks
            if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
              let initBytes := proto.initConfigBytes cfg.configSpaceSize
              if initBytes == b'.transport.configSpace.deviceConfig then
                (b', tOut)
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
              if qs' == b'.transport.queues then
                (b', tOut)
              else
                let t' := { b'.transport with queues := qs' }
                ({ b' with transport := t' }, .ok t')
            else
              (b', tOut)
          | _, _ => (b', tOut) -- §4.2: non-status or rejected MMIO outcomes leave bridged state untouched
        ({ bridged := bFinal, mem := ds.mem, devState := devState' }, .transportStep tOutFinal kOut)
  | .queue qAct =>
    let (ds', qOut) := stepMmioDeviceQueue proto cfg pol ds qAct
    (ds', .queueStep qOut)

/-- Execute a multi-step trace of `MmioDeviceAction`s starting from `ds`. -/
def runMmioDeviceTrace {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (cfg : MmioDeviceConfig)
    (pol : QueuePolicy)
    (ds : MmioDeviceState σ)
    (acts : List MmioDeviceAction) : MmioDeviceState σ × List MmioDeviceStepResult :=
  acts.foldl (fun (cur, acc) act =>
    let (cur', res) := stepMmioDevice profile proto cfg pol cur act
    (cur', acc ++ [res])) (ds, [])

/-! ## OASIS Chapter 5 Bridged Device Runtime Traceability Bindings -/

attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] stepPciDevice
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] stepMmioDevice

end LeanVirtio.Device
