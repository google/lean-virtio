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
# Transport-Bridged OASIS VIRTIO 1.4 §5.4 Entropy Device (PCI & MMIO)

Instantiates the generic Phase 3 transport-bridged device runtime (`Device.Bridged`)
specifically for the OASIS VIRTIO 1.4 §5.4 Entropy Device (`Device.Entropy`):
- Compliant PCI (`mkEntropyPciConfig`) and MMIO (`mkEntropyMmioConfig`, `deviceId = 4`)
  factories enforcing 1 virtqueue (`requestq`), `0`-byte config space (§5.4.4), and
  `VIRTIO_F_VERSION_1`
- Concrete `EntropyPciState` and `EntropyMmioState` step/trace entrypoints
- Explicit-payload completion helpers (`stepEntropyPciExplicitFill`, `stepEntropyMmioExplicitFill`)
  supporting granular interactive Split & Packed request traces without duplicating spec logic
-/

module

public import LeanVirtio.Spec.Device.Entropy.Protocol
public import LeanVirtio.Spec.Device.Runtime
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Compliant §5.4 Entropy PCI & MMIO Transport Config Factories -/

/-- Build a modern PCI transport configuration for an OASIS 1.4 §5.4 Entropy Device:
    1 virtqueue (`[queueMaxSize]`), `0`-byte device-specific configuration space (§5.4.4),
    and `VIRTIO_F_VERSION_1 ||| extraFeatures`. -/
def mkEntropyPciConfig
    (ram : RamLayout)
    (queueMaxSize : Nat)
    (extraFeatures : Nat := 0)
    (msixEnabled : Bool := false)
    (msixTableSize : Nat := 0)
    (sriovCap : Bool := false) : PciDeviceConfig :=
  { offeredFeatures := featureBit VIRTIO_F_VERSION_1 ||| extraFeatures
    featureDeps     := []
    queueMaxSizes   := [queueMaxSize]
    ram             := ram
    msixEnabled     := msixEnabled
    msixTableSize   := msixTableSize
    configSpaceSize := 0
    sriovCap        := sriovCap
    adminQueueIndex := 1#16
    adminQueueNum   := 0#16 }

/-- Build a modern MMIO v2 transport configuration for an OASIS 1.4 §5.4 Entropy Device:
    `deviceId := 4` (§5.4.1), 1 virtqueue (`[queueMaxSize]`), `0`-byte configuration space (§5.4.4),
    and `VIRTIO_F_VERSION_1 ||| extraFeatures`. -/
def mkEntropyMmioConfig
    (ram : RamLayout)
    (queueMaxSize : Nat)
    (extraFeatures : Nat := 0)
    (vendorId : BitVec 32 := 0#32) : MmioDeviceConfig :=
  { deviceId        := BitVec.ofNat 32 VIRTIO_DEV_ID_ENTROPY
    vendorId        := vendorId
    offeredFeatures := featureBit VIRTIO_F_VERSION_1 ||| extraFeatures
    featureDeps     := []
    queueMaxSizes   := [queueMaxSize]
    ram             := ram
    configSpaceSize := 0 }

/-! ## 2. Concrete PCI & MMIO Entropy Device Entrypoints -/

/-- Bridged PCI state specialized to the §5.4 Entropy Device. -/
abbrev EntropyPciState := PciDeviceState EntropyState

/-- Bridged MMIO state specialized to the §5.4 Entropy Device. -/
abbrev EntropyMmioState := MmioDeviceState EntropyState

/-- Initial clean post-reset PCI Entropy Device state (§2.4, §4.1, §5.4). -/
def initEntropyPciState
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0) :
    EntropyPciState :=
  initPciDeviceState (entropyProtocol entCfg) pciCfg mem

/-- Step a bridged PCI Entropy Device by one `PciDeviceAction`. -/
def stepEntropyPci
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyPciState) (act : PciDeviceAction) :
    EntropyPciState × PciDeviceStepResult :=
  stepPciDevice entropyProfile (entropyProtocol entCfg) pciCfg pol ds act

/-- Execute a multi-step trace on a bridged PCI Entropy Device. -/
def runEntropyPciTrace
    (entCfg : EntropyConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyPciState) (acts : List PciDeviceAction) :
    EntropyPciState × List PciDeviceStepResult :=
  runPciDeviceTrace entropyProfile (entropyProtocol entCfg) pciCfg pol ds acts

/-- Initial clean post-reset MMIO Entropy Device state (§2.4, §4.2, §5.4). -/
def initEntropyMmioState
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0) :
    EntropyMmioState :=
  initMmioDeviceState (entropyProtocol entCfg) mmioCfg mem

/-- Step a bridged MMIO Entropy Device by one `MmioDeviceAction`. -/
def stepEntropyMmio
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyMmioState) (act : MmioDeviceAction) :
    EntropyMmioState × MmioDeviceStepResult :=
  stepMmioDevice entropyProfile (entropyProtocol entCfg) mmioCfg pol ds act

/-- Execute a multi-step trace on a bridged MMIO Entropy Device. -/
def runEntropyMmioTrace
    (entCfg : EntropyConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : EntropyMmioState) (acts : List MmioDeviceAction) :
    EntropyMmioState × List MmioDeviceStepResult :=
  runMmioDeviceTrace entropyProfile (entropyProtocol entCfg) mmioCfg pol ds acts

/-! ## 3. Explicit-Payload Completion Helpers for Interactive Split/Packed Traces (§5.4.6) -/

/-- Outcome of completing an in-flight `requestq` descriptor chain with an explicit caller-supplied
    random byte payload and `reportedUsedLen` (§5.4.6, §2.7.8.2, §2.8.4). -/
inductive EntropyExplicitFillOutcome where
  | blockedNotOperational
  | blockedQueueDisabled
  | invalidQueueOrMode
  | completedSplit (elem : UsedElem) (usedLen : Nat)
  | completedPacked (bufferId : Nat) (usedLen : Nat) (usedIdx : PackedIndex)
  | queueFaulted (reason : QueueFaultReason) (cfgIrqDelivered : Bool)
  | entropyFaulted (err : EntropyRequestError) (cfgIrqDelivered : Bool)
  deriving DecidableEq, Repr

/-- Complete an in-flight `requestq` (queue `0`) request `reqId` on a bridged PCI Entropy Device
    using an explicit `(payload, reportedUsedLen)` pair, validating §5.4.6.1 / §5.4.6.2 / §2.7.8.2
    before mutating guest `ByteMem` and propagating any fault into `DEVICE_NEEDS_RESET` (§2.1.2). -/
def stepEntropyPciExplicitFill
    (pciCfg : PciDeviceConfig)
    (pol : QueuePolicy)
    (entPol : EntropyPolicy)
    (ds : EntropyPciState)
    (reqId : Nat)
    (payload : List UInt8)
    (reportedUsedLen : Nat) : EntropyPciState × EntropyExplicitFillOutcome :=
  let statusOk :=
    isDeviceLive ds.bridged.transport.status ||
    isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition
  match ds.bridged.transport.queues[ENTROPY_REQUESTQ]? with
  | none =>
    if !statusOk then
      (ds, .blockedNotOperational)
    else
      (ds, .invalidQueueOrMode)
  | some q =>
    if !canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0))
        ds.bridged.transport.suspendTransition then
      if !statusOk then
        (ds, .blockedNotOperational)
      else
        (ds, .blockedQueueDisabled)
    else
      match lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ with
      | some (.split st) =>
        if st.needsReset then
          (ds, .blockedNotOperational)
        else if reqId ≥ U16_MOD then
          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation
          let (b', cfgIrq) := latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ
          ({ ds with bridged := b' }, .queueFaulted (.invalidCompletionId reqId) cfgIrq)
        else
          let head16 := BitVec.ofNat 16 reqId
          match lookupSplitInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ head16 with
          | none =>
            let (b', out) := stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ
              (.split (.completeUsed head16 0))
            match out with
            | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: fault ignores used-IRQ and needsReset flags
              ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
            | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.7: fallback for unexpected non-fault outcome
          | some req =>
            if st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some req.headIdx) then
              let (b', out) := stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ
                (.split (.completeUsed req.headIdx 0))
              match out with
              | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.7.9: in-order fault ignores used-IRQ flag
                ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
              | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.7.9: fallback for unexpected non-fault outcome
            else
              let fillRes := execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen
              match fillRes.error with
              | some err =>
                let (b', cfgIrq) := latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ
                ({ ds with bridged := b' }, .entropyFaulted err cfgIrq)
              | none =>
                let (b', out) := stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ
                  (.split (.completeUsed req.headIdx reportedUsedLen))
                match out with
                | .splitStep (.completed elem _) _ _ _ => -- §2.7.8.2: commit ignores non-fault bridge flags
                  let dev' : EntropyState :=
                    { cursor           := ds.devState.cursor + reportedUsedLen
                      totalBytesServed := ds.devState.totalBytesServed + reportedUsedLen
                      requestsServed   := ds.devState.requestsServed + 1 }
                  ({ bridged := b', mem := fillRes.mem', devState := dev' }, .completedSplit elem reportedUsedLen)
                | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: completion fault discards guest ByteMem mutation
                  ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
                | _ => -- §2.7: fallback leaves guest ByteMem untouched
                  ({ ds with bridged := b' }, .invalidQueueOrMode)
      | some (.packed st) =>
        if st.needsReset then
          (ds, .blockedNotOperational)
        else
          match lookupPackedInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ reqId with
          | none =>
            let (b', out) := stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ
              (.packed (.completeUsed reqId 0))
            match out with
            | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: fault ignores used-IRQ and needsReset flags
              ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
            | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.8: fallback for unexpected non-fault outcome
          | some req =>
            if st.cfg.features.inOrder && (st.inFlight.head?.map PackedInFlightReq.bufferId != some req.bufferId) then
              let (b', out) := stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ
                (.packed (.completeUsed req.bufferId 0))
              match out with
              | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.8.8: in-order fault ignores used-IRQ flag
                ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
              | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.8.8: fallback for unexpected non-fault outcome
            else
              let fillRes := execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen
              match fillRes.error with
              | some err =>
                let (b', cfgIrq) := latchPciDeviceFault pciCfg ds.bridged ENTROPY_REQUESTQ
                ({ ds with bridged := b' }, .entropyFaulted err cfgIrq)
              | none =>
                let (b', out) := stepPciBridgedQueueOp pciCfg pol ds.bridged ENTROPY_REQUESTQ
                  (.packed (.completeUsed req.bufferId reportedUsedLen))
                match out with
                | .packedStep (.completed bid written usedIdx) _ _ _ => -- §2.8.4: commit ignores non-fault bridge flags
                  let dev' : EntropyState :=
                    { cursor           := ds.devState.cursor + written
                      totalBytesServed := ds.devState.totalBytesServed + written
                      requestsServed   := ds.devState.requestsServed + 1 }
                  ({ bridged := b', mem := fillRes.mem', devState := dev' }, .completedPacked bid written usedIdx)
                | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: completion fault discards guest ByteMem mutation
                  ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
                | _ => -- §2.8: fallback leaves guest ByteMem untouched
                  ({ ds with bridged := b' }, .invalidQueueOrMode)
      | none =>
        (ds, .invalidQueueOrMode)

/-- Complete an in-flight `requestq` (queue `0`) request `reqId` on a bridged MMIO Entropy Device
    using an explicit `(payload, reportedUsedLen)` pair, validating §5.4.6.1 / §5.4.6.2 / §2.7.8.2
    before mutating guest `ByteMem` and propagating any fault into `DEVICE_NEEDS_RESET` (§2.1.2). -/
def stepEntropyMmioExplicitFill
    (mmioCfg : MmioDeviceConfig)
    (pol : QueuePolicy)
    (entPol : EntropyPolicy)
    (ds : EntropyMmioState)
    (reqId : Nat)
    (payload : List UInt8)
    (reportedUsedLen : Nat) : EntropyMmioState × EntropyExplicitFillOutcome :=
  let statusOk :=
    isDeviceLive ds.bridged.transport.status ||
    isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition
  match ds.bridged.transport.queues[ENTROPY_REQUESTQ]? with
  | none =>
    if !statusOk then
      (ds, .blockedNotOperational)
    else
      (ds, .invalidQueueOrMode)
  | some q =>
    if !canStepBridgedQueue ds.bridged.transport.status q (.split (.completeUsed 0 0))
        ds.bridged.transport.suspendTransition then
      if !statusOk then
        (ds, .blockedNotOperational)
      else
        (ds, .blockedQueueDisabled)
    else
      match lookupActiveQueue ds.bridged.activeQueues ENTROPY_REQUESTQ with
      | some (.split st) =>
        if st.needsReset then
          (ds, .blockedNotOperational)
        else if reqId ≥ U16_MOD then
          -- §2.7.8.2, §2.1.2: Split descriptor IDs are 16-bit; reject out-of-range reqId without BitVec 16 truncation
          let (b', cfgIrq) := latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ
          ({ ds with bridged := b' }, .queueFaulted (.invalidCompletionId reqId) cfgIrq)
        else
          let head16 := BitVec.ofNat 16 reqId
          match lookupSplitInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ head16 with
          | none =>
            let (b', out) := stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ
              (.split (.completeUsed head16 0))
            match out with
            | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: fault ignores used-IRQ and needsReset flags
              ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
            | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.7: fallback for unexpected non-fault outcome
          | some req =>
            if st.cfg.features.inOrder && (st.inFlight.head?.map SplitInFlightReq.headIdx != some req.headIdx) then
              let (b', out) := stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ
                (.split (.completeUsed req.headIdx 0))
              match out with
              | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.7.9: in-order fault ignores used-IRQ flag
                ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
              | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.7.9: fallback for unexpected non-fault outcome
            else
              let fillRes := execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen
              match fillRes.error with
              | some err =>
                let (b', cfgIrq) := latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ
                ({ ds with bridged := b' }, .entropyFaulted err cfgIrq)
              | none =>
                let (b', out) := stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ
                  (.split (.completeUsed req.headIdx reportedUsedLen))
                match out with
                | .splitStep (.completed elem _) _ _ _ => -- §2.7.8.2: commit ignores non-fault bridge flags
                  let dev' : EntropyState :=
                    { cursor           := ds.devState.cursor + reportedUsedLen
                      totalBytesServed := ds.devState.totalBytesServed + reportedUsedLen
                      requestsServed   := ds.devState.requestsServed + 1 }
                  ({ bridged := b', mem := fillRes.mem', devState := dev' }, .completedSplit elem reportedUsedLen)
                | .splitStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: completion fault discards guest ByteMem mutation
                  ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
                | _ => -- §2.7: fallback leaves guest ByteMem untouched
                  ({ ds with bridged := b' }, .invalidQueueOrMode)
      | some (.packed st) =>
        if st.needsReset then
          (ds, .blockedNotOperational)
        else
          match lookupPackedInFlight ds.bridged.activeQueues ENTROPY_REQUESTQ reqId with
          | none =>
            let (b', out) := stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ
              (.packed (.completeUsed reqId 0))
            match out with
            | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: fault ignores used-IRQ and needsReset flags
              ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
            | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.8: fallback for unexpected non-fault outcome
          | some req =>
            if st.cfg.features.inOrder && (st.inFlight.head?.map PackedInFlightReq.bufferId != some req.bufferId) then
              let (b', out) := stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ
                (.packed (.completeUsed req.bufferId 0))
              match out with
              | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.8.8: in-order fault ignores used-IRQ flag
                ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
              | _ => ({ ds with bridged := b' }, .invalidQueueOrMode) -- §2.8.8: fallback for unexpected non-fault outcome
            else
              let fillRes := execEntropyExplicitFill entPol ds.mem req.readable req.writable payload reportedUsedLen
              match fillRes.error with
              | some err =>
                let (b', cfgIrq) := latchMmioDeviceFault mmioCfg ds.bridged ENTROPY_REQUESTQ
                ({ ds with bridged := b' }, .entropyFaulted err cfgIrq)
              | none =>
                let (b', out) := stepMmioBridgedQueueOp mmioCfg pol ds.bridged ENTROPY_REQUESTQ
                  (.packed (.completeUsed req.bufferId reportedUsedLen))
                match out with
                | .packedStep (.completed bid written usedIdx) _ _ _ => -- §2.8.4: commit ignores non-fault bridge flags
                  let dev' : EntropyState :=
                    { cursor           := ds.devState.cursor + written
                      totalBytesServed := ds.devState.totalBytesServed + written
                      requestsServed   := ds.devState.requestsServed + 1 }
                  ({ bridged := b', mem := fillRes.mem', devState := dev' }, .completedPacked bid written usedIdx)
                | .packedStep (.faultTriggered reason) _ _ cfgIrq => -- §2.1.2: completion fault discards guest ByteMem mutation
                  ({ ds with bridged := b' }, .queueFaulted reason cfgIrq)
                | _ => -- §2.8: fallback leaves guest ByteMem untouched
                  ({ ds with bridged := b' }, .invalidQueueOrMode)
      | none =>
        (ds, .invalidQueueOrMode)

/-! ## OASIS §5.4 Bridged Traceability Bindings -/

attribute [oasis "entropy.profile.id_and_single_requestq" definition] mkEntropyPciConfig
attribute [oasis "entropy.profile.id_and_single_requestq" definition] mkEntropyMmioConfig

attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] mkEntropyPciConfig
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] mkEntropyMmioConfig
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] stepEntropyPci
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] stepEntropyMmio
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] stepEntropyPciExplicitFill
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] stepEntropyMmioExplicitFill

end LeanVirtio.Device
