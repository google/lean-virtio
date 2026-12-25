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
# Transport-Bridged OASIS VIRTIO 1.4 §5.3 Console Device (PCI & MMIO)

Instantiates the generic Phase 3 transport-bridged device runtime (`Device.Bridged`)
specifically for the OASIS VIRTIO 1.4 §5.3 Console Device (`Device.Console`):
- Compliant PCI (`mkConsolePciConfig`) and MMIO (`mkConsoleMmioConfig`, `deviceId = 3`)
  factories enforcing `2` (single-port) or `2 * maxNrPorts + 2` (multiport) virtqueues,
  12-byte configuration space (§5.3.4), and `VIRTIO_F_VERSION_1`
- Concrete `ConsolePciState` and `ConsoleMmioState` initialization, step, and trace entrypoints
- Pre-init emergency write helpers (`stepConsolePciEmergWrite`, `stepConsoleMmioEmergWrite`)
  implementing §5.3.4 / §5.3.5.1 (`AMB-CON-02`) without requiring `DRIVER_OK` or feature ack
-/

module

public import LeanVirtio.Spec.Device.Console.Protocol
public import LeanVirtio.Spec.Device.Runtime
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Compliant §5.3 Console PCI & MMIO Transport Config Factories -/

/-- Build a modern PCI transport configuration for an OASIS 1.4 §5.3 Console Device:
    `consoleNumQueues multiport maxNrPorts` virtqueues of size `queueMaxSize`,
    12-byte configuration space (§5.3.4), and `VIRTIO_F_VERSION_1 ||| extraFeatures`
    (automatically setting `VIRTIO_CONSOLE_F_MULTIPORT` when `multiport = true`). -/
def mkConsolePciConfig
    (ram : RamLayout)
    (queueMaxSize : Nat)
    (multiport : Bool := false)
    (maxNrPorts : Nat := 1)
    (extraFeatures : Nat := 0)
    (msixEnabled : Bool := false)
    (msixTableSize : Nat := 0)
    (sriovCap : Bool := false) : PciDeviceConfig :=
  let numQ := consoleNumQueues multiport maxNrPorts
  let mpBit := if multiport then featureBit VIRTIO_CONSOLE_F_MULTIPORT else 0
  { offeredFeatures := featureBit VIRTIO_F_VERSION_1 ||| mpBit ||| extraFeatures
    featureDeps     := []
    queueMaxSizes   := List.replicate numQ queueMaxSize
    ram             := ram
    msixEnabled     := msixEnabled
    msixTableSize   := msixTableSize
    configSpaceSize := CONSOLE_CONFIG_SPACE_SIZE
    sriovCap        := sriovCap
    adminQueueIndex := BitVec.ofNat 16 numQ
    adminQueueNum   := 0#16 }

/-- Build a modern MMIO v2 transport configuration for an OASIS 1.4 §5.3 Console Device:
    `deviceId := 3` (§5.3.1), `consoleNumQueues multiport maxNrPorts` virtqueues of size
    `queueMaxSize`, 12-byte configuration space (§5.3.4), and `VIRTIO_F_VERSION_1 ||| extraFeatures`. -/
def mkConsoleMmioConfig
    (ram : RamLayout)
    (queueMaxSize : Nat)
    (multiport : Bool := false)
    (maxNrPorts : Nat := 1)
    (extraFeatures : Nat := 0)
    (vendorId : BitVec 32 := 0#32) : MmioDeviceConfig :=
  let numQ := consoleNumQueues multiport maxNrPorts
  let mpBit := if multiport then featureBit VIRTIO_CONSOLE_F_MULTIPORT else 0
  { deviceId        := BitVec.ofNat 32 VIRTIO_DEV_ID_CONSOLE
    vendorId        := vendorId
    offeredFeatures := featureBit VIRTIO_F_VERSION_1 ||| mpBit ||| extraFeatures
    featureDeps     := []
    queueMaxSizes   := List.replicate numQ queueMaxSize
    ram             := ram
    configSpaceSize := CONSOLE_CONFIG_SPACE_SIZE }

/-- Combined Console + PCI transport configuration validity check (§5.3.2, §5.3.3, §5.3.4):
    enforces `1 ≤ conCfg.maxNrPorts < 2^32` (preventing both `maxNrPorts = 0` inconsistency and
    silent `BitVec 32` wrap), `consoleProfile.pciConfigValid pciCfg`, bidirectional agreement between
    `conCfg.multiport` and offered `VIRTIO_CONSOLE_F_MULTIPORT`, and exact §5.3.2 queue count
    agreement (`2` without multiport, `2 * maxNrPorts + 2 ≥ 4` with multiport). -/
def consolePciConfigValid (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) : Bool :=
  consoleConfigValid conCfg &&
  consoleProfile.pciConfigValid pciCfg &&
  (conCfg.multiport == hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_MULTIPORT) &&
  decide (pciCfg.queueMaxSizes.length = consoleNumQueues conCfg.multiport conCfg.maxNrPorts)

/-- Combined Console + MMIO transport configuration validity check (§5.3.2, §5.3.3, §5.3.4):
    enforces `1 ≤ conCfg.maxNrPorts < 2^32`, `consoleProfile.mmioConfigValid mmioCfg`,
    bidirectional agreement between `conCfg.multiport` and offered `VIRTIO_CONSOLE_F_MULTIPORT`,
    and exact §5.3.2 queue count agreement. -/
def consoleMmioConfigValid (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) : Bool :=
  consoleConfigValid conCfg &&
  consoleProfile.mmioConfigValid mmioCfg &&
  (conCfg.multiport == hasFeatureBit mmioCfg.offeredFeatures VIRTIO_CONSOLE_F_MULTIPORT) &&
  decide (mmioCfg.queueMaxSizes.length = consoleNumQueues conCfg.multiport conCfg.maxNrPorts)

/-! ## 2. Concrete PCI & MMIO Console Device Entrypoints -/

/-- Bridged PCI state specialized to the §5.3 Console Device. -/
abbrev ConsolePciState := PciDeviceState ConsoleState

/-- Bridged MMIO state specialized to the §5.3 Console Device. -/
abbrev ConsoleMmioState := MmioDeviceState ConsoleState

/-- Initial clean post-reset PCI Console Device state with encoded `virtio_console_config`
    (preserving any trailing `pciCfg.configSpaceSize` padding) populated in transport config space (§2.4, §4.1, §5.3.4). -/
def initConsolePciState
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0) :
    ConsolePciState :=
  initPciDeviceState (consoleProtocol conCfg) pciCfg mem

/-- Step a bridged PCI Console Device by one `PciDeviceAction` (§2.4, §4.1, §5.3.2, §5.3.4, §5.3.5.1):
    delegates directly to `stepPciDevice (consoleProtocol conCfg)`, which invokes
    `consoleOnConfigWrite`, `initConsoleConfigBytesPadded` on reset, and `queueAllowedAfterFeatures`
    on `FEATURES_OK` multiport fallback. -/
def stepConsolePci
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (act : PciDeviceAction) :
    ConsolePciState × PciDeviceStepResult :=
  stepPciDevice (consoleProtocol conCfg) pciCfg pol ds act

/-- Execute a multi-step trace on a bridged PCI Console Device. -/
def runConsolePciTrace
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (acts : List PciDeviceAction) :
    ConsolePciState × List PciDeviceStepResult :=
  runPciDeviceTrace (consoleProtocol conCfg) pciCfg pol ds acts

/-- Initial clean post-reset MMIO Console Device state with encoded `virtio_console_config`
    (preserving any trailing `mmioCfg.configSpaceSize` padding) populated in transport config space (§2.4, §4.2, §5.3.4). -/
def initConsoleMmioState
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0) :
    ConsoleMmioState :=
  initMmioDeviceState (consoleProtocol conCfg) mmioCfg mem

/-- Step a bridged MMIO Console Device by one `MmioDeviceAction` (§2.4, §4.2, §5.3.2, §5.3.4, §5.3.5.1):
    delegates directly to `stepMmioDevice (consoleProtocol conCfg)`, which enforces placeholder
    rejection, `consoleOnConfigWrite`, `initConsoleConfigBytesPadded` on reset, and
    `queueAllowedAfterFeatures` on `FEATURES_OK` multiport fallback. -/
def stepConsoleMmio
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (act : MmioDeviceAction) :
    ConsoleMmioState × MmioDeviceStepResult :=
  stepMmioDevice (consoleProtocol conCfg) mmioCfg pol ds act

/-- Execute a multi-step trace on a bridged MMIO Console Device. -/
def runConsoleMmioTrace
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (acts : List MmioDeviceAction) :
    ConsoleMmioState × List MmioDeviceStepResult :=
  runMmioDeviceTrace (consoleProtocol conCfg) mmioCfg pol ds acts

/-! ## 3. Pre-Init Emergency Write Helpers (`AMB-CON-02`, §5.3.4, §5.3.5.1) -/

/-- Outcome of a §5.3.5.1 `emerg_wr` write on PCI or MMIO. -/
inductive ConsoleEmergWriteOutcome where
  | written (ch : UInt8)
  | rejectedFeatureNotOffered
  | rejectedPlaceholderDevice
  | rejectedSuspended
  | rejectedBadAccess (offset width : Nat)
  deriving DecidableEq, Repr

/-- Execute a §5.3.5.1 `emerg_wr` write on a bridged PCI Console Device (`AMB-CON-02`):
    allowed even on an unconfigured device (`status = 0`) whenever `VIRTIO_CONSOLE_F_EMERG_WRITE`
    is offered, `VIRTIO_STATUS_SUSPEND` is NOT set (§3.4.1), and `(offset, width)` is a valid
    in-bounds aligned access to `emerg_wr`, updating `devState.emergLog` with the lower byte
    without mutating guest `ByteMem`. -/
def stepConsolePciEmergWrite
    (pciCfg : PciDeviceConfig) (ds : ConsolePciState) (offset width : Nat) (val : BitVec 32) :
    ConsolePciState × ConsoleEmergWriteOutcome :=
  if statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND then
    (ds, .rejectedSuspended)
  else if !hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE then
    (ds, .rejectedFeatureNotOffered)
  else if !ds.bridged.transport.configSpace.accessValid offset width ||
      !consoleEmergWriteAllowed pciCfg.offeredFeatures offset width then
    (ds, .rejectedBadAccess offset width)
  else
    let ch := consoleEmergWrByte val
    let dev' := applyConsoleEmergWrite ds.devState val
    ({ ds with devState := dev' }, .written ch)

/-- Execute a §5.3.5.1 `emerg_wr` write on a bridged MMIO Console Device (`AMB-CON-02`):
    rejects placeholder MMIO slots (`deviceId == 0`, §4.2.2.2) and suspended states (§3.4.1),
    and otherwise allows writes even on an unconfigured device (`status = 0`) whenever
    `VIRTIO_CONSOLE_F_EMERG_WRITE` is offered and `(offset, width)` is a valid in-bounds aligned
    access to `emerg_wr`, updating `devState.emergLog` with the lower byte without mutating
    guest `ByteMem`. -/
def stepConsoleMmioEmergWrite
    (mmioCfg : MmioDeviceConfig) (ds : ConsoleMmioState) (offset width : Nat) (val : BitVec 32) :
    ConsoleMmioState × ConsoleEmergWriteOutcome :=
  if mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
    (ds, .rejectedPlaceholderDevice)
  else if statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND then
    (ds, .rejectedSuspended)
  else if !hasFeatureBit mmioCfg.offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE then
    (ds, .rejectedFeatureNotOffered)
  else if !ds.bridged.transport.configSpace.accessValid offset width ||
      !consoleEmergWriteAllowed mmioCfg.offeredFeatures offset width then
    (ds, .rejectedBadAccess offset width)
  else
    let ch := consoleEmergWrByte val
    let dev' := applyConsoleEmergWrite ds.devState val
    ({ ds with devState := dev' }, .written ch)

/-! ## 4. Bridged Host-Side Console Control & RX Injection Actions (§5.3.6.2, §2.5) -/

/-- Host/device-side console actions bridged onto PCI or MMIO transport state:
    - `emitControl msg`: requires an operational (`isDeviceLive`) non-placeholder device; validates
      and enqueues a device-to-driver control message on `pendingControlRx`; when `msg = .resize 0 cols rows`
      AND `VIRTIO_CONSOLE_F_SIZE` was negotiated, atomically updates `cols`/`rows` in transport
      `configSpace` (bytes `0..3`), marks `configSpace` dirty, and delivers the config-change
      interrupt per §5.3.6.2 / §2.5 (rolling back `devState` if the config-space update fails).
    - `resizeSinglePort cols rows`: resizes port `0` in single-port mode (`!devState.multiport`)
      when live and `VIRTIO_CONSOLE_F_SIZE` is negotiated, keeping `devState.{cols,rows}` and
      `configSpace` synchronized and raising the config-change interrupt (§5.3.6 item 3).
    - `enqueueRx portId bs`: pushes host-to-guest input bytes into an existing `portId`'s pending
      receive queue once features are locked and the device is non-faulted (rejecting missing ports,
      placeholder slots, or pre-lock/faulted states). -/
inductive ConsoleHostAction where
  | emitControl (msg : ConsoleControlMsg)
  | resizeSinglePort (cols rows : BitVec 16)
  | enqueueRx (portId : Nat) (bs : List UInt8)
  deriving DecidableEq, Repr

/-- Outcome of executing one `ConsoleHostAction` on a bridged PCI or MMIO Console device. -/
inductive ConsoleHostActionOutcome where
  | controlEmitted (configUpdated : Bool)
  | controlRejected
  | rxEnqueued
  | rxRejected
  deriving DecidableEq, Repr

/-- Execute one host/device-side `ConsoleHostAction` on a bridged PCI Console device (§5.3.6.2, §2.5). -/
def stepConsolePciHost
    (pciCfg : PciDeviceConfig) (ds : ConsolePciState) (act : ConsoleHostAction) :
    ConsolePciState × ConsoleHostActionOutcome :=
  let t := ds.bridged.transport
  match act with
  | .enqueueRx portId bs =>
    if !t.featuresLocked ||
        statusHasBit t.status VIRTIO_STATUS_FAILED ||
        statusHasBit t.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
      (ds, .rxRejected)
    else
      match enqueueConsoleRxBytes? ds.devState portId bs with
      | none => (ds, .rxRejected)
      | some dev' => ({ ds with devState := dev' }, .rxEnqueued)
  | .resizeSinglePort cols rows =>
    if !isDeviceLive t.status || !hasFeatureBit t.driverFeatures VIRTIO_CONSOLE_F_SIZE then
      (ds, .controlRejected)
    else
      match resizeConsoleSinglePort ds.devState cols rows with
      | none => (ds, .controlRejected)
      | some dev' =>
        let sizeBytes := encodeLE16 cols ++ encodeLE16 rows
        match stepPci pciCfg t (.deviceUpdateConfig CONSOLE_CFG_OFF_COLS sizeBytes) with
        | .ok t' =>
          ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
            .controlEmitted true)
        -- §2.5 / §5.3.6: roll back `devState` if config-space update is rejected by PCI transport.
        | _ => (ds, .controlRejected)
  | .emitControl msg =>
    if !isDeviceLive t.status then
      (ds, .controlRejected)
    else
      match emitConsoleDeviceControl ds.devState msg with
      | none => (ds, .controlRejected)
      | some dev' =>
        match msg with
        | .resize pid cols rows =>
          if pid.toNat == 0 && hasFeatureBit t.driverFeatures VIRTIO_CONSOLE_F_SIZE then
            let sizeBytes := encodeLE16 cols ++ encodeLE16 rows
            match stepPci pciCfg t (.deviceUpdateConfig CONSOLE_CFG_OFF_COLS sizeBytes) with
            | .ok t' =>
              ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
                .controlEmitted true)
            -- §2.5 / §5.3.6.2: roll back `devState` if port-0 config-space sync is rejected by PCI transport.
            | _ => (ds, .controlRejected)
          else
            ({ ds with devState := dev' }, .controlEmitted false)
        -- §5.3.6.2: non-resize control events do not modify `virtio_console_config` bytes.
        | _ => ({ ds with devState := dev' }, .controlEmitted false)

/-- Execute one host/device-side `ConsoleHostAction` on a bridged MMIO Console device (§5.3.6.2, §2.5). -/
def stepConsoleMmioHost
    (mmioCfg : MmioDeviceConfig) (ds : ConsoleMmioState) (act : ConsoleHostAction) :
    ConsoleMmioState × ConsoleHostActionOutcome :=
  let t := ds.bridged.transport
  if mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
    match act with
    -- §4.2.2.2: placeholder MMIO slots reject RX injection regardless of port or payload.
    | .enqueueRx _ _ => (ds, .rxRejected)
    -- §4.2.2.2: placeholder MMIO slots reject single-port resize and control emission regardless of arguments.
    | .resizeSinglePort _ _ | .emitControl _ => (ds, .controlRejected)
  else
    match act with
    | .enqueueRx portId bs =>
      if !t.featuresLocked ||
          statusHasBit t.status VIRTIO_STATUS_FAILED ||
          statusHasBit t.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
        (ds, .rxRejected)
      else
        match enqueueConsoleRxBytes? ds.devState portId bs with
        | none => (ds, .rxRejected)
        | some dev' => ({ ds with devState := dev' }, .rxEnqueued)
    | .resizeSinglePort cols rows =>
      if !isDeviceLive t.status || !hasFeatureBit t.driverFeatures VIRTIO_CONSOLE_F_SIZE then
        (ds, .controlRejected)
      else
        match resizeConsoleSinglePort ds.devState cols rows with
        | none => (ds, .controlRejected)
        | some dev' =>
          let sizeBytes := encodeLE16 cols ++ encodeLE16 rows
          match stepMmio mmioCfg t (.deviceUpdateConfig CONSOLE_CFG_OFF_COLS sizeBytes) with
          | .ok t' =>
            ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
              .controlEmitted true)
          -- §2.5 / §5.3.6: roll back `devState` if config-space update is rejected by MMIO transport.
          | _ => (ds, .controlRejected)
    | .emitControl msg =>
      if !isDeviceLive t.status then
        (ds, .controlRejected)
      else
        match emitConsoleDeviceControl ds.devState msg with
        | none => (ds, .controlRejected)
        | some dev' =>
          match msg with
          | .resize pid cols rows =>
            if pid.toNat == 0 && hasFeatureBit t.driverFeatures VIRTIO_CONSOLE_F_SIZE then
              let sizeBytes := encodeLE16 cols ++ encodeLE16 rows
              match stepMmio mmioCfg t (.deviceUpdateConfig CONSOLE_CFG_OFF_COLS sizeBytes) with
              | .ok t' =>
                ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
                  .controlEmitted true)
              -- §2.5 / §5.3.6.2: roll back `devState` if port-0 config-space sync is rejected by MMIO transport.
              | _ => (ds, .controlRejected)
            else
              ({ ds with devState := dev' }, .controlEmitted false)
          -- §5.3.6.2: non-resize control events do not modify `virtio_console_config` bytes.
          | _ => ({ ds with devState := dev' }, .controlEmitted false)

/-! ## OASIS §5.3 Bridged Traceability Bindings -/

attribute [oasis "console.emerg.allow_unconfigured_write" definition] stepConsolePciEmergWrite
attribute [oasis "console.emerg.allow_unconfigured_write" definition] stepConsoleMmioEmergWrite

attribute [oasis "console.ports.one_or_more_and_queues" definition] mkConsolePciConfig
attribute [oasis "console.ports.one_or_more_and_queues" definition] mkConsoleMmioConfig
attribute [oasis "console.ports.one_or_more_and_queues" definition] consolePciConfigValid
attribute [oasis "console.ports.one_or_more_and_queues" definition] consoleMmioConfigValid

attribute [oasis "console.multiport.multiple_console_ports" definition] configureConsoleFeatures
attribute [oasis "console.multiport.multiple_console_ports" definition] stepConsolePciHost
attribute [oasis "console.multiport.multiple_console_ports" definition] stepConsoleMmioHost
attribute [oasis "console.multiport.init_handshake_order" definition] configureConsoleFeatures
attribute [oasis "console.multiport.init_handshake_order" definition] stepConsolePciHost
attribute [oasis "console.multiport.init_handshake_order" definition] stepConsoleMmioHost
attribute [oasis "console.multiport.device_add_unique_and_bounded" definition] configureConsoleFeatures
attribute [oasis "console.multiport.device_remove_existing_only" definition] configureConsoleFeatures
attribute [oasis "console.multiport.driver_device_ready" definition] configureConsoleFeatures
attribute [oasis "console.multiport.console_port_open_response" definition] configureConsoleFeatures

attribute [oasis "console.conformance.driver_and_device_clauses" definition] mkConsolePciConfig
attribute [oasis "console.conformance.driver_and_device_clauses" definition] mkConsoleMmioConfig
attribute [oasis "console.conformance.driver_and_device_clauses" definition] initConsolePciState
attribute [oasis "console.conformance.driver_and_device_clauses" definition] stepConsolePci
attribute [oasis "console.conformance.driver_and_device_clauses" definition] runConsolePciTrace
attribute [oasis "console.conformance.driver_and_device_clauses" definition] initConsoleMmioState
attribute [oasis "console.conformance.driver_and_device_clauses" definition] stepConsoleMmio
attribute [oasis "console.conformance.driver_and_device_clauses" definition] runConsoleMmioTrace

end LeanVirtio.Device
