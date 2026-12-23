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

/-- Initial 12-byte little-endian `virtio_console_config` image for `conCfg` (§5.3.4). -/
def initConsoleConfigBytes (conCfg : ConsoleConfig) : List UInt8 :=
  encodeConsoleConfig
    { cols       := conCfg.initialCols
      rows       := conCfg.initialRows
      maxNrPorts := BitVec.ofNat 32 (max 1 conCfg.maxNrPorts)
      emergWr    := 0 }

/-- Initial `virtio_console_config` image preserving any §2.5.1 trailing config-space padding
    when `configSpaceSize > CONSOLE_CONFIG_SPACE_SIZE`. -/
def initConsoleConfigBytesPadded (conCfg : ConsoleConfig) (configSpaceSize : Nat) : List UInt8 :=
  let base := initConsoleConfigBytes conCfg
  if configSpaceSize > base.length then
    base ++ List.replicate (configSpaceSize - base.length) 0
  else
    base

/-- §5.3.2: When a multiport-capable Console device locks features WITHOUT `VIRTIO_CONSOLE_F_MULTIPORT`,
    mark queues `≥ 2` unavailable (`maxSize := 0, size := 0`) at the transport layer so queue
    discovery, configuration, enablement, notifications, and bridged pop are all rejected. -/
def disableNonPort0Queues (queues : List QueueSlotConfig) : List QueueSlotConfig :=
  queues.mapIdx fun idx q =>
    if idx < CONSOLE_MIN_QUEUES then q else { q with maxSize := 0, size := 0 }

/-- Initial clean post-reset PCI Console Device state with encoded `virtio_console_config`
    (preserving any trailing `pciCfg.configSpaceSize` padding) populated in transport config space (§2.4, §4.1, §5.3.4). -/
def initConsolePciState
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0) :
    ConsolePciState :=
  let ds0 := initPciDeviceState (consoleProtocol conCfg) pciCfg mem
  let cs' := { ds0.bridged.transport.configSpace with
    deviceConfig := initConsoleConfigBytesPadded conCfg pciCfg.configSpaceSize }
  { ds0 with bridged := { ds0.bridged with transport := { ds0.bridged.transport with configSpace := cs' } } }

/-- Step a bridged PCI Console Device by one `PciDeviceAction` (§2.4, §4.1, §5.3.2, §5.3.4, §5.3.5.1):
    - Routes `.writeDeviceConfig` through Console config-space write rules, validating width (`1/2/4`),
      natural alignment, and `configSpace.deviceConfig.length` bounds via `ConfigSpaceState.accessValid` first:
      * Offset `8` (`emerg_wr`, width `4`) is allowed even before `FEATURES_OK`/`DRIVER_OK`
        whenever `VIRTIO_CONSOLE_F_EMERG_WRITE` is offered (and not `SUSPEND`), logging the lower
        byte into `devState.emergLog` without mutating `configSpace` or guest `ByteMem`.
      * Read-only fields `cols` (`0..1`), `rows` (`2..3`), and `max_nr_ports` (`4..7`) are
        protected against driver writes (`.readOnlyRegister`).
    - On `FEATURES_OK` lock without `VIRTIO_CONSOLE_F_MULTIPORT`, marks queues `≥ 2` unavailable
      (`maxSize := 0`) at the transport layer (§5.3.2).
    - Restores initial encoded `virtio_console_config` bytes (with `pciCfg.configSpaceSize` padding)
      upon `device_status = 0` reset (§2.4). -/
def stepConsolePci
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (act : PciDeviceAction) :
    ConsolePciState × PciDeviceStepResult :=
  match act with
  -- §5.3.4 / §5.3.5.1: kick payload is unused on device-config writes.
  | .transport (.writeDeviceConfig offset width val) _ =>
    if !ds.bridged.transport.configSpace.accessValid offset width then
      (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)
    else if offset == consoleConfigLayout.offsetOf .emergWr (by decide) then
      if !statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
          consoleEmergWriteAllowed pciCfg.offeredFeatures offset width then
        let dev' := applyConsoleEmergWrite ds.devState (BitVec.ofNat 32 val)
        ({ ds with devState := dev' }, .transportStep (.ok ds.bridged.transport) none)
      else
        (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
    else if offset < consoleConfigLayout.offsetOf .emergWr (by decide) then
      (ds, .transportStep (.rejected (.readOnlyRegister offset) ds.bridged.transport) none)
    else
      (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
  -- §2.4 / §5.3.2 / §5.3.4: handle `device_status = 0` reset and `FEATURES_OK` multiport fallback.
  | .transport (.writeCommon offset width val) memAvailIdx =>
    if offset == pciCommonOffset .deviceStatus && width == 1 && val == 0 then
      let (ds1, res) := stepPciDevice (consoleProtocol conCfg) pciCfg pol ds
        (.transport (.writeCommon offset width val) memAvailIdx)
      match res with
      -- §2.4: successful reset ignores previous transport snapshot and optional kick outcome.
      | .transportStep (.ok _) _ =>
        let cs' := { ds1.bridged.transport.configSpace with
          deviceConfig := initConsoleConfigBytesPadded conCfg pciCfg.configSpaceSize }
        let t' := { ds1.bridged.transport with configSpace := cs' }
        let ds2 := { ds1 with bridged := { ds1.bridged with transport := t' } }
        (ds2, .transportStep (.ok t') none)
      -- §2.4: non-ok outcomes preserve `ds1` and `res` unchanged.
      | _ => (ds1, res)
    else if conCfg.multiport && offset == pciCommonOffset .deviceStatus && width == 1 &&
        val == STATUS_INIT_FEATURES_OK.toNat then
      let (ds1, res) := stepPciDevice (consoleProtocol conCfg) pciCfg pol ds
        (.transport (.writeCommon offset width val) memAvailIdx)
      if ds.bridged.transport.status == STATUS_INIT_DRIVER &&
          !ds.bridged.transport.featuresLocked &&
          !hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_CONSOLE_F_MULTIPORT then
        match res with
        -- §5.3.2: on successful `FEATURES_OK` without multiport, disable queues `≥ 2` (ignoring previous snapshot).
        | .transportStep (.ok _) kOut =>
          let t' := { ds1.bridged.transport with
            queues := disableNonPort0Queues ds1.bridged.transport.queues }
          let ds2 := { ds1 with bridged := { ds1.bridged with transport := t' } }
          (ds2, .transportStep (.ok t') kOut)
        -- §5.3.2: rejected or non-ok status writes preserve `ds1` and `res` unchanged.
        | _ => (ds1, res)
      else
        (ds1, res)
    else
      stepPciDevice (consoleProtocol conCfg) pciCfg pol ds
        (.transport (.writeCommon offset width val) memAvailIdx)
  -- §2.4 / §4.1: all other actions delegate directly to the generic PCI device runtime.
  | _ =>
    stepPciDevice (consoleProtocol conCfg) pciCfg pol ds act

/-- Execute a multi-step trace on a bridged PCI Console Device. -/
def runConsolePciTrace
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : ConsolePciState) (acts : List PciDeviceAction) :
    ConsolePciState × List PciDeviceStepResult :=
  acts.foldl (fun (cur, acc) act =>
    let (cur', res) := stepConsolePci conCfg pciCfg pol cur act
    (cur', acc ++ [res])) (ds, [])

/-- Initial clean post-reset MMIO Console Device state with encoded `virtio_console_config`
    (preserving any trailing `mmioCfg.configSpaceSize` padding) populated in transport config space (§2.4, §4.2, §5.3.4). -/
def initConsoleMmioState
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0) :
    ConsoleMmioState :=
  let ds0 := initMmioDeviceState (consoleProtocol conCfg) mmioCfg mem
  let cs' := { ds0.bridged.transport.configSpace with
    deviceConfig := initConsoleConfigBytesPadded conCfg mmioCfg.configSpaceSize }
  { ds0 with bridged := { ds0.bridged with transport := { ds0.bridged.transport with configSpace := cs' } } }

/-- Step a bridged MMIO Console Device by one `MmioDeviceAction` (§2.4, §4.2, §5.3.2, §5.3.4, §5.3.5.1):
    - Routes `.writeReg` at `offset ≥ 0x100` through Console config-space write rules (enforcing
      `deviceId ≠ 0` placeholder rejection, `ConfigSpaceState.accessValid` width/alignment/bounds,
      pre-init `emerg_wr` logging into `devState.emergLog` when `VIRTIO_CONSOLE_F_EMERG_WRITE` is
      offered and not `SUSPEND`, and RO protection for `cols`/`rows`/`max_nr_ports`).
    - On `FEATURES_OK` lock without `VIRTIO_CONSOLE_F_MULTIPORT`, marks queues `≥ 2` unavailable
      (`maxSize := 0`) at the transport layer (§5.3.2).
    - Restores initial encoded `virtio_console_config` bytes (with `mmioCfg.configSpaceSize` padding)
      upon `Status = 0` reset (§2.4). -/
def stepConsoleMmio
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (act : MmioDeviceAction) :
    ConsoleMmioState × MmioDeviceStepResult :=
  match act with
  -- §4.2 / §5.3.4 / §5.3.5.1: kick payload is unused on MMIO register writes.
  | .transport (.writeReg offset width val) _ =>
    if offset ≥ mmioRegisterLayout.size then
      if mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
        (ds, .transportStep (.rejected .placeholderDevice ds.bridged.transport) none)
      else
        let cfgOff := offset - mmioRegisterLayout.size
        if !ds.bridged.transport.configSpace.accessValid cfgOff width then
          (ds, .transportStep (.rejected (.configOutOfBounds offset width) ds.bridged.transport) none)
        else if cfgOff == consoleConfigLayout.offsetOf .emergWr (by decide) then
          if !statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
              consoleEmergWriteAllowed mmioCfg.offeredFeatures cfgOff width then
            let dev' := applyConsoleEmergWrite ds.devState (BitVec.ofNat 32 val)
            ({ ds with devState := dev' }, .transportStep (.ok ds.bridged.transport) none)
          else
            (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
        else if cfgOff < consoleConfigLayout.offsetOf .emergWr (by decide) then
          (ds, .transportStep (.rejected (.writeToReadOnlyRegister offset) ds.bridged.transport) none)
        else
          (ds, .transportStep (.rejected (.configAccessNotAllowed ds.bridged.transport.status) ds.bridged.transport) none)
    else
      if offset == mmioOffset .status && width == 4 && val % U32_MOD == 0 then
        let (ds1, res) := stepMmioDevice (consoleProtocol conCfg) mmioCfg pol ds act
        match res with
        -- §2.4 / §5.3.4: on successful `Status = 0` reset, restore initial config space.
        | .transportStep (.ok _) _ =>
          let cs' := { ds1.bridged.transport.configSpace with
            deviceConfig := initConsoleConfigBytesPadded conCfg mmioCfg.configSpaceSize }
          let t' := { ds1.bridged.transport with configSpace := cs' }
          let ds2 := { ds1 with bridged := { ds1.bridged with transport := t' } }
          (ds2, .transportStep (.ok t') none)
        -- §2.4: non-ok outcomes preserve `ds1` and `res` unchanged.
        | _ => (ds1, res)
      else if conCfg.multiport && offset == mmioOffset .status && width == 4 &&
          val % U32_MOD == STATUS_INIT_FEATURES_OK.toNat then
        let (ds1, res) := stepMmioDevice (consoleProtocol conCfg) mmioCfg pol ds act
        if ds.bridged.transport.status == STATUS_INIT_DRIVER &&
            !ds.bridged.transport.featuresLocked &&
            !hasFeatureBit ds.bridged.transport.driverFeatures VIRTIO_CONSOLE_F_MULTIPORT then
          match res with
          -- §5.3.2: on successful `FEATURES_OK` without multiport, disable queues `≥ 2` (ignoring previous snapshot).
          | .transportStep (.ok _) kOut =>
            let t' := { ds1.bridged.transport with
              queues := disableNonPort0Queues ds1.bridged.transport.queues }
            let ds2 := { ds1 with bridged := { ds1.bridged with transport := t' } }
            (ds2, .transportStep (.ok t') kOut)
          -- §5.3.2: rejected or non-ok status writes preserve `ds1` and `res` unchanged.
          | _ => (ds1, res)
        else
          (ds1, res)
      else
        stepMmioDevice (consoleProtocol conCfg) mmioCfg pol ds act
  -- §4.2: all non-`writeReg` actions delegate directly to the generic MMIO device runtime.
  | _ =>
    stepMmioDevice (consoleProtocol conCfg) mmioCfg pol ds act

/-- Execute a multi-step trace on a bridged MMIO Console Device. -/
def runConsoleMmioTrace
    (conCfg : ConsoleConfig) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : ConsoleMmioState) (acts : List MmioDeviceAction) :
    ConsoleMmioState × List MmioDeviceStepResult :=
  acts.foldl (fun (cur, acc) act =>
    let (cur', res) := stepConsoleMmio conCfg mmioCfg pol cur act
    (cur', acc ++ [res])) (ds, [])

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
        match stepPci pciCfg t (.deviceUpdateConfig (consoleConfigLayout.offsetOf .cols (by decide)) sizeBytes) with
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
            match stepPci pciCfg t (.deviceUpdateConfig (consoleConfigLayout.offsetOf .cols (by decide)) sizeBytes) with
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
          match stepMmio mmioCfg t (.deviceUpdateConfig (consoleConfigLayout.offsetOf .cols (by decide)) sizeBytes) with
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
              match stepMmio mmioCfg t (.deviceUpdateConfig (consoleConfigLayout.offsetOf .cols (by decide)) sizeBytes) with
              | .ok t' =>
                ({ ds with bridged := { ds.bridged with transport := t' }, devState := dev' },
                  .controlEmitted true)
              -- §2.5 / §5.3.6.2: roll back `devState` if port-0 config-space sync is rejected by MMIO transport.
              | _ => (ds, .controlRejected)
            else
              ({ ds with devState := dev' }, .controlEmitted false)
          -- §5.3.6.2: non-resize control events do not modify `virtio_console_config` bytes.
          | _ => ({ ds with devState := dev' }, .controlEmitted false)

/-! ## 5. Scoped Machine-Level `emerg_wr` Conformance (§5.3.5.1) -/

/-- Lift a single-step obligation across every step of a finite run from `state`.
    Kept local to Console `emerg_wr` conformance until shared across domains. -/
def consoleForallSteps {State Action Result : Type}
    (step : (state : State) → (act : Action) → State × Result)
    (P : (pre : State) → (act : Action) → (post : State) → (res : Result) → Prop) :
    State → List Action → Prop
  | _, [] => True -- §5.3.5.1: empty trace satisfies every step obligation vacuously regardless of state
  | s, a :: rest =>
    let (s', r) := step s a
    P s a s' r ∧ consoleForallSteps step P s' rest

/-- Return the 32-bit write value when `act` is an applicable §5.3.5.1 PCI `emerg_wr` write.
    Checks static config (`F_EMERG_WRITE` offered, `configSpaceSize ≥ 12`, aligned `offset = 8`,
    `width = 4`) so a candidate cannot evade obligations by shrinking its own `deviceConfig`.
    Init status is unrestricted (`status = 0` applies); `VIRTIO_STATUS_SUSPEND` is excluded (§3.4.1;
    spurious self-suspend is constrained by transport status rules, not this scoped predicate). -/
def pciEmergWriteVal? (pciCfg : PciDeviceConfig) (ds : ConsolePciState)
    (act : PciDeviceAction) : Option (BitVec 32) :=
  match act with
  | .transport (.writeDeviceConfig offset width val) _ => -- §5.3.5.1: kick payload is unused on config writes
    if !statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
        decide (CONSOLE_CONFIG_SPACE_SIZE ≤ pciCfg.configSpaceSize) &&
        consoleEmergWriteAllowed pciCfg.offeredFeatures offset width then
      some (BitVec.ofNat 32 val)
    else
      none
  | _ => none -- §5.3.5.1: non-config-write actions do not trigger emerg_wr obligations

/-- Return the 32-bit write value when `act` is an applicable §5.3.5.1 MMIO `emerg_wr` write.
    Checks static config (non-placeholder slot §4.2.2.2, `F_EMERG_WRITE` offered,
    `configSpaceSize ≥ 12`, aligned `cfgOff = 8`, `width = 4`) so a candidate cannot evade
    obligations by shrinking its own `deviceConfig`. Init status is unrestricted; `SUSPEND` is
    excluded (§3.4.1). -/
def mmioEmergWriteVal? (mmioCfg : MmioDeviceConfig) (ds : ConsoleMmioState)
    (act : MmioDeviceAction) : Option (BitVec 32) :=
  match act with
  | .transport (.writeReg offset width val) _ => -- §5.3.5.1: kick payload is unused on register writes
    if mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER || offset < mmioRegisterLayout.size then
      none
    else
      let cfgOff := offset - mmioRegisterLayout.size
      if !statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND &&
          decide (CONSOLE_CONFIG_SPACE_SIZE ≤ mmioCfg.configSpaceSize) &&
          consoleEmergWriteAllowed mmioCfg.offeredFeatures cfgOff width then
        some (BitVec.ofNat 32 val)
      else
        none
  | _ => none -- §5.3.5.1: non-register-write actions do not trigger emerg_wr obligations

/-- §5.3.5.1 recommended `emerg_wr` obligation: on an applicable write of `val`, append its
    lower byte (`consoleEmergWrByte val`) to the model output log `emergLog`.
    Note: `emergLog` is a model-level log, not proof of external delivery. -/
def ConsoleEmergWriteShouldHold (val : BitVec 32) (beforeLog afterLog : List UInt8) : Prop :=
  afterLog = beforeLog ++ [consoleEmergWrByte val]

/-! ### Machine-level §5.3.5.1 `emerg_wr` conformance predicates (PCI)

Scoped strictly to emergency writes; does NOT assert full Console or transport conformance.
Runs quantify over all `List PciDeviceAction`. -/
namespace ConsolePciEmergWrite

/-- True iff a PCI device step accepted the transport operation (without pinning post-state). -/
def accepted : PciDeviceStepResult → Bool
  | .transportStep (.ok _) _ => true -- §5.3.5.1: accept any `.ok` post-state and kick outcome
  | _ => false -- §5.3.5.1: non-ok transport or queue results do not accept emerg_wr

abbrev Step := (state : ConsolePciState) → (act : PciDeviceAction) →
  ConsolePciState × PciDeviceStepResult

def StepMust (pciCfg : PciDeviceConfig)
    (pre : ConsolePciState) (act : PciDeviceAction)
    (_post : ConsolePciState) -- §5.3.5.1: mandatory acceptance checks step result, not post-state
    (res : PciDeviceStepResult) : Prop :=
  match pciEmergWriteVal? pciCfg pre act with
  | none => True
  | some _ => accepted res = true -- §5.3.5.1: acceptance ignores the written value

def StepShould (pciCfg : PciDeviceConfig)
    (pre : ConsolePciState) (act : PciDeviceAction)
    (post : ConsolePciState)
    (_res : PciDeviceStepResult) : Prop := -- §5.3.5.1: recommended logging checks emergLog, not step result
  match pciEmergWriteVal? pciCfg pre act with
  | none => True
  | some val => ConsoleEmergWriteShouldHold val pre.devState.emergLog post.devState.emergLog

def MustConformance (pciCfg : PciDeviceConfig) (step : Step) (s₀ : ConsolePciState) : Prop :=
  ∀ acts : List PciDeviceAction, consoleForallSteps step (StepMust pciCfg) s₀ acts

def ShouldConformance (pciCfg : PciDeviceConfig) (step : Step) (s₀ : ConsolePciState) : Prop :=
  ∀ acts : List PciDeviceAction, consoleForallSteps step (StepShould pciCfg) s₀ acts

def StrictConformance (pciCfg : PciDeviceConfig) (step : Step) (s₀ : ConsolePciState) : Prop :=
  MustConformance pciCfg step s₀ ∧ ShouldConformance pciCfg step s₀

end ConsolePciEmergWrite

/-! ### Machine-level §5.3.5.1 `emerg_wr` conformance predicates (MMIO)

Scoped strictly to emergency writes; does NOT assert full Console or transport conformance. -/
namespace ConsoleMmioEmergWrite

/-- True iff an MMIO device step accepted the transport operation (without pinning post-state). -/
def accepted : MmioDeviceStepResult → Bool
  | .transportStep (.ok _) _ => true -- §5.3.5.1: accept any `.ok` post-state and kick outcome
  | _ => false -- §5.3.5.1: non-ok transport or queue results do not accept emerg_wr

abbrev Step := (state : ConsoleMmioState) → (act : MmioDeviceAction) →
  ConsoleMmioState × MmioDeviceStepResult

def StepMust (mmioCfg : MmioDeviceConfig)
    (pre : ConsoleMmioState) (act : MmioDeviceAction)
    (_post : ConsoleMmioState) -- §5.3.5.1: mandatory acceptance checks step result, not post-state
    (res : MmioDeviceStepResult) : Prop :=
  match mmioEmergWriteVal? mmioCfg pre act with
  | none => True
  | some _ => accepted res = true -- §5.3.5.1: acceptance ignores the written value

def StepShould (mmioCfg : MmioDeviceConfig)
    (pre : ConsoleMmioState) (act : MmioDeviceAction)
    (post : ConsoleMmioState)
    (_res : MmioDeviceStepResult) : Prop := -- §5.3.5.1: recommended logging checks emergLog, not step result
  match mmioEmergWriteVal? mmioCfg pre act with
  | none => True
  | some val => ConsoleEmergWriteShouldHold val pre.devState.emergLog post.devState.emergLog

def MustConformance (mmioCfg : MmioDeviceConfig) (step : Step) (s₀ : ConsoleMmioState) : Prop :=
  ∀ acts : List MmioDeviceAction, consoleForallSteps step (StepMust mmioCfg) s₀ acts

def ShouldConformance (mmioCfg : MmioDeviceConfig) (step : Step) (s₀ : ConsoleMmioState) : Prop :=
  ∀ acts : List MmioDeviceAction, consoleForallSteps step (StepShould mmioCfg) s₀ acts

def StrictConformance (mmioCfg : MmioDeviceConfig) (step : Step) (s₀ : ConsoleMmioState) : Prop :=
  MustConformance mmioCfg step s₀ ∧ ShouldConformance mmioCfg step s₀

end ConsoleMmioEmergWrite

/-! ## OASIS §5.3 Bridged Traceability Bindings -/

attribute [oasis "console.emerg.allow_unconfigured_write" definition] stepConsolePciEmergWrite
attribute [oasis "console.emerg.allow_unconfigured_write" definition] stepConsoleMmioEmergWrite
attribute [oasis "console.emerg.allow_unconfigured_write" definition] ConsolePciEmergWrite.MustConformance
attribute [oasis "console.emerg.allow_unconfigured_write" definition] ConsoleMmioEmergWrite.MustConformance
attribute [oasis "console.emerg.transmit_lower_byte" definition] ConsoleEmergWriteShouldHold
attribute [oasis "console.emerg.transmit_lower_byte" definition] ConsolePciEmergWrite.ShouldConformance
attribute [oasis "console.emerg.transmit_lower_byte" definition] ConsoleMmioEmergWrite.ShouldConformance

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
