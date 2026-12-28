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
# Virtio Over MMIO Transport State Machine (§4.2)

Formalizes the modern OASIS VIRTIO 1.4 MMIO transport (version 2, `VIRTIO_F_VERSION_1`):
- Control register layout (`0x000`..`0x0FC`) and config space (`0x100+`, §4.2.2)
- Strict 32-bit aligned access checks and zero silent 32-bit truncation on
  `QueueSel`, `QueueSize`, `QueueReady`, `Status`, and `InterruptACK`
- Independent 32-bit split writes of `QueueDesc`, `QueueDriver`, and `QueueDevice`
- Queue activation via `QueueReady = 1` validated directly by Phase 1a `VqConfig.layoutWF`,
  post-enable immutability while `QueueReady != 0`, and queue stop via `QueueReady = 0`
- Per-queue reset via `QueueReset` (`VIRTIO_F_RING_RESET`) and complete device reset
  upon writing `0` to `Status` (§2.4, §4.2.2.1)
-/

module

public import LeanVirtio.Spec.Lifecycle.ConfigSpace
public import LeanVirtio.Spec.Transport.QueueSlot
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Transport

/-! ## 1. MMIO Register Offsets & Constants (§4.2.2) -/

def MMIO_MAGIC_VALUE_CONST : BitVec 32 := 0x74726976#32  -- "virt" LE
def MMIO_VERSION_MODERN : BitVec 32 := 2#32
def MMIO_DEVICE_ID_PLACEHOLDER : BitVec 32 := 0#32       -- §4.2.2, §4.2.3.1: placeholder device ID
def MMIO_SHM_UNIMPLEMENTED_WORD : BitVec 32 := 0xFFFFFFFF#32 -- §4.2.2: sentinel word for unused SHMSel (-1 / 0xffffffffffffffff)

/-- Keys for the modern MMIO control block (§4.2.2). -/
inductive MmioRegister where
  | magicValue
  | version
  | deviceId
  | vendorId
  | deviceFeatures
  | deviceFeaturesSel
  | driverFeatures
  | driverFeaturesSel
  | queueSel
  | queueSizeMax
  | queueSize
  | queueReady
  | queueNotify
  | interruptStatus
  | interruptAck
  | status
  | queueDescLow
  | queueDescHigh
  | queueDriverLow
  | queueDriverHigh
  | queueDeviceLow
  | queueDeviceHigh
  | shmSel
  | shmLenLow
  | shmLenHigh
  | shmBaseLow
  | shmBaseHigh
  | queueReset
  | configGeneration
  deriving DecidableEq

/-- The modern MMIO control block (§4.2.2), with gaps in 32-bit words. -/
def mmioRegisterLayout : WireLayout MmioRegister :=
  [.field .magicValue .le32, -- R
   .field .version .le32, -- R
   .field .deviceId .le32, -- R
   .field .vendorId .le32, -- R
   .field .deviceFeatures .le32, -- R
   .field .deviceFeaturesSel .le32, -- W
   .reservedWords 2,
   .field .driverFeatures .le32, -- W
   .field .driverFeaturesSel .le32, -- W
   .reservedWords 2,
   .field .queueSel .le32, -- W
   .field .queueSizeMax .le32, -- R
   .field .queueSize .le32, -- W
   .reservedWords 2,
   .field .queueReady .le32, -- RW
   .reservedWords 2,
   .field .queueNotify .le32, -- W
   .reservedWords 3,
   .field .interruptStatus .le32, -- R
   .field .interruptAck .le32, -- W
   .reservedWords 2,
   .field .status .le32, -- RW
   .reservedWords 3,
   .field .queueDescLow .le32, -- W
   .field .queueDescHigh .le32, -- W
   .reservedWords 2,
   .field .queueDriverLow .le32, -- W
   .field .queueDriverHigh .le32, -- W
   .reservedWords 2,
   .field .queueDeviceLow .le32, -- W
   .field .queueDeviceHigh .le32, -- W
   .reservedWords 1,
   .field .shmSel .le32, -- W
   .field .shmLenLow .le32, -- R
   .field .shmLenHigh .le32, -- R
   .field .shmBaseLow .le32, -- R
   .field .shmBaseHigh .le32, -- R
   .field .queueReset .le32, -- RW (VIRTIO_F_RING_RESET)
   .reservedWords 14,
   .field .configGeneration .le32] -- R

/-- Byte offset in the MMIO control block (§4.2.2). -/
@[match_pattern]
def mmioOffset (reg : MmioRegister) : Nat :=
  mmioRegisterLayout.offsetOf reg (by cases reg <;> decide)

/-- `InterruptStatus` / `InterruptACK` bit 0: Used Buffer Notification (§4.2.2). -/
def MMIO_INT_USED_BUFFER : BitVec 32 := 1#32
/-- `InterruptStatus` / `InterruptACK` bit 1: Configuration Change Notification (§4.2.2). -/
def MMIO_INT_CONFIG_CHANGE : BitVec 32 := 2#32
/-- Mask of all defined MMIO interrupt bits (§4.2.2). -/
def MMIO_INT_KNOWN_MASK : BitVec 32 := MMIO_INT_USED_BUFFER ||| MMIO_INT_CONFIG_CHANGE

/-! ## 2. MMIO Discovery Probe (`MagicValue`, `Version`, `DeviceID == 0`, §4.2.2.2, §4.2.3.1) -/

/-- Outcome of probing MMIO `MagicValue`, `Version`, and `DeviceID` (§4.2.2.2, §4.2.3.1). -/
inductive MmioProbeOutcome where
  | validDevice (deviceId : BitVec 32)
  | placeholderAbortNoError
  | invalidMagic
  | unsupportedVersion
  deriving DecidableEq, Repr, Inhabited

/-- §4.2.2.2, §4.2.3.1: Executable MMIO device initialization probe:
    - `magic ≠ 0x74726976`: driver MUST ignore device (`.invalidMagic`).
    - `version ≠ 0x2`: driver MUST ignore device (`.unsupportedVersion`).
    - `deviceId == 0`: placeholder device; driver MUST abort initialization without error
      and MUST NOT access any other register (`.placeholderAbortNoError`).
    - Otherwise: active modern VirtIO MMIO device (`.validDevice deviceId`). -/
def mmioProbeDevice (magic version deviceId : BitVec 32) : MmioProbeOutcome :=
  if magic != MMIO_MAGIC_VALUE_CONST then
    .invalidMagic
  else if version != MMIO_VERSION_MODERN then
    .unsupportedVersion
  else if deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
    .placeholderAbortNoError
  else
    .validDevice deviceId

/-- §4.2.2.2, §4.2.3.1: Independent declarative MMIO discovery probe specification. -/
inductive MmioProbeSpec : BitVec 32 → BitVec 32 → BitVec 32 → MmioProbeOutcome → Prop where
  | bad_magic {magic version deviceId : BitVec 32}
      (hm : magic ≠ MMIO_MAGIC_VALUE_CONST) :
      MmioProbeSpec magic version deviceId .invalidMagic
  | bad_version {version deviceId : BitVec 32}
      (hv : version ≠ MMIO_VERSION_MODERN) :
      MmioProbeSpec MMIO_MAGIC_VALUE_CONST version deviceId .unsupportedVersion
  | placeholder_zero_id :
      MmioProbeSpec MMIO_MAGIC_VALUE_CONST MMIO_VERSION_MODERN MMIO_DEVICE_ID_PLACEHOLDER .placeholderAbortNoError
  | valid_id {deviceId : BitVec 32}
      (hid : deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
      MmioProbeSpec MMIO_MAGIC_VALUE_CONST MMIO_VERSION_MODERN deviceId (.validDevice deviceId)

/-! ## 3. MMIO Configuration & State -/

/-- Static configuration of a modern VirtIO 1.4 MMIO device (§4.2). -/
structure MmioDeviceConfig where
  deviceId        : BitVec 32 := 1#32
  vendorId        : BitVec 32 := 0#32
  offeredFeatures : Nat
  featureDeps     : List FeatureDep := []
  queueMaxSizes   : List Nat
  ram             : RamLayout
  configSpaceSize : Nat := 64
  /-- Shared-memory regions indexed by `SHMSel`, each storing `(base, len)` (§4.2.2). -/
  shmRegions      : List (BitVec 64 × BitVec 64) := []
  deriving DecidableEq, Repr, Inhabited

/-- Dynamic state of a modern VirtIO 1.4 MMIO transport (§4.2, §3.4). -/
structure MmioState where
  status                   : BitVec 8 := 0#8
  deviceFeatureSelect      : BitVec 32 := 0#32
  /-- Tracks whether the driver wrote `DeviceFeaturesSel` since reset (§4.2.2.2). -/
  deviceFeaturesSelWritten : Bool := false
  driverFeatureSelect      : BitVec 32 := 0#32
  /-- Tracks whether the driver wrote `DriverFeaturesSel` since reset (§4.2.2.2). -/
  driverFeaturesSelWritten : Bool := false
  driverFeatures           : Nat := 0
  featuresLocked           : Bool := false
  interruptStatus          : BitVec 32 := 0#32
  configSpace              : ConfigSpaceState .mmio := {}
  /-- Full 32-bit `QueueSel` value (never silently truncated to 16 bits). -/
  queueSelect              : BitVec 32 := 0#32
  queues                   : List QueueSlotConfig := []
  activated                : Bool := false
  /-- Currently selected shared-memory region ID (`SHMSel`, cleared on reset, §4.2.2). -/
  shmSel                   : BitVec 32 := 0#32
  /-- Pending asynchronous §3.4 suspend/resume transition. -/
  suspendTransition        : SuspendTransition := .none
  /-- Deferred configuration change notification accumulated while suspended (§3.4.2). -/
  deferredConfigChange     : Bool := false
  /-- Staged device-side configuration-space updates deferred while suspended/suspending/resuming
      so staged bytes stay hidden until resume. Reads can acknowledge earlier updates (§3.4.2). -/
  pendingConfigSpace       : Option (ConfigSpaceState .mmio) := none
  deriving DecidableEq, Repr, Inhabited

/-- Initial clean post-reset MMIO transport state (§2.4, §4.2.2.1). -/
def initMmioState (cfg : MmioDeviceConfig) : MmioState :=
  { status                   := 0#8
    deviceFeatureSelect      := 0#32
    deviceFeaturesSelWritten := false
    driverFeatureSelect      := 0#32
    driverFeaturesSelWritten := false
    driverFeatures           := 0
    featuresLocked           := false
    interruptStatus          := 0#32
    configSpace              := ConfigSpaceState.init cfg.configSpaceSize
    queueSelect              := 0#32
    queues                   := initQueueSlots .mmio cfg.queueMaxSizes
    activated                := false
    shmSel                   := 0#32
    suspendTransition        := .none
    deferredConfigChange     := false
    pendingConfigSpace       := none }

/-- Complete MMIO device reset on `Status = 0`, preserving `configSpace` bytes/generation while
    clearing status, features, selectors, `SHMSel`, `InterruptStatus`, and all queues (§2.4, §4.2.2.1). -/
def resetMmioState (cfg : MmioDeviceConfig) (cs : ConfigSpaceState .mmio) : MmioState :=
  { (initMmioState cfg) with configSpace := cs }

/-! ## 4. MMIO Actions, Errors & Transition Function -/

/-- Rejection errors for MMIO transport actions. -/
inductive MmioError where
  | placeholderDevice
  | invalidControlWidthOrAlign (offset width : Nat)
  | unknownRegister (offset : Nat)
  | readFromWriteOnlyRegister (offset : Nat)
  | writeToReadOnlyRegister (offset : Nat)
  | featureWriteNotAllowed (status : BitVec 8)
  | statusError (err : StatusTransitionError)
  | invalidQueueSelect (sel : Nat)
  | queueConfigNotAllowed (sel : Nat) (status : BitVec 8)
  | queueAlreadyReady (sel : Nat)
  | invalidQueueSize (sel sz : Nat)
  | invalidQueueReadyValue (sel val : Nat)
  | queueLayoutInvalid (sel : Nat)
  | invalidInterruptAckBits (val : BitVec 32)
  | ringResetNotNegotiated
  | invalidQueueResetValue (val : Nat)
  | notifyBeforeDriverOk (status : BitVec 8)
  | notifyInactiveQueue (vqId : Nat)
  | configAccessNotAllowed (status : BitVec 8)
  | configOutOfBounds (offset width : Nat)
  | suspendTransitionNotPending (status : BitVec 8)
  | suspendDrainIncomplete (status : BitVec 8)
  deriving DecidableEq, Repr

/-- Transport operations on a VirtIO MMIO device (§4.2, §3.4). -/
inductive MmioDriverAction where
  | readReg (offset width : Nat)
  | writeReg (offset width val : Nat)
  deriving DecidableEq, Repr

inductive MmioDeviceEvent where
  | signalUsed (queueIdx : Nat)
  | updateConfig (offset : Nat) (newBytes : List UInt8)
  | signalNeedsReset
  | completeQueueReset (queueIdx : Nat)
  | completeSuspend (succeeded : Bool)
  | completeResume (succeeded : Bool)
  deriving DecidableEq, Repr

inductive MmioAction where
  | driver (act : MmioDriverAction)
  | device (event : MmioDeviceEvent)
  deriving DecidableEq, Repr

/-- Outcome of executing a single `MmioAction`. -/
inductive MmioStepOutcome where
  | ok (st : MmioState)
  | readOk (val : Nat) (st : MmioState)
  | featuresRejected (st : MmioState)
  | rejected (err : MmioError) (st : MmioState)
  deriving DecidableEq, Repr

/-- Extract the post-step `MmioState` from any `MmioStepOutcome`. -/
def MmioStepOutcome.state : MmioStepOutcome → MmioState
  | .ok st               => st
  | .readOk _ st         => st -- §4.2.2: read result value ignored when projecting state
  | .featuresRejected st => st
  | .rejected _ st       => st -- §4.2.2: rejected error leaves state unchanged

/-- Read an MMIO register (`0x000..0x0FF` control or `0x100+` device config, §4.2.2, §4.2.3.1).
    When `cfg.deviceId == 0` (placeholder device), reads are permitted ONLY on
    `{MagicValue, Version, DeviceID}` (`{0x000, 0x004, 0x008}`, width 4); all other reads
    (including config space `0x100+`) are rejected with `.placeholderDevice`. -/
def stepMmioRead (cfg : MmioDeviceConfig) (st : MmioState) (offset width : Nat) :
    MmioStepOutcome :=
  if cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
    if offset == mmioOffset .magicValue || offset == mmioOffset .version || offset == mmioOffset .deviceId then
      if width != 4 then
        .rejected (.invalidControlWidthOrAlign offset width) st
      else if offset == mmioOffset .magicValue then
        .readOk MMIO_MAGIC_VALUE_CONST.toNat st
      else if offset == mmioOffset .version then
        .readOk MMIO_VERSION_MODERN.toNat st
      else
        .readOk cfg.deviceId.toNat st
    else
      .rejected .placeholderDevice st
  else if offset ≥ mmioRegisterLayout.size then
    if !canReadConfigSpace st.status then
      .rejected (.configAccessNotAllowed st.status) st
    else
      match st.configSpace.readLE? (offset - mmioRegisterLayout.size) width with
      | some v =>
        let cs := st.configSpace.afterRead
        -- Deferred bytes stay dirty but must not restore a stale generation on resume.
        let pending := st.pendingConfigSpace.map fun p => { p with configGeneration := cs.configGeneration }
        .readOk v { st with configSpace := cs, pendingConfigSpace := pending }
      | none => .rejected (.configOutOfBounds offset width) st
  else if width != 4 || offset % 4 != 0 then
    -- §4.2.2.2: Control registers MUST use 32-bit wide and aligned accesses.
    .rejected (.invalidControlWidthOrAlign offset width) st
  else
    let selQ? := st.queues[st.queueSelect.toNat]?
    let selShm? := cfg.shmRegions[st.shmSel.toNat]?
    match offset with
    | mmioOffset .magicValue => .readOk MMIO_MAGIC_VALUE_CONST.toNat st
    | mmioOffset .version => .readOk MMIO_VERSION_MODERN.toNat st
    | mmioOffset .deviceId => .readOk cfg.deviceId.toNat st
    | mmioOffset .vendorId => .readOk cfg.vendorId.toNat st
    | mmioOffset .deviceFeatures => .readOk (featureWord cfg.offeredFeatures st.deviceFeatureSelect.toNat).toNat st
    | mmioOffset .queueSizeMax => .readOk (match selQ? with | some q => q.maxSize | none => 0) st
    | mmioOffset .queueReady => .readOk (match selQ? with | some q => if q.enabled then 1 else 0 | none => 0) st
    | mmioOffset .interruptStatus => .readOk st.interruptStatus.toNat st
    | mmioOffset .status => .readOk st.status.toNat st
    -- §4.2.2: SHM discovery registers return 0xFFFFFFFF (-1 / 0xffffffffffffffff) when unimplemented.
    | mmioOffset .shmLenLow =>
      .readOk (match selShm? with | some (_, len) => (len.extractLsb' 0 32).toNat | none => MMIO_SHM_UNIMPLEMENTED_WORD.toNat) st -- §4.2.2: base unused for SHMLenLow
    | mmioOffset .shmLenHigh =>
      .readOk (match selShm? with | some (_, len) => (len.extractLsb' 32 32).toNat | none => MMIO_SHM_UNIMPLEMENTED_WORD.toNat) st -- §4.2.2: base unused for SHMLenHigh
    | mmioOffset .shmBaseLow =>
      .readOk (match selShm? with | some (base, _) => (base.extractLsb' 0 32).toNat | none => MMIO_SHM_UNIMPLEMENTED_WORD.toNat) st -- §4.2.2: len unused for SHMBaseLow
    | mmioOffset .shmBaseHigh =>
      .readOk (match selShm? with | some (base, _) => (base.extractLsb' 32 32).toNat | none => MMIO_SHM_UNIMPLEMENTED_WORD.toNat) st -- §4.2.2: len unused for SHMBaseHigh
    | mmioOffset .queueReset =>
      if hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET && st.featuresLocked then
        .readOk (match selQ? with | some q => if q.resetting then 1 else 0 | none => 0) st
      else
        .rejected .ringResetNotNegotiated st
    | mmioOffset .configGeneration => .readOk (st.configSpace.exposedGeneration) st
    -- Write-only registers (§4.2.2.2: driver MUST NOT read from direction W registers)
    | mmioOffset .deviceFeaturesSel | mmioOffset .driverFeatures | mmioOffset .driverFeaturesSel
    | mmioOffset .queueSel | mmioOffset .queueSize | mmioOffset .queueNotify | mmioOffset .interruptAck
    | mmioOffset .queueDescLow | mmioOffset .queueDescHigh | mmioOffset .queueDriverLow
    | mmioOffset .queueDriverHigh | mmioOffset .queueDeviceLow | mmioOffset .queueDeviceHigh
    | mmioOffset .shmSel =>
      .rejected (.readFromWriteOnlyRegister offset) st
    | _ => .rejected (.unknownRegister offset) st -- §4.2.2: unallocated MMIO control offset

/-- Helper: apply a checked staged-address half write to the currently selected MMIO queue. -/
def writeMmioQueueAddrHalf
    (st : MmioState) (upd : QueueSlotConfig → QueueSlotConfig) : MmioStepOutcome :=
  let sel := st.queueSelect.toNat
  match st.queues[sel]? with
  | none => .rejected (.invalidQueueSelect sel) st
  | some q =>
    if q.enabled then
      .rejected (.queueAlreadyReady sel) st
    else if !q.canMutateConfig st.status st.driverFeatures then
      .rejected (.queueConfigNotAllowed sel st.status) st
    else
      .ok { st with queues := updateListAt st.queues sel upd }

/-- Write an MMIO register (`0x000..0x0FF` control or `0x100+` device config, §4.2.2, §4.2.3.1).
    Rejects ALL writes when `cfg.deviceId == 0` (placeholder device), and never truncates
    32-bit values on `QueueSel`, `QueueSize`, `QueueReady`, or `Status`. -/
def stepMmioWrite (cfg : MmioDeviceConfig) (st : MmioState) (offset width val : Nat) :
    MmioStepOutcome :=
  if cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
    .rejected .placeholderDevice st
  else if offset ≥ mmioRegisterLayout.size then
    if !canWriteConfigSpace st.status then
      .rejected (.configAccessNotAllowed st.status) st
    else
      match st.configSpace.writeLE? (offset - mmioRegisterLayout.size) width val with
      | some cs' => .ok { st with configSpace := cs' }
      | none => .rejected (.configOutOfBounds offset width) st
  else if width != 4 || offset % 4 != 0 then
    .rejected (.invalidControlWidthOrAlign offset width) st
  else
    let word : BitVec 32 := BitVec.ofNat 32 val
    let sel := st.queueSelect.toNat
    match offset with
    -- Read-only registers (§4.2.2.2: driver MUST NOT write to direction R registers)
    | mmioOffset .magicValue | mmioOffset .version | mmioOffset .deviceId | mmioOffset .vendorId
    | mmioOffset .deviceFeatures | mmioOffset .queueSizeMax | mmioOffset .interruptStatus
    | mmioOffset .shmLenLow | mmioOffset .shmLenHigh | mmioOffset .shmBaseLow
    | mmioOffset .shmBaseHigh | mmioOffset .configGeneration =>
      .rejected (.writeToReadOnlyRegister offset) st
    -- DeviceFeaturesSel (§3.4.1/§3.4.2: forbidden while SUSPEND is set)
    | mmioOffset .deviceFeaturesSel =>
      if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
        .rejected (.configAccessNotAllowed st.status) st
      else
        .ok { st with deviceFeatureSelect := word, deviceFeaturesSelWritten := true }
    -- DriverFeatures
    | mmioOffset .driverFeatures =>
      if !canWriteDriverFeatures st.status || st.featuresLocked then
        .rejected (.featureWriteNotAllowed st.status) st
      else
        .ok { st with driverFeatures := writeFeatureWord st.driverFeatures st.driverFeatureSelect.toNat word }
    -- DriverFeaturesSel (§3.4.1/§3.4.2: forbidden while SUSPEND is set)
    | mmioOffset .driverFeaturesSel =>
      if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
        .rejected (.configAccessNotAllowed st.status) st
      else
        .ok { st with driverFeatureSelect := word, driverFeaturesSelWritten := true }
    -- QueueSel: keep full 32-bit value (no u16 truncation; §3.4.1/§3.4.2: forbidden while SUSPEND is set)
    | mmioOffset .queueSel =>
      if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
        .rejected (.configAccessNotAllowed st.status) st
      else
        .ok { st with queueSelect := word }
    -- QueueSize: validate full 32-bit value (no u16 truncation)
    | mmioOffset .queueSize =>
      match st.queues[sel]? with
      | none => .rejected (.invalidQueueSelect sel) st
      | some q =>
        if q.enabled then
          .rejected (.queueAlreadyReady sel) st
        else if !q.canMutateConfig st.status st.driverFeatures then
          .rejected (.queueConfigNotAllowed sel st.status) st
        else if !q.sizeValueValid st.driverFeatures word.toNat then
          .rejected (.invalidQueueSize sel word.toNat) st
        else
          .ok { st with queues := updateListAt st.queues sel (fun slot => { slot with size := word.toNat }) }
    -- QueueReady: exact 0 or 1; 1 enforces Phase 1a layoutWF
    | mmioOffset .queueReady =>
      match st.queues[sel]? with
      | none => .rejected (.invalidQueueSelect sel) st
      | some q =>
        if word == 0#32 then
          -- §4.2.2.2, §3.4: Writing 0 to QueueReady stops an implemented queue (forbidden while suspended/faulted).
          if q.maxSize == 0 ||
              q.resetting ||
              !statusHasBit st.status VIRTIO_STATUS_FEATURES_OK ||
              statusHasBit st.status VIRTIO_STATUS_SUSPEND ||
              statusHasBit st.status VIRTIO_STATUS_FAILED ||
              statusHasBit st.status VIRTIO_STATUS_DEVICE_NEEDS_RESET then
            .rejected (.queueConfigNotAllowed sel st.status) st
          else
            .ok { st with
              queues := updateListAt st.queues sel (fun slot =>
                { slot with enabled := false }) }
        else if word == 1#32 then
          if q.enabled then
            .rejected (.queueAlreadyReady sel) st
          else if !q.canMutateConfig st.status st.driverFeatures then
            .rejected (.queueConfigNotAllowed sel st.status) st
          else if !q.canEnable st.driverFeatures cfg.ram then
            .rejected (.queueLayoutInvalid sel) st
          else
            .ok { st with
              queues := updateListAt st.queues sel (fun slot =>
                { slot with enabled := true, resetting := false }) }
        else
          .rejected (.invalidQueueReadyValue sel word.toNat) st
    -- QueueNotify (§4.2.3.3, §2.9)
    | mmioOffset .queueNotify =>
      if !isDeviceLive st.status then
        .rejected (.notifyBeforeDriverOk st.status) st
      else
        let notifData := hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA
        let packed := hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED
        let vqId :=
          if notifData then
            (decodeDriverNotify32 word).vqId.toNat
          else
            word.toNat
        match st.queues[vqId]? with
        | some q =>
          if q.maxSize > 0 && q.enabled && !q.resetting then
            match decodeDriverNotify .mmio notifData false packed (BitVec.ofNat 16 vqId) q.notifConfigData width word with
            | .ok _ => .ok st -- §2.9/§4.2.3.3: decoded notify payload accepted for active MMIO queue
            | .error _ => .rejected (.notifyInactiveQueue vqId) st -- §2.9: malformed MMIO notify payload
          else .rejected (.notifyInactiveQueue vqId) st
        | none => .rejected (.notifyInactiveQueue vqId) st
    -- InterruptACK (§4.2.2.2: MUST NOT set undefined bits)
    | mmioOffset .interruptAck =>
      if (word &&& MMIO_INT_KNOWN_MASK) != word then
        .rejected (.invalidInterruptAckBits word) st
      else
        .ok { st with interruptStatus := st.interruptStatus &&& (MMIO_INT_KNOWN_MASK ^^^ word) }
    -- Status: full 32-bit value checked (no u8 truncation)
    | mmioOffset .status =>
      let acceptable :=
        deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
        driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps
      let suspNeg := st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND
      match validateStatusWrite st.status word.toNat acceptable suspNeg with
      | .reset => .ok (resetMmioState cfg st.configSpace)
      | .advanced nextStatus =>
        let locked := st.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
        let act := st.activated || statusHasBit nextStatus VIRTIO_STATUS_DRIVER_OK
        .ok { st with status := nextStatus, featuresLocked := locked, activated := act, suspendTransition := .none }
      | .suspendRequested nextStatus =>
        .ok { st with status := nextStatus, suspendTransition := .suspending }
      | .resumeRequested nextStatus =>
        .ok { st with status := nextStatus, suspendTransition := .resuming }
      | .failedLatched nextStatus =>
        .ok { st with status := nextStatus, suspendTransition := .none, deferredConfigChange := false, pendingConfigSpace := none }
      | .featuresOkRejected nextStatus =>
        .featuresRejected { st with status := nextStatus }
      | .rejected err =>
        .rejected (.statusError err) st
    -- Independent 32-bit split address writes (§4.2.2): staged without early validation
    | mmioOffset .queueDescLow => writeMmioQueueAddrHalf st (fun slot => { slot with descLo := word })
    | mmioOffset .queueDescHigh => writeMmioQueueAddrHalf st (fun slot => { slot with descHi := word })
    | mmioOffset .queueDriverLow => writeMmioQueueAddrHalf st (fun slot => { slot with driverLo := word })
    | mmioOffset .queueDriverHigh => writeMmioQueueAddrHalf st (fun slot => { slot with driverHi := word })
    | mmioOffset .queueDeviceLow => writeMmioQueueAddrHalf st (fun slot => { slot with deviceLo := word })
    | mmioOffset .queueDeviceHigh => writeMmioQueueAddrHalf st (fun slot => { slot with deviceHi := word })
    -- SHMSel (§4.2.2, §3.4.1/§3.4.2: forbidden while SUSPEND is set)
    | mmioOffset .shmSel =>
      if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
        .rejected (.configAccessNotAllowed st.status) st
      else
        .ok { st with shmSel := word }
    -- QueueReset (requires VIRTIO_F_RING_RESET, §2.6.1, §3.4, §4.2.2.1)
    | mmioOffset .queueReset =>
      if !hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET || !st.featuresLocked then
        .rejected .ringResetNotNegotiated st
      else if word != 1#32 then
        .rejected (.invalidQueueResetValue word.toNat) st
      else if !canResetQueueStatus st.status then
        .rejected (.queueConfigNotAllowed sel st.status) st
      else
        match st.queues[sel]? with
        | none => .rejected (.invalidQueueSelect sel) st
        | some q =>
          if q.maxSize == 0 then
            .rejected (.invalidQueueSelect sel) st
          else
            .ok { st with
              queues := updateListAt st.queues sel (fun slot =>
                { slot with resetting := true }) }
    | _ => .rejected (.unknownRegister offset) st -- §4.2.2: unallocated MMIO control offset

/-! ## 5. Independent Declarative MMIO Queue-Enable & Driver-Access Specifications (§4.2.2.2, §4.2.3.1) -/

/-- §4.2.2.2: Driver MUST write `DeviceFeaturesSel` before reading `DeviceFeatures`, and
    MUST write `DriverFeaturesSel` before writing `DriverFeatures`. -/
def mmioDriverSelectorWrittenOk (st : MmioState) (isWrite : Bool) (offset : Nat) : Bool :=
  if !isWrite && offset == mmioOffset .deviceFeatures then
    st.deviceFeaturesSelWritten
  else if isWrite && offset == mmioOffset .driverFeatures then
    st.driverFeaturesSelWritten
  else
    true

/-- Independent declarative selector-before-access predicate matching `mmioDriverSelectorWrittenOk` (§4.2.2.2). -/
def MmioDriverSelectorWritten (st : MmioState) (isWrite : Bool) (offset : Nat) : Prop :=
  (isWrite = false → offset = mmioOffset .deviceFeatures → st.deviceFeaturesSelWritten = true) ∧
  (isWrite = true → offset = mmioOffset .driverFeatures → st.driverFeaturesSelWritten = true)

/-- Executable activation precondition for MMIO `QueueReady = 1` on the selected queue (§4.2.2, §4.2.3.2). -/
def mmioQueueEnableCheck (cfg : MmioDeviceConfig) (st : MmioState) : Bool :=
  (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) &&
  match st.queues[st.queueSelect.toNat]? with
  | none => false
  | some q =>
    !q.enabled &&
    q.canMutateConfig st.status st.driverFeatures &&
    q.canEnable st.driverFeatures cfg.ram

/-- Independent declarative precondition for MMIO `QueueReady = 1` on the selected queue (§4.2.2, §4.2.3.2). -/
def MmioQueueEnableOk (cfg : MmioDeviceConfig) (st : MmioState) : Prop :=
  cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER ∧
  ∃ q,
    st.queues[st.queueSelect.toNat]? = some q ∧
    q.enabled = false ∧
    q.resetting = false ∧
    statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true ∧
    statusHasBit st.status VIRTIO_STATUS_SUSPEND = false ∧
    statusHasBit st.status VIRTIO_STATUS_FAILED = false ∧
    statusHasBit st.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false ∧
    (statusHasBit st.status VIRTIO_STATUS_DRIVER_OK = false ∨
     hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = true) ∧
    0 < q.size ∧ q.size ≤ q.maxSize ∧ q.maxSize ≤ MAX_QUEUE_SIZE ∧
    (hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED = true ∨ isPowerOfTwo q.size = true) ∧
    (q.toVqConfig st.driverFeatures).layoutWF cfg.ram = true

/-- §4.2.2, §4.2.2.2, §4.2.3.1: Executable driver-obligation legality check for an MMIO
    control-register read (`isWrite = false`) or write (`isWrite = true`) at `(offset, width)`.
    Enforces 32-bit aligned access, `DeviceID == 0` placeholder abort (reads limited to
    `{MagicValue, Version, DeviceID}`; all writes forbidden), `R`/`W`/`RW` directionality,
    `VIRTIO_F_RING_RESET` gating on `QueueReset`, and selector-before-access ordering. -/
def mmioDriverAccessCheck
    (cfg : MmioDeviceConfig) (st : MmioState) (isWrite : Bool) (offset width : Nat) : Bool :=
  (width == 4) &&
  (offset % 4 == 0) &&
  mmioDriverSelectorWrittenOk st isWrite offset &&
  if !isWrite then
    if cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
      offset == mmioOffset .magicValue ||
      offset == mmioOffset .version ||
      offset == mmioOffset .deviceId
    else
      offset == mmioOffset .magicValue ||
      offset == mmioOffset .version ||
      offset == mmioOffset .deviceId ||
      offset == mmioOffset .vendorId ||
      offset == mmioOffset .deviceFeatures ||
      offset == mmioOffset .queueSizeMax ||
      offset == mmioOffset .queueReady ||
      offset == mmioOffset .interruptStatus ||
      offset == mmioOffset .status ||
      offset == mmioOffset .shmLenLow ||
      offset == mmioOffset .shmLenHigh ||
      offset == mmioOffset .shmBaseLow ||
      offset == mmioOffset .shmBaseHigh ||
      offset == mmioOffset .configGeneration ||
      (offset == mmioOffset .queueReset &&
        hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET &&
        st.featuresLocked)
  else
    (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) &&
    (offset == mmioOffset .status ||
     offset == mmioOffset .interruptAck ||
     (!statusHasBit st.status VIRTIO_STATUS_SUSPEND &&
      (offset == mmioOffset .deviceFeaturesSel ||
       offset == mmioOffset .driverFeatures ||
       offset == mmioOffset .driverFeaturesSel ||
       offset == mmioOffset .queueSel ||
       offset == mmioOffset .queueSize ||
       offset == mmioOffset .queueReady ||
       offset == mmioOffset .queueNotify ||
       offset == mmioOffset .queueDescLow ||
       offset == mmioOffset .queueDescHigh ||
       offset == mmioOffset .queueDriverLow ||
       offset == mmioOffset .queueDriverHigh ||
       offset == mmioOffset .queueDeviceLow ||
       offset == mmioOffset .queueDeviceHigh ||
       offset == mmioOffset .shmSel ||
       (offset == mmioOffset .queueReset &&
         canResetQueueStatus st.status &&
         hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET &&
         st.featuresLocked))))

/-- Independent declarative driver-obligation specification for MMIO control-register accesses
    matching `mmioDriverAccessCheck` (§4.2.2, §4.2.2.2, §4.2.3.1, §3.4). -/
def MmioDriverAccessOk
    (cfg : MmioDeviceConfig) (st : MmioState) (isWrite : Bool) (offset width : Nat) : Prop :=
  width = 4 ∧
  offset % 4 = 0 ∧
  MmioDriverSelectorWritten st isWrite offset ∧
  if isWrite = false then
    if cfg.deviceId = MMIO_DEVICE_ID_PLACEHOLDER then
      offset = mmioOffset .magicValue ∨
      offset = mmioOffset .version ∨
      offset = mmioOffset .deviceId
    else
      offset = mmioOffset .magicValue ∨
      offset = mmioOffset .version ∨
      offset = mmioOffset .deviceId ∨
      offset = mmioOffset .vendorId ∨
      offset = mmioOffset .deviceFeatures ∨
      offset = mmioOffset .queueSizeMax ∨
      offset = mmioOffset .queueReady ∨
      offset = mmioOffset .interruptStatus ∨
      offset = mmioOffset .status ∨
      offset = mmioOffset .shmLenLow ∨
      offset = mmioOffset .shmLenHigh ∨
      offset = mmioOffset .shmBaseLow ∨
      offset = mmioOffset .shmBaseHigh ∨
      offset = mmioOffset .configGeneration ∨
      (offset = mmioOffset .queueReset ∧
        hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = true ∧
        st.featuresLocked = true)
  else
    cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER ∧
    (offset = mmioOffset .status ∨
     offset = mmioOffset .interruptAck ∨
     (statusHasBit st.status VIRTIO_STATUS_SUSPEND = false ∧
      (offset = mmioOffset .deviceFeaturesSel ∨
       offset = mmioOffset .driverFeatures ∨
       offset = mmioOffset .driverFeaturesSel ∨
       offset = mmioOffset .queueSel ∨
       offset = mmioOffset .queueSize ∨
       offset = mmioOffset .queueReady ∨
       offset = mmioOffset .queueNotify ∨
       offset = mmioOffset .queueDescLow ∨
       offset = mmioOffset .queueDescHigh ∨
       offset = mmioOffset .queueDriverLow ∨
       offset = mmioOffset .queueDriverHigh ∨
       offset = mmioOffset .queueDeviceLow ∨
       offset = mmioOffset .queueDeviceHigh ∨
       offset = mmioOffset .shmSel ∨
       (offset = mmioOffset .queueReset ∧
         canResetQueueStatus st.status = true ∧
         hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = true ∧
         st.featuresLocked = true))))

/-- Execute one deterministic step of the VirtIO 1.4 MMIO transport state machine (§4.2, §3.4). -/
def stepMmio (cfg : MmioDeviceConfig) (st : MmioState) : MmioAction → MmioStepOutcome
  | .driver (.readReg offset width) =>
    stepMmioRead cfg st offset width
  | .driver (.writeReg offset width val) =>
    stepMmioWrite cfg st offset width val
  | .device (.signalUsed queueIdx) =>
    if !(isDeviceLive st.status || isDeviceSuspendingDrain st.status st.suspendTransition) then
      .rejected (.notifyBeforeDriverOk st.status) st
    else
      match st.queues[queueIdx]? with
      | some q =>
        if q.enabled && !q.resetting then
          .ok { st with interruptStatus := st.interruptStatus ||| MMIO_INT_USED_BUFFER }
        else
          .rejected (.notifyInactiveQueue queueIdx) st
      | none => .rejected (.notifyInactiveQueue queueIdx) st
  | .device (.updateConfig offset newBytes) =>
    if cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER then
      .rejected .placeholderDevice st
    else if isDeviceConfigChangeDeferred st.status st.suspendTransition then
      -- §3.4.2: While suspending/suspended/resuming, MUST NOT expose config-space modifications or
      -- send config-change notifications; stage the update in `pendingConfigSpace` until resume.
      let baseCs := st.pendingConfigSpace.getD st.configSpace
      match baseCs.deviceUpdate? offset newBytes with
      | none => .rejected (.configOutOfBounds offset newBytes.length) st
      | some cs' =>
        .ok { st with pendingConfigSpace := some cs', deferredConfigChange := true }
    else
      match st.configSpace.deviceUpdate? offset newBytes with
      | none => .rejected (.configOutOfBounds offset newBytes.length) st
      | some cs' =>
        let st1 := { st with configSpace := cs' }
        if isDeviceLive st.status then
          .ok { st1 with interruptStatus := st1.interruptStatus ||| MMIO_INT_CONFIG_CHANGE }
        else
          .ok st1
  | .device .signalNeedsReset =>
    let irq :=
      if statusHasBit st.status VIRTIO_STATUS_DRIVER_OK then
        st.interruptStatus ||| MMIO_INT_CONFIG_CHANGE
      else
        st.interruptStatus
    .ok { st with
      status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
      interruptStatus := irq
      suspendTransition := .none
      deferredConfigChange := false
      pendingConfigSpace := none }
  | .device (.completeQueueReset queueIdx) =>
    if !canResetQueueStatus st.status then
      .rejected (.queueConfigNotAllowed queueIdx st.status) st
    else
      match st.queues[queueIdx]? with
      | some q =>
        if q.resetting then
          .ok { st with queues := updateListAt st.queues queueIdx (QueueSlotConfig.resetQueueOnly .mmio) }
        else
          .rejected (.invalidQueueSelect queueIdx) st
      | none => .rejected (.invalidQueueSelect queueIdx) st
  | .device (.completeSuspend succeeded) =>
    if st.suspendTransition == .suspending && st.status == STATUS_SUSPENDING then
      if succeeded then
        .ok { st with status := STATUS_SUSPENDED, suspendTransition := .none }
      else
        .ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          interruptStatus := st.interruptStatus ||| MMIO_INT_CONFIG_CHANGE
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }
    else
      .rejected (.suspendTransitionNotPending st.status) st
  | .device (.completeResume succeeded) =>
    if st.suspendTransition == .resuming && st.status == STATUS_SUSPENDING then
      if succeeded then
        let csFinal := st.pendingConfigSpace.getD st.configSpace
        let irq :=
          if st.deferredConfigChange then
            st.interruptStatus ||| MMIO_INT_CONFIG_CHANGE
          else
            st.interruptStatus
        .ok { st with
          status := STATUS_INIT_DRIVER_OK
          configSpace := csFinal
          interruptStatus := irq
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }
      else
        .ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          interruptStatus := st.interruptStatus ||| MMIO_INT_CONFIG_CHANGE
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }
    else
      .rejected (.suspendTransitionNotPending st.status) st

/-- Execute a sequence of `MmioAction`s starting from `st`. -/
def runMmioTrace (cfg : MmioDeviceConfig) (st : MmioState) (acts : List MmioAction) :
    MmioState × List MmioStepOutcome :=
  acts.foldl (fun (cur, acc) act =>
    let out := stepMmio cfg cur act
    (out.state, acc ++ [out])) (st, [])


/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.notify.no_before_driver_ok" decision] stepMmio
attribute [oasis "config.access.pre_features_ok_read_only" decision] stepMmio
attribute [oasis "mmio.probe.magic_version_and_placeholder" definition] MmioProbeSpec
attribute [oasis "mmio.probe.magic_version_and_placeholder" definition] MmioDriverAccessOk
attribute [oasis "mmio.probe.magic_version_and_placeholder" definition] MMIO_MAGIC_VALUE_CONST
attribute [oasis "mmio.probe.magic_version_and_placeholder" definition] MMIO_VERSION_MODERN
attribute [oasis "mmio.probe.magic_version_and_placeholder" definition] MMIO_DEVICE_ID_PLACEHOLDER
attribute [oasis "mmio.probe.magic_version_and_placeholder" decision] mmioProbeDevice
attribute [oasis "mmio.probe.magic_version_and_placeholder" decision] mmioDriverAccessCheck
attribute [oasis "mmio.probe.magic_version_and_placeholder" decision] stepMmio
attribute [oasis "mmio.regs.width_align_direction_and_selectors" definition] MmioDriverAccessOk
attribute [oasis "mmio.regs.width_align_direction_and_selectors" definition] MmioDriverSelectorWritten
attribute [oasis "mmio.regs.width_align_direction_and_selectors" definition] MMIO_SHM_UNIMPLEMENTED_WORD
attribute [oasis "mmio.regs.width_align_direction_and_selectors" decision] mmioDriverAccessCheck
attribute [oasis "mmio.regs.width_align_direction_and_selectors" decision] mmioDriverSelectorWrittenOk
attribute [oasis "mmio.regs.width_align_direction_and_selectors" decision] stepMmio
attribute [oasis "mmio.regs.full_32bit_no_truncation" definition] MmioQueueEnableOk
attribute [oasis "mmio.regs.full_32bit_no_truncation" decision] stepMmio
attribute [oasis "mmio.regs.full_32bit_no_truncation" decision] runMmioTrace
attribute [oasis "mmio.regs.full_32bit_no_truncation" decision] mmioQueueEnableCheck
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" definition] MmioQueueEnableOk
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" decision] mmioQueueEnableCheck
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" decision] stepMmio
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" decision] runMmioTrace
attribute [oasis "bridge.queue.reenable_new_config" decision] stepMmio
attribute [oasis "mmio.queue.stop_vs_ring_reset" interpretation] MmioQueueEnableOk
attribute [oasis "mmio.queue.stop_vs_ring_reset" decision] stepMmio
attribute [oasis "mmio.queue.reset_and_reenable" definition] MmioDriverAccessOk
attribute [oasis "mmio.queue.reset_and_reenable" definition] MmioQueueEnableOk
attribute [oasis "mmio.queue.reset_and_reenable" definition] MmioRegister.queueReset
attribute [oasis "mmio.queue.reset_and_reenable" decision] mmioDriverAccessCheck
attribute [oasis "mmio.queue.reset_and_reenable" decision] stepMmioRead
attribute [oasis "mmio.queue.reset_and_reenable" decision] stepMmio
attribute [oasis "mmio.irq.status_ack_and_reset_clear" definition] MMIO_INT_USED_BUFFER
attribute [oasis "mmio.irq.status_ack_and_reset_clear" definition] MMIO_INT_CONFIG_CHANGE
attribute [oasis "mmio.irq.status_ack_and_reset_clear" definition] resetMmioState
attribute [oasis "mmio.irq.status_ack_and_reset_clear" decision] stepMmio
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] stepMmio
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] stepMmio
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" decision] stepMmio
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] stepMmio
attribute [oasis "lifecycle.suspend.device_ignore_config_writes_while_suspended" decision] stepMmio
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" decision] stepMmio

end LeanVirtio.Transport
