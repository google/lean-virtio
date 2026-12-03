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
# VirtIO 1.4 Device Lifecycle, Feature Negotiation, Reset, Suspend & Driver Notifications

Formalizes transport-independent OASIS VIRTIO 1.4 CS01 modern (`VIRTIO_F_VERSION_1`)
facility rules:
- §2.1 Device Status Field (`ACKNOWLEDGE`, `DRIVER`, `FEATURES_OK`, `DRIVER_OK`,
  `SUSPEND`, `DEVICE_NEEDS_RESET`, `FAILED`) and monotonic initialization transitions (§3.1)
- §2.2 & §6 Feature Bits, reserved feature dependencies, transport restrictions,
  `VIRTIO_F_SUSPEND` (43), and feature lock-in upon `FEATURES_OK`
- §2.4 Device Reset (writing `0` to device status) and §3.3 Device Cleanup
- §3.4 Device Suspend & Resume (`SUSPEND` bit 4, `VIRTIO_F_SUSPEND`, deferred config notifications)
- §2.9 Driver Notification payload encoding/decoding (`VIRTIO_F_NOTIFICATION_DATA`)
-/

module

public import LeanVirtio.Core.Basic
public import LeanVirtio.Core.Features
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr

@[expose] public section

namespace LeanVirtio.Transport

/-! ## 1. Transport Kind & Device Status Bits (§2.1) -/

/-- Supported modern VirtIO 1.4 transport buses (§4.1 PCI, §4.2 MMIO). -/
inductive TransportKind where
  | pci
  | mmio
  deriving DecidableEq, Repr, Inhabited

/-- Device status bit 0: guest OS has found the device (§2.1). -/
def VIRTIO_STATUS_ACKNOWLEDGE : Nat := 1
/-- Device status bit 1: guest OS knows how to drive the device (§2.1). -/
def VIRTIO_STATUS_DRIVER : Nat := 2
/-- Device status bit 2: driver is set up and ready to drive the device (§2.1). -/
def VIRTIO_STATUS_DRIVER_OK : Nat := 4
/-- Device status bit 3: driver acknowledged all understood features (§2.1). -/
def VIRTIO_STATUS_FEATURES_OK : Nat := 8
/-- Device status bit 4: when `VIRTIO_F_SUSPEND` is negotiated, device suspended by driver (§2.1, §3.4). -/
def VIRTIO_STATUS_SUSPEND : Nat := 16
/-- Device status bit 6: device experienced an unrecoverable error (§2.1). -/
def VIRTIO_STATUS_DEVICE_NEEDS_RESET : Nat := 64
/-- Device status bit 7: something went wrong in the guest driver (§2.1). -/
def VIRTIO_STATUS_FAILED : Nat := 128

/-- Bitmask of all defined Device Status bits (§2.1). -/
def VIRTIO_STATUS_KNOWN_MASK : Nat :=
  VIRTIO_STATUS_ACKNOWLEDGE |||
  VIRTIO_STATUS_DRIVER |||
  VIRTIO_STATUS_DRIVER_OK |||
  VIRTIO_STATUS_FEATURES_OK |||
  VIRTIO_STATUS_SUSPEND |||
  VIRTIO_STATUS_DEVICE_NEEDS_RESET |||
  VIRTIO_STATUS_FAILED

/-- Canonical cumulative status values along normal initialization and suspend/resume (§3.1.1, §3.4). -/
def STATUS_INIT_ACK : Nat := VIRTIO_STATUS_ACKNOWLEDGE
def STATUS_INIT_DRIVER : Nat := VIRTIO_STATUS_ACKNOWLEDGE ||| VIRTIO_STATUS_DRIVER
def STATUS_INIT_FEATURES_OK : Nat :=
  VIRTIO_STATUS_ACKNOWLEDGE ||| VIRTIO_STATUS_DRIVER ||| VIRTIO_STATUS_FEATURES_OK
def STATUS_INIT_DRIVER_OK : Nat :=
  VIRTIO_STATUS_ACKNOWLEDGE ||| VIRTIO_STATUS_DRIVER |||
  VIRTIO_STATUS_FEATURES_OK ||| VIRTIO_STATUS_DRIVER_OK
/-- Intermediate status while a §3.4 suspend or resume handshake is pending (`DRIVER_OK | SUSPEND`). -/
def STATUS_SUSPENDING : Nat :=
  STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_SUSPEND
/-- Steady suspended status (`ACKNOWLEDGE | DRIVER | FEATURES_OK | SUSPEND`, `DRIVER_OK = 0`, §3.4). -/
def STATUS_SUSPENDED : Nat :=
  STATUS_INIT_FEATURES_OK ||| VIRTIO_STATUS_SUSPEND

/-- Test whether status bitmask `status` has `bit` set. -/
def statusHasBit (status bit : Nat) : Bool :=
  (status &&& bit) != 0

/-- True iff `status` fits in 8 bits and sets only defined VirtIO 1.4 status bits (§2.1). -/
def statusValidBits (status : Nat) : Bool :=
  decide (status < 256) && ((status &&& VIRTIO_STATUS_KNOWN_MASK) == status)

/-- High-level lifecycle phase derived from a device status bitmask (§2.1, §3.1, §3.4). -/
inductive LifecyclePhase where
  | reset
  | acknowledged
  | driverLoaded
  | featuresOk
  | driverOk
  | suspending
  | suspended
  | failed
  | needsReset
  deriving DecidableEq, Repr, Inhabited

/-- Pending asynchronous §3.4 suspend/resume transition while `status == STATUS_SUSPENDING`. -/
inductive SuspendTransition where
  | none
  | suspending
  | resuming
  deriving DecidableEq, Repr, Inhabited

/-- Classify a valid status register value into its high-level `LifecyclePhase`. -/
def classifyStatus (status : Nat) : LifecyclePhase :=
  if status == 0 then .reset
  else if statusHasBit status VIRTIO_STATUS_FAILED then .failed
  else if statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET then .needsReset
  else if status == STATUS_SUSPENDING then .suspending
  else if status == STATUS_SUSPENDED then .suspended
  else if status == STATUS_INIT_DRIVER_OK then .driverOk
  else if status == STATUS_INIT_FEATURES_OK then .featuresOk
  else if status == STATUS_INIT_DRIVER then .driverLoaded
  else if status == STATUS_INIT_ACK then .acknowledged
  else .failed

/-- Reason a driver status write was rejected by §2.1 / §3.1.1 / §3.4 rules. -/
inductive StatusTransitionError where
  | undefinedBits (raw : Nat)
  | driverWroteDeviceNeedsReset (raw : Nat)
  | clearedBit (curStatus newStatus : Nat)
  | failedRequiresReset (curStatus newStatus : Nat)
  | needsResetRequiresReset (curStatus newStatus : Nat)
  | suspendNotNegotiated (curStatus newStatus : Nat)
  | invalidSequence (curStatus newStatus : Nat)
  deriving DecidableEq, Repr

/-- Outcome of validating a driver write to the `device_status` / `Status` register. -/
inductive StatusWriteResult where
  /-- Writing `0` triggers a full device reset (§2.4). -/
  | reset
  /-- Valid forward monotonic initialization step (§3.1.1). -/
  | advanced (nextStatus : Nat)
  /-- Driver set `SUSPEND` (16) from live `DRIVER_OK` with `VIRTIO_F_SUSPEND` negotiated (§3.4). -/
  | suspendRequested (nextStatus : Nat)
  /-- Driver set `DRIVER_OK` (4) from `STATUS_SUSPENDED` with `VIRTIO_F_SUSPEND` negotiated (§3.4). -/
  | resumeRequested (nextStatus : Nat)
  /-- Driver latched `FAILED` (bit 7) to abort initialization/operation (§2.1.1, §3.1.1). -/
  | failedLatched (nextStatus : Nat)
  /-- Device rejected negotiated features and left `FEATURES_OK` clear (§2.2.2, §3.1.1 step 6). -/
  | featuresOkRejected (nextStatus : Nat)
  /-- Invalid driver status transition rejected without mutating status. -/
  | rejected (err : StatusTransitionError)
  deriving DecidableEq, Repr

/-- Validate a driver write `newStatus` against current status `curStatus`, device acceptance
    `featuresAcceptable` of the staged feature subset, and whether `VIRTIO_F_SUSPEND` (43) was
    negotiated (`suspendNegotiated`, §2.1, §2.2.2, §2.4, §3.1.1, §3.4). -/
def validateStatusWrite
    (curStatus newStatus : Nat)
    (featuresAcceptable : Bool)
    (suspendNegotiated : Bool := false) : StatusWriteResult :=
  -- §2.4: Writing exact 0 always requests a device reset.
  if newStatus == 0 then
    .reset
  else if !statusValidBits newStatus then
    .rejected (.undefinedBits newStatus)
  else if !statusHasBit curStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
      statusHasBit newStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET then
    .rejected (.driverWroteDeviceNeedsReset newStatus)
  -- §2.1.1: The driver MUST NOT clear a device status bit.
  else if (newStatus &&& curStatus) != curStatus then
    .rejected (.clearedBit curStatus newStatus)
  -- §2.1.1: Once FAILED is set, the driver MUST reset before re-initializing.
  else if statusHasBit curStatus VIRTIO_STATUS_FAILED then
    .rejected (.failedRequiresReset curStatus newStatus)
  -- §2.1.1 / §3.1.1: Setting FAILED latches bit 7 without adding new forward bits.
  else if statusHasBit newStatus VIRTIO_STATUS_FAILED then
    if newStatus == (curStatus ||| VIRTIO_STATUS_FAILED) then
      .failedLatched newStatus
    else
      .rejected (.invalidSequence curStatus newStatus)
  -- §2.1.1: Once DEVICE_NEEDS_RESET is set, no forward transitions until reset.
  else if statusHasBit curStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET then
    .rejected (.needsResetRequiresReset curStatus newStatus)
  -- §3.1.1 Steps 2, 3, 5, 8: strict monotonic initialization progression.
  else if curStatus == 0 && newStatus == STATUS_INIT_ACK then
    .advanced STATUS_INIT_ACK
  else if curStatus == STATUS_INIT_ACK && newStatus == STATUS_INIT_DRIVER then
    .advanced STATUS_INIT_DRIVER
  else if curStatus == STATUS_INIT_DRIVER && newStatus == STATUS_INIT_FEATURES_OK then
    if featuresAcceptable then
      .advanced STATUS_INIT_FEATURES_OK
    else
      .featuresOkRejected curStatus
  else if curStatus == STATUS_INIT_FEATURES_OK && newStatus == STATUS_INIT_DRIVER_OK then
    .advanced STATUS_INIT_DRIVER_OK
  -- §3.4: Driver initiates Device Suspend from live DRIVER_OK by setting SUSPEND (16).
  else if curStatus == STATUS_INIT_DRIVER_OK && newStatus == STATUS_SUSPENDING then
    if suspendNegotiated then
      .suspendRequested STATUS_SUSPENDING
    else
      .rejected (.suspendNotNegotiated curStatus newStatus)
  -- §3.4: Driver initiates Device Resume from STATUS_SUSPENDED by setting DRIVER_OK (4).
  else if curStatus == STATUS_SUSPENDED && newStatus == STATUS_SUSPENDING then
    if suspendNegotiated then
      .resumeRequested STATUS_SUSPENDING
    else
      .rejected (.suspendNotNegotiated curStatus newStatus)
  else
    .rejected (.invalidSequence curStatus newStatus)

/-- True iff the device is live (`DRIVER_OK` set and none of `SUSPEND`, `FAILED`, or `DEVICE_NEEDS_RESET`). -/
def isDeviceLive (status : Nat) : Bool :=
  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-- True iff the device is fully suspended (`SUSPEND` set, `DRIVER_OK` clear, neither `FAILED`
    nor `DEVICE_NEEDS_RESET`, §3.4). -/
def isDeviceSuspended (status : Nat) : Bool :=
  statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_DRIVER_OK &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-- True iff the device is in the §3.4.2 suspending drain phase: `DRIVER_OK` and `SUSPEND`
    are both set, neither `FAILED` nor `DEVICE_NEEDS_RESET` is set, and
    `suspendTransition = .suspending` (draining already in-flight buffers and used-buffer
    notifications before clearing `DRIVER_OK` to present `STATUS_SUSPENDED`). -/
def isDeviceSuspendingDrain (status : Nat) (trans : SuspendTransition) : Bool :=
  statusHasBit status VIRTIO_STATUS_DRIVER_OK &&
  statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
  (trans == .suspending)

/-- True iff the device is in a §3.4 suspend/resume period where configuration-change
    notifications MUST NOT be delivered immediately and MUST instead be deferred until
    resume completes: fully suspended (`isDeviceSuspended`), actively suspending
    (`SUSPEND` set with `trans = .suspending`), or actively resuming (`SUSPEND` set with
    `trans = .resuming`), excluding `FAILED` and `DEVICE_NEEDS_RESET`. -/
def isDeviceConfigChangeDeferred (status : Nat) (trans : SuspendTransition) : Bool :=
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
  (isDeviceSuspended status ||
    (statusHasBit status VIRTIO_STATUS_SUSPEND &&
      (trans == .suspending || trans == .resuming)))

/-- True iff per-queue reset (`queue_reset = 1` / `QueueReset = 1` / `.completeQueueReset`)
    is permitted by `status` (§2.1, §2.6.1, §3.4): forbidden while `SUSPEND`, `FAILED`,
    or `DEVICE_NEEDS_RESET` is set. -/
def canResetQueueStatus (status : Nat) : Bool :=
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-- True iff driver feature bits may be written (§3.1.1 steps 4–5: after `DRIVER`, before `FEATURES_OK`). -/
def canWriteDriverFeatures (status : Nat) : Bool :=
  statusHasBit status VIRTIO_STATUS_DRIVER &&
  !statusHasBit status VIRTIO_STATUS_FEATURES_OK &&
  !statusHasBit status VIRTIO_STATUS_DRIVER_OK &&
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-- True iff device-specific configuration space may be read (§2.5.2: allowed before `FEATURES_OK`). -/
def canReadConfigSpace (status : Nat) : Bool :=
  !statusHasBit status VIRTIO_STATUS_FAILED

/-- True iff device-specific configuration space may be written (§3.1.1 step 4 vs step 7, §3.4.1, §3.4.2):
    forbidden once `SUSPEND` (16), `FAILED`, or `DEVICE_NEEDS_RESET` is set. -/
def canWriteConfigSpace (status : Nat) : Bool :=
  statusHasBit status VIRTIO_STATUS_FEATURES_OK &&
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET

/-! ## 2. Reserved Feature Bits & Negotiation Rules (§2.2, §6) -/

/-- Reserved feature bit indices defined by OASIS VIRTIO 1.4 CS01 (§6). -/
def VIRTIO_F_INDIRECT_DESC : Nat := 28
def VIRTIO_F_EVENT_IDX : Nat := 29
def VIRTIO_F_VERSION_1 : Nat := 32
def VIRTIO_F_ACCESS_PLATFORM : Nat := 33
def VIRTIO_F_RING_PACKED : Nat := 34
def VIRTIO_F_IN_ORDER : Nat := 35
def VIRTIO_F_ORDER_PLATFORM : Nat := 36
def VIRTIO_F_SR_IOV : Nat := 37
def VIRTIO_F_NOTIFICATION_DATA : Nat := 38
def VIRTIO_F_NOTIF_CONFIG_DATA : Nat := 39
def VIRTIO_F_RING_RESET : Nat := 40
def VIRTIO_F_ADMIN_VQ : Nat := 41
def VIRTIO_F_SUSPEND : Nat := 43

/-- Number of 32-bit feature words covering bits 0..127 (§2.2). -/
def MAX_FEATURE_WORDS : Nat := 4

/-- Bitmask with only feature bit `idx` set. -/
def featureBit (idx : Nat) : Nat := 1 <<< idx

/-- Test whether feature bit `idx` is set in `mask`. -/
def hasFeatureBit (mask idx : Nat) : Bool :=
  (mask &&& featureBit idx) != 0

/-- Extract the 32-bit feature word selected by `sel` (§4.1.4.3, §4.2.2). -/
def featureWord (mask sel : Nat) : Nat :=
  if sel < MAX_FEATURE_WORDS then
    (mask >>> (sel * 32)) % U32_MOD
  else
    0

/-- Update the 32-bit feature word at page `sel` with `word` (mod `2^32`).
    Pages `sel ≥ MAX_FEATURE_WORDS` have no defined bits and leave `mask` unchanged. -/
def writeFeatureWord (mask sel word : Nat) : Nat :=
  if sel < MAX_FEATURE_WORDS then
    let shift := sel * 32
    let loPart := mask % (1 <<< shift)
    let hiPart := (mask >>> (shift + 32)) <<< (shift + 32)
    loPart + ((word % U32_MOD) <<< shift) + hiPart
  else
    mask

/-- Feature bits allocated to modern VirtIO 1.4 transport `kind` (§2.2, §6):
    - Modern device-specific bits `0..23` and `50..127`
    - Transport-common reserved bits `28..29`, `32..36`, `38`, `40`, `43` (`VIRTIO_F_SUSPEND`)
    - PCI-only reserved bits `37` (`SR_IOV`, ONLY when `sriovCap = true` per §6), `39` (`NOTIF_CONFIG_DATA`), `41` (`ADMIN_VQ`)
    Excludes legacy bits `24..27`, legacy virtio-net bit `42` (and `41` on MMIO, see AMB-21),
    reserved gaps `30..31`, `44..49`, and `≥ 128`. -/
def allowedFeaturesMask (kind : TransportKind) (sriovCap : Bool := true) : Nat :=
  let devLow := (1 <<< 24) - 1
  let devHigh := ((1 <<< 78) - 1) <<< 50
  let commonReserved :=
    featureBit VIRTIO_F_INDIRECT_DESC |||
    featureBit VIRTIO_F_EVENT_IDX |||
    featureBit VIRTIO_F_VERSION_1 |||
    featureBit VIRTIO_F_ACCESS_PLATFORM |||
    featureBit VIRTIO_F_RING_PACKED |||
    featureBit VIRTIO_F_IN_ORDER |||
    featureBit VIRTIO_F_ORDER_PLATFORM |||
    featureBit VIRTIO_F_NOTIFICATION_DATA |||
    featureBit VIRTIO_F_RING_RESET |||
    featureBit VIRTIO_F_SUSPEND
  let pciOnly :=
    (if sriovCap then featureBit VIRTIO_F_SR_IOV else 0) |||
    featureBit VIRTIO_F_NOTIF_CONFIG_DATA |||
    featureBit VIRTIO_F_ADMIN_VQ
  match kind with
  | .pci  => devLow ||| commonReserved ||| pciOnly ||| devHigh
  | .mmio => devLow ||| commonReserved ||| devHigh

/-- True iff `mask` sets only features defined and permitted on `kind` (with PCI `sriovCap` gate, §2.2, §6). -/
def featureMaskTransportValid (kind : TransportKind) (mask : Nat) (sriovCap : Bool := true) : Bool :=
  (mask &&& allowedFeaturesMask kind sriovCap) == mask

/-- A feature dependency `(reqBit, depBit)` means negotiating `reqBit` requires `depBit` (§2.2). -/
abbrev FeatureDep := Nat × Nat

/-- Check that every dependency `(req, dep) ∈ deps` holds in `mask` (§2.2.1, §2.2.2). -/
def featureDepsSatisfied (mask : Nat) (deps : List FeatureDep) : Bool :=
  deps.all fun (req, dep) => !hasFeatureBit mask req || hasFeatureBit mask dep

/-- Declarative feature-dependency predicate matching `featureDepsSatisfied` (§2.2.1, §2.2.2). -/
def FeatureDepsSatisfiedProp (mask : Nat) (deps : List FeatureDep) : Prop :=
  ∀ dep ∈ deps, hasFeatureBit mask dep.1 = true → hasFeatureBit mask dep.2 = true

/-- Check whether the device's offered feature mask complies with modern VirtIO 1.4 (§2.2.2, §6.2):
    must offer `VIRTIO_F_VERSION_1`, must not offer reserved or wrong-transport bits (including
    `VIRTIO_F_SR_IOV` when `!sriovCap`), and must satisfy all feature dependencies. -/
def deviceOfferedFeaturesValid
    (kind : TransportKind) (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool := true) : Bool :=
  hasFeatureBit offered VIRTIO_F_VERSION_1 &&
  featureMaskTransportValid kind offered sriovCap &&
  featureDepsSatisfied offered deps

/-- Independent declarative specification for valid modern VirtIO 1.4 device-offered features (§2.2.2, §6.2). -/
structure DeviceOfferedFeaturesProp
    (kind : TransportKind) (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool := true) : Prop where
  offers_version_1  : hasFeatureBit offered VIRTIO_F_VERSION_1 = true
  transport_allowed : (offered &&& allowedFeaturesMask kind sriovCap) = offered
  deps_satisfied    : FeatureDepsSatisfiedProp offered deps

/-- Check whether the driver's accepted feature mask is a valid modern VirtIO 1.4 subset (§2.2, §6):
    1. Accepts `VIRTIO_F_VERSION_1` (§6.1)
    2. Is a subset of `offered` (§2.2.1: MUST NOT accept unoffered features)
    3. Contains only transport-allowed defined bits (including `sriovCap` gate for `VIRTIO_F_SR_IOV`, §2.2.1, §6)
    4. Satisfies all feature dependencies `deps` (§2.2.1) -/
def driverAcceptedFeaturesValid
    (kind : TransportKind) (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool := true) : Bool :=
  hasFeatureBit accepted VIRTIO_F_VERSION_1 &&
  ((accepted &&& offered) == accepted) &&
  featureMaskTransportValid kind accepted sriovCap &&
  featureDepsSatisfied accepted deps

/-- Independent declarative specification for valid modern VirtIO 1.4 driver-accepted features (§2.2.1, §6.1). -/
structure DriverAcceptedFeaturesProp
    (kind : TransportKind) (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool := true) : Prop where
  accepts_version_1 : hasFeatureBit accepted VIRTIO_F_VERSION_1 = true
  subset_of_offered : (accepted &&& offered) = accepted
  transport_allowed : (accepted &&& allowedFeaturesMask kind sriovCap) = accepted
  deps_satisfied    : FeatureDepsSatisfiedProp accepted deps

/-- Project negotiated 64/128-bit feature bitmask into Phase 1a `VqFeatures`. -/
def toVqFeatures (features : Nat) : VqFeatures :=
  { indirectDesc := hasFeatureBit features VIRTIO_F_INDIRECT_DESC
    eventIdx     := hasFeatureBit features VIRTIO_F_EVENT_IDX
    ringPacked   := hasFeatureBit features VIRTIO_F_RING_PACKED
    inOrder      := hasFeatureBit features VIRTIO_F_IN_ORDER }

/-! ## 3. Driver Notification Payload (§2.9) -/

/-- Decoded payload of a driver available-buffer notification (§2.9, §4.1.5.2, §4.2.3.3). -/
structure DriverNotifyPayload where
  /-- Virtqueue index (or `queue_notif_config_data` when `VIRTIO_F_NOTIF_CONFIG_DATA` is set). -/
  vqId     : Nat
  /-- 15-bit ring offset (low 15 bits of `avail.idx` for Split; slot offset for Packed). -/
  nextOff  : Nat
  /-- 1-bit wrap counter (bit 15 of `avail.idx` for Split; wrap counter for Packed). -/
  nextWrap : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Decode a 32-bit little-endian notification word (`VIRTIO_F_NOTIFICATION_DATA`, §2.9). -/
def decodeDriverNotify32 (raw : Nat) : DriverNotifyPayload :=
  { vqId     := raw % U16_MOD
    nextOff  := (raw >>> 16) % 32768
    nextWrap := ((raw >>> 31) % 2) == 1 }

/-- Encode a `DriverNotifyPayload` into its 32-bit little-endian notification word (§2.9). -/
def encodeDriverNotify32 (p : DriverNotifyPayload) : Nat :=
  (p.vqId % U16_MOD) |||
  ((p.nextOff % 32768) <<< 16) |||
  (if p.nextWrap then (1 <<< 31) else 0)

/-- Mode-tagged decoded payload of a driver available-buffer notification (§2.9, §4.1.5.2, §4.2.3.3):
    - `vqOnly`: `VIRTIO_F_NOTIFICATION_DATA` not negotiated (16-bit queue identifier / config data).
    - `splitWithData`: `VIRTIO_F_NOTIFICATION_DATA` without `VIRTIO_F_RING_PACKED`; bits `31:16`
      carry the full 16-bit `availIdx`.
    - `packedWithData`: `VIRTIO_F_NOTIFICATION_DATA` with `VIRTIO_F_RING_PACKED`; bits `30:16`
      carry 15-bit `nextOff` (`0..32767`) and bit `31` carries 1-bit `nextWrap`. -/
inductive DecodedNotifyData where
  | vqOnly (vqToken : Nat)
  | splitWithData (vqToken : Nat) (availIdx : Nat)
  | packedWithData (vqToken : Nat) (nextOff : Nat) (nextWrap : Bool)
  deriving DecidableEq, Repr

/-- Explicit decode/validation errors for a driver notification write (§2.9, §4.1.5.2.1, §4.2.2.2, §6). -/
inductive NotifyDecodeErr where
  | notifConfigDataUnsupportedOnMmio
  | invalidAccessWidth (widthBytes : Nat)
  | highBitsNonZeroWithoutNotifData (raw : Nat)
  | tokenMismatch (expected actual : Nat)
  deriving DecidableEq, Repr

/-- §2.9, §4.1.5.2.1: Expected 16-bit queue identifier in bits `15:0` of a driver notification:
    `queueNotifConfigData % U16_MOD` when `notifConfigData = true`, else `vqIndex % U16_MOD`. -/
def expectedNotifyToken (notifConfigData : Bool) (vqIndex queueNotifConfigData : Nat) : Nat :=
  (if notifConfigData then queueNotifConfigData else vqIndex) % U16_MOD

/-- §2.9, §4.1.5.2, §4.2.3.3: Encode a 32-bit Split Virtqueue driver notification with
    `VIRTIO_F_NOTIFICATION_DATA`: `vqToken` in bits `15:0` and 16-bit `availIdx` in bits `31:16`. -/
def encodeSplitNotify32 (vqToken availIdx : Nat) : Nat :=
  (vqToken % U16_MOD) ||| ((availIdx % U16_MOD) <<< 16)

/-- §2.9, §4.1.5.2, §4.2.3.3: Encode a 32-bit Packed Virtqueue driver notification with
    `VIRTIO_F_NOTIFICATION_DATA`: `vqToken` in bits `15:0`, 15-bit `nextOff` in bits `30:16`,
    and 1-bit `nextWrap` in bit `31`. Returns `none` if `nextOff ≥ MAX_QUEUE_SIZE`. -/
def encodePackedNotify32 (vqToken nextOff : Nat) (nextWrap : Bool) : Option Nat :=
  if nextOff ≥ MAX_QUEUE_SIZE then
    none
  else
    some ((vqToken % U16_MOD) ||| (nextOff <<< 16) ||| (if nextWrap then (1 <<< 31) else 0))

/-- §2.9, §4.1.5.2.1, §4.2.2.2, §4.2.3.3, §6: Validate and decode a driver notification write across
    all valid combinations of `(kind, notificationData, notifConfigData)` and Split vs. Packed modes:
    - `VIRTIO_F_NOTIF_CONFIG_DATA` is PCI-only and forbidden on MMIO (§6).
    - Access byte width: PCI requires `2` when `!notificationData` and `4` when `notificationData`
      (§4.1.5.2.1); MMIO control writes are always `4` bytes (§4.2.2.2).
    - Without `notificationData`: upper bits (`raw >>> 16`) MUST be `0`.
    - Bits `15:0` MUST equal `expectedNotifyToken notifConfigData vqIndex queueNotifConfigData`.
    - With `notificationData`: Split decodes 16-bit `availIdx` (`31:16`), while Packed decodes
      15-bit `nextOff` (`(raw >>> 16) &&& 0x7FFF`) and 1-bit `nextWrap` (`((raw >>> 31) &&& 1) == 1`). -/
def decodeDriverNotify
    (kind : TransportKind)
    (notificationData notifConfigData ringPacked : Bool)
    (vqIndex queueNotifConfigData widthBytes raw : Nat) : Except NotifyDecodeErr DecodedNotifyData :=
  let expectedWidth :=
    match kind with
    | .pci  => if notificationData then 4 else 2
    | .mmio => 4
  if kind == .mmio && notifConfigData then
    .error .notifConfigDataUnsupportedOnMmio
  else if widthBytes != expectedWidth then
    .error (.invalidAccessWidth widthBytes)
  else if !notificationData && (raw >>> 16) != 0 then
    .error (.highBitsNonZeroWithoutNotifData raw)
  else
    let expectedTok := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
    let actualTok := raw % U16_MOD
    if actualTok != expectedTok then
      .error (.tokenMismatch expectedTok actualTok)
    else if !notificationData then
      .ok (.vqOnly actualTok)
    else if !ringPacked then
      .ok (.splitWithData actualTok ((raw >>> 16) % U16_MOD))
    else
      let nextOff := (raw >>> 16) &&& 0x7FFF
      let nextWrap := ((raw >>> 31) &&& 1) == 1
      .ok (.packedWithData actualTok nextOff nextWrap)

/-- §2.9, §4.1.5.2.1, §4.2.2.2, §4.2.3.3, §6: Independent declarative specification of a valid
    driver notification write and its decoded payload `decoded`. -/
def DriverNotifyEncodedOk
    (kind : TransportKind)
    (notificationData notifConfigData ringPacked : Bool)
    (vqIndex queueNotifConfigData widthBytes raw : Nat)
    (decoded : DecodedNotifyData) : Prop :=
  (kind = .mmio → notifConfigData = false) ∧
  widthBytes = (match kind with | .pci => if notificationData then 4 else 2 | .mmio => 4) ∧
  (notificationData = false → (raw >>> 16) = 0) ∧
  raw % U16_MOD = expectedNotifyToken notifConfigData vqIndex queueNotifConfigData ∧
  decoded =
    (let tok := raw % U16_MOD
     if !notificationData then
       .vqOnly tok
     else if !ringPacked then
       .splitWithData tok ((raw >>> 16) % U16_MOD)
     else
       .packedWithData tok ((raw >>> 16) &&& 0x7FFF) (((raw >>> 31) &&& 1) == 1))

/-! ## 4. Independent Declarative Status & Lifecycle Relations (§2.1–§2.4, §3.1, §3.4) -/

/-- Independent multi-constructor declarative relation for `validateStatusWrite`
    (§2.1, §2.2.2, §2.4, §3.1.1, §3.4). -/
inductive StatusWriteRel : Nat → Nat → Bool → Bool → StatusWriteResult → Prop where
  | reset (cur : Nat) (acc suspNeg : Bool) :
      StatusWriteRel cur 0 acc suspNeg .reset
  | err_undefined_bits {cur newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hUndef : ¬ (newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS)) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.undefinedBits newS))
  | err_driver_wrote_needs_reset {cur newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hValid : newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS)
      (hCurNoNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hNewNr : statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.driverWroteDeviceNeedsReset newS))
  | err_cleared_bit {cur newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hValid : newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS)
      (hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
               statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hCleared : (newS &&& cur) ≠ cur) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.clearedBit cur newS))
  | err_after_failed {cur newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hValid : newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS)
      (hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
               statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hMono : (newS &&& cur) = cur)
      (hCurFailed : statusHasBit cur VIRTIO_STATUS_FAILED = true) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.failedRequiresReset cur newS))
  | latch_failed {cur newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hValid : newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS)
      (hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
               statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hMono : (newS &&& cur) = cur)
      (hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false)
      (hNewFail : statusHasBit newS VIRTIO_STATUS_FAILED = true)
      (hExact : newS = (cur ||| VIRTIO_STATUS_FAILED)) :
      StatusWriteRel cur newS acc suspNeg (.failedLatched newS)
  | err_failed_with_extra_bits {cur newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hValid : newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS)
      (hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
               statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hMono : (newS &&& cur) = cur)
      (hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false)
      (hNewFail : statusHasBit newS VIRTIO_STATUS_FAILED = true)
      (hNotExact : newS ≠ (cur ||| VIRTIO_STATUS_FAILED)) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.invalidSequence cur newS))
  | err_after_needs_reset {cur newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hValid : newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS)
      (hMono : (newS &&& cur) = cur)
      (hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false)
      (hNewNoFail : statusHasBit newS VIRTIO_STATUS_FAILED = false)
      (hCurNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.needsResetRequiresReset cur newS))
  | advance_ack (acc suspNeg : Bool) :
      StatusWriteRel 0 STATUS_INIT_ACK acc suspNeg (.advanced STATUS_INIT_ACK)
  | advance_driver (acc suspNeg : Bool) :
      StatusWriteRel STATUS_INIT_ACK STATUS_INIT_DRIVER acc suspNeg (.advanced STATUS_INIT_DRIVER)
  | advance_features_ok (suspNeg : Bool) :
      StatusWriteRel STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK true suspNeg (.advanced STATUS_INIT_FEATURES_OK)
  | reject_features_ok (suspNeg : Bool) :
      StatusWriteRel STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK false suspNeg (.featuresOkRejected STATUS_INIT_DRIVER)
  | advance_driver_ok (acc suspNeg : Bool) :
      StatusWriteRel STATUS_INIT_FEATURES_OK STATUS_INIT_DRIVER_OK acc suspNeg (.advanced STATUS_INIT_DRIVER_OK)
  | request_suspend (acc : Bool) :
      StatusWriteRel STATUS_INIT_DRIVER_OK STATUS_SUSPENDING acc true (.suspendRequested STATUS_SUSPENDING)
  | err_suspend_not_negotiated (acc : Bool) :
      StatusWriteRel STATUS_INIT_DRIVER_OK STATUS_SUSPENDING acc false
        (.rejected (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING))
  | request_resume (acc : Bool) :
      StatusWriteRel STATUS_SUSPENDED STATUS_SUSPENDING acc true (.resumeRequested STATUS_SUSPENDING)
  | err_resume_not_negotiated (acc : Bool) :
      StatusWriteRel STATUS_SUSPENDED STATUS_SUSPENDING acc false
        (.rejected (.suspendNotNegotiated STATUS_SUSPENDED STATUS_SUSPENDING))
  | err_invalid_sequence {cur newS : Nat} {acc suspNeg : Bool}
      (hNz : newS ≠ 0)
      (hValid : newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS)
      (hCurNoNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hNewNoNr : statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET = false)
      (hMono : (newS &&& cur) = cur)
      (hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false)
      (hNewNoFail : statusHasBit newS VIRTIO_STATUS_FAILED = false)
      (hNotAck : ¬ (cur = 0 ∧ newS = STATUS_INIT_ACK))
      (hNotDrv : ¬ (cur = STATUS_INIT_ACK ∧ newS = STATUS_INIT_DRIVER))
      (hNotFok : ¬ (cur = STATUS_INIT_DRIVER ∧ newS = STATUS_INIT_FEATURES_OK))
      (hNotDok : ¬ (cur = STATUS_INIT_FEATURES_OK ∧ newS = STATUS_INIT_DRIVER_OK))
      (hNotSusp : ¬ (cur = STATUS_INIT_DRIVER_OK ∧ newS = STATUS_SUSPENDING))
      (hNotRes : ¬ (cur = STATUS_SUSPENDED ∧ newS = STATUS_SUSPENDING)) :
      StatusWriteRel cur newS acc suspNeg (.rejected (.invalidSequence cur newS))

/-! ## 5. Standalone Transport-Agnostic Lifecycle State Machine (§2.1–§2.4, §3.1–§3.4, §6) -/

/-- Static device parameters for the transport-agnostic lifecycle FSM. -/
structure LifecycleConfig where
  kind            : TransportKind := .pci
  offeredFeatures : Nat
  featureDeps     : List FeatureDep := []
  /-- Whether the PCI device exposes an SR-IOV capability structure (required for `VIRTIO_F_SR_IOV`, §6). -/
  sriovCap        : Bool := true
  deriving DecidableEq, Repr, Inhabited

/-- Dynamic state of the transport-agnostic device lifecycle FSM. -/
structure LifecycleState where
  status               : Nat := 0
  driverFeatures       : Nat := 0
  featuresLocked       : Bool := false
  configChangePending  : Bool := false
  suspendTransition    : SuspendTransition := .none
  deferredConfigChange : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Initial post-reset lifecycle state (§2.1, §2.4). -/
def initLifecycleState : LifecycleState := {}

/-- Actions on the transport-agnostic lifecycle FSM. -/
inductive LifecycleAction where
  | writeDriverFeatureWord (sel : Nat) (word : Nat)
  | writeStatus (val : Nat)
  | deviceSignalNeedsReset
  | ackConfigChange
  | deviceConfigChange
  | deviceCompleteSuspend (succeeded : Bool)
  | deviceCompleteResume (succeeded : Bool)
  deriving DecidableEq, Repr

/-- Rejection reasons for `stepLifecycle`. -/
inductive LifecycleError where
  | featureWriteNotAllowed (status : Nat)
  | statusError (err : StatusTransitionError)
  | suspendTransitionNotPending (status : Nat)
  deriving DecidableEq, Repr

/-- Outcome of a single `stepLifecycle` transition. -/
inductive LifecycleOutcome where
  | ok (st : LifecycleState)
  | featuresRejected (st : LifecycleState)
  | rejected (err : LifecycleError) (st : LifecycleState)
  deriving DecidableEq, Repr

/-- Extract the resulting state from any `LifecycleOutcome`. -/
def LifecycleOutcome.state : LifecycleOutcome → LifecycleState
  | .ok st               => st
  | .featuresRejected st => st
  | .rejected _ st       => st -- §2.1: rejected transition leaves state unchanged

/-- Single deterministic step of the transport-agnostic lifecycle FSM (§2.1–§2.4, §3.1, §3.4, §6). -/
def stepLifecycle (cfg : LifecycleConfig) (st : LifecycleState) : LifecycleAction → LifecycleOutcome
  | .writeDriverFeatureWord sel word =>
    if !canWriteDriverFeatures st.status || st.featuresLocked then
      .rejected (.featureWriteNotAllowed st.status) st
    else
      .ok { st with driverFeatures := writeFeatureWord st.driverFeatures sel word }
  | .writeStatus val =>
    let acceptable :=
      deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap
    let suspNeg := st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND
    match validateStatusWrite st.status val acceptable suspNeg with
    | .reset => .ok initLifecycleState
    | .advanced nextStatus =>
      let locked := st.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
      .ok { st with status := nextStatus, featuresLocked := locked, suspendTransition := .none }
    | .suspendRequested nextStatus =>
      .ok { st with status := nextStatus, suspendTransition := .suspending }
    | .resumeRequested nextStatus =>
      .ok { st with status := nextStatus, suspendTransition := .resuming }
    | .failedLatched nextStatus =>
      .ok { st with status := nextStatus, suspendTransition := .none, deferredConfigChange := false }
    | .featuresOkRejected nextStatus =>
      .featuresRejected { st with status := nextStatus }
    | .rejected err =>
      .rejected (.statusError err) st
  | .deviceSignalNeedsReset =>
    -- §2.1.2: Setting DEVICE_NEEDS_RESET under DRIVER_OK MUST trigger config change notification.
    let notifyCfg := st.configChangePending || statusHasBit st.status VIRTIO_STATUS_DRIVER_OK
    .ok { st with
      status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
      configChangePending := notifyCfg
      suspendTransition := .none
      deferredConfigChange := false }
  | .ackConfigChange =>
    .ok { st with configChangePending := false }
  | .deviceConfigChange =>
    -- §3.4.2: While live, raise immediately; while suspending/suspended/resuming, defer until resume.
    if isDeviceLive st.status then
      .ok { st with configChangePending := true }
    else if isDeviceConfigChangeDeferred st.status st.suspendTransition then
      .ok { st with deferredConfigChange := true }
    else
      .ok st
  | .deviceCompleteSuspend succeeded =>
    if st.suspendTransition == .suspending && st.status == STATUS_SUSPENDING then
      if succeeded then
        .ok { st with status := STATUS_SUSPENDED, suspendTransition := .none }
      else
        .ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          configChangePending := true }
    else
      .rejected (.suspendTransitionNotPending st.status) st
  | .deviceCompleteResume succeeded =>
    if st.suspendTransition == .resuming && st.status == STATUS_SUSPENDING then
      if succeeded then
        .ok { st with
          status := STATUS_INIT_DRIVER_OK
          suspendTransition := .none
          configChangePending := st.configChangePending || st.deferredConfigChange
          deferredConfigChange := false }
      else
        .ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          configChangePending := true }
    else
      .rejected (.suspendTransitionNotPending st.status) st

/-- Independent multi-constructor declarative relation for `stepLifecycle` (§2.1–§2.4, §3.1, §3.4, §6). -/
inductive LifecycleStepRel (cfg : LifecycleConfig) :
    LifecycleState → LifecycleAction → LifecycleOutcome → Prop where
  | feature_write_rejected {st : LifecycleState} {sel word : Nat}
      (hBlocked : canWriteDriverFeatures st.status = false ∨ st.featuresLocked = true) :
      LifecycleStepRel cfg st (.writeDriverFeatureWord sel word)
        (.rejected (.featureWriteNotAllowed st.status) st)
  | feature_write_ok {st : LifecycleState} {sel word : Nat}
      (hCan : canWriteDriverFeatures st.status = true)
      (hUnlocked : st.featuresLocked = false) :
      LifecycleStepRel cfg st (.writeDriverFeatureWord sel word)
        (.ok { st with driverFeatures := writeFeatureWord st.driverFeatures sel word })
  | status_reset {st : LifecycleState} {val : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) .reset) :
      LifecycleStepRel cfg st (.writeStatus val) (.ok initLifecycleState)
  | status_advanced {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.advanced nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val)
        (.ok { st with
          status := nextStatus
          featuresLocked := st.featuresLocked || statusHasBit nextStatus VIRTIO_STATUS_FEATURES_OK
          suspendTransition := .none })
  | status_suspend_requested {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.suspendRequested nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val)
        (.ok { st with status := nextStatus, suspendTransition := .suspending })
  | status_resume_requested {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.resumeRequested nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val)
        (.ok { st with status := nextStatus, suspendTransition := .resuming })
  | status_failed_latched {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.failedLatched nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val)
        (.ok { st with status := nextStatus, suspendTransition := .none, deferredConfigChange := false })
  | status_features_rejected {st : LifecycleState} {val nextStatus : Nat} {acc : Bool}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.featuresOkRejected nextStatus)) :
      LifecycleStepRel cfg st (.writeStatus val) (.featuresRejected { st with status := nextStatus })
  | status_rejected {st : LifecycleState} {val : Nat} {acc : Bool} {err : StatusTransitionError}
      (hAcc : acc = true ↔
        (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap))
      (hRel : StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) (.rejected err)) :
      LifecycleStepRel cfg st (.writeStatus val) (.rejected (.statusError err) st)
  | signal_needs_reset (st : LifecycleState) :
      LifecycleStepRel cfg st .deviceSignalNeedsReset
        (.ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          configChangePending := st.configChangePending || statusHasBit st.status VIRTIO_STATUS_DRIVER_OK
          suspendTransition := .none
          deferredConfigChange := false })
  | ack_config_change (st : LifecycleState) :
      LifecycleStepRel cfg st .ackConfigChange
        (.ok { st with configChangePending := false })
  | config_change_live {st : LifecycleState}
      (hLive : isDeviceLive st.status = true) :
      LifecycleStepRel cfg st .deviceConfigChange
        (.ok { st with configChangePending := true })
  | config_change_deferred {st : LifecycleState}
      (hNotLive : isDeviceLive st.status = false)
      (hDef : isDeviceConfigChangeDeferred st.status st.suspendTransition = true) :
      LifecycleStepRel cfg st .deviceConfigChange
        (.ok { st with deferredConfigChange := true })
  | config_change_noop {st : LifecycleState}
      (hNotLive : isDeviceLive st.status = false)
      (hNotDef : isDeviceConfigChangeDeferred st.status st.suspendTransition = false) :
      LifecycleStepRel cfg st .deviceConfigChange (.ok st)
  | complete_suspend_ok {st : LifecycleState}
      (hPend : st.suspendTransition = .suspending ∧ st.status = STATUS_SUSPENDING) :
      LifecycleStepRel cfg st (.deviceCompleteSuspend true)
        (.ok { st with status := STATUS_SUSPENDED, suspendTransition := .none })
  | complete_suspend_fail {st : LifecycleState}
      (hPend : st.suspendTransition = .suspending ∧ st.status = STATUS_SUSPENDING) :
      LifecycleStepRel cfg st (.deviceCompleteSuspend false)
        (.ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          configChangePending := true })
  | complete_suspend_not_pending {st : LifecycleState} {succeeded : Bool}
      (hNotPend : ¬ (st.suspendTransition = .suspending ∧ st.status = STATUS_SUSPENDING)) :
      LifecycleStepRel cfg st (.deviceCompleteSuspend succeeded)
        (.rejected (.suspendTransitionNotPending st.status) st)
  | complete_resume_ok {st : LifecycleState}
      (hPend : st.suspendTransition = .resuming ∧ st.status = STATUS_SUSPENDING) :
      LifecycleStepRel cfg st (.deviceCompleteResume true)
        (.ok { st with
          status := STATUS_INIT_DRIVER_OK
          suspendTransition := .none
          configChangePending := st.configChangePending || st.deferredConfigChange
          deferredConfigChange := false })
  | complete_resume_fail {st : LifecycleState}
      (hPend : st.suspendTransition = .resuming ∧ st.status = STATUS_SUSPENDING) :
      LifecycleStepRel cfg st (.deviceCompleteResume false)
        (.ok { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          configChangePending := true })
  | complete_resume_not_pending {st : LifecycleState} {succeeded : Bool}
      (hNotPend : ¬ (st.suspendTransition = .resuming ∧ st.status = STATUS_SUSPENDING)) :
      LifecycleStepRel cfg st (.deviceCompleteResume succeeded)
        (.rejected (.suspendTransitionNotPending st.status) st)

/-- Execute a list of `LifecycleAction`s from `st`, returning the final state and per-step outcomes. -/
def runLifecycleTrace (cfg : LifecycleConfig) (st : LifecycleState) (acts : List LifecycleAction) :
    LifecycleState × List LifecycleOutcome :=
  acts.foldl (fun (cur, acc) act =>
    let out := stepLifecycle cfg cur act
    (out.state, acc ++ [out])) (st, [])


/-! ## OASIS Traceability Bindings -/

attribute [oasis_condition "VIRTIO_F_VERSION_1"] VIRTIO_F_VERSION_1
attribute [oasis_condition "VIRTIO_F_ACCESS_PLATFORM"] VIRTIO_F_ACCESS_PLATFORM
attribute [oasis_condition "VIRTIO_F_ORDER_PLATFORM"] VIRTIO_F_ORDER_PLATFORM
attribute [oasis_condition "VIRTIO_F_SR_IOV"] VIRTIO_F_SR_IOV
attribute [oasis_condition "VIRTIO_F_NOTIFICATION_DATA"] VIRTIO_F_NOTIFICATION_DATA
attribute [oasis_condition "VIRTIO_F_NOTIF_CONFIG_DATA"] VIRTIO_F_NOTIF_CONFIG_DATA
attribute [oasis_condition "VIRTIO_F_RING_RESET"] VIRTIO_F_RING_RESET
attribute [oasis_condition "VIRTIO_F_ADMIN_VQ"] VIRTIO_F_ADMIN_VQ
attribute [oasis_condition "VIRTIO_F_SUSPEND"] VIRTIO_F_SUSPEND

attribute [oasis "lifecycle.status.monotonic_init" definition] StatusWriteRel
attribute [oasis "lifecycle.status.monotonic_init" definition] LifecycleStepRel
attribute [oasis "lifecycle.status.monotonic_init" definition] statusValidBits
attribute [oasis "lifecycle.status.monotonic_init" decision] validateStatusWrite
attribute [oasis "lifecycle.status.monotonic_init" decision] stepLifecycle
attribute [oasis "lifecycle.status.monotonic_init" decision] classifyStatus
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" definition] StatusWriteRel
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" definition] VIRTIO_STATUS_FAILED
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" definition] VIRTIO_STATUS_DEVICE_NEEDS_RESET
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" decision] validateStatusWrite
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" decision] isDeviceLive
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" definition] LifecycleStepRel
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" definition] VIRTIO_STATUS_DRIVER_OK
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" decision] isDeviceLive
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" decision] stepLifecycle
attribute [oasis "lifecycle.notify.no_before_driver_ok" definition] isDeviceLive
attribute [oasis "lifecycle.features.driver_subset_and_deps" definition] DriverAcceptedFeaturesProp
attribute [oasis "lifecycle.features.driver_subset_and_deps" definition] FeatureDepsSatisfiedProp
attribute [oasis "lifecycle.features.driver_subset_and_deps" definition] allowedFeaturesMask
attribute [oasis "lifecycle.features.driver_subset_and_deps" decision] driverAcceptedFeaturesValid
attribute [oasis "lifecycle.features.driver_subset_and_deps" decision] featureDepsSatisfied
attribute [oasis "lifecycle.features.device_offered_and_features_ok" definition] DeviceOfferedFeaturesProp
attribute [oasis "lifecycle.features.device_offered_and_features_ok" definition] StatusWriteRel
attribute [oasis "lifecycle.features.device_offered_and_features_ok" decision] deviceOfferedFeaturesValid
attribute [oasis "lifecycle.features.device_offered_and_features_ok" decision] validateStatusWrite
attribute [oasis "lifecycle.features.immutable_after_features_ok" definition] LifecycleStepRel
attribute [oasis "lifecycle.features.immutable_after_features_ok" definition] canWriteDriverFeatures
attribute [oasis "lifecycle.features.immutable_after_features_ok" decision] stepLifecycle
attribute [oasis "lifecycle.features.version_1_required" definition] DeviceOfferedFeaturesProp
attribute [oasis "lifecycle.features.version_1_required" definition] DriverAcceptedFeaturesProp
attribute [oasis "lifecycle.features.version_1_required" definition] VIRTIO_F_VERSION_1
attribute [oasis "lifecycle.features.version_1_required" decision] deviceOfferedFeaturesValid
attribute [oasis "lifecycle.features.version_1_required" decision] driverAcceptedFeaturesValid
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" definition] DeviceOfferedFeaturesProp
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" definition] DriverAcceptedFeaturesProp
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" definition] VIRTIO_F_SR_IOV
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" decision] deviceOfferedFeaturesValid
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" decision] driverAcceptedFeaturesValid
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" interpretation] allowedFeaturesMask
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" interpretation] DriverNotifyEncodedOk
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" decision] decodeDriverNotify
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" decision] driverAcceptedFeaturesValid
attribute [oasis "lifecycle.features.vq_feature_projection" definition] toVqFeatures
attribute [oasis "lifecycle.features.vq_feature_projection" definition] DriverAcceptedFeaturesProp
attribute [oasis "lifecycle.features.vq_feature_projection" decision] driverAcceptedFeaturesValid
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" definition] StatusWriteRel
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" definition] initLifecycleState
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" decision] stepLifecycle
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" decision] validateStatusWrite
attribute [oasis "config.access.pre_features_ok_read_only" definition] canReadConfigSpace
attribute [oasis "config.access.pre_features_ok_read_only" definition] canWriteConfigSpace
attribute [oasis "pci.notify.width_and_payload_data" definition] DriverNotifyEncodedOk
attribute [oasis "pci.notify.width_and_payload_data" decision] decodeDriverNotify
attribute [oasis "pci.notify.width_and_payload_data" decision] decodeDriverNotify32
attribute [oasis "pci.notify.notif_config_data_token" definition] DriverNotifyEncodedOk
attribute [oasis "pci.notify.notif_config_data_token" definition] expectedNotifyToken
attribute [oasis "pci.notify.notif_config_data_token" decision] decodeDriverNotify
attribute [oasis "pci.common.feature_selectors" definition] featureWord
attribute [oasis "pci.common.feature_selectors" definition] writeFeatureWord
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] VIRTIO_STATUS_SUSPEND
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] STATUS_SUSPENDING
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] STATUS_SUSPENDED
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] isDeviceSuspended
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] VIRTIO_F_SUSPEND
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] StatusWriteRel
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] LifecycleStepRel
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] validateStatusWrite
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] stepLifecycle
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] classifyStatus
attribute [oasis "lifecycle.suspend.driver_quiescence" definition] isDeviceLive
attribute [oasis "lifecycle.suspend.driver_quiescence" definition] canWriteConfigSpace
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] isDeviceLive
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] canWriteConfigSpace
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" definition] StatusWriteRel
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" decision] validateStatusWrite
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" decision] stepLifecycle
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] LifecycleStepRel
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] isDeviceSuspended
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] isDeviceConfigChangeDeferred
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" interpretation] canWriteConfigSpace
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] isDeviceConfigChangeDeferred
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] stepLifecycle
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" definition] SuspendTransition
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" definition] LifecycleStepRel
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" decision] stepLifecycle
attribute [oasis "lifecycle.suspend.device_drain_before_suspended" decision] isDeviceSuspendingDrain

end LeanVirtio.Transport
