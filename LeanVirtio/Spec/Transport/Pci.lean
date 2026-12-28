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
# Virtio Over PCI Bus Transport State Machine (§4.1)

Formalizes the modern OASIS VIRTIO 1.4 PCI transport (`VIRTIO_F_VERSION_1`):
- Common configuration structure registers (`0x00`..`0x3E`, §4.1.4.3)
- Independent 32-bit split reads/writes of 64-bit ring addresses (§4.1.3.1)
- `queue_size`, `queue_enable` (with Phase 1a `layoutWF` validation), and
  `queue_reset` (`VIRTIO_F_RING_RESET`, §2.6.1, §4.1.4.3)
- Post-enable queue immutability and prohibition on writing `0` to `queue_enable`
- Notification capability validation (§4.1.4.4), ISR status read-to-clear (§4.1.4.5),
  and MSI-X vector mapping/unmapping (§4.1.5.1.2)
- Complete device reset upon writing `0` to `device_status` (§2.4, §4.1.4.3.1)
-/

module

public import LeanVirtio.Spec.Lifecycle.ConfigSpace
public import LeanVirtio.Spec.Transport.QueueSlot
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Transport

/-! ## 1. PCI Common Configuration Register Offsets & ISR Bits (§4.1.4.3, §4.1.4.5) -/

/-- Fields of `virtio_pci_common_cfg` (§4.1.4.3). -/
inductive PciCommonField where
  | deviceFeatureSelect
  | deviceFeature
  | driverFeatureSelect
  | driverFeature
  | configMsixVector
  | numQueues
  | deviceStatus
  | configGeneration
  | queueSelect
  | queueSize
  | queueMsixVector
  | queueEnable
  | queueNotifyOff
  | queueDesc
  | queueDriver
  | queueDevice
  | queueNotifConfigData
  | queueReset
  | adminQueueIndex
  | adminQueueNum
  deriving DecidableEq

/-- Wire order of `virtio_pci_common_cfg`; feature negotiation does not change offsets. -/
def pciCommonLayout : WireLayout PciCommonField :=
  [.field .deviceFeatureSelect .le32, -- le32 RW
   .field .deviceFeature .le32, -- le32 R
   .field .driverFeatureSelect .le32, -- le32 RW
   .field .driverFeature .le32, -- le32 RW
   .field .configMsixVector .le16, -- le16 RW
   .field .numQueues .le16, -- le16 R
   .field .deviceStatus .u8, -- u8   RW
   .field .configGeneration .u8, -- u8   R
   .field .queueSelect .le16, -- le16 RW
   .field .queueSize .le16, -- le16 RW
   .field .queueMsixVector .le16, -- le16 RW
   .field .queueEnable .le16, -- le16 RW
   .field .queueNotifyOff .le16, -- le16 R
   .field .queueDesc .le64,
   .field .queueDriver .le64,
   .field .queueDevice .le64,
   .field .queueNotifConfigData .le16, -- le16 R (VIRTIO_F_NOTIF_CONFIG_DATA)
   .field .queueReset .le16, -- le16 RW (VIRTIO_F_RING_RESET)
   .field .adminQueueIndex .le16, -- le16 R (VIRTIO_F_ADMIN_VQ)
   .field .adminQueueNum .le16] -- le16 R (VIRTIO_F_ADMIN_VQ)

/-- Byte offset in `virtio_pci_common_cfg` (§4.1.4.3). -/
@[match_pattern]
def pciCommonOffset (field : PciCommonField) : Nat :=
  pciCommonLayout.offsetOf field (by cases field <;> decide)

/-- PCI accesses fields at their wire width, except that each half of a 64-bit
    field is accessed as a separate 32-bit word (§4.1.3.1). -/
@[match_pattern]
def pciAccessWidth (field : PciCommonField) : Nat :=
  min (pciCommonLayout.widthOf field (by cases field <;> decide))
    WireWidth.le32.bytes

-- Each le64 queue address is accessed as independent low and high dwords (§4.1.3.1).
@[match_pattern]
def pciHighOffset (field : PciCommonField) : Nat :=
  pciCommonOffset field + WireWidth.le32.bytes

/-- Offset and access width for a common field or its low dword (§4.1.3.1). -/
@[match_pattern]
def pciCommonAccess (field : PciCommonField) : Nat × Nat :=
  (pciCommonOffset field, pciAccessWidth field)

/-- Offset and access width for the high dword of a queue address (§4.1.3.1). -/
@[match_pattern]
def pciHighAccess (field : PciCommonField) : Nat × Nat :=
  (pciHighOffset field, pciAccessWidth field)

/-- ISR bit 0: Queue Interrupt (§4.1.4.5). -/
def PCI_ISR_QUEUE : BitVec 8 := 1#8
/-- ISR bit 1: Device Configuration Interrupt (§4.1.4.5). -/
def PCI_ISR_CONFIG : BitVec 8 := 2#8

/-! ## 2. PCI Notification Capability & Administration Virtqueue Validation (§4.1.4.3.1, §4.1.4.4) -/

/-- Compute the Queue Notify byte offset within the Notification BAR:
    `capOffset + queueNotifyOff * notifyOffMultiplier` (§4.1.4.4). -/
def pciQueueNotifyAddr (capOffset : Nat) (queueNotifyOff : BitVec 16) (notifyOffMultiplier : Nat) : Nat :=
  capOffset + queueNotifyOff.toNat * notifyOffMultiplier

/-- Validate the PCI notification capability layout for all configured queues (§4.1.4.4.1). -/
def pciNotifyCapWF
    (offersNotifData : Bool)
    (capOffset capLength notifyOffMultiplier : Nat)
    (queueNotifyOffs : List Nat) : Bool :=
  let width := if offersNotifData then 4 else 2
  let alignOk := capOffset % width == 0
  let multOk :=
    notifyOffMultiplier == 0 ||
    (isPowerOfTwo notifyOffMultiplier && notifyOffMultiplier % width == 0)
  let lenOk :=
    decide (capLength ≥ width) &&
    queueNotifyOffs.all fun qOff =>
      decide (qOff * notifyOffMultiplier + width ≤ capLength)
  alignOk && multOk && lenOk

/-- Independent declarative specification of `virtio_pci_notify_cap` matching `pciNotifyCapWF` (§4.1.4.4.1). -/
structure PciNotifyCapOk
    (offersNotifData : Bool)
    (capOffset capLength notifyOffMultiplier : Nat)
    (queueNotifyOffs : List Nat) : Prop where
  offset_aligned : capOffset % (if offersNotifData then 4 else 2) = 0
  multiplier_ok :
    notifyOffMultiplier = 0 ∨
      (isPowerOfTwo notifyOffMultiplier = true ∧
        notifyOffMultiplier % (if offersNotifData then 4 else 2) = 0)
  min_length : capLength ≥ (if offersNotifData then 4 else 2)
  queue_offsets_fit :
    ∀ qOff ∈ queueNotifyOffs,
      qOff * notifyOffMultiplier + (if offersNotifData then 4 else 2) ≤ capLength

/-- §4.1.4.3.1: Executable check on `admin_queue_index` and `admin_queue_num` when
    `VIRTIO_F_ADMIN_VQ` is negotiated:
    `numQueues ≤ adminIdx` (disjoint from regular virtqueues `0 .. numQueues - 1`) and
    `adminIdx + adminNum ≤ U16_MOD` (`0x10000`, fitting within 16-bit queue indices). -/
def pciAdminVqConfigValid (adminVqNegotiated : Bool) (numQueues adminIdx adminNum : Nat) : Bool :=
  !adminVqNegotiated ||
  (decide (numQueues ≤ adminIdx) && decide (adminIdx + adminNum ≤ U16_MOD))

/-- §4.1.4.3.1: Independent declarative specification for PCI administration virtqueue bounds. -/
def PciAdminVqConfigOk (adminVqNegotiated : Bool) (numQueues adminIdx adminNum : Nat) : Prop :=
  adminVqNegotiated = true →
    numQueues ≤ adminIdx ∧ adminIdx + adminNum ≤ U16_MOD

/-! ## 3. PCI Transport Configuration & State -/

/-- Static configuration of a modern VirtIO 1.4 PCI device (§4.1). -/
structure PciDeviceConfig where
  offeredFeatures     : Nat
  featureDeps         : List FeatureDep := []
  queueMaxSizes       : List Nat
  ram                 : RamLayout
  msixEnabled         : Bool := false
  /-- Number of MSI-X vectors supported (`0..0x800`; valid entries are `0 .. msixTableSize - 1`). -/
  msixTableSize       : Nat := 0
  configSpaceSize     : Nat := 64
  notifyCapOffset     : BitVec 32 := 0#32
  notifyCapLength     : BitVec 32 := 4096#32
  notifyOffMultiplier : BitVec 32 := 4#32
  /-- Whether this PCI device presents a PCI SR-IOV capability structure (§6). -/
  sriovCap            : Bool := true
  /-- Index of the first administration virtqueue (`admin_queue_index`, §4.1.4.3). -/
  adminQueueIndex     : BitVec 16 := 0#16
  /-- Number of supported administration virtqueues (`admin_queue_num`, §4.1.4.3). -/
  adminQueueNum       : BitVec 16 := 0#16
  /-- Maximum queue size for PCI administration virtqueues (independent of `queueMaxSizes[0]`, §4.1.4.3). -/
  adminQueueMaxSize   : Nat := 64
  deriving DecidableEq, Repr, Inhabited

/-- Dynamic state of a modern VirtIO 1.4 PCI transport (§4.1, §3.4). -/
structure PciState where
  status               : BitVec 8 := 0#8
  deviceFeatureSelect  : BitVec 32 := 0#32
  driverFeatureSelect  : BitVec 32 := 0#32
  driverFeatures       : Nat := 0
  featuresLocked       : Bool := false
  configMsixVector     : BitVec 16 := VIRTIO_MSI_NO_VECTOR
  isrStatus            : BitVec 8 := 0#8
  configSpace          : ConfigSpaceState .pci := {}
  queueSelect          : BitVec 16 := 0#16
  queues               : List QueueSlotConfig := []
  activated            : Bool := false
  /-- Log of delivered MSI-X vector numbers (for differential & theorem observability). -/
  msixDelivered        : List (BitVec 16) := []
  /-- Pending asynchronous §3.4 suspend/resume transition. -/
  suspendTransition    : SuspendTransition := .none
  /-- Deferred configuration change notification accumulated while suspended (§3.4.2). -/
  deferredConfigChange : Bool := false
  /-- Staged device-side configuration-space updates deferred while suspended/suspending/resuming
      so staged bytes stay hidden until resume. Reads can acknowledge earlier updates (§3.4.2). -/
  pendingConfigSpace   : Option (ConfigSpaceState .pci) := none
  /-- PCI administration virtqueue slots (`adminQueueIndex .. adminQueueIndex + adminQueueNum - 1`, §4.1.4.3). -/
  adminQueues          : List QueueSlotConfig := []
  deriving DecidableEq, Repr, Inhabited

/-- Initial clean post-reset PCI transport state (§2.4, §4.1.4.3.1, §4.1.5.1.2). -/
def initPciState (cfg : PciDeviceConfig) : PciState :=
  let adminSlots :=
    (List.range cfg.adminQueueNum.toNat).map fun j =>
      QueueSlotConfig.initFor .pci (cfg.adminQueueIndex.toNat + j) cfg.adminQueueMaxSize
  { status               := 0#8
    deviceFeatureSelect  := 0#32
    driverFeatureSelect  := 0#32
    driverFeatures       := 0
    featuresLocked       := false
    configMsixVector     := VIRTIO_MSI_NO_VECTOR
    isrStatus            := 0#8
    configSpace          := ConfigSpaceState.init cfg.configSpaceSize
    queueSelect          := 0#16
    queues               := initQueueSlots .pci cfg.queueMaxSizes
    activated            := false
    msixDelivered        := []
    suspendTransition    := .none
    deferredConfigChange := false
    pendingConfigSpace   := none
    adminQueues          := adminSlots }

/-- Reset PCI state on `device_status = 0`, preserving `configSpace` bytes/generation while
    restoring status, features, all queues, MSI-X mappings, and ISR to clean defaults (§2.4, §4.1). -/
def resetPciState (cfg : PciDeviceConfig) (cs : ConfigSpaceState .pci) : PciState :=
  { (initPciState cfg) with configSpace := cs }

/-! ## 4. PCI Actions, Errors & Transition Function -/

/-- Rejection errors for PCI transport actions. -/
inductive PciError where
  | invalidAccess (offset width : Nat)
  | readOnlyRegister (offset : Nat)
  | featureWriteNotAllowed (status : BitVec 8)
  | statusError (err : StatusTransitionError)
  | invalidQueueSelect (sel : Nat)
  | queueConfigNotAllowed (sel : Nat) (status : BitVec 8)
  | queueAlreadyEnabled (sel : Nat)
  | invalidQueueSize (sel sz : Nat)
  | queueEnableZeroForbidden (sel : Nat)
  | invalidQueueEnableValue (sel val : Nat)
  | queueLayoutInvalid (sel : Nat)
  | ringResetNotNegotiated
  | invalidQueueResetValue (val : Nat)
  | notifyBeforeDriverOk (status : BitVec 8)
  | notifyInactiveQueue (vqId : Nat)
  | notifyWidthMismatch (width expected : Nat)
  | configAccessNotAllowed (status : BitVec 8)
  | configOutOfBounds (offset width : Nat)
  | suspendTransitionNotPending (status : BitVec 8)
  | suspendDrainIncomplete (status : BitVec 8)
  deriving DecidableEq, Repr

/-- Transport operations on a VirtIO PCI device (§4.1, §3.4). -/
inductive PciDriverAction where
  | readCommon (offset width : Nat)
  | writeCommon (offset width val : Nat)
  | readIsr
  | notifyQueue (width rawVal : Nat)
  | readDeviceConfig (offset width : Nat)
  | writeDeviceConfig (offset width val : Nat)
  deriving DecidableEq, Repr

/-- Read a common field, or the low half of a 64-bit queue address. -/
abbrev PciDriverAction.readCommonField (field : PciCommonField) : PciDriverAction :=
  .readCommon (pciCommonOffset field) (pciAccessWidth field)

/-- Write a common field, or the low half of a 64-bit queue address. -/
abbrev PciDriverAction.writeCommonField (field : PciCommonField) (val : Nat) : PciDriverAction :=
  .writeCommon (pciCommonOffset field) (pciAccessWidth field) val

/-- Write the high half of a queue address (§4.1.3.1). The proof rules out
    narrower fields, where adding four bytes would target another register. -/
abbrev PciDriverAction.writeCommonHigh (field : PciCommonField) (val : Nat)
    (_is64 : pciCommonLayout.widthOf field (by cases field <;> decide) = WireWidth.le64.bytes := by rfl) :
    PciDriverAction :=
  .writeCommon (pciHighOffset field) (pciAccessWidth field) val

inductive PciDeviceEvent where
  | signalUsed (queueIdx : Nat)
  | updateConfig (offset : Nat) (newBytes : List UInt8)
  | signalNeedsReset
  | completeQueueReset (queueIdx : Nat)
  | completeSuspend (succeeded : Bool)
  | completeResume (succeeded : Bool)
  deriving DecidableEq, Repr

inductive PciAction where
  | driver (act : PciDriverAction)
  | device (event : PciDeviceEvent)
  deriving DecidableEq, Repr

/-- Outcome of executing a single `PciAction`. -/
inductive PciStepOutcome where
  | ok (st : PciState)
  | readOk (val : Nat) (st : PciState)
  | featuresRejected (st : PciState)
  | rejected (err : PciError) (st : PciState)
  deriving DecidableEq, Repr

/-- Extract the post-step `PciState` from any `PciStepOutcome`. -/
def PciStepOutcome.state : PciStepOutcome → PciState
  | .ok st               => st
  | .readOk _ st         => st -- §4.1.4.3: read result value ignored when projecting state
  | .featuresRejected st => st
  | .rejected _ st       => st -- §4.1.4.3: rejected error leaves state unchanged

/-- Deliver a PCI config-change interrupt via MSI-X or INT#x ISR (§4.1.5.4). -/
def deliverPciConfigIrq (cfg : PciDeviceConfig) (st : PciState) : PciState :=
  if cfg.msixEnabled then
    if st.configMsixVector != VIRTIO_MSI_NO_VECTOR then
      { st with msixDelivered := st.msixDelivered ++ [st.configMsixVector] }
    else
      st
  else
    { st with isrStatus := st.isrStatus ||| PCI_ISR_CONFIG }

/-- True iff PCI administration virtqueues are negotiated, locked, and well-formed (§4.1.4.3.1). -/
def pciAdminVqActive (cfg : PciDeviceConfig) (st : PciState) : Bool :=
  hasFeatureBit st.driverFeatures VIRTIO_F_ADMIN_VQ &&
  st.featuresLocked &&
  pciAdminVqConfigValid true st.queues.length cfg.adminQueueIndex.toNat cfg.adminQueueNum.toNat

/-- Look up a PCI virtqueue slot — either a regular virtqueue `0 .. queues.length - 1` or an
    active administration virtqueue `adminQueueIndex .. adminQueueIndex + adminQueueNum - 1` (§4.1.4.3). -/
def lookupPciQueue? (cfg : PciDeviceConfig) (st : PciState) (qIdx : Nat) : Option QueueSlotConfig :=
  match st.queues[qIdx]? with
  | some q => some q
  | none =>
    if pciAdminVqActive cfg st &&
        decide (cfg.adminQueueIndex.toNat ≤ qIdx) &&
        decide (qIdx < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat) then
      st.adminQueues[qIdx - cfg.adminQueueIndex.toNat]?
    else
      none

/-- Update a PCI virtqueue slot (regular or active administration virtqueue) in place (§4.1.4.3). -/
def updatePciQueue (cfg : PciDeviceConfig) (st : PciState) (qIdx : Nat)
    (upd : QueueSlotConfig → QueueSlotConfig) : PciState :=
  if qIdx < st.queues.length then
    { st with queues := updateListAt st.queues qIdx upd }
  else if pciAdminVqActive cfg st &&
      decide (cfg.adminQueueIndex.toNat ≤ qIdx) &&
      decide (qIdx < cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat) then
    { st with adminQueues := updateListAt st.adminQueues (qIdx - cfg.adminQueueIndex.toNat) upd }
  else
    st

/-- Enumerate all addressable PCI queue slots `(qIdx, slot)` — regular queues plus active
    administration virtqueues when `VIRTIO_F_ADMIN_VQ` is negotiated (§4.1.4.3, §4.1.5.2). -/
def allPciQueueSlots (cfg : PciDeviceConfig) (st : PciState) : List (Nat × QueueSlotConfig) :=
  let regular := (List.range st.queues.length).zip st.queues
  if pciAdminVqActive cfg st then
    let admin := ((List.range st.adminQueues.length).map (fun j => cfg.adminQueueIndex.toNat + j)).zip st.adminQueues
    regular ++ admin
  else
    regular

/-- Resolve target PCI queue `(qIdx, slot)` from a 16-bit notification token (§4.1.5.2),
    enforcing `q.maxSize > 0` and unique `notifConfigData` disambiguation when
    `VIRTIO_F_NOTIF_CONFIG_DATA` is negotiated. -/
def lookupPciNotifyToken? (cfg : PciDeviceConfig) (st : PciState) (vqToken : Nat) :
    Option (Nat × QueueSlotConfig) :=
  let tok := BitVec.ofNat 16 vqToken
  if !hasFeatureBit st.driverFeatures VIRTIO_F_NOTIF_CONFIG_DATA then
    match lookupPciQueue? cfg st tok.toNat with
    | some q => if q.maxSize > 0 then some (tok.toNat, q) else none
    | none => none
  else
    let matchesList := (allPciQueueSlots cfg st).filter (fun p =>
      p.2.maxSize > 0 && p.2.notifConfigData == tok)
    match matchesList with
    | [(qIdx, q)] => some (qIdx, q)
    | _ => none -- §4.1.5.2: zero matches or ambiguous duplicate notifConfigData token

/-- Deliver a PCI used-buffer interrupt for queue `queueIdx` via MSI-X or INT#x ISR (§4.1.5.3). -/
def deliverPciQueueIrq (cfg : PciDeviceConfig) (st : PciState) (queueIdx : Nat) : PciState :=
  if cfg.msixEnabled then
    match lookupPciQueue? cfg st queueIdx with
    | some q =>
      if q.msixVector != VIRTIO_MSI_NO_VECTOR then
        { st with msixDelivered := st.msixDelivered ++ [q.msixVector] }
      else
        st
    | none => st
  else
    { st with isrStatus := st.isrStatus ||| PCI_ISR_QUEUE }

/-- Map a driver-written MSI-X vector against `cfg.msixTableSize`, returning
    `VIRTIO_MSI_NO_VECTOR` on unmap or out-of-range failure (§4.1.5.1.2). -/
def mapMsixVector (cfg : PciDeviceConfig) (val : BitVec 16) : BitVec 16 :=
  if val == VIRTIO_MSI_NO_VECTOR then
    VIRTIO_MSI_NO_VECTOR
  else if val.toNat < cfg.msixTableSize && val.toNat < 0x800 then
    val
  else
    VIRTIO_MSI_NO_VECTOR

/-- Resolve target PCI queue `(qIdx, slot)` from a Notification BAR write at `(barOffset, widthBytes)`
    carrying 16-bit queue token `vqToken` (§4.1.4.4, §4.1.5.2):
    handles both per-queue doorbell offsets (`notifyOffMultiplier > 0`) AND shared BAR doorbell
    offsets (`notifyOffMultiplier == 0`, where all queues map to `cfg.notifyCapOffset` and are
    disambiguated strictly by `vqToken` or `queue_notif_config_data`). -/
def resolvePciNotifyTargetQueue
    (cfg : PciDeviceConfig)
    (st : PciState)
    (barOffset widthBytes vqToken : Nat) : Option (Nat × QueueSlotConfig) :=
  let tok := BitVec.ofNat 16 vqToken
  if barOffset < cfg.notifyCapOffset.toNat ||
      barOffset + widthBytes > cfg.notifyCapOffset.toNat + cfg.notifyCapLength.toNat then
    none
  else if !hasFeatureBit st.driverFeatures VIRTIO_F_NOTIF_CONFIG_DATA then
    match lookupPciQueue? cfg st tok.toNat with
    | none => none
    | some q =>
      let expectedAddr := pciQueueNotifyAddr cfg.notifyCapOffset.toNat q.notifyOff cfg.notifyOffMultiplier.toNat
      if q.maxSize > 0 && barOffset == expectedAddr then
        some (tok.toNat, q)
      else
        none
  else
    let matchesList := (allPciQueueSlots cfg st).filter (fun p =>
      let q := p.2
      q.maxSize > 0 &&
      q.notifConfigData == tok &&
      barOffset == pciQueueNotifyAddr cfg.notifyCapOffset.toNat q.notifyOff cfg.notifyOffMultiplier.toNat)
    match matchesList with
    | [(qIdx, q)] => some (qIdx, q)
    | _ => none -- §4.1.5.2: zero matches or ambiguous duplicate notifConfigData at same BAR offset

/-- Effective PCI `queue_size` presented on read and applied on enable (§4.1.4.3.1):
    returns `0` when the queue is unavailable (`q.maxSize = 0`), `q.size` unchanged when
    `VIRTIO_F_RING_PACKED` is negotiated and locked, and otherwise the largest power of 2
    not exceeding `min q.size (min q.maxSize MAX_QUEUE_SIZE)`. -/
def pciPresentedQueueSize (st : PciState) (q : QueueSlotConfig) : Nat :=
  if q.maxSize == 0 then
    0
  else if hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED && st.featuresLocked then
    q.size
  else
    match min q.size (min q.maxSize MAX_QUEUE_SIZE) with
    | 0 => 0
    | n + 1 => 1 <<< Nat.log2 (n + 1)

/-- Read a register in `virtio_pci_common_cfg` enforcing exact field width (§4.1.3.1, §4.1.4.3). -/
def stepPciReadCommon (cfg : PciDeviceConfig) (st : PciState) (offset width : Nat) :
    PciStepOutcome :=
  let selQ? := lookupPciQueue? cfg st st.queueSelect.toNat
  match (offset, width) with
  | pciCommonAccess .deviceFeatureSelect => .readOk st.deviceFeatureSelect.toNat st
  | pciCommonAccess .deviceFeature => .readOk (featureWord cfg.offeredFeatures st.deviceFeatureSelect.toNat).toNat st
  | pciCommonAccess .driverFeatureSelect => .readOk st.driverFeatureSelect.toNat st
  | pciCommonAccess .driverFeature => .readOk (featureWord st.driverFeatures st.driverFeatureSelect.toNat).toNat st
  | pciCommonAccess .configMsixVector => .readOk st.configMsixVector.toNat st
  | pciCommonAccess .numQueues => .readOk st.queues.length st
  | pciCommonAccess .deviceStatus => .readOk st.status.toNat st
  | pciCommonAccess .configGeneration => .readOk (st.configSpace.exposedGeneration) st
  | pciCommonAccess .queueSelect => .readOk st.queueSelect.toNat st
  | pciCommonAccess .queueSize =>
    .readOk (match selQ? with | some q => pciPresentedQueueSize st q | none => 0) st
  | pciCommonAccess .queueMsixVector => .readOk (match selQ? with | some q => q.msixVector.toNat | none => VIRTIO_MSI_NO_VECTOR.toNat) st
  | pciCommonAccess .queueEnable => .readOk (match selQ? with | some q => if q.enabled then 1 else 0 | none => 0) st
  | pciCommonAccess .queueNotifyOff => .readOk (match selQ? with | some q => q.notifyOff.toNat | none => 0) st
  | pciCommonAccess .queueDesc => .readOk (match selQ? with | some q => q.descLo.toNat | none => 0) st -- le32 RW
  | pciHighAccess .queueDesc => .readOk (match selQ? with | some q => q.descHi.toNat | none => 0) st -- le32 RW
  | pciCommonAccess .queueDriver => .readOk (match selQ? with | some q => q.driverLo.toNat | none => 0) st -- le32 RW
  | pciHighAccess .queueDriver => .readOk (match selQ? with | some q => q.driverHi.toNat | none => 0) st -- le32 RW
  | pciCommonAccess .queueDevice => .readOk (match selQ? with | some q => q.deviceLo.toNat | none => 0) st -- le32 RW
  | pciHighAccess .queueDevice => .readOk (match selQ? with | some q => q.deviceHi.toNat | none => 0) st -- le32 RW
  | pciCommonAccess .queueNotifConfigData =>
    if hasFeatureBit st.driverFeatures VIRTIO_F_NOTIF_CONFIG_DATA && st.featuresLocked then
      .readOk (match selQ? with | some q => q.notifConfigData.toNat | none => 0) st
    else
      .rejected (.invalidAccess offset width) st
  | pciCommonAccess .queueReset =>
    if hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET && st.featuresLocked then
      .readOk (match selQ? with | some q => if q.resetting then 1 else 0 | none => 0) st
    else
      .rejected (.invalidAccess offset width) st
  | pciCommonAccess .adminQueueIndex =>
    if hasFeatureBit st.driverFeatures VIRTIO_F_ADMIN_VQ && st.featuresLocked then
      .readOk cfg.adminQueueIndex.toNat st
    else
      .rejected (.invalidAccess offset width) st
  | pciCommonAccess .adminQueueNum =>
    if hasFeatureBit st.driverFeatures VIRTIO_F_ADMIN_VQ && st.featuresLocked then
      .readOk cfg.adminQueueNum.toNat st
    else
      .rejected (.invalidAccess offset width) st
  | _ => .rejected (.invalidAccess offset width) st -- §4.1.3.1, §4.1.4.3: unknown or wrong-width common_cfg offset

/-- Helper: apply a checked staged-address half write to the currently selected PCI queue. -/
def writePciQueueAddrHalf
    (cfg : PciDeviceConfig) (st : PciState) (upd : QueueSlotConfig → QueueSlotConfig) :
    PciStepOutcome :=
  let sel := st.queueSelect.toNat
  match lookupPciQueue? cfg st sel with
  | none => .rejected (.invalidQueueSelect sel) st
  | some q =>
    if q.enabled then
      .rejected (.queueAlreadyEnabled sel) st
    else if !q.canMutateConfig st.status st.driverFeatures then
      .rejected (.queueConfigNotAllowed sel st.status) st
    else
      .ok (updatePciQueue cfg st sel upd)

/-- Write a register in `virtio_pci_common_cfg` enforcing §2.1, §2.2, §2.4, §3.1, §4.1.4.3. -/
def stepPciWriteCommon (cfg : PciDeviceConfig) (st : PciState) (offset width val : Nat) :
    PciStepOutcome :=
  let sel := st.queueSelect.toNat
  match (offset, width) with
  -- Read-only registers (§4.1.4.3.2)
  | pciCommonAccess .deviceFeature | pciCommonAccess .numQueues
  | pciCommonAccess .configGeneration | pciCommonAccess .queueNotifyOff
  | pciCommonAccess .queueNotifConfigData | pciCommonAccess .adminQueueIndex
  | pciCommonAccess .adminQueueNum =>
    .rejected (.readOnlyRegister offset) st
  -- device_feature_select (le32, §3.4.1/§3.4.2: forbidden while SUSPEND is set)
  | pciCommonAccess .deviceFeatureSelect =>
    if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
      .rejected (.configAccessNotAllowed st.status) st
    else
      .ok { st with deviceFeatureSelect := BitVec.ofNat 32 val }
  -- driver_feature_select (le32, §3.4.1/§3.4.2: forbidden while SUSPEND is set)
  | pciCommonAccess .driverFeatureSelect =>
    if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
      .rejected (.configAccessNotAllowed st.status) st
    else
      .ok { st with driverFeatureSelect := BitVec.ofNat 32 val }
  -- driver_feature (le32)
  | pciCommonAccess .driverFeature =>
    if !canWriteDriverFeatures st.status || st.featuresLocked then
      .rejected (.featureWriteNotAllowed st.status) st
    else
      .ok { st with driverFeatures := writeFeatureWord st.driverFeatures st.driverFeatureSelect.toNat (BitVec.ofNat 32 val) }
  -- config_msix_vector (le16, §3.4.1/§3.4.2: forbidden while SUSPEND is set)
  | pciCommonAccess .configMsixVector =>
    if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
      .rejected (.configAccessNotAllowed st.status) st
    else
      .ok { st with configMsixVector := mapMsixVector cfg (BitVec.ofNat 16 val) }
  -- device_status (u8)
  | pciCommonAccess .deviceStatus =>
    let acceptable :=
      deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap
    let suspNeg := st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND
    match validateStatusWrite st.status val acceptable suspNeg with
    | .reset => .ok (resetPciState cfg st.configSpace)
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
  -- queue_select (le16, §3.4.1/§3.4.2: forbidden while SUSPEND is set)
  | pciCommonAccess .queueSelect =>
    if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
      .rejected (.configAccessNotAllowed st.status) st
    else
      .ok { st with queueSelect := BitVec.ofNat 16 val }
  -- queue_size (le16)
  | pciCommonAccess .queueSize =>
    match lookupPciQueue? cfg st sel with
    | none => .rejected (.invalidQueueSelect sel) st
    | some q =>
      if q.enabled then
        .rejected (.queueAlreadyEnabled sel) st
      else if !q.canMutateConfig st.status st.driverFeatures then
        .rejected (.queueConfigNotAllowed sel st.status) st
      else if !q.sizeValueValid st.driverFeatures val then
        .rejected (.invalidQueueSize sel val) st
      else
        .ok (updatePciQueue cfg st sel (fun slot => { slot with size := val }))
  -- queue_msix_vector (le16, §3.4.1/§3.4.2: forbidden while SUSPEND is set; requires maxSize > 0)
  | pciCommonAccess .queueMsixVector =>
    if statusHasBit st.status VIRTIO_STATUS_SUSPEND then
      .rejected (.configAccessNotAllowed st.status) st
    else
      match lookupPciQueue? cfg st sel with
      | none => .rejected (.invalidQueueSelect sel) st
      | some q =>
        if q.maxSize == 0 then
          .rejected (.invalidQueueSelect sel) st
        else
          let mapped := mapMsixVector cfg (BitVec.ofNat 16 val)
          .ok (updatePciQueue cfg st sel (fun slot => { slot with msixVector := mapped }))
  -- queue_enable (le16)
  | pciCommonAccess .queueEnable =>
    if val == 0 then
      -- §4.1.4.3.2: The driver MUST NOT write a 0 to queue_enable.
      .rejected (.queueEnableZeroForbidden sel) st
    else if val != 1 then
      .rejected (.invalidQueueEnableValue sel val) st
    else
      match lookupPciQueue? cfg st sel with
      | none => .rejected (.invalidQueueSelect sel) st
      | some q =>
        if q.enabled then
          .rejected (.queueAlreadyEnabled sel) st
        else if !q.canMutateConfig st.status st.driverFeatures then
          .rejected (.queueConfigNotAllowed sel st.status) st
        else
          let effSize := pciPresentedQueueSize st q
          if !({ q with size := effSize }).canEnable st.driverFeatures cfg.ram then
            .rejected (.queueLayoutInvalid sel) st
          else
            .ok (updatePciQueue cfg st sel (fun slot =>
              { slot with size := effSize, enabled := true, resetting := false }))
  -- Independent 32-bit split address writes (§4.1.3.1): staged without early validation
  | pciCommonAccess .queueDesc => writePciQueueAddrHalf cfg st (fun slot => { slot with descLo := BitVec.ofNat 32 val })
  | pciHighAccess .queueDesc => writePciQueueAddrHalf cfg st (fun slot => { slot with descHi := BitVec.ofNat 32 val })
  | pciCommonAccess .queueDriver => writePciQueueAddrHalf cfg st (fun slot => { slot with driverLo := BitVec.ofNat 32 val })
  | pciHighAccess .queueDriver => writePciQueueAddrHalf cfg st (fun slot => { slot with driverHi := BitVec.ofNat 32 val })
  | pciCommonAccess .queueDevice => writePciQueueAddrHalf cfg st (fun slot => { slot with deviceLo := BitVec.ofNat 32 val })
  | pciHighAccess .queueDevice => writePciQueueAddrHalf cfg st (fun slot => { slot with deviceHi := BitVec.ofNat 32 val })
  -- queue_reset (le16, requires VIRTIO_F_RING_RESET, §2.6.1, §3.4, §4.1.4.3.1)
  | pciCommonAccess .queueReset =>
    if !hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET || !st.featuresLocked then
      .rejected .ringResetNotNegotiated st
    else if val != 1 then
      .rejected (.invalidQueueResetValue val) st
    else if !canResetQueueStatus st.status then
      .rejected (.queueConfigNotAllowed sel st.status) st
    else
      match lookupPciQueue? cfg st sel with
      | none => .rejected (.invalidQueueSelect sel) st
      | some q =>
        if q.maxSize == 0 then
          .rejected (.invalidQueueSelect sel) st
        else
          .ok (updatePciQueue cfg st sel (fun slot =>
            { slot with resetting := true }))
  | _ => .rejected (.invalidAccess offset width) st -- §4.1.3.1, §4.1.4.3: unknown or wrong-width common_cfg offset

/-! ## 5. Independent Declarative PCI Queue-Enable & Common-Write Specifications (§4.1.4.3) -/

/-- Executable activation precondition for PCI `queue_enable = 1` on the selected queue (§4.1.4.3.2, §4.1.5.1.3). -/
def pciQueueEnableCheck (cfg : PciDeviceConfig) (st : PciState) : Bool :=
  match lookupPciQueue? cfg st st.queueSelect.toNat with
  | none => false
  | some q =>
    let effSize := pciPresentedQueueSize st q
    !q.enabled &&
    q.canMutateConfig st.status st.driverFeatures &&
    ({ q with size := effSize }).canEnable st.driverFeatures cfg.ram

/-- Independent declarative precondition for PCI `queue_enable = 1` on the selected queue (§4.1.4.3.2, §4.1.5.1.3). -/
def PciQueueEnableOk (cfg : PciDeviceConfig) (st : PciState) : Prop :=
  ∃ q,
    lookupPciQueue? cfg st st.queueSelect.toNat = some q ∧
    q.enabled = false ∧
    q.resetting = false ∧
    statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true ∧
    statusHasBit st.status VIRTIO_STATUS_SUSPEND = false ∧
    statusHasBit st.status VIRTIO_STATUS_FAILED = false ∧
    statusHasBit st.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = false ∧
    (statusHasBit st.status VIRTIO_STATUS_DRIVER_OK = false ∨
     hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = true) ∧
    let effSize := pciPresentedQueueSize st q
    0 < effSize ∧ effSize ≤ q.maxSize ∧ q.maxSize ≤ MAX_QUEUE_SIZE ∧
    (hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED = true ∨ isPowerOfTwo effSize = true) ∧
    (({ q with size := effSize }).toVqConfig st.driverFeatures).layoutWF cfg.ram = true

/-- Executable driver write-legality check for `virtio_pci_common_cfg` (§4.1.3.1, §4.1.4.3, §4.1.5.1.3):
    returns `true` iff writing `(offset, width, val)` is accepted without `.rejected`. -/
def pciCommonWriteCheck (cfg : PciDeviceConfig) (st : PciState) (offset width val : Nat) : Bool :=
  let sel := st.queueSelect.toNat
  match (offset, width) with
  | pciCommonAccess .deviceFeatureSelect | pciCommonAccess .driverFeatureSelect
  | pciCommonAccess .configMsixVector | pciCommonAccess .queueSelect =>
    !statusHasBit st.status VIRTIO_STATUS_SUSPEND
  | pciCommonAccess .driverFeature => canWriteDriverFeatures st.status && !st.featuresLocked
  | pciCommonAccess .deviceStatus =>
    let acceptable :=
      deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap
    let suspNeg := st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND
    match validateStatusWrite st.status val acceptable suspNeg with
    | .rejected _ => false -- §2.1: rejected status write fails legality check
    | _ => true -- §2.1, §2.4, §3.4: reset, forward step, suspend/resume request, failed latch, or FEATURES_OK rejection
  | pciCommonAccess .queueSize =>
    match lookupPciQueue? cfg st sel with
    | none => false
    | some q =>
      !q.enabled &&
      q.canMutateConfig st.status st.driverFeatures &&
      q.sizeValueValid st.driverFeatures val
  | pciCommonAccess .queueMsixVector =>
    !statusHasBit st.status VIRTIO_STATUS_SUSPEND &&
    match lookupPciQueue? cfg st sel with
    | some q => decide (0 < q.maxSize)
    | none => false
  | pciCommonAccess .queueEnable => (val == 1) && pciQueueEnableCheck cfg st
  | pciCommonAccess .queueDesc | pciHighAccess .queueDesc
  | pciCommonAccess .queueDriver | pciHighAccess .queueDriver
  | pciCommonAccess .queueDevice | pciHighAccess .queueDevice =>
    match lookupPciQueue? cfg st sel with
    | none => false
    | some q => !q.enabled && q.canMutateConfig st.status st.driverFeatures
  | pciCommonAccess .queueReset =>
    hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET &&
    st.featuresLocked &&
    (val == 1) &&
    canResetQueueStatus st.status &&
    match lookupPciQueue? cfg st sel with
    | some q => decide (0 < q.maxSize)
    | none => false
  | _ => false -- §4.1.4.3: read-only, unaligned, or unknown common_cfg register

/-- Independent declarative write-legality specification for `virtio_pci_common_cfg`
    (§4.1.3.1, §4.1.4.3.2, §4.1.5.1.3, §3.4). -/
def PciCommonWriteValid (cfg : PciDeviceConfig) (st : PciState) (offset width val : Nat) : Prop :=
  ((offset, width) = pciCommonAccess .deviceFeatureSelect ∧ statusHasBit st.status VIRTIO_STATUS_SUSPEND = false) ∨
  ((offset, width) = pciCommonAccess .driverFeatureSelect ∧ statusHasBit st.status VIRTIO_STATUS_SUSPEND = false) ∨
  ((offset, width) = pciCommonAccess .configMsixVector ∧ statusHasBit st.status VIRTIO_STATUS_SUSPEND = false) ∨
  ((offset, width) = pciCommonAccess .queueSelect ∧ statusHasBit st.status VIRTIO_STATUS_SUSPEND = false) ∨
  ((offset, width) = pciCommonAccess .driverFeature ∧
    canWriteDriverFeatures st.status = true ∧ st.featuresLocked = false) ∨
  ((offset, width) = pciCommonAccess .deviceStatus ∧
    ∃ (acc : Bool) (res : StatusWriteResult),
      (acc = true ↔
        (DeviceOfferedFeaturesProp .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
         DriverAcceptedFeaturesProp .pci cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)) ∧
      StatusWriteRel st.status val acc (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) res ∧
      (∀ err, res ≠ .rejected err)) ∨
  ((offset, width) = pciCommonAccess .queueSize ∧
    ∃ q, lookupPciQueue? cfg st st.queueSelect.toNat = some q ∧
      q.enabled = false ∧
      q.canMutateConfig st.status st.driverFeatures = true ∧
      0 < val ∧ val ≤ q.maxSize ∧ q.maxSize ≤ MAX_QUEUE_SIZE ∧
      (hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED = true ∨ isPowerOfTwo val = true)) ∨
  ((offset, width) = pciCommonAccess .queueMsixVector ∧
    statusHasBit st.status VIRTIO_STATUS_SUSPEND = false ∧
    ∃ q, lookupPciQueue? cfg st st.queueSelect.toNat = some q ∧ 0 < q.maxSize) ∨
  ((offset, width) = pciCommonAccess .queueEnable ∧
    val = 1 ∧ PciQueueEnableOk cfg st) ∨
  (((offset, width) = pciCommonAccess .queueDesc ∨ (offset, width) = pciHighAccess .queueDesc ∨
    (offset, width) = pciCommonAccess .queueDriver ∨ (offset, width) = pciHighAccess .queueDriver ∨
    (offset, width) = pciCommonAccess .queueDevice ∨ (offset, width) = pciHighAccess .queueDevice) ∧
    ∃ q, lookupPciQueue? cfg st st.queueSelect.toNat = some q ∧
      q.enabled = false ∧
      q.canMutateConfig st.status st.driverFeatures = true) ∨
  ((offset, width) = pciCommonAccess .queueReset ∧
    hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = true ∧
    st.featuresLocked = true ∧
    val = 1 ∧
    canResetQueueStatus st.status = true ∧
    ∃ q, lookupPciQueue? cfg st st.queueSelect.toNat = some q ∧ 0 < q.maxSize)

/-- Execute one deterministic step of the VirtIO 1.4 PCI transport state machine (§4.1, §3.4). -/
def stepPci (cfg : PciDeviceConfig) (st : PciState) : PciAction → PciStepOutcome
  | .driver (.readCommon offset width) =>
    stepPciReadCommon cfg st offset width
  | .driver (.writeCommon offset width val) =>
    stepPciWriteCommon cfg st offset width val
  | .driver .readIsr =>
    -- §4.1.4.5.1: Reading ISR status resets it to 0.
    .readOk st.isrStatus.toNat { st with isrStatus := 0#8 }
  | .driver (.notifyQueue width rawVal) =>
    if !isDeviceLive st.status then
      .rejected (.notifyBeforeDriverOk st.status) st
    else
      let notifData := hasFeatureBit st.driverFeatures VIRTIO_F_NOTIFICATION_DATA
      let notifCfg := hasFeatureBit st.driverFeatures VIRTIO_F_NOTIF_CONFIG_DATA
      let packed := hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED
      let expectedWidth := if notifData then 4 else 2
      if width != expectedWidth then
        .rejected (.notifyWidthMismatch width expectedWidth) st
      else if rawVal ≥ U32_MOD then
        .rejected (.notifyInactiveQueue rawVal) st
      else
        let raw32 := BitVec.ofNat 32 rawVal
        let vqId := if notifData then (decodeDriverNotify32 raw32).vqId.toNat else rawVal
        match lookupPciNotifyToken? cfg st vqId with
        | some (qIdx, q) =>
          if q.enabled && !q.resetting then
            match decodeDriverNotify .pci notifData notifCfg packed (BitVec.ofNat 16 qIdx) q.notifConfigData width raw32 with
            | .ok _ => .ok st -- §2.9/§4.1.5.2: decoded notify payload accepted for active PCI queue
            | .error _ => .rejected (.notifyInactiveQueue vqId) st -- §2.9: malformed PCI notify payload (e.g. high bits non-zero without NOTIFICATION_DATA)
          else .rejected (.notifyInactiveQueue vqId) st
        | none => .rejected (.notifyInactiveQueue vqId) st
  | .driver (.readDeviceConfig offset width) =>
    if !canReadConfigSpace st.status then
      .rejected (.configAccessNotAllowed st.status) st
    else
      match st.configSpace.readLE? offset width with
      | some v =>
        let cs := st.configSpace.afterRead
        -- Deferred bytes stay dirty but must not restore a stale generation on resume.
        let pending := st.pendingConfigSpace.map fun p => { p with configGeneration := cs.configGeneration }
        .readOk v { st with configSpace := cs, pendingConfigSpace := pending }
      | none => .rejected (.configOutOfBounds offset width) st
  | .driver (.writeDeviceConfig offset width val) =>
    if !canWriteConfigSpace st.status then
      .rejected (.configAccessNotAllowed st.status) st
    else
      match st.configSpace.writeLE? offset width val with
      | some cs' => .ok { st with configSpace := cs' }
      | none => .rejected (.configOutOfBounds offset width) st
  | .device (.signalUsed queueIdx) =>
    -- §2.1.2 / §2.4.1 / §3.4.2: Device MUST NOT send used buffer notifications before DRIVER_OK,
    -- while fully suspended, or for an inactive queue; permitted during §3.4.2 `.suspending` drain.
    if !(isDeviceLive st.status || isDeviceSuspendingDrain st.status st.suspendTransition) then
      .rejected (.notifyBeforeDriverOk st.status) st
    else
      match lookupPciQueue? cfg st queueIdx with
      | some q =>
        if q.enabled && !q.resetting then
          .ok (deliverPciQueueIrq cfg st queueIdx)
        else
          .rejected (.notifyInactiveQueue queueIdx) st
      | none => .rejected (.notifyInactiveQueue queueIdx) st
  | .device (.updateConfig offset newBytes) =>
    if isDeviceConfigChangeDeferred st.status st.suspendTransition then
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
          .ok (deliverPciConfigIrq cfg st1)
        else
          .ok st1
  | .device .signalNeedsReset =>
    let st1 := { st with
      status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
      suspendTransition := .none
      deferredConfigChange := false
      pendingConfigSpace := none }
    if statusHasBit st.status VIRTIO_STATUS_DRIVER_OK then
      .ok (deliverPciConfigIrq cfg st1)
    else
      .ok st1
  | .device (.completeQueueReset queueIdx) =>
    if !canResetQueueStatus st.status then
      .rejected (.queueConfigNotAllowed queueIdx st.status) st
    else
      match lookupPciQueue? cfg st queueIdx with
      | some q =>
        if q.resetting then
          .ok (updatePciQueue cfg st queueIdx (QueueSlotConfig.resetQueueOnly .pci))
        else
          .rejected (.invalidQueueSelect queueIdx) st
      | none => .rejected (.invalidQueueSelect queueIdx) st
  | .device (.completeSuspend succeeded) =>
    if st.suspendTransition == .suspending && st.status == STATUS_SUSPENDING then
      if succeeded then
        .ok { st with status := STATUS_SUSPENDED, suspendTransition := .none }
      else
        let st1 := { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }
        .ok (deliverPciConfigIrq cfg st1)
    else
      .rejected (.suspendTransitionNotPending st.status) st
  | .device (.completeResume succeeded) =>
    if st.suspendTransition == .resuming && st.status == STATUS_SUSPENDING then
      if succeeded then
        let csFinal := st.pendingConfigSpace.getD st.configSpace
        let st1 := { st with
          status := STATUS_INIT_DRIVER_OK
          configSpace := csFinal
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }
        if st.deferredConfigChange then
          .ok (deliverPciConfigIrq cfg st1)
        else
          .ok st1
      else
        let st1 := { st with
          status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
          suspendTransition := .none
          deferredConfigChange := false
          pendingConfigSpace := none }
        .ok (deliverPciConfigIrq cfg st1)
    else
      .rejected (.suspendTransitionNotPending st.status) st

/-- Execute a sequence of `PciAction`s starting from `st`. -/
def runPciTrace (cfg : PciDeviceConfig) (st : PciState) (acts : List PciAction) :
    PciState × List PciStepOutcome :=
  acts.foldl (fun (cur, acc) act =>
    let out := stepPci cfg cur act
    (out.state, acc ++ [out])) (st, [])


/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.notify.no_before_driver_ok" decision] stepPci
attribute [oasis "config.access.pre_features_ok_read_only" decision] stepPci
attribute [oasis "pci.common.feature_selectors" definition] PciCommonWriteValid
attribute [oasis "pci.common.feature_selectors" decision] pciCommonWriteCheck
attribute [oasis "pci.common.feature_selectors" decision] stepPci
attribute [oasis "pci.common.device_reset_and_sync" definition] resetPciState
attribute [oasis "pci.common.device_reset_and_sync" definition] PciCommonWriteValid
attribute [oasis "pci.common.device_reset_and_sync" decision] stepPci
attribute [oasis "pci.common.device_reset_and_sync" decision] pciCommonWriteCheck
attribute [oasis "pci.common.queue_reset" definition] PciCommonWriteValid
attribute [oasis "pci.common.queue_reset" definition] PciCommonField.queueReset
attribute [oasis "pci.common.queue_reset" decision] pciCommonWriteCheck
attribute [oasis "pci.common.queue_reset" decision] stepPci
attribute [oasis "pci.common.queue_size_and_enable" definition] PciQueueEnableOk
attribute [oasis "pci.common.queue_size_and_enable" definition] PciCommonWriteValid
attribute [oasis "pci.common.queue_size_and_enable" decision] pciQueueEnableCheck
attribute [oasis "pci.common.queue_size_and_enable" decision] pciCommonWriteCheck
attribute [oasis "pci.common.queue_size_and_enable" decision] stepPci
attribute [oasis "pci.common.post_enable_immutability_and_max_size" definition] PciCommonWriteValid
attribute [oasis "pci.common.post_enable_immutability_and_max_size" decision] pciCommonWriteCheck
attribute [oasis "pci.common.post_enable_immutability_and_max_size" decision] stepPci
attribute [oasis "pci.common.post_enable_immutability_and_max_size" decision] runPciTrace
attribute [oasis "bridge.queue.reenable_new_config" decision] stepPci
attribute [oasis "pci.common.readonly_fields" definition] PciCommonWriteValid
attribute [oasis "pci.common.readonly_fields" decision] pciCommonWriteCheck
attribute [oasis "pci.common.readonly_fields" decision] stepPci
attribute [oasis "pci.common.admin_vq_bounds" definition] PciAdminVqConfigOk
attribute [oasis "pci.common.admin_vq_bounds" definition] PciCommonField.adminQueueIndex
attribute [oasis "pci.common.admin_vq_bounds" definition] PciCommonField.adminQueueNum
attribute [oasis "pci.common.admin_vq_bounds" decision] pciAdminVqConfigValid
attribute [oasis "pci.common.admin_vq_bounds" decision] stepPci
attribute [oasis "pci.notify.cap_layout" definition] PciNotifyCapOk
attribute [oasis "pci.notify.cap_layout" definition] pciQueueNotifyAddr
attribute [oasis "pci.notify.cap_layout" decision] pciNotifyCapWF
attribute [oasis "pci.notify.cap_layout" decision] resolvePciNotifyTargetQueue
attribute [oasis "pci.notify.width_and_payload_data" decision] stepPci
attribute [oasis "pci.notify.notif_config_data_token" decision] resolvePciNotifyTargetQueue
attribute [oasis "pci.notify.notif_config_data_token" decision] stepPci
attribute [oasis "pci.isr.status_and_read_to_clear" definition] PCI_ISR_QUEUE
attribute [oasis "pci.isr.status_and_read_to_clear" definition] PCI_ISR_CONFIG
attribute [oasis "pci.isr.status_and_read_to_clear" decision] deliverPciConfigIrq
attribute [oasis "pci.isr.status_and_read_to_clear" decision] deliverPciQueueIrq
attribute [oasis "pci.isr.status_and_read_to_clear" decision] stepPci
attribute [oasis "pci.msix.vector_mapping_and_delivery" definition] mapMsixVector
attribute [oasis "pci.msix.vector_mapping_and_delivery" decision] deliverPciQueueIrq
attribute [oasis "pci.msix.vector_mapping_and_delivery" decision] deliverPciConfigIrq
attribute [oasis "pci.msix.vector_mapping_and_delivery" decision] stepPci
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] PciCommonWriteValid
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] pciCommonWriteCheck
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" decision] stepPci
attribute [oasis "lifecycle.suspend.driver_quiescence" decision] stepPci
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" decision] stepPci
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" decision] stepPci
attribute [oasis "lifecycle.suspend.device_ignore_config_writes_while_suspended" decision] stepPci
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" decision] stepPci

end LeanVirtio.Transport
