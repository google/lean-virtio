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
# Reusable VirtIO 1.4 Device Specification Framework (§2.2, §2.5, §2.7.4, §2.7.5, §2.7.8, §4.1, §4.2, §5, §6)

Provides the device-type-agnostic foundation shared across OASIS VIRTIO 1.4 Chapter 5
device specifications:
- Device identification constants (§5, §4.1.2)
- `DeviceProfile`: static per-device-type virtqueue count, device-specific feature mask
  (restricting §2.2 device-specific bit slots `0..23` and `50..127` strictly to features
  defined for that device type), and device-specific configuration space sizing (§2.5)
- Independent declarative `Prop` specifications paired with executable `Bool` validators
  for device-profile feature negotiation, queue counts, and PCI/MMIO transport configs
- `DeviceProtocol` and checked memory-commit executor `execDeviceProtocolChain`, composing
  cleanly with Phase 1 (`readByteStream`, `writeConsumerStream`, `ConsumerUsedLenSound`)
-/

module

public import LeanVirtio.Spec.Basic
public import LeanVirtio.Spec.Features
public import LeanVirtio.Spec.Virtqueue.Consumer.Contracts
public import LeanVirtio.Spec.Lifecycle.Status
public import LeanVirtio.Spec.Lifecycle.StateMachine
public import LeanVirtio.Spec.Lifecycle.ConfigSpace
public import LeanVirtio.Spec.Transport.Pci
public import LeanVirtio.Spec.Transport.Mmio
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. OASIS §5 Device Identification & §2.2 / §6 Feature-Slot Masks -/

/-- Reserved (invalid / placeholder) VirtIO Device ID (§5, §4.2.2). -/
def VIRTIO_DEV_ID_RESERVED : Nat := 0

/-- Standard VirtIO PCI Vendor ID (`0x1AF4`, §4.1.2). -/
def PCI_VENDOR_ID_VIRTIO : Nat := 0x1AF4

/-- Base PCI Device ID for modern (non-transitional) VirtIO devices (`0x1040 + Device ID`, §4.1.2). -/
def PCI_MODERN_DEVICE_ID_BASE : Nat := 0x1040

/-- Compute the modern (non-transitional) PCI Device ID for VirtIO Device ID `devId` (§4.1.2). -/
def pciModernDeviceId (devId : Nat) : Nat :=
  PCI_MODERN_DEVICE_ID_BASE + devId

/-- Exact bitmask of OASIS §2.2 device-specific feature bit slots (`0..23` and `50..127`). -/
def deviceSpecificFeatureSlotMask : Nat :=
  ((1 <<< 24) - 1) ||| (((1 <<< 78) - 1) <<< 50)

/-- Exact bitmask of modern OASIS §6 device-independent reserved feature bits permitted on
    transport `kind` (with PCI `sriovCap` gate for `VIRTIO_F_SR_IOV`, §2.2, §6).
    Contains ZERO device-specific bits (`0..23`, `50..127`), ZERO legacy bits (`24..27`, `42`),
    and ZERO reserved gaps (`30..31`, `44..49`, `≥ 128`). -/
def transportReservedFeaturesMask (kind : TransportKind) (sriovCap : Bool := true) : Nat :=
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
  | .pci  => commonReserved ||| pciOnly
  | .mmio => commonReserved

/-! ## 2. Static Device-Type Profile (`DeviceProfile`, §2.2, §2.5, §5) -/

/-- Static OASIS VIRTIO 1.4 Chapter 5 device-type profile capturing:
    - `deviceId`: VirtIO Device ID (§5)
    - `minQueues` / `maxQueues`: required and optional maximum regular virtqueue counts (§5)
    - `definedDeviceFeatures`: bitmask of feature bits defined by Chapter 5 for this device
      type within §2.2 slots `0..23` and `50..127`
    - `deviceFeatureDeps`: device-specific feature dependency pairs `(reqBit, depBit)` (§2.2)
    - `minConfigSpaceSize` / `hasConfigSpace`: minimum device-specific configuration space
      size in bytes and whether the device defines any device-specific configuration layout (§2.5) -/
structure DeviceProfile where
  deviceId              : Nat
  minQueues             : Nat
  maxQueues             : Option Nat := none
  definedDeviceFeatures : Nat := 0
  deviceFeatureDeps     : List FeatureDep := []
  minConfigSpaceSize    : Nat := 0
  hasConfigSpace        : Bool := false
  deriving DecidableEq, Repr, Inhabited

namespace DeviceProfile

/-- Full bitmask of feature bits permitted for device profile `p` on transport `kind` (§2.2, §6):
    only device-specific bits explicitly declared in `p.definedDeviceFeatures` (masked to §2.2
    slots `0..23` and `50..127`) unioned with `transportReservedFeaturesMask kind sriovCap`. -/
def allowedFeaturesMask
    (p : DeviceProfile) (kind : TransportKind) (sriovCap : Bool := true) : Nat :=
  (p.definedDeviceFeatures &&& deviceSpecificFeatureSlotMask) |||
  transportReservedFeaturesMask kind sriovCap

/-- True iff `mask` sets only features defined for device profile `p` on transport `kind` (§2.2, §6). -/
def featureMaskValid
    (p : DeviceProfile) (kind : TransportKind) (mask : Nat) (sriovCap : Bool := true) : Bool :=
  (mask &&& p.allowedFeaturesMask kind sriovCap) == mask

/-- Executable check that a device's offered feature mask complies with modern OASIS VIRTIO 1.4
    for device profile `p` on transport `kind` (§2.2.2, §6.2):
    1. Offers `VIRTIO_F_VERSION_1`
    2. Sets only features permitted by `p` on `kind` (forbidding undefined device-specific bits,
       reserved gaps, and wrong-transport bits)
    3. Satisfies all device-profile and caller-supplied feature dependencies. -/
def offeredFeaturesValid
    (p : DeviceProfile) (kind : TransportKind) (offered : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) : Bool :=
  hasFeatureBit offered VIRTIO_F_VERSION_1 &&
  p.featureMaskValid kind offered sriovCap &&
  featureDepsSatisfied offered (p.deviceFeatureDeps ++ extraDeps)

/-- Executable check that a driver's accepted feature mask complies with modern OASIS VIRTIO 1.4
    for device profile `p` on transport `kind` (§2.2.1, §6.1):
    1. Accepts `VIRTIO_F_VERSION_1`
    2. Is a subset of `offered`
    3. Sets only features permitted by `p` on `kind`
    4. Satisfies all device-profile and caller-supplied feature dependencies. -/
def acceptedFeaturesValid
    (p : DeviceProfile) (kind : TransportKind) (offered accepted : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) : Bool :=
  hasFeatureBit accepted VIRTIO_F_VERSION_1 &&
  ((accepted &&& offered) == accepted) &&
  p.featureMaskValid kind accepted sriovCap &&
  featureDepsSatisfied accepted (p.deviceFeatureDeps ++ extraDeps)

/-- Executable check that a device's `queueMaxSizes` satisfies profile `p`'s virtqueue count
    and architectural §2.6 (`≤ 65536` queues) / `MAX_QUEUE_SIZE` bounds (§2.6, §2.7, §2.8, §5). -/
def queueCountValid (p : DeviceProfile) (queueMaxSizes : List Nat) : Bool :=
  decide (p.minQueues ≤ queueMaxSizes.length) &&
  decide (queueMaxSizes.length ≤ U16_MOD) &&
  (match p.maxQueues with
   | none => true
   | some maxQ => decide (queueMaxSizes.length ≤ maxQ)) &&
  (queueMaxSizes.take p.minQueues).all (fun sz => decide (0 < sz)) &&
  queueMaxSizes.all (fun sz => decide (sz ≤ MAX_QUEUE_SIZE))

/-- Executable check that a `PciDeviceConfig` satisfies device profile `p`
    (§2.2, §2.5, §4.1.4.3.1, §4.1.4.4.1, §5, §6):
    includes `le16 num_queues < 2^16`, Split power-of-two default `queue_size` when
    `VIRTIO_F_RING_PACKED` is not offered, `pciNotifyCapWF`, and `pciAdminVqConfigValid`. -/
def pciConfigValid (p : DeviceProfile) (cfg : PciDeviceConfig) : Bool :=
  let offersPacked := hasFeatureBit cfg.offeredFeatures VIRTIO_F_RING_PACKED
  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&
  p.offeredFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
  p.queueCountValid cfg.queueMaxSizes &&
  decide (cfg.queueMaxSizes.length < U16_MOD) &&
  cfg.queueMaxSizes.all (fun sz => (sz == 0) || offersPacked || isPowerOfTwo sz) &&
  decide (p.minConfigSpaceSize ≤ cfg.configSpaceSize) &&
  (p.hasConfigSpace || (cfg.configSpaceSize == 0)) &&
  pciNotifyCapWF (hasFeatureBit cfg.offeredFeatures VIRTIO_F_NOTIFICATION_DATA)
    cfg.notifyCapOffset.toNat cfg.notifyCapLength.toNat cfg.notifyOffMultiplier.toNat (List.range cfg.queueMaxSizes.length) &&
  pciAdminVqConfigValid (hasFeatureBit cfg.offeredFeatures VIRTIO_F_ADMIN_VQ)
    cfg.queueMaxSizes.length cfg.adminQueueIndex.toNat cfg.adminQueueNum.toNat

/-- Decidable static well-formedness check for a Chapter 5 `DeviceProfile`
    (§2.2, §2.5, §2.6, §4.1.2, §4.1.4.3.1, §5, §6):
    1. Non-reserved Device ID (`deviceId ≠ 0`)
    2. At least one required queue and `le16` PCI queue-count cap (`0 < minQueues < U16_MOD`,
       and `minQueues ≤ maxQ < U16_MOD` when `maxQueues = some maxQ`)
    3. All `definedDeviceFeatures` lie strictly within §2.2 device-specific bit slots (`0..23 ∪ 50..127`)
    4. Every dependency `(reqBit, depBit)` in `deviceFeatureDeps` lies in `allowedFeaturesMask .pci true`
    5. Zero-config coherence (`hasConfigSpace = false → minConfigSpaceSize = 0`). -/
def wellFormed (p : DeviceProfile) : Bool :=
  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&
  decide (0 < p.minQueues) &&
  decide (p.minQueues < U16_MOD) &&
  (match p.maxQueues with
   | none => true
   | some maxQ => decide (p.minQueues ≤ maxQ) && decide (maxQ < U16_MOD)) &&
  ((p.definedDeviceFeatures &&& deviceSpecificFeatureSlotMask) == p.definedDeviceFeatures) &&
  p.deviceFeatureDeps.all (fun dep =>
    (p.allowedFeaturesMask .pci true).testBit dep.1 &&
    (p.allowedFeaturesMask .pci true).testBit dep.2) &&
  (p.hasConfigSpace || (p.minConfigSpaceSize == 0))

/-- Executable check that a feature bitmask `bits` is a profile-valid locked feature set on
    transport `kind` (§2.2, §3.1.1, §6). Used to constrain protocol-level feature-lock transitions
    (`ProtocolReachable.lock`) so non-vacuity witnesses cannot smuggle illegal feature masks. -/
def lockFeaturesValid (p : DeviceProfile) (kind : TransportKind) (bits : Nat) : Bool :=
  p.acceptedFeaturesValid kind (p.allowedFeaturesMask kind true) bits [] true

/-- Executable check that an `MmioDeviceConfig` satisfies device profile `p` (§2.2, §2.5, §4.2, §5, §6). -/
def mmioConfigValid (p : DeviceProfile) (cfg : MmioDeviceConfig) : Bool :=
  decide (p.deviceId ≠ VIRTIO_DEV_ID_RESERVED) &&
  decide (cfg.deviceId.toNat = p.deviceId) &&
  p.offeredFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps false &&
  p.queueCountValid cfg.queueMaxSizes &&
  decide (p.minConfigSpaceSize ≤ cfg.configSpaceSize) &&
  (p.hasConfigSpace || (cfg.configSpaceSize == 0))

end DeviceProfile

/-! ## 3. Independent Declarative Profile Specifications (§2.2, §2.5, §4.1, §4.2, §5, §6) -/

/-- Independent declarative specification of valid device-offered features for `p` (§2.2.2, §6.2). -/
structure DeviceProfileOfferedFeaturesProp
    (p : DeviceProfile) (kind : TransportKind) (offered : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) : Prop where
  offers_version_1 : hasFeatureBit offered VIRTIO_F_VERSION_1 = true
  profile_allowed  : (offered &&& p.allowedFeaturesMask kind sriovCap) = offered
  deps_satisfied   : FeatureDepsSatisfiedProp offered (p.deviceFeatureDeps ++ extraDeps)

/-- Independent declarative specification of valid driver-accepted features for `p` (§2.2.1, §6.1). -/
structure DeviceProfileAcceptedFeaturesProp
    (p : DeviceProfile) (kind : TransportKind) (offered accepted : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) : Prop where
  accepts_version_1 : hasFeatureBit accepted VIRTIO_F_VERSION_1 = true
  subset_of_offered : (accepted &&& offered) = accepted
  profile_allowed   : (accepted &&& p.allowedFeaturesMask kind sriovCap) = accepted
  deps_satisfied    : FeatureDepsSatisfiedProp accepted (p.deviceFeatureDeps ++ extraDeps)

/-- Independent declarative specification of virtqueue slot count & bounds for `p` (§2.6, §2.7, §2.8, §5). -/
structure DeviceProfileQueueCountProp
    (p : DeviceProfile) (queueMaxSizes : List Nat) : Prop where
  has_min_queues : p.minQueues ≤ queueMaxSizes.length
  within_u16_cap : queueMaxSizes.length ≤ U16_MOD
  within_max_queues : ∀ maxQ, p.maxQueues = some maxQ → queueMaxSizes.length ≤ maxQ
  required_queues_present :
    ∀ (i : Nat), i < p.minQueues → ∀ sz, queueMaxSizes[i]? = some sz → 0 < sz
  all_queues_bounded : ∀ sz ∈ queueMaxSizes, sz ≤ MAX_QUEUE_SIZE

/-- Independent declarative specification of a valid PCI transport config for `p`
    (§4.1.4.3.1, §4.1.4.4.1, §5, §6). -/
structure DeviceProfilePciConfigProp (p : DeviceProfile) (cfg : PciDeviceConfig) : Prop where
  valid_device_id      : p.deviceId ≠ VIRTIO_DEV_ID_RESERVED
  offered_features     : DeviceProfileOfferedFeaturesProp p .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap
  queue_counts         : DeviceProfileQueueCountProp p cfg.queueMaxSizes
  pci_num_queues_u16   : cfg.queueMaxSizes.length < U16_MOD
  split_pow2_max_sizes :
    ∀ sz ∈ cfg.queueMaxSizes,
      sz = 0 ∨ hasFeatureBit cfg.offeredFeatures VIRTIO_F_RING_PACKED = true ∨ isPowerOfTwo sz = true
  config_min_size      : p.minConfigSpaceSize ≤ cfg.configSpaceSize
  no_extra_config      : p.hasConfigSpace = true ∨ cfg.configSpaceSize = 0
  notify_cap_ok        : PciNotifyCapOk (hasFeatureBit cfg.offeredFeatures VIRTIO_F_NOTIFICATION_DATA)
                           cfg.notifyCapOffset.toNat cfg.notifyCapLength.toNat cfg.notifyOffMultiplier.toNat
                           (List.range cfg.queueMaxSizes.length)
  admin_vq_ok          : PciAdminVqConfigOk (hasFeatureBit cfg.offeredFeatures VIRTIO_F_ADMIN_VQ)
                           cfg.queueMaxSizes.length cfg.adminQueueIndex.toNat cfg.adminQueueNum.toNat

/-- Independent declarative specification of a valid MMIO transport config for `p` (§4.2, §5, §6). -/
structure DeviceProfileMmioConfigProp (p : DeviceProfile) (cfg : MmioDeviceConfig) : Prop where
  valid_device_id  : p.deviceId ≠ VIRTIO_DEV_ID_RESERVED
  device_id_match  : cfg.deviceId.toNat = p.deviceId
  offered_features : DeviceProfileOfferedFeaturesProp p .mmio cfg.offeredFeatures cfg.featureDeps false
  queue_counts     : DeviceProfileQueueCountProp p cfg.queueMaxSizes
  config_min_size  : p.minConfigSpaceSize ≤ cfg.configSpaceSize
  no_extra_config  : p.hasConfigSpace = true ∨ cfg.configSpaceSize = 0

/-! ## 4. Reusable Device Chain Protocol & Checked Memory-Commit Executor (§2.7.4, §2.7.5, §2.7.8) -/

/-- Device-layer protocol fault reasons that trigger `DEVICE_NEEDS_RESET` (§2.1.2, §5). -/
inductive DeviceFaultReason where
  | unexpectedQueue (qIdx : Nat)
  | forbiddenReadableBuffers (readableBytes : Nat)
  | forbiddenWritableBuffers (writableBytes : Nat)
  | zeroWritableCapacity
  | emptyEntropySource
  | invalidControlMessage (code : Nat)
  | responseExceedsWritableCapacity (respLen : Nat) (writableCap : Nat)
  | responseLengthOverflow32 (respLen : Nat)
  deriving DecidableEq, Repr

/-- Pure logical result of handling one accepted descriptor chain on queue `qIdx`. -/
inductive DeviceChainResult (σ : Type) where
  /-- Write `respBytes` sequentially into writable guest RAM and report `used.len = respBytes.length`. -/
  | complete (nextState : σ) (respBytes : List UInt8)
  /-- Signal an unrecoverable device error (`DEVICE_NEEDS_RESET`, §2.1.2) without writing guest RAM. -/
  | fault (nextState : σ) (reason : DeviceFaultReason)
  deriving DecidableEq, Repr

/-- Transport-agnostic outcome of a device-specific driver write to device configuration space
    (§2.5, §4.1, §4.2, §5). Out-of-bounds/misaligned/zero-config and §3.4.1 `SUSPEND` rejections
    are enforced centrally by the transport runtime before accepting `.handled`. -/
inductive DeviceConfigWriteOutcome (σ : Type) where
  /-- Delegate to standard Phase 2 transport write rules (`canWriteConfigSpace` + `writeLE?`). -/
  | delegateTransport
  /-- Device handled the write directly (e.g., §5.3.5.1 `emerg_wr` side effect or custom write),
      updating device state to `nextState` and optionally replacing configuration-space bytes. -/
  | handled (nextState : σ) (newConfigBytes : Option (List UInt8) := none)
  /-- Reject as a write to a read-only device configuration field (§2.5, §5). -/
  | rejectReadOnly
  /-- Reject because access is not permitted in the current status or feature state (§2.5, §3.4.1, §5). -/
  | rejectNotAllowed
  deriving DecidableEq, Repr

/-- Inputs to a Chapter 5 device, independent of the transport and guest addresses. -/
inductive DeviceEvent where
  /-- Full device reset (`Status = 0`, §2.4). -/
  | reset
  /-- Queue reset completion (`VIRTIO_F_RING_RESET`, §2.6.1). -/
  | queueReset (qIdx : Nat)
  /-- Successful `FEATURES_OK` transition (§3.1.1). -/
  | featuresLocked (driverFeatures : Nat)
  /-- Driver write to device configuration space (§2.5, §5). -/
  | configWrite (offeredFeatures driverFeatures : Nat) (status : BitVec 8)
      (configBytes : List UInt8) (cfgOffset width val : Nat)
  /-- A logical byte stream, not scatter-gather boundaries (§2.7.4.1). Descriptor
      presence is independent of byte length in each direction. -/
  | chain (qIdx : Nat) (reqBytes : List UInt8) (hasReadableDesc hasWritableDesc : Bool)
      (writableCap : Nat)

/-- Lifecycle events return the new state. Writes and chains also report their outcome. -/
abbrev DeviceEvent.Result (event : DeviceEvent) (σ : Type) : Type :=
  match event with
  -- The result type ignores the payload: every lifecycle event returns only state.
  | .reset | .queueReset _ | .featuresLocked _ => σ
  | .configWrite .. => DeviceConfigWriteOutcome σ
  | .chain .. => DeviceChainResult σ

/-- Reusable Chapter 5 VirtIO device protocol interface parameterized by internal device state `σ`:
    - `initState`: clean initial device state after reset
    - `onEvent`: handle one event with the result type determined by its constructor
    - `canStart`: queue-level scheduling gate evaluated before descriptor consumption (default `true`;
      returning `false` defers the queue without popping descriptors or mutating state/memory)
    - `initConfigBytes`: initial & post-reset device configuration space byte image (§2.4, §2.5)
    - `queueAllowedAfterFeatures`: least-privilege post-`FEATURES_OK` queue-availability mask
      (`false` marks slot `qIdx` unavailable with `maxSize := 0, size := 0`, §3.1.1, §5). -/
structure DeviceProtocol (σ : Type) where
  initState                 : σ
  onEvent                   : (event : DeviceEvent) → (state : σ) → event.Result σ
  canStart                  : σ → Nat → Bool := fun _ _ => true
  initConfigBytes           : (configSpaceSize : Nat) → List UInt8 :=
                              fun sz => List.replicate sz 0
  queueAllowedAfterFeatures : (driverFeatures : Nat) → (qIdx : Nat) → Bool :=
                              fun _ _ => true

/-- Outcome of executing `DeviceProtocol` against guest byte memory `ByteMem` with checked
    `used.len` bounds, spatial write confinement, and pre-consumption deferral (§2.7.5.1, §2.7.8.2, §2.8.4). -/
inductive DeviceExecOutcome (σ : Type) where
  | completed (nextState : σ) (mem' : ByteMem) (usedLen : Nat)
  | faulted (nextState : σ) (mem' : ByteMem) (reason : DeviceFaultReason)
  | deferred (sameState : σ) (sameMem : ByteMem)

/-- Execute `proto` on an accepted `(readable, writable)` chain on queue `qIdx` over guest byte
    memory `mem`, enforcing:
    0. Queue scheduling gate `proto.canStart st qIdx` (returning `.deferred st mem` without
       dispatching `.chain` or mutating state/memory when `false`)
    1. Readable stream extraction via `readByteStream mem readable` (§2.7.4.1)
    2. Checked response bounds (`respBytes.length ≤ totalRangeBytes writable` and `< U32_MOD`)
       prior to writing guest RAM (§2.7.8.2, §2.8.4)
    3. Sequential write into `writable` via `writeConsumerStream` on success, or zero memory
       mutation (`mem' = mem`) on any device fault (§2.7.5.1). -/
def execDeviceProtocolChain {σ : Type}
    (proto : DeviceProtocol σ)
    (st : σ)
    (mem : ByteMem)
    (qIdx : Nat)
    (readable writable : List GuestRange) : DeviceExecOutcome σ :=
  if !proto.canStart st qIdx then
    .deferred st mem
  else
    let reqBytes := readByteStream mem readable
    let hasReadableDesc := !readable.isEmpty
    let hasWritableDesc := !writable.isEmpty
    let writableCap := totalRangeBytes writable
    let result : DeviceChainResult σ :=
      proto.onEvent (.chain qIdx reqBytes hasReadableDesc hasWritableDesc writableCap) st
    match result with
    | .fault st' reason =>
      .faulted st' mem reason
    | .complete st' respBytes =>
      if respBytes.length > writableCap then
        .faulted st mem (.responseExceedsWritableCapacity respBytes.length writableCap)
      else if respBytes.length ≥ U32_MOD then
        .faulted st mem (.responseLengthOverflow32 respBytes.length)
      else
        let mem' := writeConsumerStream mem writable respBytes
        .completed st' mem' respBytes.length

/-! ## 5. Unified Chapter 5 Device Specification Bundle (`DeviceSpec`, §2.2, §2.5, §4.1, §4.2, §5) -/

/-- Single execution-side specification bundle for every concrete OASIS VIRTIO 1.4 Chapter 5 device
    parameterized by static device configuration `Cfg` and dynamic device state `St`.
    Paired with declarative `DeviceContract d` (`Spec/Device/Contract.lean`) and mandatory
    `DeviceCertified d C` (`Proofs/Device/Contract.lean`). -/
structure DeviceSpec (Cfg St : Type) where
  /-- Static OASIS Chapter 5 profile (Device ID, queue count bounds, defined features, config space). -/
  profile               : DeviceProfile
  /-- Executable device-specific static configuration validity check (§5). -/
  configValid           : Cfg → Bool
  /-- Executable compatibility check coupling `Cfg` with transport `(offeredFeatures, queueMaxSizes,
      configSpaceSize)` (§2.2, §2.5, §5). -/
  transportConfigCompat : Cfg → (offeredFeatures : Nat) → (queueMaxSizes : List Nat) →
                          (configSpaceSize : Nat) → Bool
  /-- Chapter 5 `DeviceProtocol` parameterized by `Cfg` (carrying `canStart` and transport hooks). -/
  protocol              : Cfg → DeviceProtocol St

namespace DeviceSpec

/-- Executable combined device + PCI transport configuration validity check (§2.2, §2.5, §4.1, §5). -/
def pciConfigValid {Cfg St : Type}
    (d : DeviceSpec Cfg St) (cfg : Cfg) (pciCfg : PciDeviceConfig) : Bool :=
  d.configValid cfg &&
  d.profile.pciConfigValid pciCfg &&
  d.transportConfigCompat cfg pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize

/-- Executable combined device + MMIO transport configuration validity check (§2.2, §2.5, §4.2, §5). -/
def mmioConfigValid {Cfg St : Type}
    (d : DeviceSpec Cfg St) (cfg : Cfg) (mmioCfg : MmioDeviceConfig) : Bool :=
  d.configValid cfg &&
  d.profile.mmioConfigValid mmioCfg &&
  d.transportConfigCompat cfg mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize

/-- Execute one descriptor chain directly through `d.protocol cfg` (§2.7, §2.8, §5). -/
def execChain {Cfg St : Type}
    (d : DeviceSpec Cfg St) (cfg : Cfg) (st : St) (mem : ByteMem) (qIdx : Nat)
    (readable writable : List GuestRange) : DeviceExecOutcome St :=
  execDeviceProtocolChain (d.protocol cfg) st mem qIdx readable writable

end DeviceSpec

/-- Independent declarative specification of a valid device + PCI transport configuration pair
    for `d : DeviceSpec Cfg St` (§2.2, §2.5, §4.1, §5). -/
structure DeviceSpecPciConfigProp {Cfg St : Type}
    (d : DeviceSpec Cfg St)
    (ConfigValid : Cfg → Prop)
    (TransportConfigCompat : Cfg → Nat → List Nat → Nat → Prop)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) : Prop where
  config_valid     : ConfigValid cfg
  profile_pci_ok   : DeviceProfilePciConfigProp d.profile pciCfg
  transport_compat : TransportConfigCompat cfg pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize

/-- Independent declarative specification of a valid device + MMIO transport configuration pair
    for `d : DeviceSpec Cfg St` (§2.2, §2.5, §4.2, §5). -/
structure DeviceSpecMmioConfigProp {Cfg St : Type}
    (d : DeviceSpec Cfg St)
    (ConfigValid : Cfg → Prop)
    (TransportConfigCompat : Cfg → Nat → List Nat → Nat → Prop)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) : Prop where
  config_valid     : ConfigValid cfg
  profile_mmio_ok  : DeviceProfileMmioConfigProp d.profile mmioCfg
  transport_compat : TransportConfigCompat cfg mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize

/-! ## OASIS Chapter 5 Device Framework Traceability Bindings -/

attribute [oasis "entropy.profile.id_and_single_requestq" definition] DeviceProfile
attribute [oasis "entropy.profile.id_and_single_requestq" definition] pciModernDeviceId
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] DeviceProtocol
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] DeviceSpec
attribute [oasis "console.conformance.driver_and_device_clauses" definition] DeviceSpec

end LeanVirtio.Device
