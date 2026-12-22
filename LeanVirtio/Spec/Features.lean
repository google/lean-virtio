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
# Feature Bits & Negotiation Rules (§2.2, §6)

Formalizes Virtqueue feature flags (`VqFeatures`), supported modern VirtIO 1.4
transport kinds (`TransportKind`), reserved feature bits (`§6`), feature word
selection/updates, transport feature-scope masks, and offered/accepted feature
validation rules (`§2.2`).
-/

module

public import LeanVirtio.Spec.Basic
public import LeanVirtio.Trace.Attr
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio

/-- Negotiated feature flags affecting Virtqueue configuration (§2.7.5.3, §2.7.7, §2.8). -/
structure VqFeatures where
  indirectDesc : Bool := false
  eventIdx     : Bool := false
  ringPacked   : Bool := false
  inOrder      : Bool := false
  deriving DecidableEq, Repr, Inhabited

attribute [oasis_condition "VIRTIO_F_INDIRECT_DESC"] VqFeatures.indirectDesc
attribute [oasis_condition "VIRTIO_F_EVENT_IDX"] VqFeatures.eventIdx
attribute [oasis_condition "VIRTIO_F_RING_PACKED"] VqFeatures.ringPacked
attribute [oasis_condition "VIRTIO_F_IN_ORDER"] VqFeatures.inOrder

end LeanVirtio

namespace LeanVirtio.Transport

/-! ## 1. Transport Kind (§4.1 PCI, §4.2 MMIO) -/

/-- Supported modern VirtIO 1.4 transport buses (§4.1 PCI, §4.2 MMIO). -/
inductive TransportKind where
  | pci
  | mmio
  deriving DecidableEq, Repr, Inhabited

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
def featureWord (mask sel : Nat) : BitVec 32 :=
  if sel < MAX_FEATURE_WORDS then
    BitVec.ofNat 32 (mask >>> (sel * 32))
  else
    0#32

/-- Update the 32-bit feature word at page `sel` with `word`.
    Pages `sel ≥ MAX_FEATURE_WORDS` have no defined bits and leave `mask` unchanged. -/
def writeFeatureWord (mask sel : Nat) (word : BitVec 32) : Nat :=
  if sel < MAX_FEATURE_WORDS then
    let shift := sel * 32
    let loPart := mask % (1 <<< shift)
    let hiPart := (mask >>> (shift + 32)) <<< (shift + 32)
    loPart + (word.toNat <<< shift) + hiPart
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
attribute [oasis "lifecycle.features.driver_subset_and_deps" definition] DriverAcceptedFeaturesProp
attribute [oasis "lifecycle.features.driver_subset_and_deps" definition] FeatureDepsSatisfiedProp
attribute [oasis "lifecycle.features.driver_subset_and_deps" definition] allowedFeaturesMask
attribute [oasis "lifecycle.features.driver_subset_and_deps" decision] driverAcceptedFeaturesValid
attribute [oasis "lifecycle.features.driver_subset_and_deps" decision] featureDepsSatisfied
attribute [oasis "lifecycle.features.device_offered_and_features_ok" definition] DeviceOfferedFeaturesProp
attribute [oasis "lifecycle.features.device_offered_and_features_ok" decision] deviceOfferedFeaturesValid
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
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" decision] driverAcceptedFeaturesValid
attribute [oasis "lifecycle.features.vq_feature_projection" definition] toVqFeatures
attribute [oasis "lifecycle.features.vq_feature_projection" definition] DriverAcceptedFeaturesProp
attribute [oasis "lifecycle.features.vq_feature_projection" decision] driverAcceptedFeaturesValid
attribute [oasis "pci.common.feature_selectors" definition] featureWord
attribute [oasis "pci.common.feature_selectors" definition] writeFeatureWord
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" definition] VIRTIO_F_SUSPEND

end LeanVirtio.Transport
