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
# Transport-to-Virtqueue Bridge (§2.6, §2.7, §2.8, §4.1, §4.2)

Connects transport-layer staged per-queue registers (32-bit split address halves,
`queue_size`/`QueueSize`, `queue_enable`/`QueueReady`, `queue_reset`/`QueueReset`)
directly into Phase 1a `VqConfig`, `VqConfig.layoutWF` (`splitWF` / `packedWF`),
and `SplitDevState` / `PackedDevState`.
-/

module

public import LeanVirtio.Spec.Features
public import LeanVirtio.Spec.Lifecycle.Status
public import LeanVirtio.Spec.Lifecycle.StateMachine
public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Transport

/-- Special MSI-X vector value indicating unmapped / disabled interrupt (§4.1.5.1.2). -/
def VIRTIO_MSI_NO_VECTOR : BitVec 16 := 0xFFFF#16

/-- Reassemble a 64-bit guest physical address from independent low and high 32-bit writes
    (§4.1.3.1, §4.2.2). -/
def assembleAddr64 (lo hi : BitVec 32) : BitVec 64 :=
  hi ++ lo

/-- Per-queue configuration registers staged by the transport before activation. -/
structure QueueSlotConfig where
  /-- Static maximum queue size offered by the device (`0` = queue unavailable). -/
  maxSize         : Nat
  /-- Driver-configured queue size (`maxSize` on PCI reset; `0` on MMIO reset). -/
  size            : Nat
  /-- Low 32 bits of Descriptor Area physical address. -/
  descLo          : BitVec 32 := 0#32
  /-- High 32 bits of Descriptor Area physical address. -/
  descHi          : BitVec 32 := 0#32
  /-- Low 32 bits of Driver Area physical address. -/
  driverLo        : BitVec 32 := 0#32
  /-- High 32 bits of Driver Area physical address. -/
  driverHi        : BitVec 32 := 0#32
  /-- Low 32 bits of Device Area physical address. -/
  deviceLo        : BitVec 32 := 0#32
  /-- High 32 bits of Device Area physical address. -/
  deviceHi        : BitVec 32 := 0#32
  /-- Whether the queue is currently enabled (`queue_enable = 1` / `QueueReady = 1`). -/
  enabled         : Bool := false
  /-- Whether a per-queue reset (`VIRTIO_F_RING_RESET`) is currently in progress. -/
  resetting       : Bool := false
  /-- PCI MSI-X vector mapped to this queue (`VIRTIO_MSI_NO_VECTOR` when unmapped). -/
  msixVector      : BitVec 16 := VIRTIO_MSI_NO_VECTOR
  /-- PCI read-only `queue_notify_off` offset multiplier index (§4.1.4.3). -/
  notifyOff       : BitVec 16 := 0#16
  /-- PCI read-only `queue_notif_config_data` identifier (§4.1.4.3). -/
  notifConfigData : BitVec 16 := 0#16
  deriving DecidableEq, Repr, Inhabited

namespace QueueSlotConfig

/-- Clean post-reset slot state for PCI (`size := maxSize` per §4.1.4.3) or MMIO (`size := 0` per §4.2.2). -/
def initFor (kind : TransportKind) (idx maxSize : Nat) : QueueSlotConfig :=
  { maxSize         := maxSize
    size            := match kind with | .pci => maxSize | .mmio => 0
    descLo          := 0#32
    descHi          := 0#32
    driverLo        := 0#32
    driverHi        := 0#32
    deviceLo        := 0#32
    deviceHi        := 0#32
    enabled         := false
    resetting       := false
    msixVector      := VIRTIO_MSI_NO_VECTOR
    notifyOff       := BitVec.ofNat 16 idx
    notifConfigData := BitVec.ofNat 16 idx }

/-- Reassembled 64-bit Descriptor Area guest physical address. -/
def descAddr (q : QueueSlotConfig) : BitVec 64 :=
  assembleAddr64 q.descLo q.descHi

/-- Reassembled 64-bit Driver Area guest physical address. -/
def driverAreaAddr (q : QueueSlotConfig) : BitVec 64 :=
  assembleAddr64 q.driverLo q.driverHi

/-- Reassembled 64-bit Device Area guest physical address. -/
def deviceAreaAddr (q : QueueSlotConfig) : BitVec 64 :=
  assembleAddr64 q.deviceLo q.deviceHi

/-- Project a staged transport queue slot into a Phase 1a `VqConfig`. -/
def toVqConfig (q : QueueSlotConfig) (features : Nat) : VqConfig :=
  { size           := q.size
    descAddr       := q.descAddr.toNat
    driverAreaAddr := q.driverAreaAddr.toNat
    deviceAreaAddr := q.deviceAreaAddr.toNat
    features       := toVqFeatures features }

/-- Validate a candidate `queue_size` / `QueueSize` write against `q.maxSize`, the
    architectural `MAX_QUEUE_SIZE` (`32768`) cap, and Split power-of-two rules (§2.7, §2.8, §4.1.4.3, §4.2.2).
    Never truncates 32-bit values. -/
def sizeValueValid (q : QueueSlotConfig) (features sz : Nat) : Bool :=
  decide (0 < sz) &&
  decide (sz ≤ q.maxSize) &&
  decide (q.maxSize ≤ MAX_QUEUE_SIZE) &&
  (hasFeatureBit features VIRTIO_F_RING_PACKED || isPowerOfTwo sz)

/-- Full activation precondition for enabling a queue (`queue_enable = 1` / `QueueReady = 1`):
    1. Queue exists (`q.maxSize > 0`) and `q.size` satisfies size/power-of-two bounds
    2. Reassembled 64-bit ring addresses satisfy Phase 1a `VqConfig.layoutWF` (`splitWF` or `packedWF`) -/
def canEnable (q : QueueSlotConfig) (features : Nat) (ram : RamLayout) : Bool :=
  q.sizeValueValid features q.size &&
  (q.toVqConfig features).layoutWF ram

/-- True iff the transport permits mutating staged queue fields (`size`, `desc*`, `driver*`, `device*`):
    - Queue must NOT be enabled or mid-reset (§4.1.4.3.2, §4.2.2.2 post-enable immutability)
    - `FEATURES_OK` must be set and none of `SUSPEND`, `FAILED`, or `DEVICE_NEEDS_RESET` (§3.4)
    - Either before `DRIVER_OK` (normal init §3.1.1 step 7) or with `VIRTIO_F_RING_RESET`
      negotiated for a reset queue (§2.6.1.2) -/
def canMutateConfig (status : BitVec 8) (features : Nat) (q : QueueSlotConfig) : Bool :=
  decide (0 < q.maxSize) &&
  !q.enabled &&
  !q.resetting &&
  statusHasBit status VIRTIO_STATUS_FEATURES_OK &&
  !statusHasBit status VIRTIO_STATUS_SUSPEND &&
  !statusHasBit status VIRTIO_STATUS_FAILED &&
  !statusHasBit status VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
  (!statusHasBit status VIRTIO_STATUS_DRIVER_OK || hasFeatureBit features VIRTIO_F_RING_RESET)

/-- Reset a single queue slot to clean defaults while preserving static `maxSize`, `notifyOff`,
    and `notifConfigData` (§2.4, §2.6.1). -/
def resetSlot (kind : TransportKind) (q : QueueSlotConfig) : QueueSlotConfig :=
  { q with
    size       := match kind with | .pci => q.maxSize | .mmio => 0
    descLo     := 0#32
    descHi     := 0#32
    driverLo   := 0#32
    driverHi   := 0#32
    deviceLo   := 0#32
    deviceHi   := 0#32
    enabled    := false
    resetting  := false
    msixVector := VIRTIO_MSI_NO_VECTOR }

/-- Reset a single queue slot via `VIRTIO_F_RING_RESET` (§2.6.1): clears ring staging and
    `enabled` / `resetting`, keeping the queue's static `maxSize` and `msixVector`. -/
def resetQueueOnly (kind : TransportKind) (q : QueueSlotConfig) : QueueSlotConfig :=
  { q with
    size      := match kind with | .pci => q.maxSize | .mmio => 0
    descLo    := 0#32
    descHi    := 0#32
    driverLo  := 0#32
    driverHi  := 0#32
    deviceLo  := 0#32
    deviceHi  := 0#32
    enabled   := false
    resetting := false }

end QueueSlotConfig

/-- Phase 1a active virtqueue runtime state initialized directly from an enabled transport queue. -/
inductive ActiveQueueRuntime where
  | split (st : SplitDevState)
  | packed (st : PackedDevState)
  deriving DecidableEq, Repr

namespace ActiveQueueRuntime

/-- Extract the underlying Phase 1a `VqConfig` of an active Split or Packed virtqueue (§2.7, §2.8). -/
def vqConfig : ActiveQueueRuntime → VqConfig
  | .split st  => st.cfg
  | .packed st => st.cfg

/-- Test whether the active Split or Packed virtqueue has latched `needsReset = true` (§2.1.2). -/
def needsReset : ActiveQueueRuntime → Bool
  | .split st  => st.needsReset
  | .packed st => st.needsReset

/-- True iff this active runtime represents a Packed Virtqueue (`VIRTIO_F_RING_PACKED`, §2.8). -/
def isPacked : ActiveQueueRuntime → Bool
  | .split _  => false -- §2.7: Split Virtqueue runtime
  | .packed _ => true  -- §2.8: Packed Virtqueue runtime

end ActiveQueueRuntime

/-- Initialize a Phase 1a `SplitDevState` or `PackedDevState` directly from a transport queue slot. -/
def initActiveQueueRuntime (q : QueueSlotConfig) (features : Nat) : ActiveQueueRuntime :=
  let vqCfg := q.toVqConfig features
  if hasFeatureBit features VIRTIO_F_RING_PACKED then
    .packed (initPackedDevState vqCfg)
  else
    .split (initSplitDevState vqCfg)

/-- Helper: update element `idx` in a list if `idx < xs.length`. -/
def updateListAt {α : Type} (xs : List α) (idx : Nat) (f : α → α) : List α :=
  match xs, idx with
  | [], _ => [] -- unused index when queue list is empty
  | x :: rest, 0 => f x :: rest
  | x :: rest, n + 1 => x :: updateListAt rest n f

/-- Construct the initial clean queue slot list from static `queueMaxSizes`. -/
def initQueueSlots (kind : TransportKind) (maxSizes : List Nat) : List QueueSlotConfig :=
  (List.range maxSizes.length).zipWith (fun idx maxSz => QueueSlotConfig.initFor kind idx maxSz) maxSizes


/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.features.vq_feature_projection" definition] QueueSlotConfig.toVqConfig
attribute [oasis "packed.feature.ring_packed" decision] initActiveQueueRuntime
attribute [oasis "lifecycle.features.vq_feature_projection" decision] initActiveQueueRuntime
attribute [oasis "bridge.addr64.split_32bit_reassembly" definition] assembleAddr64
attribute [oasis "bridge.addr64.split_32bit_reassembly" definition] QueueSlotConfig.descAddr
attribute [oasis "bridge.addr64.split_32bit_reassembly" definition] QueueSlotConfig.driverAreaAddr
attribute [oasis "bridge.addr64.split_32bit_reassembly" definition] QueueSlotConfig.deviceAreaAddr
attribute [oasis "bridge.queue.reset_and_state_isolation" definition] QueueSlotConfig.resetQueueOnly
attribute [oasis "bridge.queue.reenable_new_config" definition] QueueSlotConfig.canMutateConfig
attribute [oasis "bridge.queue.reenable_new_config" definition] QueueSlotConfig.canEnable
attribute [oasis "bridge.queue.reenable_new_config" definition] QueueSlotConfig.toVqConfig
attribute [oasis "bridge.queue.reenable_new_config" decision] initActiveQueueRuntime
attribute [oasis "pci.common.post_enable_immutability_and_max_size" definition] QueueSlotConfig.canMutateConfig
attribute [oasis "pci.common.post_enable_immutability_and_max_size" definition] QueueSlotConfig.sizeValueValid
attribute [oasis "pci.msix.vector_mapping_and_delivery" definition] VIRTIO_MSI_NO_VECTOR

end LeanVirtio.Transport
