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
# OASIS VIRTIO 1.4 §5.3 Console Device Specification

Formalizes the complete transport-independent specification of the VirtIO Console Device
(Device ID 3, §5.3):
- §5.3.1 Device ID (`3`), PCI modern Device ID (`0x1043`) & transitional ID (`0x1003`) (§4.1.2)
- §5.3.2 Virtqueues: single-port (`0=receiveq(0)`, `1=transmitq(0)`) and multiport
  (`2=control receiveq`, `3=control transmitq`, `2*(p+1)=receiveq(p)`, `2*(p+1)+1=transmitq(p)`
  for `p ≥ 1`), total queues `2` (single-port) or `2 * max_nr_ports + 2` (multiport)
- §5.3.3 Feature bits: `VIRTIO_CONSOLE_F_SIZE (0)`, `VIRTIO_CONSOLE_F_MULTIPORT (1)`,
  `VIRTIO_CONSOLE_F_EMERG_WRITE (2)`
- §5.3.4 Device configuration layout: 12-byte `struct virtio_console_config`
  (`le16 cols`, `le16 rows`, `le32 max_nr_ports`, `le32 emerg_wr`) with little-endian encoding/decoding
- §5.3.5 Device Initialization: pre-init `emerg_wr` write semantics (allowed even on an unconfigured
  device without negotiating `VIRTIO_CONSOLE_F_EMERG_WRITE`, transmitting lower byte)
- §5.3.6.1 Driver normative data-plane requirements: MUST NOT place device-readable buffers in a
  `receiveq`; MUST NOT place device-writable buffers in a `transmitq`
- §5.3.6.2 Multiport control protocol: 8-byte `struct virtio_console_control` (`le32 id`,
  `le16 event`, `le16 value`) + optional payloads (`RESIZE` 4-byte `cols`/`rows`, `PORT_NAME`
  non-NUL UTF-8 bytes), all 8 event types (`0..7`), and port lifecycle invariants (`DEVICE_ADD`
  MUST NOT specify an existing port or `≥ max_nr_ports`; `DEVICE_REMOVE` MUST NOT specify an
  uncreated port; `CONSOLE_PORT` requires driver `PORT_OPEN(1)` response)
- Explicit policy parameterization & documentation of OASIS §5.3 ambiguities:
  - `AMB-CON-01`: `VIRTIO_CONSOLE_PORT_ADD` prose typo (`description.tex:134,169`) refers to
    `VIRTIO_CONSOLE_DEVICE_ADD (1)`
  - `AMB-CON-02`: `emerg_wr` pre-init write (§5.3.4, §5.3.5.1) carves out an exception to §3.1.1/§2.5
  - `AMB-CON-03`: device reaction to directional violations on `receiveq`/`transmitq`/`control_*`
    (including zero-length descriptors)
  - `AMB-CON-04`: zero-writable-capacity chains on `receiveq`/`control_rx`
  - `AMB-CON-05`: short control-queue buffers (`control_tx` < 8B or `control_rx` < encoded message)
-/

module

public import LeanVirtio.Spec.Device.Framework
public import LeanVirtio.Spec.Device.Contract
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. §5.3.1–§5.3.4 Static Profile, Device IDs, Feature Bits & Config Constants -/

/-- VirtIO Device ID for the Console Device (§5, §5.3.1). -/
def VIRTIO_DEV_ID_CONSOLE : Nat := 3

/-- Modern (non-transitional) PCI Device ID for the Console Device (`0x1040 + 3 = 0x1043`, §4.1.2). -/
def CONSOLE_PCI_MODERN_DEVICE_ID : Nat :=
  pciModernDeviceId VIRTIO_DEV_ID_CONSOLE

/-- Transitional PCI Device ID for the Console Device (`0x1003`, §4.1.2.1). -/
def CONSOLE_PCI_TRANSITIONAL_DEVICE_ID : Nat := 0x1003

/-- §5.3.3 Feature bit 0: Configuration `cols` and `rows` are valid. -/
def VIRTIO_CONSOLE_F_SIZE : Nat := 0

/-- §5.3.3 Feature bit 1: Device supports multiple ports (`max_nr_ports` and control virtqueues). -/
def VIRTIO_CONSOLE_F_MULTIPORT : Nat := 1

/-- §5.3.3 Feature bit 2: Device supports emergency write (`emerg_wr` config field). -/
def VIRTIO_CONSOLE_F_EMERG_WRITE : Nat := 2

/-- Exact bitmask of all OASIS §5.3.3 Console device-specific feature bits (`0`, `1`, `2`). -/
def consoleDefinedFeaturesMask : Nat :=
  featureBit VIRTIO_CONSOLE_F_SIZE |||
  featureBit VIRTIO_CONSOLE_F_MULTIPORT |||
  featureBit VIRTIO_CONSOLE_F_EMERG_WRITE

/-- Field keys for `struct virtio_console_config` (§5.3.4). -/
inductive ConsoleConfigField where
  | cols
  | rows
  | maxNrPorts
  | emergWr
  deriving DecidableEq

/-- Wire order and types of `struct virtio_console_config` (§5.3.4). -/
def consoleConfigLayout : WireLayout ConsoleConfigField :=
  [.field .cols .le16, .field .rows .le16, .field .maxNrPorts .le32, .field .emergWr .le32]

/-- Size in bytes of `struct virtio_console_config` (§5.3.4). -/
def CONSOLE_CONFIG_SPACE_SIZE : Nat := consoleConfigLayout.size

/-- Minimum regular virtqueue count for a Console Device (`receiveq(0)` + `transmitq(0)`, §5.3.2). -/
def CONSOLE_MIN_QUEUES : Nat := 2

/-- Canonical OASIS VIRTIO 1.4 §5.3 `DeviceProfile`:
    Device ID `3`, minimum `2` queues (`receiveq(0)`, `transmitq(0)`), device-specific features
    `{F_SIZE, F_MULTIPORT, F_EMERG_WRITE}`, and 12-byte configuration space (§5.3.1–§5.3.4). -/
def consoleProfile : DeviceProfile :=
  { deviceId              := VIRTIO_DEV_ID_CONSOLE
    minQueues             := CONSOLE_MIN_QUEUES
    maxQueues             := none
    definedDeviceFeatures := consoleDefinedFeaturesMask
    deviceFeatureDeps     := []
    minConfigSpaceSize    := CONSOLE_CONFIG_SPACE_SIZE
    hasConfigSpace        := true }

/-! ## 2. §5.3.3 Feature-Bit Validation (§2.2, §5.3.3, §6) -/

/-- Exact bitmask of all feature bits permitted for a Console Device on transport `kind` (§2.2, §5.3.3, §6). -/
def consoleAllowedFeaturesMask (kind : TransportKind) (sriovCap : Bool := true) : Nat :=
  consoleDefinedFeaturesMask ||| transportReservedFeaturesMask kind sriovCap

/-- Independent declarative specification of valid device-offered features for an OASIS 1.4
    Console Device on transport `kind` (§2.2.2, §5.3.3, §6.2). -/
structure ConsoleOfferedFeaturesValid
    (kind : TransportKind) (offered : Nat) (sriovCap : Bool := true) : Prop where
  offers_version_1 : hasFeatureBit offered VIRTIO_F_VERSION_1 = true
  console_mask_ok  : (offered &&& consoleAllowedFeaturesMask kind sriovCap) = offered

/-- Executable decision procedure for `ConsoleOfferedFeaturesValid` (§2.2.2, §5.3.3, §6.2). -/
def consoleOfferedFeaturesCheck
    (kind : TransportKind) (offered : Nat) (sriovCap : Bool := true) : Bool :=
  consoleProfile.offeredFeaturesValid kind offered [] sriovCap

/-- Independent declarative specification of valid driver-accepted features for an OASIS 1.4
    Console Device on transport `kind` (§2.2.1, §5.3.3, §6.1). -/
structure ConsoleAcceptedFeaturesValid
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool := true) : Prop where
  accepts_version_1 : hasFeatureBit accepted VIRTIO_F_VERSION_1 = true
  subset_of_offered : (accepted &&& offered) = accepted
  console_mask_ok   : (accepted &&& consoleAllowedFeaturesMask kind sriovCap) = accepted

/-- Executable decision procedure for `ConsoleAcceptedFeaturesValid` (§2.2.1, §5.3.3, §6.1). -/
def consoleAcceptedFeaturesCheck
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool := true) : Bool :=
  consoleProfile.acceptedFeaturesValid kind offered accepted [] sriovCap

/-! ## 3. §5.3.2 Virtqueue Index Mapping & Multiport Queue Count -/

/-- Virtqueue index of `receiveq(port0)` (§5.3.2). -/
def CONSOLE_PORT0_RXQ : Nat := 0

/-- Virtqueue index of `transmitq(port0)` (§5.3.2). -/
def CONSOLE_PORT0_TXQ : Nat := 1

/-- Virtqueue index of `control receiveq` (device → driver, §5.3.2, §5.3.6.2). -/
def CONSOLE_CONTROL_RXQ : Nat := 2

/-- Virtqueue index of `control transmitq` (driver → device, §5.3.2, §5.3.6.2). -/
def CONSOLE_CONTROL_TXQ : Nat := 3

/-- Map port ID `p` to its `receiveq(p)` virtqueue index (§5.3.2):
    `0` for `p = 0`, and `2 * (p + 1)` for `p ≥ 1`. -/
def consoleReceiveqIdx (p : Nat) : Nat :=
  if p == 0 then CONSOLE_PORT0_RXQ else 2 * (p + 1)

/-- Map port ID `p` to its `transmitq(p)` virtqueue index (§5.3.2):
    `1` for `p = 0`, and `2 * (p + 1) + 1` for `p ≥ 1`. -/
def consoleTransmitqIdx (p : Nat) : Nat :=
  if p == 0 then CONSOLE_PORT0_TXQ else 2 * (p + 1) + 1

/-- Exact total virtqueue count for a Console Device (§5.3.2):
    `2` without `VIRTIO_CONSOLE_F_MULTIPORT`, or `2 * (max 1 maxNrPorts) + 2` (`≥ 4`, always
    including `control receiveq (2)` and `control transmitq (3)`) with `VIRTIO_CONSOLE_F_MULTIPORT`. -/
def consoleNumQueues (multiport : Bool) (maxNrPorts : Nat) : Nat :=
  if multiport then 2 * (max 1 maxNrPorts) + 2 else CONSOLE_MIN_QUEUES

/-- Semantic role of a Console virtqueue index (§5.3.2). -/
inductive ConsoleQueueRole where
  | receiveq (portId : Nat)
  | transmitq (portId : Nat)
  | controlRx
  | controlTx
  deriving DecidableEq, Repr, Inhabited

/-- Classify any virtqueue index `qIdx` into its §5.3.2 `ConsoleQueueRole`. -/
def consoleQueueRole (qIdx : Nat) : ConsoleQueueRole :=
  if qIdx == 0 then .receiveq 0
  else if qIdx == 1 then .transmitq 0
  else if qIdx == 2 then .controlRx
  else if qIdx == 3 then .controlTx
  else if qIdx % 2 == 0 then .receiveq (qIdx / 2 - 1)
  else .transmitq (qIdx / 2 - 1)

/-- Inverse mapping from `ConsoleQueueRole` back to its §5.3.2 virtqueue index. -/
def consoleRoleQueueIdx : ConsoleQueueRole → Nat
  | .receiveq p  => consoleReceiveqIdx p
  | .transmitq p => consoleTransmitqIdx p
  | .controlRx   => CONSOLE_CONTROL_RXQ
  | .controlTx   => CONSOLE_CONTROL_TXQ

/-- True iff virtqueue index `qIdx` exists for `(multiport, maxNrPorts)` (§5.3.2). -/
def consoleQueueValid (multiport : Bool) (maxNrPorts qIdx : Nat) : Bool :=
  if multiport then
    decide (0 < maxNrPorts) && decide (qIdx < consoleNumQueues true maxNrPorts)
  else
    decide (qIdx < CONSOLE_MIN_QUEUES)

/-! ## 4. §5.3.4 / §5.3.5 Configuration Space & Emergency Write -/

/-- OASIS §5.3.4 `struct virtio_console_config` (12 bytes, little-endian in modern mode). -/
structure ConsoleConfigSpace where
  cols       : BitVec 16 := 80
  rows       : BitVec 16 := 25
  maxNrPorts : BitVec 32 := 1
  emergWr    : BitVec 32 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Encode `ConsoleConfigSpace` into its exact 12-byte little-endian layout (§5.3.4). -/
def encodeConsoleConfig (c : ConsoleConfigSpace) : List UInt8 :=
  encodeLE16 c.cols ++ encodeLE16 c.rows ++ encodeLE32 c.maxNrPorts ++ encodeLE32 c.emergWr

/-- Decode an exact 12-byte little-endian buffer into `ConsoleConfigSpace` (§5.3.4). -/
def decodeConsoleConfig? : List UInt8 → Option ConsoleConfigSpace
  | [c0, c1, r0, r1, m0, m1, m2, m3, e0, e1, e2, e3] =>
    some
      { cols       := decodeLE16 c0 c1
        rows       := decodeLE16 r0 r1
        maxNrPorts := decodeLE32 m0 m1 m2 m3
        emergWr    := decodeLE32 e0 e1 e2 e3 }
  | _ => none -- §5.3.4: reject any buffer whose length differs from 12 bytes

/-- Lower byte transmitted by a write to `emerg_wr` (§5.3.5.1). -/
def consoleEmergWrByte (val : BitVec 32) : UInt8 :=
  ⟨val.extractLsb' 0 8⟩

/-- `AMB-CON-02` (§5.3.4, §5.3.5.1): `emerg_wr` write is permitted whenever `VIRTIO_CONSOLE_F_EMERG_WRITE`
    is offered by the device, regardless of device initialization status or feature acknowledgement,
    for an aligned full-width write to the `le32 emerg_wr` field. -/
def consoleEmergWriteAllowed (offeredFeatures : Nat) (offset width : Nat) : Bool :=
  let field := consoleConfigLayout.fieldSpan .emergWr (by decide)
  hasFeatureBit offeredFeatures VIRTIO_CONSOLE_F_EMERG_WRITE &&
  offset == field.offset &&
  width == field.width.bytes

/-! ## 5. §5.3.6.2 Multiport Control Protocol Messages & Event Codes -/

/-- Field keys for `struct virtio_console_control` (§5.3.6.2). -/
inductive ConsoleControlField where
  | id
  | event
  | value
  deriving DecidableEq

/-- Wire order and types of `struct virtio_console_control` (§5.3.6.2). -/
def consoleControlLayout : WireLayout ConsoleControlField :=
  [.field .id .le32, .field .event .le16, .field .value .le16]

/-- Size in bytes of `struct virtio_console_control` (§5.3.6.2). -/
def CONSOLE_CONTROL_HEADER_SIZE : Nat := consoleControlLayout.size

/-- Field keys for `struct virtio_console_resize` (§5.3.6.2). -/
inductive ConsoleResizeField where
  | cols
  | rows
  deriving DecidableEq

/-- Wire order and types of `struct virtio_console_resize` (§5.3.6.2). -/
def consoleResizeLayout : WireLayout ConsoleResizeField :=
  [.field .cols .le16, .field .rows .le16]

/-- Size in bytes of `struct virtio_console_resize` payload (§5.3.6.2). -/
def CONSOLE_RESIZE_PAYLOAD_SIZE : Nat := consoleResizeLayout.size

/-- §5.3.6.2 Control event `0`: Driver ready to receive control messages (`value`: 1=ok, 0=fail). -/
def VIRTIO_CONSOLE_DEVICE_READY : BitVec 16 := 0

/-- §5.3.6.2 Control event `1`: Device creates a new port (`id`).
    `AMB-CON-01`: Prose in §5.3.6 (`description.tex:134,169`) contains the typo
    `VIRTIO_CONSOLE_PORT_ADD`, which refers to this event (`1`). -/
def VIRTIO_CONSOLE_DEVICE_ADD : BitVec 16 := 1

/-- §5.3.6.2 Control event `2`: Device removes an existing port (`id`). -/
def VIRTIO_CONSOLE_DEVICE_REMOVE : BitVec 16 := 2

/-- §5.3.6.2 Control event `3`: Driver confirms port `id` is ready (`value`: 1=ok, 0=fail). -/
def VIRTIO_CONSOLE_PORT_READY : BitVec 16 := 3

/-- §5.3.6.2 Control event `4`: Device nominates port `id` as a console port. -/
def VIRTIO_CONSOLE_CONSOLE_PORT : BitVec 16 := 4

/-- §5.3.6.2 Control event `5`: Device notifies console size change (followed by `cols`, `rows`). -/
def VIRTIO_CONSOLE_RESIZE : BitVec 16 := 5

/-- §5.3.6.2 Control event `6`: Bidirectional port open/close (`value`: 0=closed, 1=open). -/
def VIRTIO_CONSOLE_PORT_OPEN : BitVec 16 := 6

/-- §5.3.6.2 Control event `7`: Device assigns UTF-8 name (without NUL) to port `id`. -/
def VIRTIO_CONSOLE_PORT_NAME : BitVec 16 := 7

/-- Typed enumeration of all 8 OASIS §5.3.6.2 control event types (`0..7`). -/
inductive ConsoleControlEvent where
  | deviceReady
  | deviceAdd
  | deviceRemove
  | portReady
  | consolePort
  | resize
  | portOpen
  | portName
  deriving DecidableEq, Repr, Inhabited

/-- Encode a `ConsoleControlEvent` to its §5.3.6.2 `le16` wire code (`0..7`). -/
def ConsoleControlEvent.toBitVec16 : ConsoleControlEvent → BitVec 16
  | .deviceReady  => VIRTIO_CONSOLE_DEVICE_READY
  | .deviceAdd    => VIRTIO_CONSOLE_DEVICE_ADD
  | .deviceRemove => VIRTIO_CONSOLE_DEVICE_REMOVE
  | .portReady    => VIRTIO_CONSOLE_PORT_READY
  | .consolePort  => VIRTIO_CONSOLE_CONSOLE_PORT
  | .resize       => VIRTIO_CONSOLE_RESIZE
  | .portOpen     => VIRTIO_CONSOLE_PORT_OPEN
  | .portName     => VIRTIO_CONSOLE_PORT_NAME

/-- Decode a §5.3.6.2 `le16` wire code into `ConsoleControlEvent` (`none` for `≥ 8`). -/
def ConsoleControlEvent.fromBitVec16? (code : BitVec 16) : Option ConsoleControlEvent :=
  if code == VIRTIO_CONSOLE_DEVICE_READY then some .deviceReady
  else if code == VIRTIO_CONSOLE_DEVICE_ADD then some .deviceAdd
  else if code == VIRTIO_CONSOLE_DEVICE_REMOVE then some .deviceRemove
  else if code == VIRTIO_CONSOLE_PORT_READY then some .portReady
  else if code == VIRTIO_CONSOLE_CONSOLE_PORT then some .consolePort
  else if code == VIRTIO_CONSOLE_RESIZE then some .resize
  else if code == VIRTIO_CONSOLE_PORT_OPEN then some .portOpen
  else if code == VIRTIO_CONSOLE_PORT_NAME then some .portName
  else none

/-- True iff `ev` is permitted in the driver → device direction (`control transmitq`, §5.3.6.2). -/
def ConsoleControlEvent.isDriverToDevice : ConsoleControlEvent → Bool
  | .deviceReady | .portReady | .portOpen => true
  | .deviceAdd | .deviceRemove | .consolePort | .resize | .portName => false

/-- True iff `ev` is permitted in the device → driver direction (`control receiveq`, §5.3.6.2). -/
def ConsoleControlEvent.isDeviceToDriver : ConsoleControlEvent → Bool
  | .deviceAdd | .deviceRemove | .consolePort | .resize | .portOpen | .portName => true
  | .deviceReady | .portReady => false

/-- OASIS §5.3.6.2 `struct virtio_console_control` (8 bytes, little-endian). -/
structure ConsoleControlHeader where
  id    : BitVec 32
  event : BitVec 16
  value : BitVec 16
  deriving DecidableEq, Repr, Inhabited

/-- Encode `ConsoleControlHeader` into 8 little-endian bytes (§5.3.6.2). -/
def encodeConsoleControlHeader (h : ConsoleControlHeader) : List UInt8 :=
  encodeLE32 h.id ++ encodeLE16 h.event ++ encodeLE16 h.value

/-- Decode an exact 8-byte little-endian buffer into `ConsoleControlHeader` (§5.3.6.2). -/
def decodeConsoleControlHeader? : List UInt8 → Option ConsoleControlHeader
  | [i0, i1, i2, i3, e0, e1, v0, v1] =>
    some
      { id    := decodeLE32 i0 i1 i2 i3
        event := decodeLE16 e0 e1
        value := decodeLE16 v0 v1 }
  | _ => none -- §5.3.6.2: reject any header slice not equal to 8 bytes

/-- Typed OASIS §5.3.6.2 control message including optional `RESIZE` or `PORT_NAME` payload. -/
inductive ConsoleControlMsg where
  | deviceReady (ok : Bool)
  | deviceAdd (portId : BitVec 32)
  | deviceRemove (portId : BitVec 32)
  | portReady (portId : BitVec 32) (ok : Bool)
  | consolePort (portId : BitVec 32) (isConsole : Bool)
  | resize (portId : BitVec 32) (cols rows : BitVec 16)
  | portOpen (portId : BitVec 32) (isOpen : Bool)
  | portName (portId : BitVec 32) (nameBytes : List UInt8)
  deriving DecidableEq, Repr, Inhabited

/-- Driver observations relevant to §5.3.6.2. Enqueuing a message is not receipt, and a
    device-originated `PORT_OPEN` is not a driver response. -/
inductive ConsolePortEvent where
  | receivedConsolePort (pid : BitVec 32)
  | sentPortOpen (pid : BitVec 32) (opened : Bool)
  deriving DecidableEq, Repr

/-- On a complete multiport trace, each `CONSOLE_PORT` receipt must be followed by a
    driver `PORT_OPEN` with the same port ID and value 1 (§5.3.6.2). -/
def ConsolePortOpenResponse (driverFeatures : Nat) (trace : List ConsolePortEvent) : Prop :=
  hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT = true →
  ∀ before pid after, trace = before ++ .receivedConsolePort pid :: after →
    ConsolePortEvent.sentPortOpen pid true ∈ after

/-- Receipts without a matching response in the observed suffix (§5.3.6.2).
    On an incomplete trace these are unanswered so far, not necessarily violations. -/
def consoleUnansweredPorts (trace : List ConsolePortEvent) : List (BitVec 32) :=
  match trace with
  | [] => []
  | .sentPortOpen _ _ :: rest => consoleUnansweredPorts rest -- §5.3.6.2: only receipts require a reply
  | .receivedConsolePort pid :: rest =>
    let unanswered := consoleUnansweredPorts rest
    if .sentPortOpen pid true ∈ rest then unanswered else pid :: unanswered

/-! ### Mandatory multiport driver behavior (§5.3.6.2.2) -/

namespace ConsoleMultiportDriver

/-- Initialization returns driver state and messages sent after feature negotiation.
    Both success and failure are valid `DEVICE_READY` values (§5.3.6.2). -/
abbrev Init (State : Type) := (driverFeatures : Nat) → State × List ConsoleControlMsg

/-- Each round delivers a `CONSOLE_PORT` ID or gives the driver a turn without a receipt.
    The driver then sends zero or more messages. Unrelated inputs are outside this scope. -/
abbrev Step (State : Type) := (state : State) → (receipt : Option (BitVec 32)) →
  State × List ConsoleControlMsg

abbrev Inputs := Nat → Option (BitVec 32)

/-- State and transmissions at round `i`, running from initialization on the same input stream. -/
def run {State : Type} (step : Step State) (initial : State) (inputs : Inputs) (i : Nat) :
    State × List ConsoleControlMsg :=
  match i with
  | 0 => step initial (inputs 0)
  | j + 1 =>
    let (state, _) := run step initial inputs j
    step state (inputs (j + 1))

/-- Project the driver's `PORT_OPEN` transmissions over a finite response window.
    Other receipts still drive the machine and each has its own response window. -/
def replies {State : Type} (step : Step State) (initial : State) (inputs : Inputs)
    (start count : Nat) : List ConsolePortEvent :=
  (List.range count).flatMap fun offset =>
    let (_, msgs) := run step initial inputs (start + offset)
    msgs.filterMap fun msg =>
      match msg with
      | .portOpen pid opened => some (.sentPortOpen pid opened)
      | _ => none -- §5.3.6.2.2: no other message can answer a console nomination

/-- A driver that negotiates MULTIPORT must send `DEVICE_READY` at initialization (§5.3.6.2.2). -/
def SendsDeviceReady {State : Type} (driverFeatures : Nat) (init : Init State) : Prop :=
  hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT = true →
    ∃ ok, ConsoleControlMsg.deviceReady ok ∈ (init driverFeatures).2

/-- A driver that negotiates MULTIPORT must answer every `CONSOLE_PORT` receipt with
    `PORT_OPEN(1)` for the same port. The response window starts at the receipt round and
    has no fixed deadline (§5.3.6.2.2). -/
def OpensConsolePortOnReceipt {State : Type} (driverFeatures : Nat) (init : Init State)
    (step : Step State) : Prop :=
  hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT = true →
    ∀ (inputs : Inputs) (i : Nat) (pid : BitVec 32), inputs i = some pid →
      ∃ count, ConsolePortOpenResponse driverFeatures
        (.receivedConsolePort pid :: replies step (init driverFeatures).1 inputs i count)

/-- The mandatory driver messages for MULTIPORT (§5.3.6.2.2). -/
def MustConformance {State : Type} (driverFeatures : Nat) (init : Init State) (step : Step State) : Prop :=
  SendsDeviceReady driverFeatures init ∧ OpensConsolePortOnReceipt driverFeatures init step

end ConsoleMultiportDriver

/-- Encode a `ConsoleControlMsg` to its §5.3.6.2 wire byte sequence. -/
def encodeConsoleControlMsg : ConsoleControlMsg → List UInt8
  | .deviceReady ok =>
    encodeConsoleControlHeader { id := 0, event := VIRTIO_CONSOLE_DEVICE_READY, value := if ok then 1 else 0 }
  | .deviceAdd pid =>
    encodeConsoleControlHeader { id := pid, event := VIRTIO_CONSOLE_DEVICE_ADD, value := 0 }
  | .deviceRemove pid =>
    encodeConsoleControlHeader { id := pid, event := VIRTIO_CONSOLE_DEVICE_REMOVE, value := 0 }
  | .portReady pid ok =>
    encodeConsoleControlHeader { id := pid, event := VIRTIO_CONSOLE_PORT_READY, value := if ok then 1 else 0 }
  | .consolePort pid isCon =>
    encodeConsoleControlHeader { id := pid, event := VIRTIO_CONSOLE_CONSOLE_PORT, value := if isCon then 1 else 0 }
  | .resize pid cols rows =>
    encodeConsoleControlHeader { id := pid, event := VIRTIO_CONSOLE_RESIZE, value := 0 } ++
    encodeLE16 cols ++ encodeLE16 rows
  | .portOpen pid isOpen =>
    encodeConsoleControlHeader { id := pid, event := VIRTIO_CONSOLE_PORT_OPEN, value := if isOpen then 1 else 0 }
  | .portName pid nameBytes =>
    encodeConsoleControlHeader { id := pid, event := VIRTIO_CONSOLE_PORT_NAME, value := 0 } ++ nameBytes

/-- Decode a §5.3.6.2 wire byte sequence into a typed `ConsoleControlMsg`, rejecting:
    - buffers shorter than 8 bytes,
    - unknown event codes (`≥ 8`),
    - invalid boolean `value` fields (`> 1`) for `DEVICE_READY`/`PORT_READY`/`CONSOLE_PORT`/`PORT_OPEN`,
    - malformed payload lengths (`RESIZE` requires exact 4 trailing bytes; non-payload events require 0),
    - `PORT_NAME` containing a NUL (`0x00`) byte (§5.3.6.2 "without a NUL terminator"). -/
def decodeConsoleControlMsg? (bs : List UInt8) : Option ConsoleControlMsg :=
  if bs.length < CONSOLE_CONTROL_HEADER_SIZE then
    none
  else
    let hdrBytes := bs.take CONSOLE_CONTROL_HEADER_SIZE
    let tail := bs.drop CONSOLE_CONTROL_HEADER_SIZE
    match decodeConsoleControlHeader? hdrBytes with
    | none => none -- §5.3.6.2: unreachable because bs.length ≥ 8
    | some hdr =>
      match ConsoleControlEvent.fromBitVec16? hdr.event with
      | none => none
      | some .deviceReady =>
        if tail.isEmpty && (hdr.value == 0 || hdr.value == 1) then
          some (.deviceReady (hdr.value == 1))
        else none
      | some .deviceAdd =>
        if tail.isEmpty then some (.deviceAdd hdr.id) else none
      | some .deviceRemove =>
        if tail.isEmpty then some (.deviceRemove hdr.id) else none
      | some .portReady =>
        if tail.isEmpty && (hdr.value == 0 || hdr.value == 1) then
          some (.portReady hdr.id (hdr.value == 1))
        else none
      | some .consolePort =>
        if tail.isEmpty && (hdr.value == 0 || hdr.value == 1) then
          some (.consolePort hdr.id (hdr.value == 1))
        else none
      | some .resize =>
        match tail with
        | [c0, c1, r0, r1] => some (.resize hdr.id (decodeLE16 c0 c1) (decodeLE16 r0 r1))
        | _ => none -- §5.3.6.2: RESIZE requires exact 4-byte virtio_console_resize payload
      | some .portOpen =>
        if tail.isEmpty && (hdr.value == 0 || hdr.value == 1) then
          some (.portOpen hdr.id (hdr.value == 1))
        else none
      | some .portName =>
        if tail.any (fun b => b == 0) then none else some (.portName hdr.id tail)

/-! ## 6. §5.3.6 Policy, State, Port Lifecycle Invariants & Data/Control Checks -/

/-- Policy governing device reaction to directional violations on Console virtqueues (`AMB-CON-03`, §5.3.6.1). -/
inductive ConsoleDirViolationPolicy where
  /-- Strict: signal `DEVICE_NEEDS_RESET` (§2.1.2) without writing guest RAM. -/
  | rejectFault
  /-- Defensive: complete the chain back to the Used Ring with `used.len = 0` without writing RAM. -/
  | completeZero
  deriving DecidableEq, Repr, Inhabited

/-- Parameterized policy capturing OASIS §5.3 implementation degrees of freedom (`AMB-CON-03`, `AMB-CON-04`). -/
structure ConsolePolicy where
  dirViolationPolicy    : ConsoleDirViolationPolicy := .rejectFault
  /-- `AMB-CON-03`: whether a zero-length descriptor in the forbidden direction counts as a violation. -/
  zeroLenDirIsViolation : Bool := true
  /-- `AMB-CON-04`: whether a zero-writable-capacity `receiveq`/`control_rx` chain faults. -/
  rejectZeroWritableCap : Bool := true
  deriving DecidableEq, Repr, Inhabited

namespace ConsolePolicy

/-- Strict OASIS §5.3 conformance policy. -/
def oasisStrict : ConsolePolicy := {}

end ConsolePolicy

/-- Per-port dynamic state for OASIS §5.3 Console Device. -/
structure ConsolePortState where
  portId      : Nat
  driverReady : Bool := false
  isConsole   : Bool := false
  hostOpen    : Bool := false
  guestOpen   : Bool := false
  cols        : BitVec 16 := 80
  rows        : BitVec 16 := 25
  name        : List UInt8 := []
  rxPending   : List UInt8 := []
  txLog       : List UInt8 := []
  deriving DecidableEq, Repr, Inhabited

/-- Static configuration for a Console Device instance (§5.3). -/
structure ConsoleConfig where
  multiport      : Bool := false
  maxNrPorts     : Nat := 1
  initialCols    : BitVec 16 := 80
  initialRows    : BitVec 16 := 25
  initialRxPort0 : List UInt8 := []
  policy         : ConsolePolicy := ConsolePolicy.oasisStrict
  deriving DecidableEq, Repr, Inhabited

/-- Independent declarative well-formedness predicate for `ConsoleConfig` (§5.3.2, §5.3.4):
    a console device MUST expose at least 1 port (`1 ≤ maxNrPorts`) and `maxNrPorts` MUST fit in
    `le32 max_nr_ports` (`maxNrPorts < 2^32`, preventing silent `BitVec.ofNat 32` wrap). -/
def ConsoleConfigValid (cfg : ConsoleConfig) : Prop :=
  0 < cfg.maxNrPorts ∧ cfg.maxNrPorts < U32_MOD

/-- Executable well-formedness check for `ConsoleConfig` (§5.3.2, §5.3.4). -/
def consoleConfigValid (cfg : ConsoleConfig) : Bool :=
  decide (0 < cfg.maxNrPorts) && decide (cfg.maxNrPorts < U32_MOD)

/-- Dynamic session state of a VirtIO 1.4 §5.3 Console Device. -/
structure ConsoleState where
  multiport              : Bool := false
  maxNrPorts             : Nat := 1
  cols                   : BitVec 16 := 80
  rows                   : BitVec 16 := 25
  emergLog               : List UInt8 := []
  driverDeviceReady      : Bool := false
  ports                  : List ConsolePortState := []
  pendingControlRx       : List (List UInt8) := []
  rxBytesServed          : Nat := 0
  txBytesConsumed        : Nat := 0
  requestsServed         : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Clean post-reset Console Device state (§2.4, §5.3.5):
    in single-port mode, port `0` is pre-created and open; in multiport mode, ports start empty
    until announced via `VIRTIO_CONSOLE_DEVICE_ADD` (§5.3.6.2). -/
def initConsoleState (cfg : ConsoleConfig) : ConsoleState :=
  let initPorts :=
    if cfg.multiport then []
    else
      [{ portId := 0
         driverReady := true
         isConsole := true
         hostOpen := true
         guestOpen := true
         cols := cfg.initialCols
         rows := cfg.initialRows
         rxPending := cfg.initialRxPort0 }]
  { multiport  := cfg.multiport
    maxNrPorts := max 1 cfg.maxNrPorts
    cols       := cfg.initialCols
    rows       := cfg.initialRows
    ports      := initPorts }

/-- Full device reset transition for `ConsoleState` (`Status = 0`, §2.4). -/
def resetConsoleState (cfg : ConsoleConfig) (_st : ConsoleState) : ConsoleState :=
  initConsoleState cfg

/-- Commit negotiated feature bits at `FEATURES_OK` (§5.3.3, §5.3.5):
    multiport mode is active iff BOTH the device config supports multiport (`cfg.multiport`)
    AND the driver negotiated `VIRTIO_CONSOLE_F_MULTIPORT`. When a single-port driver connects
    to a multiport-capable device without negotiating `VIRTIO_CONSOLE_F_MULTIPORT`, the device
    falls back cleanly to single-port mode (pre-creating open port `0` and rejecting queues `≥ 2`),
    preserving any pre-init `emergLog` bytes written before `FEATURES_OK` (§5.3.5.1). -/
def configureConsoleFeatures (cfg : ConsoleConfig) (driverFeatures : Nat) (st : ConsoleState) :
    ConsoleState :=
  let mpActive := cfg.multiport && hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT
  let base := initConsoleState { cfg with multiport := mpActive }
  { base with emergLog := st.emergLog }

/-- Look up port `portId` in `ports`. -/
def lookupConsolePort (ports : List ConsolePortState) (portId : Nat) : Option ConsolePortState :=
  ports.find? (fun p => p.portId == portId)

/-- True iff port `portId` currently exists in `ports`. -/
def consolePortExists (ports : List ConsolePortState) (portId : Nat) : Bool :=
  ports.any (fun p => p.portId == portId)

/-- True iff port `portId` exists and the driver has completed `VIRTIO_CONSOLE_PORT_READY(1)` (§5.3.5, §5.3.6.2). -/
def consolePortDriverReady (ports : List ConsolePortState) (portId : Nat) : Bool :=
  match lookupConsolePort ports portId with
  | some p => p.driverReady
  | none   => false

/-- True iff port `portId` exists, is driver-ready, and is marked as a console port (§5.3.6.2). -/
def consolePortIsReadyConsole (ports : List ConsolePortState) (portId : Nat) : Bool :=
  match lookupConsolePort ports portId with
  | some p => p.driverReady && p.isConsole
  | none   => false

/-- Update an existing port `p.portId` in `ports` (preserving order and uniqueness). -/
def updateConsolePort (ports : List ConsolePortState) (p : ConsolePortState) : List ConsolePortState :=
  ports.map (fun cur => if cur.portId == p.portId then p else cur)

/-- Remove port `portId` from `ports`. -/
def removeConsolePort (ports : List ConsolePortState) (portId : Nat) : List ConsolePortState :=
  ports.filter (fun cur => cur.portId != portId)

/-- Port lifecycle invariant (§5.3.6.2.1):
    every active port has `portId < st.maxNrPorts`, and port IDs are strictly unique (`Nodup`). -/
structure ConsolePortLifecycleInv (st : ConsoleState) : Prop where
  ports_in_bounds : ∀ p ∈ st.ports, p.portId < st.maxNrPorts
  ports_unique    : (st.ports.map ConsolePortState.portId).Nodup

/-! ## 7. Independent Declarative & Executable §5.3.6 Data-Plane & Control Validators -/

/-- Independent declarative specification of a conformant §5.3.6.1 driver `receiveq` request:
    1. MUST NOT place device-readable buffers in `receiveq`
    2. Positive device-writable capacity (`AMB-CON-04`). -/
structure ConsoleReceiveqRequestValid
    (pol : ConsolePolicy) (readable writable : List GuestRange) : Prop where
  no_readable :
    if pol.zeroLenDirIsViolation = true then readable = []
    else totalRangeBytes readable = 0
  has_writable_cap : 0 < totalRangeBytes writable

/-- Executable decision procedure for `ConsoleReceiveqRequestValid` (§5.3.6.1). -/
def consoleReceiveqRequestCheck
    (pol : ConsolePolicy) (readable writable : List GuestRange) : Bool :=
  (if pol.zeroLenDirIsViolation then readable.isEmpty else totalRangeBytes readable == 0) &&
  decide (0 < totalRangeBytes writable)

/-- Independent declarative specification of a conformant §5.3.6.1 driver `transmitq` request:
    MUST NOT place device-writable buffers in `transmitq`. -/
structure ConsoleTransmitqRequestValid
    (pol : ConsolePolicy) (readable writable : List GuestRange) : Prop where
  no_writable :
    if pol.zeroLenDirIsViolation = true then writable = []
    else totalRangeBytes writable = 0

/-- Executable decision procedure for `ConsoleTransmitqRequestValid` (§5.3.6.1). -/
def consoleTransmitqRequestCheck
    (pol : ConsolePolicy) (_readable writable : List GuestRange) : Bool :=
  if pol.zeroLenDirIsViolation then writable.isEmpty else totalRangeBytes writable == 0

/-- Independent declarative specification of a conformant §5.3.6 `receiveq` device response
    (composed with §2.7.8.2 and §2.8.4). -/
structure ConsoleReceiveqResponseValid
    (writable : List GuestRange) (payload : List UInt8) (reportedUsedLen : Nat) : Prop where
  within_writable : payload.length ≤ totalRangeBytes writable
  fits_u32        : payload.length < U32_MOD
  exact_used_len  : reportedUsedLen = payload.length

/-- Executable decision procedure for `ConsoleReceiveqResponseValid` (§5.3.6, §2.7.8.2). -/
def consoleReceiveqResponseCheck
    (writable : List GuestRange) (payloadLen reportedUsedLen : Nat) : Bool :=
  decide (payloadLen ≤ totalRangeBytes writable) &&
  decide (payloadLen < U32_MOD) &&
  decide (reportedUsedLen = payloadLen)

/-- Independent declarative specification of a valid device-to-driver control message emission
    against `st` (§5.3.5, §5.3.6.2, §5.3.6.2.1, `AMB-CON-06`):
    - Multiport control queue MUST be active (`st.multiport = true`) and the driver MUST have
      signaled `VIRTIO_CONSOLE_DEVICE_READY(1)` (`st.driverDeviceReady = true`) before the device
      emits port creation or per-port control messages (§5.3.5 item 3).
    - `DEVICE_ADD(id)`: `id < st.maxNrPorts` and port `id` does NOT exist
    - `DEVICE_REMOVE(id)`: port `id` MUST already exist
    - `CONSOLE_PORT(id)` / `PORT_OPEN(id)`: port `id` MUST exist AND `p.driverReady = true`
      (driver sent `VIRTIO_CONSOLE_PORT_READY(id, 1)`, §5.3.5 item 3)
    - `RESIZE(id)`: port `id` MUST exist, `p.driverReady = true`, AND `p.isConsole = true` (§5.3.6.2)
    - `PORT_NAME(id, name)`: port `id` MUST exist, `p.driverReady = true`, and `name` MUST NOT
      contain NUL (`0x00`) (§5.3.5 item 3, §5.3.6.2)
    - Driver-only events (`DEVICE_READY`, `PORT_READY`) are forbidden from the device. -/
def ConsoleDeviceControlEmitValid (st : ConsoleState) : ConsoleControlMsg → Prop
  | .deviceAdd pid =>
    st.multiport = true ∧ st.driverDeviceReady = true ∧
    pid.toNat < st.maxNrPorts ∧ consolePortExists st.ports pid.toNat = false
  | .deviceRemove pid =>
    st.multiport = true ∧ st.driverDeviceReady = true ∧
    consolePortExists st.ports pid.toNat = true
  | .consolePort pid _ => -- §5.3.5/§5.3.6.2: boolean console flag is unrestricted once port is driver-ready
    st.multiport = true ∧ st.driverDeviceReady = true ∧
    ∃ p, lookupConsolePort st.ports pid.toNat = some p ∧ p.driverReady = true
  | .resize pid _ _ => -- §5.3.6.2: any le16 cols/rows dimensions are valid once ready console port exists
    st.multiport = true ∧ st.driverDeviceReady = true ∧
    ∃ p, lookupConsolePort st.ports pid.toNat = some p ∧ p.driverReady = true ∧ p.isConsole = true
  | .portOpen pid _ => -- §5.3.5/§5.3.6.2: boolean open/close state is unrestricted once port is driver-ready
    st.multiport = true ∧ st.driverDeviceReady = true ∧
    ∃ p, lookupConsolePort st.ports pid.toNat = some p ∧ p.driverReady = true
  | .portName pid nameBytes =>
    st.multiport = true ∧ st.driverDeviceReady = true ∧
    (∃ p, lookupConsolePort st.ports pid.toNat = some p ∧ p.driverReady = true) ∧
    (∀ b ∈ nameBytes, b ≠ 0)
  | .deviceReady _ | .portReady _ _ => False -- §5.3.6.2: driver-to-device only events forbidden from device

/-- Executable decision procedure for `ConsoleDeviceControlEmitValid` (§5.3.5, §5.3.6.2.1). -/
def consoleDeviceControlEmitCheck (st : ConsoleState) : ConsoleControlMsg → Bool
  | .deviceAdd pid =>
    st.multiport && st.driverDeviceReady &&
    decide (pid.toNat < st.maxNrPorts) && !consolePortExists st.ports pid.toNat
  | .deviceRemove pid =>
    st.multiport && st.driverDeviceReady && consolePortExists st.ports pid.toNat
  | .consolePort pid _ => -- §5.3.5/§5.3.6.2: boolean console flag is unrestricted once port is driver-ready
    st.multiport && st.driverDeviceReady && consolePortDriverReady st.ports pid.toNat
  | .resize pid _ _ => -- §5.3.6.2: any le16 cols/rows dimensions are valid once ready console port exists
    st.multiport && st.driverDeviceReady && consolePortIsReadyConsole st.ports pid.toNat
  | .portOpen pid _ => -- §5.3.5/§5.3.6.2: boolean open/close state is unrestricted once port is driver-ready
    st.multiport && st.driverDeviceReady && consolePortDriverReady st.ports pid.toNat
  | .portName pid nameBytes =>
    st.multiport && st.driverDeviceReady &&
    consolePortDriverReady st.ports pid.toNat && !(nameBytes.any (fun b => b == 0))
  | .deviceReady _ | .portReady _ _ => false -- §5.3.6.2: driver-to-device only events forbidden from device

/-- Apply a validated device-side control event to `ConsoleState`, enqueueing its wire bytes onto
    `pendingControlRx` and updating port lifecycle state (§5.3.6.2.1, §5.3.6.2.2).
    Returns `none` iff `consoleDeviceControlEmitCheck st msg = false`. -/
def emitConsoleDeviceControl (st : ConsoleState) (msg : ConsoleControlMsg) : Option ConsoleState :=
  if !consoleDeviceControlEmitCheck st msg then
    none
  else
    let encoded := encodeConsoleControlMsg msg
    let q' := st.pendingControlRx ++ [encoded]
    match msg with
    | .deviceAdd pid =>
      let newPort : ConsolePortState := { portId := pid.toNat }
      some { st with ports := st.ports ++ [newPort], pendingControlRx := q' }
    | .deviceRemove pid =>
      some { st with ports := removeConsolePort st.ports pid.toNat, pendingControlRx := q' }
    | .consolePort pid isCon =>
      let ports' :=
        match lookupConsolePort st.ports pid.toNat with
        | some p => updateConsolePort st.ports { p with isConsole := isCon }
        | none   => st.ports -- §5.3.6.2: unreachable after consoleDeviceControlEmitCheck
      some { st with ports := ports', pendingControlRx := q' }
    | .resize pid cols rows =>
      let ports' :=
        match lookupConsolePort st.ports pid.toNat with
        | some p => updateConsolePort st.ports { p with cols := cols, rows := rows }
        | none   => st.ports -- §5.3.6.2: unreachable after consoleDeviceControlEmitCheck
      let cols' := if pid.toNat == 0 then cols else st.cols
      let rows' := if pid.toNat == 0 then rows else st.rows
      some { st with ports := ports', cols := cols', rows := rows', pendingControlRx := q' }
    | .portOpen pid isOpen =>
      let ports' :=
        match lookupConsolePort st.ports pid.toNat with
        | some p => updateConsolePort st.ports { p with hostOpen := isOpen }
        | none   => st.ports -- §5.3.6.2: unreachable after consoleDeviceControlEmitCheck
      some { st with ports := ports', pendingControlRx := q' }
    | .portName pid nameBytes =>
      let ports' :=
        match lookupConsolePort st.ports pid.toNat with
        | some p => updateConsolePort st.ports { p with name := nameBytes }
        | none   => st.ports -- §5.3.6.2: unreachable after consoleDeviceControlEmitCheck
      some { st with ports := ports', pendingControlRx := q' }
    | .deviceReady _ | .portReady _ _ => none -- §5.3.6.2: unreachable after consoleDeviceControlEmitCheck

/-- Apply a driver-to-device control message received on `control transmitq` (§5.3.5, §5.3.6.2, §5.3.6.2.2).
    Returns `none` when multiport is disabled, for device-only events, for `PORT_READY` / `PORT_OPEN`
    before `DEVICE_READY(1)`, for unknown port IDs, or for `PORT_OPEN` before `PORT_READY(1)`. -/
def applyConsoleDriverControl (st : ConsoleState) : ConsoleControlMsg → Option ConsoleState
  | .deviceReady ok =>
    if !st.multiport then none
    else some { st with driverDeviceReady := ok }
  | .portReady pid ok =>
    if !st.multiport || !st.driverDeviceReady then none
    else
      match lookupConsolePort st.ports pid.toNat with
      | none => none
      | some p =>
        some { st with ports := updateConsolePort st.ports { p with driverReady := ok } }
  | .portOpen pid isOpen =>
    if !st.multiport || !st.driverDeviceReady then none
    else
      match lookupConsolePort st.ports pid.toNat with
      | none => none
      | some p =>
        if !p.driverReady then none
        else
          some { st with ports := updateConsolePort st.ports { p with guestOpen := isOpen } }
  | .deviceAdd _ | .deviceRemove _ | .consolePort _ _ | .resize _ _ _ | .portName _ _ => -- §5.3.6.2: device-to-driver only events forbidden from driver
    none

/-- Record an emergency-write character into `st.emergLog` (§5.3.4, §5.3.5.1). -/
def applyConsoleEmergWrite (st : ConsoleState) (val : BitVec 32) : ConsoleState :=
  { st with emergLog := st.emergLog ++ [consoleEmergWrByte val] }

/-- Push host-to-guest input bytes into an existing port `portId`'s pending receive buffer (§5.3.6).
    Returns `none` iff port `portId` does not exist in `st.ports`. -/
def enqueueConsoleRxBytes? (st : ConsoleState) (portId : Nat) (bs : List UInt8) : Option ConsoleState :=
  match lookupConsolePort st.ports portId with
  | none => none
  | some p =>
    some { st with ports := updateConsolePort st.ports { p with rxPending := p.rxPending ++ bs } }

/-- Push host-to-guest input bytes into port `portId`'s pending receive buffer (§5.3.6),
    leaving `st` unchanged if `portId` does not exist. -/
def enqueueConsoleRxBytes (st : ConsoleState) (portId : Nat) (bs : List UInt8) : ConsoleState :=
  (enqueueConsoleRxBytes? st portId bs).getD st

/-- Resize port `0` in single-port mode (`!st.multiport`, `VIRTIO_CONSOLE_F_SIZE`, §5.3.4, §5.3.6):
    updates `st.cols`, `st.rows`, and port `0`'s cached dimensions. Returns `none` when multiport
    is active or port `0` is absent. -/
def resizeConsoleSinglePort (st : ConsoleState) (cols rows : BitVec 16) : Option ConsoleState :=
  if st.multiport then
    none
  else
    match lookupConsolePort st.ports 0 with
    | none => none
    | some p =>
      some
        { st with
          cols  := cols
          rows  := rows
          ports := updateConsolePort st.ports { p with cols := cols, rows := rows } }

/-! ## 8. Executable §5.3 Console `DeviceProtocol` Implementation -/

/-- Pure logical §5.3 Console chain handler for `DeviceEvent.chain`
    across `receiveq(p)`, `transmitq(p)`, `control receiveq (2)`, and `control transmitq (3)`. -/
def handleConsoleChain
    (cfg : ConsoleConfig)
    (st : ConsoleState)
    (qIdx : Nat)
    (reqBytes : List UInt8)
    (hasReadableDesc : Bool)
    (hasWritableDesc : Bool)
    (writableCap : Nat) : DeviceChainResult ConsoleState :=
  if !consoleQueueValid st.multiport st.maxNrPorts qIdx then
    .fault st (.unexpectedQueue qIdx)
  else
    let writableBad :=
      if cfg.policy.zeroLenDirIsViolation then hasWritableDesc else writableCap > 0
    match consoleQueueRole qIdx with
    | .receiveq portId =>
      let readableBad :=
        if cfg.policy.zeroLenDirIsViolation then hasReadableDesc else !reqBytes.isEmpty
      if readableBad then
        match cfg.policy.dirViolationPolicy with
        | .rejectFault  => .fault st (.forbiddenReadableBuffers reqBytes.length)
        | .completeZero => .complete { st with requestsServed := st.requestsServed + 1 } []
      else if writableCap == 0 && cfg.policy.rejectZeroWritableCap then
        .fault st .zeroWritableCapacity
      else
        match lookupConsolePort st.ports portId with
        | none => .complete { st with requestsServed := st.requestsServed + 1 } []
        | some p =>
          if !(p.driverReady && p.hostOpen) then
            .complete { st with requestsServed := st.requestsServed + 1 } []
          else
            let maxN := min writableCap (U32_MOD - 1)
            let chunk := p.rxPending.take maxN
            let rest := p.rxPending.drop maxN
            let st' :=
              { st with
                ports          := updateConsolePort st.ports { p with rxPending := rest }
                rxBytesServed  := st.rxBytesServed + chunk.length
                requestsServed := st.requestsServed + 1 }
            .complete st' chunk
    | .transmitq portId =>
      if writableBad then
        match cfg.policy.dirViolationPolicy with
        | .rejectFault  => .fault st (.forbiddenWritableBuffers writableCap)
        | .completeZero => .complete { st with requestsServed := st.requestsServed + 1 } []
      else
        match lookupConsolePort st.ports portId with
        | none => .complete { st with requestsServed := st.requestsServed + 1 } []
        | some p =>
          if !(p.driverReady && p.guestOpen) then
            .complete { st with requestsServed := st.requestsServed + 1 } []
          else
            let st' :=
              { st with
                ports           := updateConsolePort st.ports { p with txLog := p.txLog ++ reqBytes }
                txBytesConsumed := st.txBytesConsumed + reqBytes.length
                requestsServed  := st.requestsServed + 1 }
            .complete st' []
    | .controlRx =>
      let readableBad :=
        if cfg.policy.zeroLenDirIsViolation then hasReadableDesc else !reqBytes.isEmpty
      if readableBad then
        match cfg.policy.dirViolationPolicy with
        | .rejectFault  => .fault st (.forbiddenReadableBuffers reqBytes.length)
        | .completeZero => .complete { st with requestsServed := st.requestsServed + 1 } []
      else if writableCap == 0 && cfg.policy.rejectZeroWritableCap then
        .fault st .zeroWritableCapacity
      else
        match st.pendingControlRx with
        | [] => .complete { st with requestsServed := st.requestsServed + 1 } []
        | msgBytes :: rest =>
          if msgBytes.length > writableCap then
            -- `AMB-CON-05`: control_rx buffer shorter than pending control message; fault without dropping
            .fault st (.invalidControlMessage 1)
          else if msgBytes.length ≥ U32_MOD then
            .fault st (.responseLengthOverflow32 msgBytes.length)
          else
            let st' :=
              { st with
                pendingControlRx := rest
                rxBytesServed    := st.rxBytesServed + msgBytes.length
                requestsServed   := st.requestsServed + 1 }
            .complete st' msgBytes
    | .controlTx =>
      if writableBad then
        match cfg.policy.dirViolationPolicy with
        | .rejectFault  => .fault st (.forbiddenWritableBuffers writableCap)
        | .completeZero => .complete { st with requestsServed := st.requestsServed + 1 } []
      else
        match decodeConsoleControlMsg? reqBytes with
        | none => .fault st (.invalidControlMessage 2)
        | some msg =>
          match applyConsoleDriverControl st msg with
          | none => .fault st (.invalidControlMessage 3)
          | some st1 =>
            let st' :=
              { st1 with
                txBytesConsumed := st1.txBytesConsumed + reqBytes.length
                requestsServed  := st1.requestsServed + 1 }
            .complete st' []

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

/-- §5.3.4 / §5.3.5.1 Console config-space write hook for PCI and MMIO:
    - Offset `8` (`emerg_wr`, width `4`) is allowed even before `FEATURES_OK`/`DRIVER_OK`
      whenever `VIRTIO_CONSOLE_F_EMERG_WRITE` is offered (and not `SUSPEND`), logging the lower
      byte into `st.emergLog` without mutating `configSpace` or guest `ByteMem`.
    - Read-only fields `cols` (`0..1`), `rows` (`2..3`), and `max_nr_ports` (`4..7`) are
      protected against driver writes (`.rejectReadOnly`).
    - Any trailing offsets `> emerg_wr` are rejected with `.rejectNotAllowed`. -/
def consoleOnConfigWrite
    (offered _driverFeatures : Nat) (status : BitVec 8) (_configBytes : List UInt8)
    (st : ConsoleState) (cfgOff width val : Nat) : DeviceConfigWriteOutcome ConsoleState :=
  if cfgOff == consoleConfigLayout.offsetOf .emergWr (by decide) then
    if !statusHasBit status VIRTIO_STATUS_SUSPEND &&
        consoleEmergWriteAllowed offered cfgOff width then
      .handled (applyConsoleEmergWrite st (BitVec.ofNat 32 val)) none
    else
      .rejectNotAllowed
  else if cfgOff < consoleConfigLayout.offsetOf .emergWr (by decide) then
    .rejectReadOnly
  else
    .rejectNotAllowed

/-- Complete §5.3 Console `DeviceProtocol` instance (§5.3). -/
def consoleProtocol (cfg : ConsoleConfig) : DeviceProtocol ConsoleState :=
  { initState               := initConsoleState cfg
    onEvent := fun event st =>
      match event with
      | .reset => resetConsoleState cfg st
      | .queueReset _ => st -- §2.6.1: per-queue reset wipes queue in-flight chains; port state stays intact
      | .featuresLocked df => configureConsoleFeatures cfg df st
      | .configWrite offered df status bytes off width val =>
          consoleOnConfigWrite offered df status bytes st off width val
      | .chain qIdx reqBytes hasReadable hasWritable cap =>
          handleConsoleChain cfg st qIdx reqBytes hasReadable hasWritable cap
    initConfigBytes         := initConsoleConfigBytesPadded cfg
    queueAllowedAfterFeatures := fun df qIdx =>
      if cfg.multiport && !hasFeatureBit df VIRTIO_CONSOLE_F_MULTIPORT then
        qIdx < CONSOLE_MIN_QUEUES
      else
        true }

/-! ## 9. Chapter 5 Unified Device Specification & Declarative Contract (§5.3) -/

/-- Canonical Chapter 5 `DeviceSpec` for the OASIS VIRTIO 1.4 §5.3 Console Device. -/
def consoleSpec : DeviceSpec ConsoleConfig ConsoleState where
  profile               := consoleProfile
  protocol              := consoleProtocol
  configValid           := fun cfg => consoleConfigValid cfg && (cfg.policy == .oasisStrict)
  transportConfigCompat := fun cfg offered qMaxSizes _cfgSz =>
    (cfg.multiport == hasFeatureBit offered VIRTIO_CONSOLE_F_MULTIPORT) &&
    decide (qMaxSizes.length = consoleNumQueues cfg.multiport cfg.maxNrPorts) &&
    qMaxSizes.all (fun sz => decide (0 < sz))

/-- Driver control transitions before accounting for transfer bytes (§5.3.6.2).
    Device-to-driver messages have no control-TX transition. -/
def ConsoleCtlStep (s : ConsoleState) (msg : ConsoleControlMsg) (s' : ConsoleState) : Prop :=
  match msg with
  | .deviceReady ok =>
      s.multiport = true ∧
      s' = { s with driverDeviceReady := ok }
  | .portReady pid ok =>
      s.multiport = true ∧ s.driverDeviceReady = true ∧
      ∃ p, lookupConsolePort s.ports pid.toNat = some p ∧
        s' = { s with ports := updateConsolePort s.ports { p with driverReady := ok } }
  | .portOpen pid opened =>
      s.multiport = true ∧ s.driverDeviceReady = true ∧
      ∃ p, lookupConsolePort s.ports pid.toNat = some p ∧ p.driverReady = true ∧
        s' = { s with ports := updateConsolePort s.ports { p with guestOpen := opened } }
  | .deviceAdd _ | .deviceRemove _ | .consolePort _ _ | .resize _ _ _ | .portName _ _ => False -- §5.3.6.2: device-to-driver messages are invalid on control transmitq

/-- Declarative validity of a raw driver-to-device control-TX byte payload (§5.3.6.2). -/
def ConsoleCtlValid (s : ConsoleState) (bs : List UInt8) : Prop :=
  ∃ msg s', decodeConsoleControlMsg? bs = some msg ∧ ConsoleCtlStep s msg s'

/-- Executable decision procedure for `ConsoleCtlValid` (§5.3.6.2). -/
def consoleCtlCheck (s : ConsoleState) (bs : List UInt8) : Bool :=
  ((decodeConsoleControlMsg? bs).bind (applyConsoleDriverControl s)).isSome

/-- Operation classes for a fixed Console configuration (`multiport = false` exposes only
    data RX/TX; `multiport = true` additionally exposes control RX/TX, §5.3.2, §5.3.6). -/
inductive ConsoleOp (multi : Bool) where
  | rx
  | tx
  | controlRx (enabled : multi = true)
  | controlTx (enabled : multi = true)

/-- Classifies a `ChainRequest` into its `ConsoleOp` operation class (§5.3.2). -/
def consoleIsOp {m : Bool} (op : ConsoleOp m) (r : ChainRequest) : Prop :=
  match op, consoleQueueRole r.qIdx with
  | .rx, .receiveq _ | .tx, .transmitq _ | .controlRx _, .controlRx
  | .controlTx _, .controlTx => True -- §5.3.2: operation class depends only on role kind, not port ID or multiport witness
  | _, _ => False -- §5.3.2: mismatched operation class and queue role

/-- Observable post-execution progress effect required for each `ConsoleOp` witness (§5.3.6). -/
def consoleEffect {m : Bool} (op : ConsoleOp m) (s t : ConsoleState) (n : Nat) : Prop :=
  match op with
  | .rx => 0 < n ∧ t.rxBytesServed = s.rxBytesServed + n
  | .tx => n = 0 ∧ s.txBytesConsumed < t.txBytesConsumed
  | .controlRx _ => 0 < n ∧ s.pendingControlRx.length = t.pendingControlRx.length + 1 -- §5.3.6.2: multiport witness unused in effect
  | .controlTx _ => n = 0 ∧ s.driverDeviceReady = false ∧ t.driverDeviceReady = true -- §5.3.6.2: multiport witness unused in effect

/-- Successful host/backend-initiated Console transitions (§5.3.5.1, §5.3.6.2). -/
inductive ConsoleAux : ConsoleState → ConsoleState → Prop where
  | emit {s t} (msg : ConsoleControlMsg) (h : emitConsoleDeviceControl s msg = some t) :
      ConsoleAux s t
  | inject {s t} (pid : Nat) (bs : List UInt8) (h : enqueueConsoleRxBytes? s pid bs = some t) :
      ConsoleAux s t
  | resize {s t} (cols rows : BitVec 16) (h : resizeConsoleSinglePort s cols rows = some t) :
      ConsoleAux s t
  | emergency (s : ConsoleState) (v : BitVec 32) : ConsoleAux s (applyConsoleEmergWrite s v)

/-- Independent declarative driver-side request validity for strict OASIS §5.3 Console. -/
def consoleDriverValid (s : ConsoleState) (r : ChainRequest) : Prop :=
  (if s.multiport = true then 0 < s.maxNrPorts ∧ r.qIdx < 2 * s.maxNrPorts + 2 else r.qIdx < CONSOLE_MIN_QUEUES) ∧
  match consoleQueueRole r.qIdx with
  | .receiveq _ | .controlRx => ConsoleReceiveqRequestValid .oasisStrict r.readable r.writable -- §5.3.6.1: port ID does not alter RX direction rule
  | .transmitq _ => ConsoleTransmitqRequestValid .oasisStrict r.readable r.writable -- §5.3.6.1: port ID does not alter TX direction rule
  | .controlTx => ConsoleTransmitqRequestValid .oasisStrict r.readable r.writable ∧
      ConsoleCtlValid s r.input

/-- Executable decision procedure for `consoleDriverValid`. -/
def consoleCheckRequest (s : ConsoleState) (r : ChainRequest) : Bool :=
  consoleQueueValid s.multiport s.maxNrPorts r.qIdx &&
  match consoleQueueRole r.qIdx with
  | .receiveq _ | .controlRx => consoleReceiveqRequestCheck .oasisStrict r.readable r.writable -- §5.3.6.1: port ID does not alter RX direction check
  | .transmitq _ => consoleTransmitqRequestCheck .oasisStrict r.readable r.writable -- §5.3.6.1: port ID does not alter TX direction check
  | .controlTx => consoleTransmitqRequestCheck .oasisStrict r.readable r.writable &&
      consoleCtlCheck s r.input

/-- Request readiness precondition under which a valid Console request must complete cleanly:
    empty queues and closed ports complete with zero bytes; a pending control-RX message must
    fit in full within `r.capacity` and `< 2^32` (`AMB-CON-05`). -/
def consoleReady (s : ConsoleState) (r : ChainRequest) : Prop :=
  r.qIdx = CONSOLE_CONTROL_RXQ →
    ∀ bs rest, s.pendingControlRx = bs :: rest → bs.length ≤ r.capacity ∧ bs.length < U32_MOD

/-- Readable RX byte pool for `pid` when the port exists, is driver-ready, and host-open. -/
def consoleRxSource (s : ConsoleState) (pid : Nat) : List UInt8 :=
  match lookupConsolePort s.ports pid with
  | none => []
  | some p => if p.driverReady && p.hostOpen then p.rxPending else []

/-- Non-deterministic declarative response relation for Console (§5.3.6):
    ordinary RX may return any valid prefix (including partial fills); nonempty control RX
    supplies exactly its first pending message; TX returns empty bytes. -/
def consoleReply (s : ConsoleState) (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  ConsoleReceiveqResponseValid r.writable bs n ∧
  match consoleQueueRole r.qIdx with
  | .receiveq pid => bs = (consoleRxSource s pid).take n
  | .controlRx => bs = s.pendingControlRx.headD []
  | .transmitq _ | .controlTx => bs = [] -- §5.3.6.1: transmit queues never return device-written bytes

/-- Executable decision procedure for `consoleReply`. -/
def consoleCheckReply (s : ConsoleState) (r : ChainRequest) (bs : List UInt8) (n : Nat) : Bool :=
  consoleReceiveqResponseCheck r.writable bs.length n &&
  match consoleQueueRole r.qIdx with
  | .receiveq pid => bs == (consoleRxSource s pid).take n
  | .controlRx => bs == s.pendingControlRx.headD []
  | .transmitq _ | .controlTx => bs.isEmpty -- §5.3.6.1: transmit queues always return empty response bytes

/-- Increment `requestsServed` without mutating port buffers (closed/missing port completion). -/
def consoleIdle (s : ConsoleState) : ConsoleState := { s with requestsServed := s.requestsServed + 1 }

/-- Declarative post-completion state relation parameterized by the actual transferred prefix `n`
    (allowing non-deterministic partial RX fills; `_bs` is ignored per §5.3.6 since `n` alone
    determines the dropped RX prefix and byte counter). -/
def consoleNext (s : ConsoleState) (r : ChainRequest) (_bs : List UInt8) (n : Nat)
    (t : ConsoleState) : Prop :=
  match consoleQueueRole r.qIdx with
  | .receiveq pid =>
    match lookupConsolePort s.ports pid with
    | none => t = consoleIdle s
    | some p =>
      if p.driverReady && p.hostOpen then
        t = { s with ports := updateConsolePort s.ports { p with rxPending := p.rxPending.drop n }
                     rxBytesServed := s.rxBytesServed + n, requestsServed := s.requestsServed + 1 }
      else t = consoleIdle s
  | .transmitq pid =>
    match lookupConsolePort s.ports pid with
    | none => t = consoleIdle s
    | some p =>
      if p.driverReady && p.guestOpen then
        t = { s with ports := updateConsolePort s.ports { p with txLog := p.txLog ++ r.input }
                     txBytesConsumed := s.txBytesConsumed + r.input.length
                     requestsServed := s.requestsServed + 1 }
      else t = consoleIdle s
  | .controlRx =>
    t = { s with pendingControlRx := s.pendingControlRx.drop 1
                 rxBytesServed := s.rxBytesServed + n, requestsServed := s.requestsServed + 1 }
  | .controlTx =>
    ∃ msg u, decodeConsoleControlMsg? r.input = some msg ∧ ConsoleCtlStep s msg u ∧
      t = { u with txBytesConsumed := u.txBytesConsumed + r.input.length
                   requestsServed := u.requestsServed + 1 }

/-- Independent declarative fault classification for strict OASIS §5.3 Console (`AMB-CON-03`–`05`). -/
def consoleFault (s : ConsoleState) (r : ChainRequest) (why : DeviceFaultReason) : Prop :=
  if consoleQueueValid s.multiport s.maxNrPorts r.qIdx then
    match consoleQueueRole r.qIdx with
    | .receiveq _ | .controlRx => -- §5.3.6.1: RX/controlRx share identical directional & capacity fault rules
      if r.readable ≠ [] then why = .forbiddenReadableBuffers r.input.length
      else if r.capacity = 0 then why = .zeroWritableCapacity
      else consoleQueueRole r.qIdx = .controlRx ∧
        ∃ bs tail, s.pendingControlRx = bs :: tail ∧
          ((r.capacity < bs.length ∧ why = .invalidControlMessage 1) ∨
           (bs.length ≤ r.capacity ∧ U32_MOD ≤ bs.length ∧ why = .responseLengthOverflow32 bs.length))
    | .transmitq _ | .controlTx => -- §5.3.6.1: TX/controlTx share identical writable-buffer prohibition
      if r.writable ≠ [] then why = .forbiddenWritableBuffers r.capacity
      else consoleQueueRole r.qIdx = .controlTx ∧
        ((decodeConsoleControlMsg? r.input = none ∧ why = .invalidControlMessage 2) ∨
         ((∃ msg, decodeConsoleControlMsg? r.input = some msg ∧ ¬ ∃ t, ConsoleCtlStep s msg t) ∧
           why = .invalidControlMessage 3))
  else why = .unexpectedQueue r.qIdx

/-- Declarative Chapter 5 contract for the OASIS VIRTIO 1.4 §5.3 Console Device. -/
def consoleContract : DeviceContract consoleSpec where
  ConfigValid           := fun cfg => ConsoleConfigValid cfg ∧ cfg.policy = .oasisStrict
  Serviceable           := fun cfg => ConsoleConfigValid cfg ∧ cfg.policy = .oasisStrict
  TransportConfigCompat := fun cfg offered qMaxSizes _ =>
    cfg.multiport = hasFeatureBit offered VIRTIO_CONSOLE_F_MULTIPORT ∧
    qMaxSizes.length = consoleNumQueues cfg.multiport cfg.maxNrPorts ∧
    ∀ sz ∈ qMaxSizes, 0 < sz
  Inv                   := fun _ s => ConsolePortLifecycleInv s
  FeaturesLockedInv     := fun cfg df s =>
    s.multiport = (cfg.multiport && hasFeatureBit df VIRTIO_CONSOLE_F_MULTIPORT) ∧
    (hasFeatureBit df VIRTIO_CONSOLE_F_MULTIPORT = false →
      s.multiport = false ∧ consolePortDriverReady s.ports 0 = true ∧
      (∀ q ≥ 2, consoleQueueValid s.multiport s.maxNrPorts q = false))
  HostStep              := fun _ => ConsoleAux
  Op                    := fun cfg => ConsoleOp cfg.multiport
  IsOp                  := fun _ => consoleIsOp
  Effect                := fun _ op s t n _ => consoleEffect op s t n
  DriverValid           := fun _ => consoleDriverValid
  MayStart              := fun _ _ _ => True
  Ready                 := fun _ => consoleReady
  ResponseValid         := fun _ => consoleReply
  Next                  := fun _ s r bs n t =>
    consoleDriverValid s r ∧ consoleReady s r ∧ consoleNext s r bs n t
  FaultAllowed          := fun _ s r why t => t = s ∧ consoleFault s r why

/-- Strengthened handler-boundary specification capturing both soundness and exact converse
    of request validity and readiness under `.oasisStrict`. -/
def ConsoleResult (s : ConsoleState) (r : ChainRequest) : DeviceChainResult ConsoleState → Prop
  | .complete t bs => consoleDriverValid s r ∧ consoleReady s r ∧
      consoleReply s r bs bs.length ∧ consoleNext s r bs bs.length t
  | .fault t why => t = s ∧ consoleFault s r why

/-- Shorthand invoking `handleConsoleChain` on a `ChainRequest`. -/
def consoleHandle (cfg : ConsoleConfig) (s : ConsoleState) (r : ChainRequest) :
    DeviceChainResult ConsoleState :=
  handleConsoleChain cfg s r.qIdx r.input (!r.readable.isEmpty) (!r.writable.isEmpty) r.capacity

/-! ## OASIS §5.3 Traceability Bindings -/

attribute [oasis_condition "VIRTIO_CONSOLE_F_SIZE"] VIRTIO_CONSOLE_F_SIZE
attribute [oasis_condition "VIRTIO_CONSOLE_F_MULTIPORT"] VIRTIO_CONSOLE_F_MULTIPORT
attribute [oasis_condition "VIRTIO_CONSOLE_F_EMERG_WRITE"] VIRTIO_CONSOLE_F_EMERG_WRITE

attribute [oasis "console.ports.one_or_more_and_queues" definition] VIRTIO_DEV_ID_CONSOLE
attribute [oasis "console.ports.one_or_more_and_queues" definition] consoleProfile
attribute [oasis "console.ports.one_or_more_and_queues" definition] consoleNumQueues
attribute [oasis "console.ports.one_or_more_and_queues" definition] consoleQueueRole
attribute [oasis "console.ports.one_or_more_and_queues" definition] consoleRoleQueueIdx
attribute [oasis "console.ports.one_or_more_and_queues" definition] consoleQueueValid
attribute [oasis "console.ports.one_or_more_and_queues" definition] consoleReceiveqIdx
attribute [oasis "console.ports.one_or_more_and_queues" definition] consoleTransmitqIdx

attribute [oasis "console.features.bits_and_config_layout" definition] consoleDefinedFeaturesMask
attribute [oasis "console.features.bits_and_config_layout" definition] ConsoleOfferedFeaturesValid
attribute [oasis "console.features.bits_and_config_layout" definition] ConsoleAcceptedFeaturesValid
attribute [oasis "console.features.bits_and_config_layout" definition] ConsoleConfigSpace
attribute [oasis "console.features.bits_and_config_layout" definition] encodeConsoleConfig
attribute [oasis "console.features.bits_and_config_layout" decision] consoleOfferedFeaturesCheck
attribute [oasis "console.features.device_no_undefined_offers" definition] ConsoleOfferedFeaturesValid
attribute [oasis "console.features.device_no_undefined_offers" decision] consoleOfferedFeaturesCheck
attribute [oasis "console.features.bits_and_config_layout" decision] consoleAcceptedFeaturesCheck
attribute [oasis "console.features.driver_no_undefined_acceptance" definition] ConsoleAcceptedFeaturesValid
attribute [oasis "console.features.driver_no_undefined_acceptance" decision] consoleAcceptedFeaturesCheck
attribute [oasis "console.features.bits_and_config_layout" decision] decodeConsoleConfig?

attribute [oasis "console.emerg.allow_unconfigured_write" definition] consoleEmergWriteAllowed
attribute [oasis "console.emerg.allow_unconfigured_write" definition] applyConsoleEmergWrite
attribute [oasis "console.emerg.allow_unconfigured_write" decision] consoleEmergWriteAllowed

attribute [oasis "console.emerg.transmit_lower_byte" definition] consoleEmergWrByte
attribute [oasis "console.emerg.transmit_lower_byte" definition] applyConsoleEmergWrite
attribute [oasis "console.emerg.transmit_lower_byte" definition] consoleEmergWriteAllowed
attribute [oasis "console.emerg.transmit_lower_byte" decision] consoleEmergWrByte

attribute [oasis "console.data.no_readable_in_receiveq" definition] ConsoleReceiveqRequestValid
attribute [oasis "console.data.no_readable_in_receiveq" definition] ConsoleReceiveqResponseValid
attribute [oasis "console.data.no_readable_in_receiveq" definition] ConsolePolicy
attribute [oasis "console.data.no_readable_in_receiveq" decision] consoleReceiveqRequestCheck
attribute [oasis "console.data.no_readable_in_receiveq" decision] consoleReceiveqResponseCheck

attribute [oasis "console.data.no_writable_in_transmitq" definition] ConsoleTransmitqRequestValid
attribute [oasis "console.data.no_writable_in_transmitq" definition] ConsolePolicy
attribute [oasis "console.data.no_writable_in_transmitq" decision] consoleTransmitqRequestCheck

attribute [oasis "console.multiport.multiple_console_ports" definition] ConsolePortState
attribute [oasis "console.multiport.multiple_console_ports" definition] emitConsoleDeviceControl
attribute [oasis "console.multiport.multiple_console_ports" definition] consoleDeviceControlEmitCheck

attribute [oasis "console.multiport.device_add_unique_and_bounded" definition] ConsolePortLifecycleInv
attribute [oasis "console.multiport.device_add_unique_and_bounded" definition] ConsoleDeviceControlEmitValid
attribute [oasis "console.multiport.device_add_unique_and_bounded" definition] emitConsoleDeviceControl
attribute [oasis "console.multiport.device_add_unique_and_bounded" definition] VIRTIO_CONSOLE_DEVICE_ADD
attribute [oasis "console.multiport.device_add_unique_and_bounded" definition] consoleDeviceControlEmitCheck

attribute [oasis "console.multiport.device_remove_existing_only" definition] ConsoleDeviceControlEmitValid
attribute [oasis "console.multiport.device_remove_existing_only" definition] emitConsoleDeviceControl
attribute [oasis "console.multiport.device_remove_existing_only" definition] VIRTIO_CONSOLE_DEVICE_REMOVE
attribute [oasis "console.multiport.device_remove_existing_only" definition] consoleDeviceControlEmitCheck

attribute [oasis "console.multiport.driver_device_ready" definition] applyConsoleDriverControl
attribute [oasis "console.multiport.driver_device_ready" definition] encodeConsoleControlMsg
attribute [oasis "console.multiport.driver_device_ready" definition] decodeConsoleControlMsg?
attribute [oasis "console.multiport.driver_device_ready" definition] VIRTIO_CONSOLE_DEVICE_READY

attribute [oasis "console.multiport.driver_sends_device_ready" definition] ConsoleMultiportDriver.SendsDeviceReady
attribute [oasis "console.multiport.console_port_open_on_receipt" definition] ConsoleMultiportDriver.OpensConsolePortOnReceipt
attribute [oasis "console.multiport.console_port_open_response" definition] ConsolePortOpenResponse
attribute [oasis "console.multiport.console_port_open_response" decision] consoleUnansweredPorts

attribute [oasis "console.multiport.init_handshake_order" definition] ConsoleDeviceControlEmitValid
attribute [oasis "console.multiport.init_handshake_order" definition] emitConsoleDeviceControl
attribute [oasis "console.multiport.init_handshake_order" definition] applyConsoleDriverControl
attribute [oasis "console.multiport.init_handshake_order" definition] consolePortDriverReady
attribute [oasis "console.multiport.init_handshake_order" definition] consolePortIsReadyConsole
attribute [oasis "console.multiport.init_handshake_order" definition] VIRTIO_CONSOLE_PORT_READY
attribute [oasis "console.multiport.init_handshake_order" definition] consoleDeviceControlEmitCheck

attribute [oasis "console.conformance.driver_and_device_clauses" definition] consoleProtocol
attribute [oasis "console.conformance.driver_and_device_clauses" definition] consoleOnConfigWrite
attribute [oasis "console.conformance.driver_and_device_clauses" definition] consoleSpec
attribute [oasis "console.conformance.driver_and_device_clauses" definition] consoleContract

end LeanVirtio.Device
