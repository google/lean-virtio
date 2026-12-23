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
# OASIS VIRTIO 1.4 §5.4 Entropy Device Specification

Formalizes the complete transport-independent specification of the VirtIO Entropy Device
(Device ID 4, §5.4):
- §5.4.1 Device ID (`4`), PCI modern Device ID (`0x1044`) & transitional ID (`0x1005`) (§4.1.2)
- §5.4.2 Virtqueues: single `requestq` at index `0`
- §5.4.3 Feature bits: none currently defined (forbids all §2.2 device-specific bits `0..23`, `50..127`)
- §5.4.4 Device configuration layout: none currently defined (`0` bytes, §2.5, §4.1.4.6)
- §5.4.6.1 Driver normative requirements: MUST NOT place device-readable buffers into `requestq`,
  and MUST examine the length written by the device to determine how many random bytes were received
- §5.4.6.2 Device normative requirements: MUST place one or more random bytes (`1 ≤ used.len ≤ writableCap`,
  `used.len < 2^32`) into the buffer, and MAY use less than the entire buffer length (partial fill)
- Explicit policy parameterization of OASIS §5.4 ambiguities:
  - `AMB-ENT-01`: device reaction to forbidden device-readable buffers (including zero-length readable)
  - `AMB-ENT-02`: unsatisfiability of zero-writable-capacity chains (`totalRangeBytes writable = 0`)
  - `AMB-ENT-04`: `writableCap ≥ 2^32` bounded strictly below `U32_MOD` (`2^32`) by `le32 used.len` (§2.7.8, §2.8.4)
  - `AMB-ENT-05`: `VIRTIO_F_IN_ORDER` batch-skipping legality under partial vs. full fills (§2.7.9, §2.8.8)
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

/-! ## 1. §5.4.1–§5.4.4 Static Profile & Architectural Constants -/

/-- VirtIO Device ID for the Entropy Device (§5, §5.4.1). -/
def VIRTIO_DEV_ID_ENTROPY : Nat := 4

/-- Virtqueue index of the single Entropy `requestq` (§5.4.2). -/
def ENTROPY_REQUESTQ : Nat := 0

/-- Exact number of regular virtqueues exposed by the Entropy Device (§5.4.2). -/
def ENTROPY_NUM_QUEUES : Nat := 1

/-- Modern (non-transitional) PCI Device ID for the Entropy Device (`0x1040 + 4 = 0x1044`, §4.1.2). -/
def ENTROPY_PCI_MODERN_DEVICE_ID : Nat :=
  pciModernDeviceId VIRTIO_DEV_ID_ENTROPY

/-- Transitional PCI Device ID for the Entropy Device (`0x1005`, §4.1.2.1). -/
def ENTROPY_PCI_TRANSITIONAL_DEVICE_ID : Nat := 0x1005

/-- Canonical OASIS VIRTIO 1.4 §5.4 `DeviceProfile`:
    Device ID `4`, exact queue count `1` (`requestq`), `0` device-specific feature bits (§5.4.3),
    and `0`-byte device-specific configuration space (§5.4.4). -/
def entropyProfile : DeviceProfile :=
  { deviceId              := VIRTIO_DEV_ID_ENTROPY
    minQueues             := ENTROPY_NUM_QUEUES
    maxQueues             := some ENTROPY_NUM_QUEUES
    definedDeviceFeatures := 0
    deviceFeatureDeps     := []
    minConfigSpaceSize    := 0
    hasConfigSpace        := false }

/-! ## 2. §5.4.3 Feature-Bit Validation (§2.2, §5.4.3, §6) -/

/-- Independent declarative specification of valid device-offered features for an OASIS 1.4
    Entropy Device on transport `kind` (§2.2.2, §5.4.3, §6.2):
    MUST offer `VIRTIO_F_VERSION_1` and MUST set ONLY transport-permitted §6 reserved bits
    (zero device-specific bits in `0..23` or `50..127`). -/
structure EntropyOfferedFeaturesValid
    (kind : TransportKind) (offered : Nat) (sriovCap : Bool := true) : Prop where
  offers_version_1      : hasFeatureBit offered VIRTIO_F_VERSION_1 = true
  transport_reserved_ok : (offered &&& transportReservedFeaturesMask kind sriovCap) = offered

/-- Executable decision procedure for `EntropyOfferedFeaturesValid` (§2.2.2, §5.4.3, §6.2). -/
def entropyOfferedFeaturesCheck
    (kind : TransportKind) (offered : Nat) (sriovCap : Bool := true) : Bool :=
  entropyProfile.offeredFeaturesValid kind offered [] sriovCap

/-- Independent declarative specification of valid driver-accepted features for an OASIS 1.4
    Entropy Device on transport `kind` (§2.2.1, §5.4.3, §6.1):
    MUST accept `VIRTIO_F_VERSION_1`, MUST be a subset of `offered`, and MUST set ONLY
    transport-permitted §6 reserved bits (zero device-specific bits in `0..23` or `50..127`). -/
structure EntropyAcceptedFeaturesValid
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool := true) : Prop where
  accepts_version_1     : hasFeatureBit accepted VIRTIO_F_VERSION_1 = true
  subset_of_offered     : (accepted &&& offered) = accepted
  transport_reserved_ok : (accepted &&& transportReservedFeaturesMask kind sriovCap) = accepted

/-- Executable decision procedure for `EntropyAcceptedFeaturesValid` (§2.2.1, §5.4.3, §6.1). -/
def entropyAcceptedFeaturesCheck
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool := true) : Bool :=
  entropyProfile.acceptedFeaturesValid kind offered accepted [] sriovCap

/-! ## 3. §5.4.6 Ambiguity Policy, Entropy Config & Dynamic State -/

/-- Policy governing device reaction when a driver violates §5.4.6.1 by placing device-readable
    buffers into `requestq` (`AMB-ENT-01`). Under all policies, the device MUST NOT write to any
    device-readable buffer (§2.7.5.1). -/
inductive EntropyReadablePolicy where
  /-- Strict: signal `DEVICE_NEEDS_RESET` (§2.1.2) without writing guest RAM. -/
  | rejectFault
  /-- Defensive: complete the chain back to the Used Ring with `used.len = 0` without writing RAM. -/
  | completeZero
  /-- Lenient: ignore readable buffers and fill writable buffers if `writableCap > 0`. -/
  | ignoreReadableFillWritable
  deriving DecidableEq, Repr, Inhabited

/-- Policy governing device reaction to a chain with `totalRangeBytes writable = 0` (`AMB-ENT-02`),
    where §5.4.6.2 (`1 ≤ used.len`) and §2.7.8.2 (`used.len ≤ writableCap`) are mutually unsatisfiable. -/
inductive EntropyZeroCapPolicy where
  /-- Strict: signal `DEVICE_NEEDS_RESET` (§2.1.2) without writing guest RAM. -/
  | rejectFault
  /-- Defensive: complete the chain back to the Used Ring with `used.len = 0` without writing RAM. -/
  | completeZero
  deriving DecidableEq, Repr, Inhabited

/-- Parameterized policy capturing OASIS §5.4 implementation degrees of freedom. -/
structure EntropyPolicy where
  readablePolicy             : EntropyReadablePolicy := .rejectFault
  /-- `AMB-ENT-01`: whether a zero-length (`len = 0`) device-readable descriptor counts as placing
      a device-readable buffer into `requestq` (§5.4.6.1). -/
  zeroLenReadableIsViolation : Bool := true
  zeroCapPolicy              : EntropyZeroCapPolicy := .rejectFault
  deriving DecidableEq, Repr, Inhabited

namespace EntropyPolicy

/-- Strict OASIS §5.4 conformance policy (fault with `DEVICE_NEEDS_RESET` on any violation). -/
def oasisStrict : EntropyPolicy := {}

end EntropyPolicy

/-- Static Entropy Device configuration (§5.4):
    - `pool`: abstract backing byte stream supplying random bytes (empty models unavailable source)
    - `maxChunk`: optional per-request cap (`some k` with `k ≥ 1` models §5.4.6.2 partial fills;
      `none` fills up to `min writableCap (U32_MOD - 1)`)
    - `policy`: handling policy for malformed driver chains (`AMB-ENT-01`, `AMB-ENT-02`) -/
structure EntropyConfig where
  pool     : List UInt8 := [0xA5, 0x5A, 0x3C, 0xC3]
  maxChunk : Option Nat := none
  policy   : EntropyPolicy := EntropyPolicy.oasisStrict
  deriving DecidableEq, Repr, Inhabited

/-- Dynamic session state of the Entropy Device (§5.4). -/
structure EntropyState where
  cursor           : Nat := 0
  totalBytesServed : Nat := 0
  requestsServed   : Nat := 0
  deriving DecidableEq, Repr, Inhabited

/-- Clean initial post-reset Entropy Device state (§2.4, §5.4.5). -/
def initEntropyState : EntropyState := {}

/-- Full device reset transition for `EntropyState` (`Status = 0`, §2.4). -/
def resetEntropyState (st : EntropyState) : EntropyState :=
  { st with cursor := 0, totalBytesServed := 0, requestsServed := 0 }

/-! ## 4. Independent Declarative & Executable §5.4.6 Request/Response Specifications -/

/-- Independent declarative specification of a conformant §5.4.6.1 Entropy driver request on
    `requestq`:
    1. `no_readable`: driver MUST NOT place device-readable buffers into `requestq` (strictly
       `readable = []` when `pol.zeroLenReadableIsViolation = true`, or `totalRangeBytes readable = 0`
       under permissive `AMB-ENT-01` interpretation)
    2. `has_writable_cap`: non-zero device-writable capacity (`0 < totalRangeBytes writable`)
       so the device can satisfy §5.4.6.2 (`1 ≤ used.len ≤ writableCap`, `AMB-ENT-02`). -/
structure EntropyDriverRequestValid
    (pol : EntropyPolicy) (readable writable : List GuestRange) : Prop where
  no_readable :
    if pol.zeroLenReadableIsViolation = true then readable = []
    else totalRangeBytes readable = 0
  has_writable_cap : 0 < totalRangeBytes writable

/-- Executable decision procedure for `EntropyDriverRequestValid` (§5.4.6.1). -/
def entropyDriverRequestCheck
    (pol : EntropyPolicy) (readable writable : List GuestRange) : Bool :=
  (if pol.zeroLenReadableIsViolation then readable.isEmpty else totalRangeBytes readable == 0) &&
  decide (0 < totalRangeBytes writable)

/-- Independent declarative specification of a conformant §5.4.6.2 Entropy device response
    (composed with §2.7.8.2 and §2.8.4):
    1. `at_least_one_byte`: MUST place one or more random bytes (`1 ≤ payload.length`)
    2. `within_writable`: MAY use less than the entire buffer length (`payload.length ≤ totalRangeBytes writable`)
    3. `fits_u32`: fits in 32-bit `used.len` (`payload.length < U32_MOD`)
    4. `exact_used_len`: `reportedUsedLen = payload.length`. -/
structure EntropyDeviceResponseValid
    (writable : List GuestRange) (payload : List UInt8) (reportedUsedLen : Nat) : Prop where
  at_least_one_byte : 1 ≤ payload.length
  within_writable   : payload.length ≤ totalRangeBytes writable
  fits_u32          : payload.length < U32_MOD
  exact_used_len    : reportedUsedLen = payload.length

/-- Executable decision procedure for `EntropyDeviceResponseValid` (§5.4.6.2, §2.7.8.2, §2.8.4). -/
def entropyDeviceResponseCheck
    (writable : List GuestRange) (payloadLen reportedUsedLen : Nat) : Bool :=
  decide (1 ≤ payloadLen) &&
  decide (payloadLen ≤ totalRangeBytes writable) &&
  decide (payloadLen < U32_MOD) &&
  decide (reportedUsedLen = payloadLen)

/-- §5.4.6.1 + §2.7.8.3: Driver extraction of random bytes received from a completed `requestq`
    buffer using the device-reported `reportedUsedLen`, ignoring all trailing bytes beyond it. -/
def entropyDriverConsumeBytes (writableBytes : List UInt8) (reportedUsedLen : Nat) : List UInt8 :=
  writableBytes.take reportedUsedLen

/-- Independent declarative specification of §5.4.6.1 driver consumption of completed entropy bytes:
    `reportedUsedLen` lies within the writable buffer capacity and `received` equals the exact
    prefix of `reportedUsedLen` bytes. -/
structure EntropyDriverConsumeValid
    (writableBytes : List UInt8) (reportedUsedLen : Nat) (received : List UInt8) : Prop where
  len_within_buf : reportedUsedLen ≤ writableBytes.length
  eq_prefix      : received = writableBytes.take reportedUsedLen

/-- Executable decision procedure for `EntropyDriverConsumeValid` (§5.4.6.1, §2.7.8.3). -/
def entropyDriverConsumeCheck
    (writableBytes : List UInt8) (reportedUsedLen : Nat) (received : List UInt8) : Bool :=
  decide (reportedUsedLen ≤ writableBytes.length) &&
  decide (received = writableBytes.take reportedUsedLen)

/-- Independent declarative specification for `VIRTIO_F_IN_ORDER` batch-skipping legality on an
    Entropy request (`AMB-ENT-05`, §2.7.9, §2.8.8, §5.4.6.2): skipped buffers have no explicit
    `used.len` entry and are assumed completely written, so ONLY complete fills
    (`bytesWritten = writableCap` with `1 ≤ bytesWritten < U32_MOD`) may be batch-skipped;
    partial fills MUST emit an individual used entry. -/
structure EntropyInOrderBatchSkipOk (bytesWritten writableCap : Nat) : Prop where
  complete_fill     : bytesWritten = writableCap
  at_least_one_byte : 1 ≤ bytesWritten
  fits_u32          : bytesWritten < U32_MOD

/-- Executable decision procedure for `EntropyInOrderBatchSkipOk` (§2.7.9, §2.8.8, §5.4.6.2). -/
def entropyInOrderBatchSkipAllowed (bytesWritten writableCap : Nat) : Bool :=
  decide (bytesWritten = writableCap) &&
  decide (1 ≤ bytesWritten) &&
  decide (bytesWritten < U32_MOD)

/-! ## 5. Executable Entropy Protocol & Explicit-Payload Validation (§5.4.6) -/

/-- Draw `count` bytes cyclically from `pool` starting at `cursor`. Returns `[]` if `pool` is empty. -/
def drawCyclicBytes (pool : List UInt8) (cursor count : Nat) : List UInt8 :=
  match hLen : pool.length with
  | 0 => []
  | n + 1 =>
    (List.range count).map fun i =>
      pool[(cursor + i) % (n + 1)]'(by rw [hLen]; exact Nat.mod_lt _ (Nat.succ_pos n))

/-- Compute the target fill byte count for `writableCap` under `cfg` (§5.4.6.2, `AMB-ENT-04`):
    bounded by `writableCap`, optional `cfg.maxChunk`, and `U32_MOD - 1` (`le32 used.len`). -/
def entropyTargetFillLen (cfg : EntropyConfig) (writableCap : Nat) : Nat :=
  let capped :=
    match cfg.maxChunk with
    | none => writableCap
    | some k => min writableCap k
  min capped (U32_MOD - 1)

/-- Pure logical §5.4 Entropy chain handler implementing `DeviceProtocol.handleChain` (§5.4.2, §5.4.6). -/
def handleEntropyChain
    (cfg : EntropyConfig)
    (st : EntropyState)
    (qIdx : Nat)
    (reqBytes : List UInt8)
    (hasReadableDesc : Bool)
    (_hasWritableDesc : Bool)
    (writableCap : Nat) : DeviceChainResult EntropyState :=
  if qIdx != ENTROPY_REQUESTQ then
    .fault st (.unexpectedQueue qIdx)
  else
    let readableBad :=
      if cfg.policy.zeroLenReadableIsViolation then hasReadableDesc else !reqBytes.isEmpty
    let handleWritable (s : EntropyState) : DeviceChainResult EntropyState :=
      if writableCap == 0 then
        match cfg.policy.zeroCapPolicy with
        | .rejectFault  => .fault s .zeroWritableCapacity
        | .completeZero => .complete { s with requestsServed := s.requestsServed + 1 } []
      else
        let n := entropyTargetFillLen cfg writableCap
        if cfg.pool.isEmpty || n == 0 then
          .fault s .emptyEntropySource
        else
          let payload := drawCyclicBytes cfg.pool s.cursor n
          .complete
            { cursor           := s.cursor + n
              totalBytesServed := s.totalBytesServed + n
              requestsServed   := s.requestsServed + 1 }
            payload
    if readableBad then
      match cfg.policy.readablePolicy with
      | .rejectFault => .fault st (.forbiddenReadableBuffers reqBytes.length)
      | .completeZero => .complete { st with requestsServed := st.requestsServed + 1 } []
      | .ignoreReadableFillWritable => handleWritable st
    else
      handleWritable st

/-- Complete §5.4 Entropy `DeviceProtocol` instance (§5.4). -/
def entropyProtocol (cfg : EntropyConfig) : DeviceProtocol EntropyState :=
  { profile         := entropyProfile
    initState       := initEntropyState
    onReset         := resetEntropyState
    onQueueReset    := fun _ st => st -- §2.6.1: per-queue reset wipes in-flight chains in queue state; completed counters stay intact
    handleChain     := handleEntropyChain cfg
    initConfigBytes := fun _ => [] } -- §5.4.4: Entropy has a 0-byte device-specific configuration space

/-! ## 5b. Unified Chapter 5 `DeviceSpec` & Declarative `DeviceContract` (§5.4) -/

/-- Unified Chapter 5 `DeviceSpec` packaging the §5.4 Entropy profile, strict-policy config check,
    and protocol implementation. -/
def entropySpec : DeviceSpec EntropyConfig EntropyState :=
  { profile               := entropyProfile
    configValid           := fun cfg => cfg.policy == .oasisStrict
    transportConfigCompat := fun _ _ _ _ => true
    protocol              := entropyProtocol }

/-- Operation classes exposed by the §5.4 Entropy device. -/
inductive EntropyOp where
  | fill
  deriving DecidableEq, Repr

/-- Inductive bookkeeping invariant for `EntropyState`: under the strict OASIS policy, every
    completed request supplies at least one byte (`requestsServed ≤ totalBytesServed`) and
    `cursor = totalBytesServed`. -/
def entropyInv (s : EntropyState) : Prop :=
  s.cursor = s.totalBytesServed ∧ s.requestsServed ≤ s.totalBytesServed

/-- Source-readiness predicate: backing entropy pool is non-empty and `maxChunk ≠ some 0`. -/
def entropyReady (cfg : EntropyConfig) : Prop :=
  cfg.pool ≠ [] ∧ cfg.maxChunk ≠ some 0

/-- Declarative strict-policy driver validity on `requestq` (§5.4.6.1, `AMB-ENT-01`, `AMB-ENT-02`). -/
def entropyValid (r : ChainRequest) : Prop :=
  r.qIdx = ENTROPY_REQUESTQ ∧ EntropyDriverRequestValid .oasisStrict r.readable r.writable

/-- Declarative strict-policy fault relation for §5.4 Entropy requests (§2.1.2, §5.4.6). -/
def entropyFault (cfg : EntropyConfig) (r : ChainRequest) : DeviceFaultReason → Prop
  | .unexpectedQueue q => q = r.qIdx ∧ r.qIdx ≠ ENTROPY_REQUESTQ
  | .forbiddenReadableBuffers k =>
      r.qIdx = ENTROPY_REQUESTQ ∧ r.readable ≠ [] ∧ k = (readByteStream r.mem r.readable).length
  | .zeroWritableCapacity =>
      r.qIdx = ENTROPY_REQUESTQ ∧ r.readable = [] ∧ totalRangeBytes r.writable = 0
  | .emptyEntropySource => entropyValid r ∧ ¬ entropyReady cfg
  | _ => False -- §5.4.6: all other DeviceFaultReason variants cannot occur for strict Entropy

/-- Driver-side acceptance over guest-memory-observed scatter-gather bytes (§5.4.6.1, §2.7.8.3). -/
def entropyAccepts (r : ChainRequest) (bs : List UInt8) (n : Nat) : Prop :=
  let view := readByteStream (writeConsumerStream r.mem r.writable bs) r.writable
  let received := entropyDriverConsumeBytes view n
  received = bs ∧ EntropyDriverConsumeValid view n received

/-- Declarative Chapter 5 contract paired with `entropySpec` (§5.4). -/
def entropyContract : DeviceContract entropySpec where
  ConfigValid   := fun cfg => cfg.policy = .oasisStrict
  Serviceable   := fun cfg => cfg.policy = .oasisStrict ∧ entropyReady cfg
  Inv           := fun _ s => entropyInv s
  Op            := fun _ => EntropyOp
  IsOp          := fun _ .fill r => r.qIdx = ENTROPY_REQUESTQ
  Effect        := fun _ .fill _ _ n _ => 0 < n
  DriverValid   := fun _ _ r => entropyValid r
  Ready         := fun cfg _ _ => entropyReady cfg
  ResponseValid := fun _ _ r bs n => EntropyDeviceResponseValid r.writable bs n
  Next          := fun cfg s r _ n s' =>
    entropyValid r ∧ entropyReady cfg ∧
    s'.cursor = s.cursor + n ∧ s'.totalBytesServed = s.totalBytesServed + n ∧
    s'.requestsServed = s.requestsServed + 1
  FaultAllowed  := fun cfg s r reason s' => s' = s ∧ entropyFault cfg r reason
  DriverAccept  := fun _ r bs n => entropyAccepts r bs n

/-- Bridge from §5.4 Entropy into Phase 1b `DeviceConsumer EntropyState` (§2.7.4.1, §5.4.6):
    draws `min (entropyTargetFillLen cfg writableCap) maxAllocBudget` bytes without ever inspecting
    descriptor boundaries. Because Phase 1b `DeviceConsumer` sees only the logical `reqBytes`
    stream (not zero-length readable descriptor count, cf. `AMB-ENT-01`) and cannot emit
    `DeviceFaultReason`, degenerate cases (`!reqBytes.isEmpty`, `writableCap = 0`, `cfg.pool = []`,
    `cfg.maxChunk = some 0`, or `maxAllocBudget = 0`) return `respBytes = []` (`usedLen = 0` in
    `execDeviceConsumer`) while leaving `EntropyState` unchanged. -/
def entropyDeviceConsumer (cfg : EntropyConfig) (maxAllocBudget : Nat) : DeviceConsumer EntropyState :=
  { maxAllocBudget := maxAllocBudget
    handle := fun st reqBytes writableCap =>
      if !reqBytes.isEmpty || writableCap == 0 || cfg.pool.isEmpty then
        { nextState := st, respBytes := [], requestedAlloc := 0 }
      else
        let n := min (entropyTargetFillLen cfg writableCap) maxAllocBudget
        if n == 0 then
          { nextState := st, respBytes := [], requestedAlloc := 0 }
        else
          let payload := drawCyclicBytes cfg.pool st.cursor n
          { nextState :=
              { cursor           := st.cursor + n
                totalBytesServed := st.totalBytesServed + n
                requestsServed   := st.requestsServed + 1 }
            respBytes      := payload
            requestedAlloc := n } }

/-- Classified single-request conformance error for explicit-payload §5.4 Entropy checking (§5.4.6). -/
inductive EntropyRequestError where
  | readableForbidden
  | zeroWritableCap
  | emptyEntropy
  | zeroUsedLen
  | usedLenExceedsCap
  | usedLenOverflow32
  | usedLenMismatchWritten
  deriving DecidableEq, Repr

/-- Classify the first §5.4.6.1 / §5.4.6.2 / §2.7.8.2 conformance violation for an explicit
    `(readable, writable, payloadLen, reportedUsedLen)` request/response pair, returning `none`
    iff both `EntropyDriverRequestValid` and `EntropyDeviceResponseValid` hold. -/
def classifyEntropyRequestError
    (pol : EntropyPolicy)
    (readable writable : List GuestRange)
    (payloadLen reportedUsedLen : Nat) : Option EntropyRequestError :=
  let readableBad :=
    if pol.zeroLenReadableIsViolation then !readable.isEmpty
    else totalRangeBytes readable != 0
  let wCap := totalRangeBytes writable
  if readableBad then
    some .readableForbidden
  else if wCap == 0 then
    some .zeroWritableCap
  else if payloadLen == 0 then
    some .emptyEntropy
  else if reportedUsedLen == 0 then
    some .zeroUsedLen
  else if reportedUsedLen > wCap || payloadLen > wCap then
    some .usedLenExceedsCap
  else if reportedUsedLen ≥ U32_MOD || payloadLen ≥ U32_MOD then
    some .usedLenOverflow32
  else if reportedUsedLen != payloadLen then
    some .usedLenMismatchWritten
  else
    none

/-- Result of validating and executing an explicit entropy payload write against `ByteMem` (§5.4.6). -/
structure EntropyExplicitExecResult where
  drvReqOk  : Bool
  devRespOk : Bool
  error     : Option EntropyRequestError
  mem'      : ByteMem
  received  : List UInt8

/-- Validate an explicit `(readable, writable, payload, reportedUsedLen)` §5.4 Entropy request and,
    iff both driver and device checks pass, write `payload` into `writable` via `writeConsumerStream`
    and return the §5.4.6.1 driver-received byte slice; otherwise leave `mem` completely unchanged. -/
def execEntropyExplicitFill
    (pol : EntropyPolicy)
    (mem : ByteMem)
    (readable writable : List GuestRange)
    (payload : List UInt8)
    (reportedUsedLen : Nat) : EntropyExplicitExecResult :=
  let drvOk := entropyDriverRequestCheck pol readable writable
  let devOk := entropyDeviceResponseCheck writable payload.length reportedUsedLen
  let err := classifyEntropyRequestError pol readable writable payload.length reportedUsedLen
  if drvOk && devOk then
    let mem' := writeConsumerStream mem writable payload
    let received := entropyDriverConsumeBytes (readByteStream mem' writable) reportedUsedLen
    { drvReqOk := true, devRespOk := true, error := none, mem' := mem', received := received }
  else
    { drvReqOk := drvOk, devRespOk := devOk, error := err, mem' := mem, received := [] }

/-! ## OASIS §5.4 Traceability Bindings -/

attribute [oasis "entropy.profile.id_and_single_requestq" definition] VIRTIO_DEV_ID_ENTROPY
attribute [oasis "entropy.profile.id_and_single_requestq" definition] ENTROPY_REQUESTQ
attribute [oasis "entropy.profile.id_and_single_requestq" definition] ENTROPY_NUM_QUEUES
attribute [oasis "entropy.profile.id_and_single_requestq" definition] ENTROPY_PCI_MODERN_DEVICE_ID
attribute [oasis "entropy.profile.id_and_single_requestq" definition] ENTROPY_PCI_TRANSITIONAL_DEVICE_ID
attribute [oasis "entropy.profile.id_and_single_requestq" definition] entropyProfile

attribute [oasis "entropy.profile.no_features_and_empty_config" definition] entropyProfile
attribute [oasis "entropy.profile.no_features_and_empty_config" definition] EntropyOfferedFeaturesValid
attribute [oasis "entropy.profile.no_features_and_empty_config" definition] EntropyAcceptedFeaturesValid
attribute [oasis "entropy.profile.no_features_and_empty_config" decision] entropyOfferedFeaturesCheck
attribute [oasis "entropy.profile.no_features_and_empty_config" decision] entropyAcceptedFeaturesCheck

attribute [oasis "entropy.op.no_readable_buffers" definition] EntropyDriverRequestValid
attribute [oasis "entropy.op.no_readable_buffers" definition] EntropyReadablePolicy
attribute [oasis "entropy.op.no_readable_buffers" definition] EntropyZeroCapPolicy
attribute [oasis "entropy.op.no_readable_buffers" definition] EntropyPolicy
attribute [oasis "entropy.op.no_readable_buffers" decision] entropyDriverRequestCheck
attribute [oasis "entropy.op.no_readable_buffers" decision] classifyEntropyRequestError

attribute [oasis "entropy.op.driver_examine_written_len" definition] EntropyDriverConsumeValid
attribute [oasis "entropy.op.driver_examine_written_len" decision] entropyDriverConsumeCheck

attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" definition] EntropyDeviceResponseValid
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" definition] EntropyInOrderBatchSkipOk
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" decision] entropyDeviceResponseCheck
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" decision] entropyInOrderBatchSkipAllowed

attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] EntropyConfig
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] EntropyState
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] initEntropyState
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] resetEntropyState
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] drawCyclicBytes
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] entropyTargetFillLen
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] handleEntropyChain
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] entropyProtocol
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] entropySpec
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] entropyContract
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] entropyDriverConsumeBytes
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] entropyDeviceConsumer
attribute [oasis "entropy.conformance.driver_and_device_clauses" definition] execEntropyExplicitFill

end LeanVirtio.Device
