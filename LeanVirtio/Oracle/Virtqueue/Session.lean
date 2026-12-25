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
# Stateful OASIS VIRTIO 1.4 Split & Packed Virtqueue Inspector Session

Implements persistent stateful session management (`SESSION_INIT`, `SESSION_INIT_PACKED`,
`SESSION_RESET`, `SESSION_FREE`, `SESSION_STEP`, `SESSION_STEP_PACKED`) over both
`LeanVirtio.SplitDevState` (§2.7) and `LeanVirtio.PackedDevState` (§2.8), coupling:
- Sequential Split Available-Ring and Packed Descriptor-Ring pop reconstruction,
  wrap-counter tracking, Buffer ID validation, and `VIRTIO_F_IN_ORDER` batching,
- `O(#intervals)` guest-RAM write confinement auditing via `consumerAccessTraceCheckFast`,
- `used.len <= writable_cap` completion contract verification,
- Pre-transition 3-valued notification obligation checking (`splitStatefulNotifyObligation`
  and `packedSessionNotifyObligation3` / `packedStatefulNotifyObligation`) prior to
  `.checkUsedNotify` resetting `completedSinceCheck := 0`,
- OASIS clause coverage attribution (`0 .. < LV_CLAUSE_MAX`, `0xFFFF` = empty), and
- Monotonic `driver_violated` latching that relaxes functional liveness while continuing
  to enforce host safety and guest-RAM write confinement.
-/

module

public import LeanVirtio.Spec.Virtqueue
import all LeanVirtio.Spec.Virtqueue
public import LeanVirtio.Oracle.Virtqueue.FastEval
import all LeanVirtio.Oracle.Virtqueue.FastEval
public import LeanVirtio.Oracle.Virtqueue.Clauses
import all LeanVirtio.Oracle.Virtqueue.Clauses
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed

public section

open LeanVirtio

namespace LeanVirtio.Oracle

/-! ## 1. Outcome, Fault, Error, & Policy Encodings -/

/-- Step verdict outcome codes (`0..4`). -/
inductive StepOutcomeCode where
  | ok                       -- 0
  | driverViolationTolerated -- 1
  | specViolation            -- 2
  | safetyOrContractBug      -- 3
  | protocolErr              -- 4
  deriving DecidableEq, Repr, Inhabited

def StepOutcomeCode.toUInt8 : StepOutcomeCode → UInt8
  | .ok                       => 0
  | .driverViolationTolerated => 1
  | .specViolation            => 2
  | .safetyOrContractBug      => 3
  | .protocolErr              => 4

/-- Deterministic `u8` wire encoding for `Option QueueFaultReason` (plus `20` for policy zero-len descriptor). -/
def faultReasonToU8 : Option QueueFaultReason → UInt8
  | none                                    => 0
  | some (.availJumpBeyondQueueSize ..)     => 1
  | some (.availHeadOutOfBounds ..)         => 2
  | some (.duplicateInFlightId ..)          => 3
  | some (.inFlightCapacityExceeded ..)     => 4
  | some (.slotAlreadyDeviceOwned ..)       => 5
  | some (.invalidNotificationPayload ..)   => 6
  | some (.invalidNotificationWrap ..)      => 7
  | some (.splitChainError ..)              => 8
  | some (.packedChainError ..)             => 9
  | some (.chainLimitExceeded ..)           => 10
  | some .bufferAliasesRing                 => 11
  | some .bufferSelfAliasing                => 12
  | some (.invalidCompletionId ..)          => 13
  | some (.inOrderCompletionViolation ..)   => 14
  | some (.writeExceedsWritableCapacity ..) => 15
  | some (.writeLengthOverflow32 ..)        => 16
  | some (.usedFlagsNonZeroWithEventIdx ..) => 17
  | some (.invalidUsedFlags ..)             => 18
  | some (.invalidAvailFlags ..)            => 19

def splitIndirectErrorToU8 : SplitIndirectError → UInt8
  | .indexOutOfBounds ..          => 1
  | .oracleFault ..               => 2
  | .unnegotiatedIndirect ..      => 3
  | .indirectWithNext ..          => 4
  | .invalidIndirectTableLen ..   => 5
  | .invalidIndirectTableRange .. => 6
  | .nestedIndirectForbidden ..   => 7
  | .indirectIndexOutOfBounds ..  => 8
  | .directInOrderViolation ..    => 9
  | .indirectInOrderViolation ..  => 10
  | .invalidBufferRange ..        => 11
  | .writeOrderViolation ..       => 12
  | .totalLengthOverflow ..       => 13
  | .loopOrLimitExceeded ..       => 14

def packedIndirectErrorToU8 : PackedIndirectError → UInt8
  | .indexOutOfBounds ..          => 1
  | .oracleFault ..               => 2
  | .midChainNotAvailable ..      => 3
  | .unnegotiatedIndirect ..      => 4
  | .indirectInChainedList ..     => 5
  | .invalidIndirectTableLen ..   => 6
  | .invalidIndirectTableRange .. => 7
  | .indirectIndexOutOfBounds ..  => 8
  | .invalidIndirectEntryFlags .. => 9
  | .invalidBufferRange ..        => 10
  | .writeOrderViolation ..       => 11
  | .loopOrLimitExceeded ..       => 12

def faultReasonSubErr : Option QueueFaultReason → UInt8
  | some (.splitChainError e)  => splitIndirectErrorToU8 e
  | some (.packedChainError e) => packedIndirectErrorToU8 e
  | _                          => 0

def faultReasonToken : QueueFaultReason → String
  | .availJumpBeyondQueueSize ..     => "avail_jump_beyond_queue_size"
  | .availHeadOutOfBounds ..         => "avail_head_oob"
  | .duplicateInFlightId ..          => "duplicate_inflight_id"
  | .inFlightCapacityExceeded ..     => "inflight_capacity_exceeded"
  | .slotAlreadyDeviceOwned ..       => "slot_already_device_owned"
  | .invalidNotificationPayload ..   => "invalid_notification_payload"
  | .invalidNotificationWrap ..      => "invalid_notification_wrap"
  | .splitChainError e =>
    match e with
    | .indexOutOfBounds ..          => "chain_index_oob"
    | .oracleFault ..               => "chain_missing_desc"
    | .unnegotiatedIndirect ..      => "unnegotiated_indirect"
    | .indirectWithNext ..          => "indirect_with_next"
    | .invalidIndirectTableLen ..   => "invalid_indirect_len"
    | .invalidIndirectTableRange .. => "invalid_indirect_range"
    | .nestedIndirectForbidden ..   => "nested_indirect"
    | .indirectIndexOutOfBounds ..  => "indirect_index_oob"
    | .directInOrderViolation ..    => "split_inorder_non_sequential_next_accepted"
    | .indirectInOrderViolation ..  => "indirect_in_order_violation"
    | .invalidBufferRange ..        => "invalid_buffer_range"
    | .writeOrderViolation ..       => "write_order_violation"
    | .totalLengthOverflow ..       => "total_len_overflow"
    | .loopOrLimitExceeded ..       => "loop_or_limit_exceeded"
  | .packedChainError e =>
    match e with
    | .indexOutOfBounds ..          => "packed_index_oob"
    | .oracleFault ..               => "packed_missing_desc"
    | .midChainNotAvailable ..      => "mid_chain_not_available"
    | .unnegotiatedIndirect ..      => "unnegotiated_indirect"
    | .indirectInChainedList ..     => "indirect_in_chained_list"
    | .invalidIndirectTableLen ..   => "invalid_indirect_len"
    | .invalidIndirectTableRange .. => "invalid_indirect_range"
    | .indirectIndexOutOfBounds ..  => "indirect_index_oob"
    | .invalidIndirectEntryFlags .. => "invalid_indirect_entry_flags"
    | .invalidBufferRange ..        => "invalid_buffer_range"
    | .writeOrderViolation ..       => "write_order_violation"
    | .loopOrLimitExceeded ..       => "loop_or_limit_exceeded"
  | .chainLimitExceeded ..           => "chain_limit_exceeded"
  | .bufferAliasesRing               => "buffer_aliases_ring"
  | .bufferSelfAliasing              => "buffer_self_aliasing"
  | .invalidCompletionId ..          => "invalid_completion_id"
  | .inOrderCompletionViolation ..   => "in_order_violation"
  | .writeExceedsWritableCapacity .. => "used_len_exceeds_writable_cap"
  | .writeLengthOverflow32 ..        => "write_len_overflow_u32"
  | .usedFlagsNonZeroWithEventIdx .. => "used_flags_nonzero_event_idx"
  | .invalidUsedFlags ..             => "invalid_used_flags"
  | .invalidAvailFlags ..            => "invalid_avail_flags"

/-- Structured per-step verdict serialized to `VERDICT ...` and mirrored by `lv_step_verdict`. -/
structure SessionStepVerdict where
  outcome     : StepOutcomeCode
  needsReset  : Bool
  fault       : UInt8
  obligation  : SplitNotifyObligation3
  err         : UInt8
  clauses     : UInt16 × UInt16 × UInt16 × UInt16
  usedId      : UInt32
  usedLen     : UInt32
  writableCap : UInt32
  reason      : String
  deriving DecidableEq, Repr

def clampNatToU32 (n : Nat) : UInt32 :=
  if n >= U32_MOD then UInt32.ofNat (U32_MOD - 1) else UInt32.ofNat n

def SessionStepVerdict.formatWire (v : SessionStepVerdict) : String :=
  let nr := if v.needsReset then "1" else "0"
  let (c0, c1, c2, c3) := v.clauses
  s!"VERDICT outcome={v.outcome.toUInt8.toNat} needs_reset={nr} fault={v.fault.toNat} obligation={v.obligation.toCode.toNat} err={v.err.toNat} clauses={c0.toNat},{c1.toNat},{c2.toNat},{c3.toNat} used_id={v.usedId.toNat} used_len={v.usedLen.toNat} writable_cap={v.writableCap.toNat} reason={v.reason}"

def mkProtocolErrVerdict (errCode : UInt8) (reason : String) : SessionStepVerdict :=
  { outcome     := .protocolErr
    needsReset  := false
    fault       := 0
    obligation  := .may
    err         := errCode
    clauses     := (LV_CLAUSE_EMPTY, LV_CLAUSE_EMPTY, LV_CLAUSE_EMPTY, LV_CLAUSE_EMPTY)
    usedId      := 0
    usedLen     := 0
    writableCap := 0
    reason      := reason }

/-- Policy flags decoded from `policy_flags_u32` (`bit0=strict_oasis`, `bit1=enforce_rw_order`,
    `bit2=allow_zero_len_desc`, `bit3=require_pow2`). -/
structure SessionPolicy where
  strictOasis      : Bool
  enforceRwOrder   : Bool
  allowZeroLenDesc : Bool
  requirePow2      : Bool
  queuePolicy      : QueuePolicy
  deriving DecidableEq, Repr

def decodeSessionPolicy (flags : UInt32) : SessionPolicy :=
  let bits := flags.toNat
  let strictOasis    := (bits &&& 1) != 0
  let enforceRwOrder := (bits &&& 2) != 0
  let allowZeroLen   := (bits &&& 4) != 0
  let requirePow2    := (bits &&& 8) != 0
  { strictOasis      := strictOasis
    enforceRwOrder   := enforceRwOrder
    allowZeroLenDesc := allowZeroLen
    requirePow2      := requirePow2
    queuePolicy := {
      chainPolicy              := ChainPolicy.oasis (strictOasis && enforceRwOrder)
      maxChainDescriptors      := none
      checkAvailIdxBounds      := strictOasis
      checkDriverEventParams   := strictOasis
      checkPackedNotifyPayload := strictOasis
      forbidBufferRingAliasing := strictOasis
      forbidBufferSelfAliasing := strictOasis
      forbidInFlightCollision  := true
    } }

/-- Decode OASIS VIRTIO 1.4 feature bits from a 64-bit negotiated feature mask:
    - bit 28: `VIRTIO_F_INDIRECT_DESC`
    - bit 29: `VIRTIO_F_EVENT_IDX`
    - bit 34: `VIRTIO_F_RING_PACKED`
    - bit 35: `VIRTIO_F_IN_ORDER` -/
def decodeVqFeaturesU64 (bits : Nat) : VqFeatures :=
  { indirectDesc := (bits &&& (1 <<< 28)) != 0
    eventIdx     := (bits &&& (1 <<< 29)) != 0
    ringPacked   := (bits &&& (1 <<< 34)) != 0
    inOrder      := (bits &&& (1 <<< 35)) != 0 }

/-- Descriptor update targeting either a direct Packed ring slot or a 1-level indirect table. -/
inductive PackedDescUpdate where
  | direct (slot : Nat) (desc : PackedDesc)
  | indirect (headSlotOpt : Option Nat) (subIdx : Nat) (desc : PackedDesc)
  deriving DecidableEq, Repr

/-- Persistent per-queue inspector session state supporting both Split (§2.7) and Packed (§2.8). -/
structure InspectorSession where
  isPacked             : Bool
  cfg                  : VqConfig
  ram                  : RamLayout
  policy               : SessionPolicy
  dev                  : SplitDevState
  packedDev            : PackedDevState
  driverViolated       : Bool
  obsNeedsResetLatched : Bool
  descTable            : Array (Option SplitDesc)
  /-- Unkeyed indirect entries (`idx + 32768`): one table shared by the whole queue. -/
  indTable             : List (Nat × SplitDesc)
  /-- Keyed by the index of the INDIRECT descriptor, which can differ from the chain head. -/
  splitIndTables       : Array (List (Nat × SplitDesc))
  availRing            : Array (Option (BitVec 16))
  packedDescRing       : Array PackedDesc
  packedIndTables      : List (Option Nat × List (Nat × PackedDesc))
  deriving Repr

/-- Construct a fresh initial `InspectorSession` for `cfg` (`isPacked` selects §2.8 vs §2.7). -/
def mkInitialInspectorSession
    (isPacked : Bool) (cfg : VqConfig) (ram : RamLayout) (pol : SessionPolicy) : InspectorSession :=
  let cfg' := if isPacked then { cfg with features := { cfg.features with ringPacked := true } } else cfg
  { isPacked             := isPacked
    cfg                  := cfg'
    ram                  := ram
    policy               := pol
    dev                  := initSplitDevState cfg'
    packedDev            := initPackedDevState cfg'
    driverViolated       := false
    obsNeedsResetLatched := false
    descTable            := if isPacked then #[] else Array.replicate cfg'.size none
    indTable             := []
    splitIndTables       := if isPacked then #[] else Array.replicate cfg'.size []
    availRing            := if isPacked then #[] else Array.replicate cfg'.size none
    packedDescRing       := if isPacked then Array.replicate cfg'.size zeroPackedDesc else #[]
    packedIndTables      := [] }

/-- Reset an existing `InspectorSession` back to its post-init state (`SESSION_RESET`). -/
def resetInspectorSession (sess : InspectorSession) : InspectorSession :=
  mkInitialInspectorSession sess.isPacked sess.cfg sess.ram sess.policy

/-- Mutable session table threaded across CLI lines in `Main.lean` and `lv_so_dispatch_line`. -/
structure SessionStore where
  nextId   : Nat := 1
  sessions : List (Nat × InspectorSession) := []
  deriving Repr

namespace SessionStore

def find? (store : SessionStore) (sid : Nat) : Option InspectorSession :=
  (store.sessions.find? (fun p => p.1 == sid)).map Prod.snd

def insert (store : SessionStore) (sid : Nat) (sess : InspectorSession) : SessionStore :=
  { store with sessions := (sid, sess) :: store.sessions.filter (fun p => p.1 != sid) }

def erase (store : SessionStore) (sid : Nat) : SessionStore :=
  { store with sessions := store.sessions.filter (fun p => p.1 != sid) }

def alloc (store : SessionStore) (sess : InspectorSession) : SessionStore × Nat :=
  let sid := store.nextId
  ({ nextId := sid + 1, sessions := (sid, sess) :: store.sessions }, sid)

end SessionStore

/-! ## 2. Zero-Copy `ByteArray` Parsers for `SESSION_*` Wire Commands -/

/-- Contiguous `[lo, hi)` view into a UTF-8 `ByteArray` avoiding per-token string allocations. -/
structure ByteSlice where
  bs : ByteArray
  lo : Nat
  hi : Nat

private def isWsByte (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0D || b == 0x0A || b == 0x00

def trimByteSlice (s : ByteSlice) : ByteSlice :=
  let rec trimLo (i : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => i
    | f + 1 =>
      if i < s.hi && isWsByte (s.bs.get! i) then trimLo (i + 1) f else i
  let lo' := trimLo s.lo (s.hi - s.lo)
  let rec trimHi (j : Nat) (fuel : Nat) : Nat :=
    match fuel with
    | 0 => j
    | f + 1 =>
      if lo' < j && isWsByte (s.bs.get! (j - 1)) then trimHi (j - 1) f else j
  let hi' := trimHi s.hi (s.hi - lo')
  { bs := s.bs, lo := lo', hi := hi' }

def sliceEqAscii (s : ByteSlice) (lit : String) : Bool :=
  let lbs := lit.toUTF8
  let n := lbs.size
  if s.hi - s.lo != n then
    false
  else
    let rec go (k : Nat) (fuel : Nat) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if s.bs.get! (s.lo + k) == lbs.get! k then go (k + 1) f else false
    go 0 n

private def sliceIsDashOrNone (raw : ByteSlice) : Bool :=
  let s := trimByteSlice raw
  s.hi ≤ s.lo || sliceEqAscii s "-" || sliceEqAscii s "NONE"

/-- Split a UTF-8 `ByteArray` on ASCII whitespace in a single linear pass. -/
partial def splitWsSlices (bs : ByteArray) : List ByteSlice :=
  let n := bs.size
  let rec go (i : Nat) (tokStart : Option Nat) (accRev : List ByteSlice) : List ByteSlice :=
    if i >= n then
      let accRev' := match tokStart with
        | none => accRev
        | some st => { bs := bs, lo := st, hi := n } :: accRev
      accRev'.reverse
    else
      let b := bs.get! i
      if isWsByte b then
        match tokStart with
        | none => go (i + 1) none accRev
        | some st => go (i + 1) none ({ bs := bs, lo := st, hi := i } :: accRev)
      else
        match tokStart with
        | none => go (i + 1) (some i) accRev
        | some _ => go (i + 1) tokStart accRev
  go 0 none []

private def hexByteVal? (b : UInt8) : Option Nat :=
  if 0x30 ≤ b && b ≤ 0x39 then some (b - 0x30).toNat
  else if 0x61 ≤ b && b ≤ 0x66 then some (10 + (b - 0x61).toNat)
  else if 0x41 ≤ b && b ≤ 0x46 then some (10 + (b - 0x41).toNat)
  else none

/-- Parse a decimal or `0x`/`0X` hexadecimal `Nat` directly from a `ByteSlice` with zero allocations. -/
def parseSliceNat? (raw : ByteSlice) : Option Nat :=
  let s := trimByteSlice raw
  let len := s.hi - s.lo
  if len == 0 then
    none
  else if len ≥ 2 && s.bs.get! s.lo == 0x30 &&
      (s.bs.get! (s.lo + 1) == 0x78 || s.bs.get! (s.lo + 1) == 0x58) then
    if len == 2 then
      none
    else
      let rec goHex (i : Nat) (acc : Nat) (fuel : Nat) : Option Nat :=
        match fuel with
        | 0 => some acc
        | f + 1 =>
          match hexByteVal? (s.bs.get! i) with
          | none => none
          | some d => goHex (i + 1) (acc * 16 + d) f
      goHex (s.lo + 2) 0 (len - 2)
  else
    let rec goDec (i : Nat) (acc : Nat) (fuel : Nat) : Option Nat :=
      match fuel with
      | 0 => some acc
      | f + 1 =>
        let b := s.bs.get! i
        if 0x30 ≤ b && b ≤ 0x39 then
          goDec (i + 1) (acc * 10 + (b - 0x30).toNat) f
        else
          none
    goDec s.lo 0 len

/-- Parse a non-negative integer formatted in decimal or `0x`/`0X` hexadecimal. -/
def parseDecOrHexNat? (raw : String) : Option Nat :=
  let bs := raw.toUTF8
  parseSliceNat? { bs := bs, lo := 0, hi := bs.size }

private def parseBool01Slice? (raw : ByteSlice) : Option Bool :=
  let s := trimByteSlice raw
  if s.hi - s.lo != 1 then none
  else
    let b := s.bs.get! s.lo
    if b == 0x30 then some false
    else if b == 0x31 then some true
    else none

private def parseU16NatSlice? (raw : ByteSlice) : Option Nat := do
  let n ← parseSliceNat? raw
  if n < U16_MOD then some n else none

private def parseU16Slice? (raw : ByteSlice) : Option (BitVec 16) := do
  let n ← parseU16NatSlice? raw
  some (BitVec.ofNat 16 n)

private def parseU32NatSlice? (raw : ByteSlice) : Option Nat := do
  let n ← parseSliceNat? raw
  if n < U32_MOD then some n else none

private def parseU32Slice? (raw : ByteSlice) : Option UInt32 := do
  let n ← parseU32NatSlice? raw
  some (UInt32.ofNat n)

private def parseU64NatSlice? (raw : ByteSlice) : Option Nat := do
  let n ← parseSliceNat? raw
  if n < U64_MOD then some n else none

private def parseLenU64Slice? (raw : ByteSlice) : Option Nat := do
  let n ← parseSliceNat? raw
  if n ≤ U64_MOD then some n else none

/-- Find the first index of byte `sep` within `[start, stop)`. -/
private def findByteInRange? (bs : ByteArray) (sep : UInt8) (start stop : Nat) : Option Nat :=
  let rec go (i : Nat) (fuel : Nat) : Option Nat :=
    match fuel with
    | 0 => none
    | f + 1 =>
      if bs.get! i == sep then some i else go (i + 1) f
  if start < stop then go start (stop - start) else none

/-- Split a `ByteSlice` on `':'` (`0x3A`) into exactly 2 sub-slices. -/
private def splitColon2? (raw : ByteSlice) : Option (ByteSlice × ByteSlice) := do
  let s := trimByteSlice raw
  let c1 ← findByteInRange? s.bs 0x3A s.lo s.hi
  if (findByteInRange? s.bs 0x3A (c1 + 1) s.hi).isSome then
    none
  else
    some ({ bs := s.bs, lo := s.lo, hi := c1 },
          { bs := s.bs, lo := c1 + 1, hi := s.hi })

/-- Split a `ByteSlice` on `':'` (`0x3A`) into 2 or 3 sub-slices. -/
private def splitColon2Or3? (raw : ByteSlice) : Option (ByteSlice × ByteSlice × Option ByteSlice) := do
  let s := trimByteSlice raw
  let c1 ← findByteInRange? s.bs 0x3A s.lo s.hi
  match findByteInRange? s.bs 0x3A (c1 + 1) s.hi with
  | none =>
    some ({ bs := s.bs, lo := s.lo, hi := c1 },
          { bs := s.bs, lo := c1 + 1, hi := s.hi },
          none)
  | some c2 =>
    if (findByteInRange? s.bs 0x3A (c2 + 1) s.hi).isSome then
      none
    else
      some ({ bs := s.bs, lo := s.lo, hi := c1 },
            { bs := s.bs, lo := c1 + 1, hi := c2 },
            some { bs := s.bs, lo := c2 + 1, hi := s.hi })

/-- Split a `ByteSlice` on `':'` (`0x3A`) into exactly 5 sub-slices. -/
private def splitColon5? (raw : ByteSlice) :
    Option (ByteSlice × ByteSlice × ByteSlice × ByteSlice × ByteSlice) := do
  let s := trimByteSlice raw
  let c1 ← findByteInRange? s.bs 0x3A s.lo s.hi
  let c2 ← findByteInRange? s.bs 0x3A (c1 + 1) s.hi
  let c3 ← findByteInRange? s.bs 0x3A (c2 + 1) s.hi
  let c4 ← findByteInRange? s.bs 0x3A (c3 + 1) s.hi
  if (findByteInRange? s.bs 0x3A (c4 + 1) s.hi).isSome then
    none
  else
    some ({ bs := s.bs, lo := s.lo, hi := c1 },
          { bs := s.bs, lo := c1 + 1, hi := c2 },
          { bs := s.bs, lo := c2 + 1, hi := c3 },
          { bs := s.bs, lo := c3 + 1, hi := c4 },
          { bs := s.bs, lo := c4 + 1, hi := s.hi })

/-- Map-accumulate comma-delimited sub-slices in a single `O(bytes)` tail-recursive pass. -/
private partial def mapCommaSlices? {α : Type} (raw : ByteSlice) (f : ByteSlice → Option α) : Option (List α) :=
  if sliceIsDashOrNone raw then
    some []
  else
    let s := trimByteSlice raw
    let rec go (segLo : Nat) (i : Nat) (accRev : List α) : Option (List α) :=
      if i >= s.hi then
        match f { bs := s.bs, lo := segLo, hi := s.hi } with
        | none => none
        | some v => some (v :: accRev).reverse
      else if s.bs.get! i == 0x2C then
        match f { bs := s.bs, lo := segLo, hi := i } with
        | none => none
        | some v => go (i + 1) (i + 1) (v :: accRev)
      else
        go segLo (i + 1) accRev
    go s.lo s.lo []

/-- Parse `base:len,...` (or `-`/`NONE`) into `List GuestRange`, checking 64-bit non-overflow. -/
private def parseColonRangesSlice? (raw : ByteSlice) : Option (List GuestRange) :=
  mapCommaSlices? raw fun item => do
    let (bS, lS) ← splitColon2? item
    let base ← parseU64NatSlice? bS
    let len ← parseLenU64Slice? lS
    if base + len ≤ U64_MOD then
      some { addr := base, len := len }
    else
      none

/-- Parse a plain index or `slot@idx`. The numeric parser rejects extra separators. -/
private def parseDescIndexToken? (s : ByteSlice) : Option (Option Nat × Nat) := do
  match findByteInRange? s.bs 0x40 s.lo s.hi with
  | none =>
    let idx ← parseU16NatSlice? s
    some (none, idx)
  | some pos =>
    let slot ← parseU16NatSlice? { s with hi := pos }
    let idx ← parseU16NatSlice? { s with lo := pos + 1 }
    some (some slot, idx)

inductive SplitDescUpdate where
  | direct (idx : Nat) (desc : SplitDesc)
  | indirect (slot : Option Nat) (idx : Nat) (desc : SplitDesc)
  deriving Repr

/-- Split indices are direct, unkeyed indirect (32768 + i), or keyed indirect (slot@i). -/
private def parseSessionDescsSlice? (raw : ByteSlice) : Option (List SplitDescUpdate) :=
  mapCommaSlices? raw fun item => do
    let (idxS, addrS, lenS, flS, nxtS) ← splitColon5? item
    let addr ← parseU64NatSlice? addrS
    let len ← parseU32NatSlice? lenS
    let flags ← parseU16NatSlice? flS
    let next ← parseU16NatSlice? nxtS
    let d : SplitDesc :=
      { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len,
        flags := BitVec.ofNat 16 flags, next := BitVec.ofNat 16 next }
    match ← parseDescIndexToken? idxS with
    | (some slot, sub) =>
      if slot >= MAX_QUEUE_SIZE || sub >= MAX_QUEUE_SIZE then none
      else some (.indirect (some slot) sub d)
    | (none, idx) =>
      if idx >= MAX_QUEUE_SIZE then some (.indirect none (idx - MAX_QUEUE_SIZE) d)
      else some (.direct idx d)

/-- Parse `-` or `idx:addr:len:id:flags,...` (or `slot@subIdx:addr:len:id:flags,...`) for Packed descriptors. -/
private def parsePackedDescsSlice? (raw : ByteSlice) : Option (List PackedDescUpdate) :=
  mapCommaSlices? raw fun item => do
    let (idxS, addrS, lenS, idS, flS) ← splitColon5? item
    let addr ← parseU64NatSlice? addrS
    let len ← parseU32NatSlice? lenS
    let bid ← parseU16NatSlice? idS
    let flags ← parseU16NatSlice? flS
    let d : PackedDesc := { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len, id := BitVec.ofNat 16 bid, flags := BitVec.ofNat 16 flags }
    match ← parseDescIndexToken? idxS with
    | (some slot, sub) => some (.indirect (some slot) sub d)
    | (none, idx) =>
      if idx >= MAX_QUEUE_SIZE then
        some (.indirect none (idx - MAX_QUEUE_SIZE) d)
      else
        some (.direct idx d)

/-- Parse `-` or `slot:head,...`. -/
private def parseSessionAvailRingSlice? (raw : ByteSlice) : Option (List (Nat × BitVec 16)) :=
  mapCommaSlices? raw fun item => do
    let (slS, hdS) ← splitColon2? item
    let slot ← parseU16NatSlice? slS
    let head ← parseU16Slice? hdS
    some (slot, head)

/-- Parse `-` or `id:len,...` for Split used-ring observations. -/
private def parseSessionUsedObsSlice? (raw : ByteSlice) : Option (List (Nat × Nat)) :=
  mapCommaSlices? raw fun item => do
    let (idS, lenS) ← splitColon2? item
    let uid ← parseU32NatSlice? idS
    let ulen ← parseU32NatSlice? lenS
    some (uid, ulen)

/-- Parse `-` or `id:len[,...]` (also accepting `id:len:slots`) for Packed used-descriptor observations. -/
private def parsePackedUsedObsSlice? (raw : ByteSlice) : Option (List (Nat × Nat × Option Nat)) :=
  mapCommaSlices? raw fun item => do
    let (idS, lenS, slotsOptS) ← splitColon2Or3? item
    let uid ← parseU32NatSlice? idS
    let ulen ← parseU32NatSlice? lenS
    match slotsOptS with
    | none => some (uid, ulen, none)
    | some slS =>
      let sl ← parseU16NatSlice? slS
      if sl == 0 then none else some (uid, ulen, some sl)

/-- Parse optional Packed kick payload (`-` / `NONE` / `off:wrap` / `off_wrap_u16`). -/
private def parsePackedKickSlice? (raw : ByteSlice) : Option (Option (Nat × Bool)) :=
  if sliceIsDashOrNone raw then
    some none
  else
    match splitColon2? raw with
    | some (offS, wrapS) => do
      let off ← parseU16NatSlice? offS
      let wrap ← parseBool01Slice? wrapS
      some (some (off, wrap))
    | none => do
      let raw16 ← parseU16NatSlice? raw
      some (some (raw16 % MAX_QUEUE_SIZE, decide (raw16 ≥ MAX_QUEUE_SIZE)))

/-! ## 3. Split Policy-Parameterized & Permissive Chain Helpers -/

private def lookupDirectDesc (tbl : Array (Option SplitDesc)) : StepIdx → Nat → Option SplitDesc :=
  fun _ idx => (tbl[idx]?).join

private def lookupIndDesc (entries : List (Nat × SplitDesc)) : StepIdx → Nat → Option SplitDesc :=
  oracleOfSplitList entries

/-- Follow NEXT to the INDIRECT descriptor. Bound the walk in case the chain loops. -/
private def splitIndirectSlot? (cfg : VqConfig) (tbl : Array (Option SplitDesc)) (head : Nat) : Option Nat :=
  let rec go : Nat → Nat → Option Nat
    | 0, _ => none
    | fuel + 1, idx =>
      if idx >= cfg.size then none
      else do
        let d ← (tbl[idx]?).join
        if d.isIndirect then some idx
        else if d.hasNext then go fuel d.next.toNat
        else none
  go cfg.size head

/-- Check whether any buffer descriptor visited along a Split chain has `len = 0` when `!allowZeroLenDesc`. -/
private def walkHasZeroLenBuffer
    (cfg : VqConfig) (tbl : Array (Option SplitDesc)) (indEntries : List (Nat × SplitDesc))
    (fuel : Nat) (currIdx : Nat) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    match (tbl[currIdx]?).join with
    | none => false
    | some d =>
      if d.isIndirect then
        if cfg.features.indirectDesc && !d.hasNext && d.len.toNat > 0 && d.len.toNat % splitDescStride == 0 then
          let tableEntries := d.len.toNat / splitDescStride
          let rec walkInd : Nat → Nat → Bool
            | 0, _ => false
            | f + 1, i =>
              if i >= tableEntries then false
              else
                match lookupIndDesc indEntries 0 i with
                | none => false
                | some idesc =>
                  if idesc.len == 0 then true
                  else if idesc.hasNext then walkInd f idesc.next.toNat
                  else false
          walkInd (min (fuel' + 1) tableEntries) 0
        else
          false
      else if d.len == 0 then
        true
      else if d.hasNext then
        walkHasZeroLenBuffer cfg tbl indEntries fuel' d.next.toNat
      else
        false

/-- Relaxed RW-order Split chain walker used when `policy.enforceRwOrder = false`. -/
private def walkSplitChainRelaxRw
    (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (fuel : Nat) (step : StepIdx) (currIdx : Nat)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) :
    Except SplitIndirectError ValidatedChain :=
  match fuel with
  | 0 => .error (.loopOrLimitExceeded step)
  | fuel' + 1 =>
    if currIdx >= cfg.size then
      .error (.indexOutOfBounds currIdx cfg.size)
    else
      match directRd step currIdx with
      | none => .error (.oracleFault step currIdx)
      | some d =>
        if d.isIndirect then
          if !cfg.features.indirectDesc then
            .error (.unnegotiatedIndirect step currIdx)
          else if d.hasNext then
            .error (.indirectWithNext step currIdx)
          else if d.len.toNat == 0 || d.len.toNat % splitDescStride != 0 then
            .error (.invalidIndirectTableLen step currIdx d.len.toNat)
          else if !ram.validRange d.toRange then
            .error (.invalidIndirectTableRange step currIdx d.toRange)
          else
            let tableEntries := d.len.toNat / splitDescStride
            let indFuel := min (fuel' + 1) tableEntries
            let rec walkInd (f : Nat) (stIdx : Nat) (i : Nat)
                (rAcc wAcc : List GuestRange) (tot : Nat) :
                Except SplitIndirectError ValidatedChain :=
              match f with
              | 0 => .error (.loopOrLimitExceeded stIdx)
              | f' + 1 =>
                if i >= tableEntries then
                  .error (.indirectIndexOutOfBounds stIdx i tableEntries)
                else
                  match indRd stIdx i with
                  | none => .error (.oracleFault stIdx i)
                  | some idesc =>
                    if idesc.isIndirect then
                      .error (.nestedIndirectForbidden stIdx i)
                    else if cfg.features.inOrder && idesc.hasNext && decide (idesc.next.toNat != i + 1) then
                      .error (.indirectInOrderViolation stIdx i idesc.next.toNat)
                    else
                      let segOk := if idesc.len.toNat > 0 then ram.validRange idesc.toRange else true
                      if !segOk then
                        .error (.invalidBufferRange stIdx i idesc.toRange)
                      else
                        let newTot := tot + idesc.len.toNat
                        if newTot > U32_MOD then
                          .error (.totalLengthOverflow stIdx newTot)
                        else
                          let rAcc' := if !idesc.isWrite && idesc.len.toNat > 0 then rAcc ++ [idesc.toRange] else rAcc
                          let wAcc' := if idesc.isWrite && idesc.len.toNat > 0 then wAcc ++ [idesc.toRange] else wAcc
                          if idesc.hasNext then
                            walkInd f' (stIdx + 1) idesc.next.toNat rAcc' wAcc' newTot
                          else
                            .ok { readable := rAcc', writable := wAcc', totalBytes := newTot,
                                  stepsVisited := stIdx, indirectTableRange := some d.toRange }
            walkInd indFuel (step + 1) 0 readAcc writeAcc totalBytes
        else if cfg.features.inOrder && !splitRingInOrderNextOk cfg.size currIdx d then
          .error (.directInOrderViolation step currIdx d.next.toNat)
        else
          let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true
          if !segOk then
            .error (.invalidBufferRange step currIdx d.toRange)
          else
            let newTotal := totalBytes + d.len.toNat
            if newTotal > U32_MOD then
              .error (.totalLengthOverflow step newTotal)
            else
              let readAcc'  := if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc
              let writeAcc' := if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc
              if d.hasNext then
                walkSplitChainRelaxRw cfg ram directRd indRd fuel' (step + 1) d.next.toNat readAcc' writeAcc' newTotal
              else
                .ok { readable := readAcc', writable := writeAcc', totalBytes := newTotal, stepsVisited := step + 1 }

/-- Validate a Split chain under `SessionPolicy` (`enforceRwOrder`, `allowZeroLenDesc`, `chainPolicy`). -/
def validateSessionSplitChain
    (cfg : VqConfig) (ram : RamLayout) (pol : SessionPolicy)
    (tbl : Array (Option SplitDesc)) (indEntries : List (Nat × SplitDesc))
    (head : Nat) : Except (QueueFaultReason × UInt8) ValidatedChain := do
  if !pol.allowZeroLenDesc && walkHasZeroLenBuffer cfg tbl indEntries cfg.size head then
    .error (.splitChainError (.invalidBufferRange 0 head ⟨0, 0⟩), 20)
  else
    let directRd := lookupDirectDesc tbl
    let indRd    := lookupIndDesc indEntries
    let res :=
      if pol.enforceRwOrder then
        chainSpecWithIndirect pol.queuePolicy.chainPolicy cfg ram directRd indRd head
      else
        walkSplitChainRelaxRw cfg ram directRd indRd cfg.size 0 head [] [] 0
    match res with
    | .error err => .error (.splitChainError err, splitIndirectErrorToU8 err)
    | .ok vc =>
      let indRegOpt := vc.indirectTableRange
      if pol.queuePolicy.forbidBufferRingAliasing &&
          (!splitChainRingDisjoint cfg vc || !splitIndirectTableRingDisjoint cfg indRegOpt) then
        .error (.bufferAliasesRing, 0)
      else if pol.queuePolicy.forbidBufferSelfAliasing &&
          (!chainWritableNoSelfAlias vc.readable vc.writable ||
           !indirectTableWritableDisjoint vc.writable indRegOpt) then
        .error (.bufferSelfAliasing, 0)
      else
        .ok vc

/-- Permissive extraction of guest-authorized writable (`VIRTQ_DESC_F_WRITE`) Split RAM intervals
    for confinement auditing after `driver_violated = 1` is latched. -/
def extractPermissiveWritable
    (cfg : VqConfig) (ram : RamLayout)
    (tbl : Array (Option SplitDesc)) (indEntries : List (Nat × SplitDesc))
    (head : Nat) : List GuestRange × Nat :=
  let rec goInd (fuel : Nat) (tableEntries : Nat) (idx : Nat) (acc : List GuestRange) : List GuestRange :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if idx >= tableEntries then acc
      else
        match lookupIndDesc indEntries 0 idx with
        | none => acc
        | some d =>
          if d.isIndirect then acc
          else
            let acc' := if d.isWrite && d.len.toNat > 0 && ram.validRange d.toRange then acc ++ [d.toRange] else acc
            if d.hasNext then goInd f tableEntries d.next.toNat acc' else acc'
  let rec goDir (fuel : Nat) (idx : Nat) (acc : List GuestRange) : List GuestRange :=
    match fuel with
    | 0 => acc
    | f + 1 =>
      if idx >= cfg.size then acc
      else
        match (tbl[idx]?).join with
        | none => acc
        | some d =>
          if d.isIndirect then
            if cfg.features.indirectDesc && d.len.toNat > 0 && d.len.toNat % splitDescStride == 0 && ram.validRange d.toRange then
              let nEnt := d.len.toNat / splitDescStride
              goInd (min (f + 1) nEnt) nEnt 0 acc
            else
              acc
          else
            let acc' := if d.isWrite && d.len.toNat > 0 && ram.validRange d.toRange then acc ++ [d.toRange] else acc
            if d.hasNext then goDir f d.next.toNat acc' else acc'
  let ws := goDir cfg.size head []
  (ws, totalRangeBytes ws)

/-! ## 4. Packed (§2.8) Policy-Parameterized & Permissive Chain Helpers -/

private def lookupPackedDirectDesc
    (ring : Array PackedDesc) (ignoreWrap : Bool) (expWrap : Bool) : StepIdx → Nat → Option PackedDesc :=
  fun _ idx =>
    match ring[idx]? with
    | none => none
    | some d =>
      if !ignoreWrap then
        some d
      else
        -- Streaming multi-lap mode: normalize non-zero descriptors to `expWrap`.
        if d.addr == 0#64 && d.len == 0#32 && d.flags == 0#16 then
          some d
        else
          some { d with flags := packedEncodeAvailFlags d.flags expWrap }

private def lookupPackedIndEntries
    (tables : List (Option Nat × List (Nat × PackedDesc))) (headSlot : Nat) : List (Nat × PackedDesc) :=
  match tables.find? (fun p => p.1 == some headSlot) with
  | some (_, entries) => entries
  | none =>
    match tables.find? (fun p => p.1 == none) with
    | some (_, entries) => entries
    | none => []

private def walkPackedHasZeroLenBuffer
    (cfg : VqConfig) (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (fuel : Nat) (step : StepIdx) (cur : PackedIndex) : Bool :=
  match fuel with
  | 0 => false
  | fuel' + 1 =>
    if cur.index >= cfg.size then false
    else
      match directRd step cur.index with
      | none => false
      | some d =>
        if !d.isAvailable cur.wrapCounter then false
        else if d.isIndirect then
          if step == 0 && cfg.features.indirectDesc && !d.hasNext && d.len.toNat > 0 && d.len.toNat % packedDescStride == 0 then
            let nEnt := d.len.toNat / packedDescStride
            let rec goInd : Nat → Nat → Bool
              | 0, _ => false
              | f + 1, i =>
                if i >= nEnt then false
                else
                  match indRd (i + 1) i with
                  | none => false
                  | some idesc =>
                    if idesc.len == 0#32 then true else goInd f (i + 1)
            goInd (min (fuel' + 1) nEnt) 0
          else
            false
        else if d.len == 0#32 then
          true
        else if d.hasNext then
          walkPackedHasZeroLenBuffer cfg directRd indRd fuel' (step + 1) (cur.stepOne cfg.size)
        else
          false

/-- Relaxed RW-order Packed chain walker used when `policy.enforceRwOrder = false`. -/
private def walkPackedChainRelaxRw
    (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) : Except PackedIndirectError (Option ValidatedPackedChain) :=
  if cfg.size == 0 then
    .error (.loopOrLimitExceeded 0)
  else if avail.index >= cfg.size then
    .error (.indexOutOfBounds avail.index cfg.size)
  else
    match directRd 0 avail.index with
    | none => .error (.oracleFault 0 avail.index)
    | some d =>
      if !d.isAvailable avail.wrapCounter then
        .ok none
      else if d.isIndirect then
        if !cfg.features.indirectDesc then
          .error (.unnegotiatedIndirect 0 avail.index)
        else if d.hasNext then
          .error (.indirectInChainedList 0 avail.index)
        else if d.len.toNat == 0 || d.len.toNat % packedDescStride != 0 then
          .error (.invalidIndirectTableLen 0 avail.index d.len.toNat)
        else
          let tableEntries := d.len.toNat / packedDescStride
          if tableEntries > cfg.size then
            .error (.loopOrLimitExceeded tableEntries)
          else if !ram.validRange d.toRange then
            .error (.invalidIndirectTableRange 0 avail.index d.toRange)
          else
            let rec goInd (rem : Nat) (step : StepIdx) (indIdx : Nat)
                (rAcc wAcc : List GuestRange) (tot : Nat) :
                Except PackedIndirectError ValidatedPackedChain :=
              match rem with
              | 0 =>
                .ok { wireId := d.id, readable := rAcc, writable := wAcc, totalBytes := tot,
                      nextAvail := avail.stepOne cfg.size, stepsVisited := tableEntries,
                      indirectTableRange := some d.toRange }
              | rem' + 1 =>
                if indIdx >= tableEntries then
                  .error (.indirectIndexOutOfBounds step indIdx tableEntries)
                else
                  match indRd step indIdx with
                  | none => .error (.oracleFault step indIdx)
                  | some idesc =>
                    if !packedIndirectEntryDeviceFlagsOk idesc then
                      .error (.invalidIndirectEntryFlags step indIdx idesc.flags)
                    else
                      let segOk := if idesc.len.toNat > 0 then ram.validRange idesc.toRange else true
                      if !segOk then
                        .error (.invalidBufferRange step indIdx idesc.toRange)
                      else
                        let rAcc' := if !idesc.isWrite && idesc.len.toNat > 0 then rAcc ++ [idesc.toRange] else rAcc
                        let wAcc' := if idesc.isWrite && idesc.len.toNat > 0 then wAcc ++ [idesc.toRange] else wAcc
                        goInd rem' (step + 1) (indIdx + 1) rAcc' wAcc' (tot + idesc.len.toNat)
            match goInd tableEntries 1 0 [] [] 0 with
            | .ok vc => .ok (some vc)
            | .error e => .error e
      else
        let rec goDir (fuel : Nat) (step : StepIdx) (curr : PackedIndex)
            (rAcc wAcc : List GuestRange) (tot : Nat) :
            Except PackedIndirectError (Option ValidatedPackedChain) :=
          match fuel with
          | 0 => .error (.loopOrLimitExceeded step)
          | fuel' + 1 =>
            if curr.index >= cfg.size then
              .error (.indexOutOfBounds curr.index cfg.size)
            else
              match directRd step curr.index with
              | none => .error (.oracleFault step curr.index)
              | some cd =>
                if !cd.isAvailable curr.wrapCounter then
                  if step == 0 then .ok none else .error (.midChainNotAvailable step curr.index)
                else if cd.isIndirect then
                  if !cfg.features.indirectDesc then .error (.unnegotiatedIndirect step curr.index)
                  else .error (.indirectInChainedList step curr.index)
                else
                  let segOk := if cd.len.toNat > 0 then ram.validRange cd.toRange else true
                  if !segOk then
                    .error (.invalidBufferRange step curr.index cd.toRange)
                  else
                    let rAcc' := if !cd.isWrite && cd.len.toNat > 0 then rAcc ++ [cd.toRange] else rAcc
                    let wAcc' := if cd.isWrite && cd.len.toNat > 0 then wAcc ++ [cd.toRange] else wAcc
                    let nextIdx := curr.stepOne cfg.size
                    if cd.hasNext then
                      goDir fuel' (step + 1) nextIdx rAcc' wAcc' (tot + cd.len.toNat)
                    else
                      .ok (some { wireId := cd.id, readable := rAcc', writable := wAcc',
                                  totalBytes := tot + cd.len.toNat, nextAvail := nextIdx,
                                  stepsVisited := step + 1 })
        goDir cfg.size 0 avail [] [] 0

/-- Validate a Packed chain starting at `avail` under `SessionPolicy`. -/
def validateSessionPackedChain
    (cfg : VqConfig) (ram : RamLayout) (pol : SessionPolicy)
    (ring : Array PackedDesc) (indTables : List (Option Nat × List (Nat × PackedDesc)))
    (ignoreWrap : Bool) (avail : PackedIndex) :
    Except (QueueFaultReason × UInt8) (Option ValidatedPackedChain) := do
  let directRd := lookupPackedDirectDesc ring ignoreWrap avail.wrapCounter
  let indRd    := oracleOfPackedList (lookupPackedIndEntries indTables avail.index)
  if !pol.allowZeroLenDesc && walkPackedHasZeroLenBuffer cfg directRd indRd cfg.size 0 avail then
    .error (.packedChainError (.invalidBufferRange 0 avail.index ⟨0, 0⟩), 20)
  else
    let res :=
      if pol.enforceRwOrder then
        packedChainSpecWithIndirect pol.queuePolicy.chainPolicy cfg ram directRd indRd avail
      else
        walkPackedChainRelaxRw cfg ram directRd indRd avail
    match res with
    | .error err => .error (.packedChainError err, packedIndirectErrorToU8 err)
    | .ok none => .ok none
    | .ok (some vc) =>
      let indRegOpt := vc.indirectTableRange
      if pol.queuePolicy.forbidBufferRingAliasing &&
          (!packedChainRingDisjoint cfg vc || !packedIndirectTableRingDisjoint cfg indRegOpt) then
        .error (.bufferAliasesRing, 0)
      else if pol.queuePolicy.forbidBufferSelfAliasing &&
          (!chainWritableNoSelfAlias vc.readable vc.writable ||
           !indirectTableWritableDisjoint vc.writable indRegOpt) then
        .error (.bufferSelfAliasing, 0)
      else
        .ok (some vc)

/-- Permissive extraction of guest-authorized writable (`VIRTQ_DESC_F_WRITE`) Packed RAM intervals
    and `(bufferId, slotCount, nextAvail)` for confinement auditing when a chain has driver violations. -/
def extractPermissivePackedChain
    (cfg : VqConfig) (ram : RamLayout)
    (ring : Array PackedDesc) (indTables : List (Option Nat × List (Nat × PackedDesc)))
    (ignoreWrap : Bool) (avail : PackedIndex) : Option (BitVec 16 × Nat × PackedIndex × List GuestRange × Nat) :=
  let directRd := lookupPackedDirectDesc ring ignoreWrap avail.wrapCounter
  match directRd 0 avail.index with
  | none => none
  | some d0 =>
    if !d0.isAvailable avail.wrapCounter then
      none
    else if d0.isIndirect then
      let indEntries := lookupPackedIndEntries indTables avail.index
      let indRd := oracleOfPackedList indEntries
      let len := d0.len.toNat
      let nEnt :=
        if cfg.features.indirectDesc && len > 0 && len % packedDescStride == 0 then
          min (len / packedDescStride) cfg.size
        else 0
      let rec goInd (rem : Nat) (i : Nat) (acc : List GuestRange) : List GuestRange :=
        match rem with
        | 0 => acc
        | r + 1 =>
          match indRd (i + 1) i with
          | none => acc
          | some idesc =>
            if idesc.isIndirect then acc
            else
              let acc' := if idesc.isWrite && idesc.len > 0 && ram.validRange idesc.toRange then acc ++ [idesc.toRange] else acc
              goInd r (i + 1) acc'
      let ws := goInd nEnt 0 []
      let nxt := avail.stepOne cfg.size
      some (d0.id, 1, nxt, ws, totalRangeBytes ws)
    else
      let rec goDir (fuel : Nat) (slots : Nat) (cur : PackedIndex) (lastId : BitVec 16) (acc : List GuestRange) :
          BitVec 16 × Nat × PackedIndex × List GuestRange :=
        match fuel with
        | 0 => (lastId, slots, cur, acc)
        | f + 1 =>
          match directRd slots cur.index with
          | none => (lastId, slots, cur, acc)
          | some d =>
            if slots > 0 && !d.isAvailable cur.wrapCounter then
              (lastId, slots, cur, acc)
            else if d.isIndirect then
              let nxt := cur.stepOne cfg.size
              (d.id, slots + 1, nxt, acc)
            else
              let acc' := if d.isWrite && d.len > 0 && ram.validRange d.toRange then acc ++ [d.toRange] else acc
              let nxt := cur.stepOne cfg.size
              if d.hasNext && f > 0 then
                goDir f (slots + 1) nxt d.id acc'
              else
                (d.id, slots + 1, nxt, acc')
      let (bid, slotCnt, nxt, ws) := goDir cfg.size 0 avail d0.id []
      let effSlots := if slotCnt == 0 then 1 else slotCnt
      let effNext  := if slotCnt == 0 then avail.stepOne cfg.size else nxt
      some (bid, effSlots, effNext, ws, totalRangeBytes ws)

/-! ## 5. Stateful Split & Packed Step Evaluators -/

private def lookupAvailSlot
    (ringArr : Array (Option (BitVec 16))) (qSize : Nat) (cursor : BitVec 16) : Option (BitVec 16) :=
  (ringArr[cursor.toNat % qSize]?).join

private def pushUniqueRanges (acc : List GuestRange) (rs : List GuestRange) : List GuestRange :=
  rs.foldl (fun cur r => if cur.contains r then cur else r :: cur) acc

private def collectExposedPendingWritable
    (cfg : VqConfig) (ram : RamLayout)
    (tbl : Array (Option SplitDesc)) (indFor : Nat → List (Nat × SplitDesc))
    (ringArr : Array (Option (BitVec 16)))
    (nextAvail availIdx : BitVec 16) : List GuestRange :=
  let pending := min (availIdx - nextAvail).toNat cfg.size
  let rec go (fuel : Nat) (cur : BitVec 16) (acc : List GuestRange) : List GuestRange :=
    match fuel with
    | 0 => acc.reverse
    | f + 1 =>
      match lookupAvailSlot ringArr cfg.size cur with
      | none => acc.reverse
      | some hd =>
        let (ws, _) := extractPermissiveWritable cfg ram tbl (indFor hd.toNat) hd.toNat
        go f (cur + 1) (pushUniqueRanges acc ws)
  go pending nextAvail []

private def collectExposedPackedWritable
    (cfg : VqConfig) (ram : RamLayout)
    (ring : Array PackedDesc) (indTables : List (Option Nat × List (Nat × PackedDesc)))
    (avail : PackedIndex) : List GuestRange :=
  let rec go (fuelChains : Nat) (slotsUsed : Nat) (cur : PackedIndex) (acc : List GuestRange) : List GuestRange :=
    match fuelChains with
    | 0 => acc.reverse
    | f + 1 =>
      if slotsUsed >= cfg.size then
        acc.reverse
      else
        match extractPermissivePackedChain cfg ram ring indTables false cur with
        | none => acc.reverse
        | some (_, slCnt, nxt, ws, _) =>
          go f (slotsUsed + slCnt) nxt (pushUniqueRanges acc ws)
  go cfg.size 0 avail []

/-- Core pure evaluator for Split `SESSION_STEP` updating `InspectorSession` and producing `SessionStepVerdict`. -/
def stepInspectorSession
    (sess : InspectorSession)
    (drvViolArg : Bool)
    (availFlags availIdx usedEvent : BitVec 16)
    (stepDescs : List SplitDescUpdate)
    (stepAvail : List (Nat × BitVec 16))
    (usedObs : List (Nat × Nat))
    (dirtyRanges : List GuestRange)
    (irqFired obsNeedsReset : Bool) : InspectorSession × SessionStepVerdict :=
  if sess.isPacked then
    (sess, mkProtocolErrVerdict 42 "session_mode_mismatch")
  else
    let cfg := sess.cfg
    let ram := sess.ram
    let pol := sess.policy
    let latchedViol := sess.driverViolated || drvViolArg

    -- 1. Apply descriptors first so changing a table pointer never discards this step's entries.
    --    Rewriting a descriptor drops its slot's keyed table unless it still points to the same
    --    table (indirect, same address and length), so a reused slot never sees an old table.
    let (descTable, keyed0) := stepDescs.foldl (fun (arr, keyed) upd =>
      match upd with
      | .direct idx d =>
        if idx < cfg.size then
          let sameTable :=
            match (arr[idx]?).join with
            | some old => old.isIndirect && d.isIndirect && old.addr == d.addr && old.len == d.len
            | none => false
          let keyed' := if sameTable || idx >= keyed.size then keyed else keyed.set! idx []
          (arr.set! idx (some d), keyed')
        else (arr, keyed)
      | .indirect _ _ _ => (arr, keyed)) (sess.descTable, sess.splitIndTables)
    let (indTable, splitIndTables) := stepDescs.foldl (fun (inds, keyed) upd =>
      match upd with
      | .direct _ _ => (inds, keyed)
      | .indirect none subIdx d =>
        ((subIdx, d) :: inds.filter (fun p => p.1 != subIdx), keyed)
      | .indirect (some slot) subIdx d =>
        if slot < keyed.size then
          let cur := keyed[slot]!
          (inds, keyed.set! slot ((subIdx, d) :: cur.filter (fun p => p.1 != subIdx)))
        else (inds, keyed)) (sess.indTable, keyed0)
    -- A chain without a keyed table (unkeyed trace, or slot just reused) uses the unkeyed table.
    let indFor (head : Nat) :=
      match splitIndirectSlot? cfg descTable head with
      | none => indTable
      | some slot =>
        let entries := (splitIndTables[slot]?).getD []
        if entries.isEmpty then indTable else entries
    let availRing := stepAvail.foldl (fun arr (slot, hd) =>
      arr.set! (slot % cfg.size) (some hd)) sess.availRing

    let sessShadow : InspectorSession :=
      { sess with
        driverViolated := latchedViol
        descTable      := descTable
        indTable       := indTable
        splitIndTables := splitIndTables
        availRing      := availRing }

    let dirtyOps := dirtyRanges.map FastConsumerMemOp.discardRange

    -- 2. Handle previously latched device `DEVICE_NEEDS_RESET`.
    if sess.obsNeedsResetLatched then
      let inFlWritable := sess.dev.inFlight.flatMap SplitInFlightReq.writable
      if !consumerAccessTraceCheckFast [] inFlWritable dirtyOps then
        (sessShadow,
         { outcome := .safetyOrContractBug, needsReset := true, fault := 0, obligation := .may,
           err := 31, clauses := (53, 62, LV_CLAUSE_EMPTY, 51), usedId := 0, usedLen := 0, writableCap := 0,
           reason := "dirty_outside_writable" })
      else if !usedObs.isEmpty then
        let (u0, l0) := usedObs.head?.getD (0, 0)
        (sessShadow,
         { outcome := .safetyOrContractBug, needsReset := true, fault := 0, obligation := .may,
           err := 35, clauses := (53, LV_CLAUSE_EMPTY, 63, 51),
           usedId := clampNatToU32 u0, usedLen := clampNatToU32 l0, writableCap := 0,
           reason := "used_after_needs_reset" })
      else if !obsNeedsReset && !latchedViol then
        (sessShadow,
         { outcome := .specViolation, needsReset := true, fault := 0, obligation := .may,
           err := 36, clauses := (53, LV_CLAUSE_EMPTY, LV_CLAUSE_EMPTY, 51),
           usedId := 0, usedLen := 0, writableCap := 0,
           reason := "needs_reset_cleared_without_reset" })
      else
        (sessShadow,
         { outcome := if latchedViol then .driverViolationTolerated else .ok,
           needsReset := true, fault := faultReasonToU8 sess.dev.faultReason, obligation := .may,
           err := 0, clauses := (53, LV_CLAUSE_EMPTY, LV_CLAUSE_EMPTY, 51),
           usedId := 0, usedLen := 0, writableCap := 0,
           reason := if latchedViol then "driver_violation_tolerated" else "halted_needs_reset" })
    else
      -- 3. Active Split queue step: reconstruct pops & completions across `usedObs`.
      let st0 := sess.dev
      let initPending := (availIdx - st0.nextAvail).toNat
      let streamingMultiLap := usedObs.length > cfg.size
      let initFault : Option (QueueFaultReason × UInt8) :=
        if !streamingMultiLap && pol.queuePolicy.checkAvailIdxBounds && initPending > cfg.size then
          some (.availJumpBeyondQueueSize availIdx st0.nextAvail cfg.size, 0)
        else if pol.queuePolicy.checkDriverEventParams && !splitDevCheckAvailFlagsOk availFlags then
          some (.invalidAvailFlags availFlags, 0)
        else
          none

      let popOneSlot (curSt : SplitDevState) (curFault : Option (QueueFaultReason × UInt8)) :
          Option (SplitDevState × Option (QueueFaultReason × UInt8) × BitVec 16) :=
        match lookupAvailSlot availRing cfg.size curSt.nextAvail with
        | none => none
        | some availHead =>
          if latchedViol then
            if availHead.toNat >= cfg.size then
              some ({ curSt with nextAvail := curSt.nextAvail + 1 },
                    curFault.orElse (fun () => some (.availHeadOutOfBounds availHead.toNat cfg.size, 0)),
                    availHead)
            else
              let (ws, wCap) := extractPermissiveWritable cfg ram descTable (indFor availHead.toNat) availHead.toNat
              let req : SplitInFlightReq :=
                { headIdx := availHead, readable := [], writable := ws, writableCap := wCap, stepsVisited := 1 }
              let filtered := curSt.inFlight.filter (fun r => r.headIdx != availHead)
              some ({ curSt with nextAvail := curSt.nextAvail + 1, inFlight := filtered ++ [req] },
                    curFault, availHead)
          else if availHead.toNat >= cfg.size then
            let f := curFault.orElse (fun () => some (.availHeadOutOfBounds availHead.toNat cfg.size, 0))
            some ({ curSt with nextAvail := curSt.nextAvail + 1 }, f, availHead)
          else if pol.queuePolicy.forbidInFlightCollision && curSt.inFlight.length >= cfg.size then
            let f := curFault.orElse (fun () => some (.inFlightCapacityExceeded curSt.inFlight.length cfg.size, 0))
            some ({ curSt with nextAvail := curSt.nextAvail + 1 }, f, availHead)
          else if pol.queuePolicy.forbidInFlightCollision && curSt.inFlight.any (fun r => r.headIdx == availHead) then
            let f := curFault.orElse (fun () => some (.duplicateInFlightId availHead.toNat, 0))
            some ({ curSt with nextAvail := curSt.nextAvail + 1 }, f, availHead)
          else
            match validateSessionSplitChain cfg ram pol descTable (indFor availHead.toNat) availHead.toNat with
            | .ok vc =>
              let crossOk :=
                !pol.queuePolicy.forbidBufferSelfAliasing || splitCrossReqNoAlias curSt.inFlight vc
              let f' :=
                if crossOk then curFault
                else curFault.orElse (fun () => some (.bufferSelfAliasing, 0))
              let req : SplitInFlightReq :=
                { headIdx      := availHead
                  readable     := vc.readable
                  writable     := vc.writable
                  writableCap  := totalRangeBytes vc.writable
                  stepsVisited := vc.stepsVisited }
              some ({ curSt with nextAvail := curSt.nextAvail + 1, inFlight := curSt.inFlight ++ [req] },
                    f', availHead)
            | .error (fReason, fSub) =>
              let (ws, wCap) := extractPermissiveWritable cfg ram descTable (indFor availHead.toNat) availHead.toNat
              let req : SplitInFlightReq :=
                { headIdx := availHead, readable := [], writable := ws, writableCap := wCap, stepsVisited := 1 }
              let filtered := curSt.inFlight.filter (fun r => r.headIdx != availHead)
              some ({ curSt with nextAvail := curSt.nextAvail + 1, inFlight := filtered ++ [req] },
                    curFault.orElse (fun () => some (fReason, fSub)), availHead)

      let maxTotalPops := if streamingMultiLap then usedObs.length + cfg.size else
        if latchedViol then min (if initPending == 0 then 0 else cfg.size) (max initPending cfg.size)
        else min initPending cfg.size

      let rec popUntilHead (fuel : Nat) (popsUsed : Nat) (target : BitVec 16)
          (curSt : SplitDevState) (curFault : Option (QueueFaultReason × UInt8)) :
          SplitDevState × Option (QueueFaultReason × UInt8) × Nat :=
        match fuel with
        | 0 => (curSt, curFault, popsUsed)
        | f + 1 =>
          if popsUsed >= maxTotalPops then
            (curSt, curFault, popsUsed)
          else if !streamingMultiLap && !(latchedViol && initPending > cfg.size) && curSt.nextAvail == availIdx then
            (curSt, curFault, popsUsed)
          else
            match popOneSlot curSt curFault with
            | none => (curSt, curFault, popsUsed)
            | some (st1, fault1, poppedHead) =>
              if poppedHead == target then
                (st1, fault1, popsUsed + 1)
              else
                popUntilHead f (popsUsed + 1) target st1 fault1

      -- A used element whose `len` exceeds its buffer's writable capacity does not stop the
      -- step: the device did return the buffer, so the completion is applied and the rest of
      -- the step is checked and committed as usual, keeping the session in step with the ring
      -- (otherwise later steps report faults that never happened, e.g.
      -- `avail_jump_beyond_queue_size`). The first such violation becomes the step's verdict,
      -- unless a write falls outside the authorized buffers.
      -- This holds only when the batch can be reconstructed: an unknown or duplicate used id
      -- (or, for split rings, a batch consuming more than was published) still rejects the
      -- step, leaving the queue cursors and in-flight requests unchanged (the step's shadow
      -- table updates and latch flags are kept, as for any rejected step).
      let rec processUsedObs
          : List (Nat × Nat) → SplitDevState → Option (QueueFaultReason × UInt8) → Nat →
              List GuestRange → (UInt32 × UInt32 × UInt32) → UInt16 → Option SessionStepVerdict →
              Except SessionStepVerdict
                (SplitDevState × Option (QueueFaultReason × UInt8) × List GuestRange × (UInt32 × UInt32 × UInt32) × UInt16 ×
                 Option SessionStepVerdict)
        | [], curSt, curFault, _, authWRev, lastStats, popClause, lenErr =>
          .ok (curSt, curFault, authWRev.reverse, lastStats, popClause, lenErr)
        | (uid, ulen) :: rest, curSt, curFault, popsUsed, authWRev, _, popClause, lenErr =>
          if uid >= cfg.size then
            .error {
              outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 13, obligation := .may,
              err := 30, clauses := (13, LV_CLAUSE_EMPTY, 63, 51),
              usedId := clampNatToU32 uid, usedLen := clampNatToU32 ulen, writableCap := 0,
              reason := "oob_used_id" }
          else
            let targetHead := BitVec.ofNat 16 uid
            let (stAfterPop, faultAfterPop, popsUsed') :=
              match curSt.inFlight.find? (fun r => r.headIdx == targetHead) with
              | some _ => (curSt, curFault, popsUsed)
              | none => popUntilHead cfg.size popsUsed targetHead curSt curFault
            match stAfterPop.inFlight.find? (fun r => r.headIdx == targetHead) with
            | none =>
              .error {
                outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 13, obligation := .may,
                err := 30, clauses := (15, LV_CLAUSE_EMPTY, 63, 51),
                usedId := clampNatToU32 uid, usedLen := clampNatToU32 ulen, writableCap := 0,
                reason := "unpopped_or_dup_used_id" }
            | some req =>
              let wCapU32 := clampNatToU32 req.writableCap
              let lenErr' : Option SessionStepVerdict :=
                if lenErr.isSome || ulen <= req.writableCap then lenErr
                else some {
                  outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 15, obligation := .may,
                  err := 32, clauses := (22, 6, 63, 51),
                  usedId := clampNatToU32 uid, usedLen := clampNatToU32 ulen, writableCap := wCapU32,
                  reason := "used_len_exceeds_writable_cap" }
              do
                let inOrdFault :=
                  if !latchedViol && cfg.features.inOrder &&
                      (stAfterPop.inFlight.head?.map SplitInFlightReq.headIdx != some targetHead) then
                    let expId := ((stAfterPop.inFlight.head?.map SplitInFlightReq.headIdx).getD 0).toNat
                    faultAfterPop.orElse (fun () => some (.inOrderCompletionViolation expId uid, 0))
                  else
                    faultAfterPop
                let stComp : SplitDevState :=
                  { stAfterPop with
                    nextUsed            := stAfterPop.nextUsed + 1
                    completedSinceCheck := stAfterPop.completedSinceCheck + 1
                    inFlight            := stAfterPop.inFlight.erase req }
                let authWRev' :=
                  if dirtyRanges.isEmpty then authWRev
                  else pushUniqueRanges authWRev req.writable
                let c0' : UInt16 :=
                  if cfg.features.indirectDesc &&
                      (splitIndirectSlot? cfg descTable targetHead.toNat).isSome then 14
                  else if !req.readable.isEmpty && !req.writable.isEmpty then 5
                  else if cfg.features.inOrder then 9
                  else 8
                processUsedObs rest stComp inOrdFault popsUsed'
                  authWRev' (clampNatToU32 uid, clampNatToU32 ulen, wCapU32)
                  (if popClause == 29 then c0' else popClause) lenErr'

      match processUsedObs usedObs st0 initFault 0 [] (0, 0, 0) 29 none with
      | .error errVerdict =>
        let sess' := { sessShadow with obsNeedsResetLatched := sess.obsNeedsResetLatched || obsNeedsReset }
        (sess', errVerdict)
      | .ok (stAfterUsed, faultAfterUsed, completedWritable, (lastUid, lastUlen, lastWcap), c0Base, lenErr) =>
        let postPending := (availIdx - stAfterUsed.nextAvail).toNat
        if streamingMultiLap && postPending > cfg.size then
          let sess' := { sessShadow with obsNeedsResetLatched := sess.obsNeedsResetLatched || obsNeedsReset }
          (sess',
           { outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 13, obligation := .may,
             err := 30, clauses := (15, LV_CLAUSE_EMPTY, 63, 51),
             usedId := lastUid, usedLen := lastUlen, writableCap := lastWcap,
             reason := "unpopped_or_dup_used_id" })
        else
          -- 4. Fast `O(#intervals)` guest-RAM write confinement audit (`consumerAccessTraceCheckFast`).
          let inFlWritable :=
            if dirtyRanges.isEmpty then []
            else stAfterUsed.inFlight.flatMap SplitInFlightReq.writable
          let exposedWritable :=
            if dirtyRanges.isEmpty then []
            else collectExposedPendingWritable cfg ram descTable indFor availRing stAfterUsed.nextAvail availIdx
          let authorizedWritable := completedWritable ++ inFlWritable ++ exposedWritable
          let memConfined :=
            dirtyRanges.isEmpty || consumerAccessTraceCheckFast [] authorizedWritable dirtyOps
          -- 5. If `usedObs` is empty and `!latchedViol`, check whether pending `avail` slot has a fault.
          let finalSpecFault : Option (QueueFaultReason × UInt8) :=
            if !usedObs.isEmpty || latchedViol || faultAfterUsed.isSome then
              faultAfterUsed
            else if initPending > 0 && initPending ≤ cfg.size && (obsNeedsReset || pol.strictOasis) then
              match lookupAvailSlot availRing cfg.size stAfterUsed.nextAvail with
              | none => none
              | some hd =>
                if hd.toNat >= cfg.size then
                  some (.availHeadOutOfBounds hd.toNat cfg.size, 0)
                else
                  match validateSessionSplitChain cfg ram pol descTable (indFor hd.toNat) hd.toNat with
                  | .ok _ => none
                  | .error fe => some fe
            else
              faultAfterUsed

          -- 6. Pre-transition 3-valued notification obligation BEFORE resetting `completedSinceCheck := 0`!
          let rawObligation := splitStatefulNotifyObligation stAfterUsed availFlags usedEvent
          let c3 := splitNotifyClauseId cfg stAfterUsed availFlags rawObligation
          let stPostNotify : SplitDevState :=
            { stAfterUsed with
              lastCheckedUsed     := stAfterUsed.nextUsed
              completedSinceCheck := 0
              needsReset          := stAfterUsed.needsReset || obsNeedsReset || finalSpecFault.isSome
              faultReason         := stAfterUsed.faultReason.orElse (fun () => finalSpecFault.map Prod.fst) }

          let sessNext : InspectorSession :=
            { sessShadow with
              dev                  := stPostNotify
              obsNeedsResetLatched := sess.obsNeedsResetLatched || obsNeedsReset }

          -- A write outside the authorized buffers is reported ahead of a used-len violation:
          -- the stray write is the actual corruption, and an oversized `len` in the same batch
          -- must not hide it. Either way the step is committed.
          if !memConfined then
            (sessNext,
             { outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 0, obligation := .may,
               err := 31,
               clauses := (c0Base, 62, if usedObs.isEmpty then LV_CLAUSE_EMPTY else 22, 51),
               usedId := lastUid, usedLen := lastUlen, writableCap := lastWcap,
               reason := "dirty_outside_writable" })
          else
            let c1 : UInt16 :=
              if !dirtyRanges.isEmpty then
                if authorizedWritable.length > 1 then 3 else 6
              else if !usedObs.isEmpty then 6
              else LV_CLAUSE_EMPTY
            let c2 : UInt16 :=
              if usedObs.isEmpty then LV_CLAUSE_EMPTY
              else if cfg.features.inOrder then 52
              else if lastUlen == 0 then 21
              else 22

            let effNeedsReset := obsNeedsReset || stPostNotify.needsReset
            let faultU8 : UInt8 :=
              match finalSpecFault with
              | some (_, 20) => 20
              | some (fr, _) => faultReasonToU8 (some fr)
              | none         => faultReasonToU8 stPostNotify.faultReason
            let subErrU8 : UInt8 :=
              match finalSpecFault with
              | some (_, sub) => if sub != 0 then sub else faultReasonSubErr (finalSpecFault.map Prod.fst)
              | none          => 0

            if let some lenVerdict := lenErr then (sessNext, lenVerdict)
            else if latchedViol then
              (sessNext,
               { outcome     := .driverViolationTolerated
                 needsReset  := effNeedsReset
                 fault       := faultU8
                 obligation  := .may
                 err         := subErrU8
                 clauses     := (c0Base, c1, c2, c3)
                 usedId      := lastUid
                 usedLen     := lastUlen
                 writableCap := lastWcap
                 reason      := "driver_violation_tolerated" })
            else
              match finalSpecFault with
              | some (fReason, fSub) =>
                let cFault : UInt16 := if fSub == 20 then 5 else splitFaultClauseId fReason
                if obsNeedsReset && usedObs.isEmpty then
                  (sessNext,
                   { outcome     := .driverViolationTolerated
                     needsReset  := true
                     fault       := faultU8
                     obligation  := .may
                     err         := subErrU8
                     clauses     := (cFault, 53, c2, c3)
                     usedId      := lastUid
                     usedLen     := lastUlen
                     writableCap := lastWcap
                     reason      := "fault_latched_needs_reset" })
                else
                  (sessNext,
                   { outcome     := .specViolation
                     needsReset  := effNeedsReset
                     fault       := faultU8
                     obligation  := rawObligation
                     err         := subErrU8
                     clauses     := (cFault, c1, 53, c3)
                     usedId      := lastUid
                     usedLen     := lastUlen
                     writableCap := lastWcap
                     reason      := faultReasonToken fReason })
              | none =>
                if obsNeedsReset then
                  (sessNext,
                   { outcome     := .specViolation
                     needsReset  := true
                     fault       := 0
                     obligation  := rawObligation
                     err         := 37
                     clauses     := (53, c1, c2, c3)
                     usedId      := lastUid
                     usedLen     := lastUlen
                     writableCap := lastWcap
                     reason      := "unexpected_needs_reset" })
                else if rawObligation == .must && !irqFired then
                  (sessNext,
                   { outcome     := .safetyOrContractBug
                     needsReset  := false
                     fault       := 0
                     obligation  := .must
                     err         := 33
                     clauses     := (c0Base, c1, c2, 63)
                     usedId      := lastUid
                     usedLen     := lastUlen
                     writableCap := lastWcap
                     reason      := "missed_must_irq" })
                else if rawObligation == .mustNot && irqFired then
                  (sessNext,
                   { outcome     := .safetyOrContractBug
                     needsReset  := false
                     fault       := 0
                     obligation  := .mustNot
                     err         := 34
                     clauses     := (c0Base, c1, c2, 63)
                     usedId      := lastUid
                     usedLen     := lastUlen
                     writableCap := lastWcap
                     reason      := "spurious_must_not_irq" })
                else
                  (sessNext,
                   { outcome     := .ok
                     needsReset  := false
                     fault       := 0
                     obligation  := rawObligation
                     err         := 0
                     clauses     := (c0Base, c1, c2, c3)
                     usedId      := lastUid
                     usedLen     := lastUlen
                     writableCap := lastWcap
                     reason      := if usedObs.isEmpty then "idle" else "ok" })

/-- Core pure evaluator for Packed `SESSION_STEP_PACKED` (§2.8) updating `InspectorSession`
    and producing `SessionStepVerdict`. -/
def stepPackedInspectorSession
    (sess : InspectorSession)
    (drvViolArg : Bool)
    (evOffWrap evFlagsRaw : BitVec 16)
    (kickOpt : Option (Nat × Bool))
    (stepDescs : List PackedDescUpdate)
    (usedObs : List (Nat × Nat × Option Nat))
    (dirtyRanges : List GuestRange)
    (irqFired obsNeedsReset : Bool) : InspectorSession × SessionStepVerdict :=
  if !sess.isPacked then
    (sess, mkProtocolErrVerdict 42 "session_mode_mismatch")
  else
    let cfg := sess.cfg
    let ram := sess.ram
    let pol := sess.policy
    let latchedViol := sess.driverViolated || drvViolArg

    -- Decode `struct pvirtq_event_suppress` (§2.8.10, §2.8.14)
    let evOff : PackedIndex :=
      { index       := evOffWrap.toNat % MAX_QUEUE_SIZE
        wrapCounter := decide (evOffWrap.toNat ≥ MAX_QUEUE_SIZE) }
    let evMode : RingEventMode :=
      match evFlagsRaw.toNat % 4 with
      | 0 => .Enable
      | 1 => .Disable
      | 2 => .Desc
      | _ => .Reserved
    let evReservedNonZero := evFlagsRaw.toNat >= 4

    -- 1. Apply Packed descriptor ring & indirect table updates (`O(1)` in-place on direct ring).
    let (packedRing, packedInds) := stepDescs.foldl (fun (ring, inds) upd =>
      match upd with
      | .direct slot d =>
        if slot < cfg.size then (ring.set! slot d, inds) else (ring, inds)
      | .indirect keyOpt subIdx d =>
        let curEntries :=
          match inds.find? (fun p => p.1 == keyOpt) with
          | some (_, es) => es
          | none => []
        let nextEntries := (subIdx, d) :: curEntries.filter (fun p => p.1 != subIdx)
        let nextInds := (keyOpt, nextEntries) :: inds.filter (fun p => p.1 != keyOpt)
        (ring, nextInds)) (sess.packedDescRing, sess.packedIndTables)

    let sessShadow : InspectorSession :=
      { sess with
        driverViolated  := latchedViol
        packedDescRing  := packedRing
        packedIndTables := packedInds }

    let dirtyOps := dirtyRanges.map FastConsumerMemOp.discardRange

    -- 2. Handle previously latched device `DEVICE_NEEDS_RESET`.
    if sess.obsNeedsResetLatched then
      let inFlWritable := sess.packedDev.inFlight.flatMap PackedInFlightReq.writable
      if !consumerAccessTraceCheckFast [] inFlWritable dirtyOps then
        (sessShadow,
         { outcome := .safetyOrContractBug, needsReset := true, fault := 0, obligation := .may,
           err := 31, clauses := (60, 62, LV_CLAUSE_EMPTY, 56), usedId := 0, usedLen := 0, writableCap := 0,
           reason := "dirty_outside_writable" })
      else if !usedObs.isEmpty then
        let (u0, l0, _) := usedObs.head?.getD (0, 0, none)
        (sessShadow,
         { outcome := .safetyOrContractBug, needsReset := true, fault := 0, obligation := .may,
           err := 35, clauses := (60, LV_CLAUSE_EMPTY, 63, 56),
           usedId := clampNatToU32 u0, usedLen := clampNatToU32 l0, writableCap := 0,
           reason := "used_after_needs_reset" })
      else if !obsNeedsReset && !latchedViol then
        (sessShadow,
         { outcome := .specViolation, needsReset := true, fault := 0, obligation := .may,
           err := 36, clauses := (60, LV_CLAUSE_EMPTY, LV_CLAUSE_EMPTY, 56),
           usedId := 0, usedLen := 0, writableCap := 0,
           reason := "needs_reset_cleared_without_reset" })
      else
        (sessShadow,
         { outcome := if latchedViol then .driverViolationTolerated else .ok,
           needsReset := true, fault := faultReasonToU8 sess.packedDev.faultReason, obligation := .may,
           err := 0, clauses := (60, LV_CLAUSE_EMPTY, LV_CLAUSE_EMPTY, 56),
           usedId := 0, usedLen := 0, writableCap := 0,
           reason := if latchedViol then "driver_violation_tolerated" else "halted_needs_reset" })
    else
      -- 3. Active Packed queue step: reconstruct pops & completions across `usedObs`.
      let st0 := sess.packedDev
      let streamingMultiLap := usedObs.length > cfg.size

      let kickFault : Option (QueueFaultReason × UInt8) :=
        match kickOpt with
        | none => none
        | some (kOff, kWrap) =>
          if pol.queuePolicy.checkAvailIdxBounds && kOff >= cfg.size then
            some (.invalidNotificationPayload kOff cfg.size, 0)
          else if pol.queuePolicy.checkPackedNotifyPayload &&
              !packedKickPayloadReachable cfg.size st0.usedCursor kOff kWrap then
            some (.invalidNotificationWrap kOff kWrap st0.usedCursor, 0)
          else
            none

      let initFault : Option (QueueFaultReason × UInt8) :=
        kickFault.orElse (fun () =>
          if pol.queuePolicy.checkDriverEventParams &&
              (!packedDevCheckEventParamsOk cfg.features cfg.size evMode evOff ||
               (pol.strictOasis && evReservedNonZero)) then
            some (.invalidAvailFlags evFlagsRaw, 0)
          else
            none)

      let popOnePacked (curSt : PackedDevState) (curFault : Option (QueueFaultReason × UInt8)) :
          Option (PackedDevState × Option (QueueFaultReason × UInt8) × Nat) :=
        if latchedViol then
          match extractPermissivePackedChain cfg ram packedRing packedInds streamingMultiLap curSt.availCursor with
          | none => none
          | some (bid, slotCnt, nxtAvail, ws, wCap) =>
            let newSlots := packedChainSlots cfg.size curSt.availCursor.index slotCnt
            let req : PackedInFlightReq :=
              { wireId := bid, headSlot := curSt.availCursor.index, slotCount := slotCnt,
                readable := [], writable := ws, writableCap := wCap }
            let filtered := curSt.inFlight.filter (fun r => r.bufferId != bid.toNat)
            some ({ curSt with
                    availCursor      := nxtAvail
                    inFlight         := filtered ++ [req]
                    deviceOwnedSlots := curSt.deviceOwnedSlots ++ newSlots },
                  curFault, bid.toNat)
        else
          match validateSessionPackedChain cfg ram pol packedRing packedInds streamingMultiLap curSt.availCursor with
          | .ok none => none
          | .ok (some vc) =>
            let rawSlotCnt := packedRingDistance cfg.size curSt.availCursor vc.nextAvail
            let slotCount := if rawSlotCnt == 0 then 1 else rawSlotCnt
            let newSlots := packedChainSlots cfg.size curSt.availCursor.index slotCount
            let totalDescs := vc.stepsVisited
            let f1 : Option (QueueFaultReason × UInt8) :=
              if !deviceChainLimitOk pol.queuePolicy.maxChainDescriptors totalDescs then
                let lim := pol.queuePolicy.maxChainDescriptors.getD cfg.size
                some (.chainLimitExceeded totalDescs lim, 0)
              else if !streamingMultiLap && pol.queuePolicy.forbidInFlightCollision &&
                  curSt.inFlight.length >= cfg.size then
                some (.inFlightCapacityExceeded curSt.inFlight.length cfg.size, 0)
              else if pol.queuePolicy.forbidInFlightCollision &&
                  curSt.inFlight.any (fun r => r.bufferId == vc.bufferId) then
                some (.duplicateInFlightId vc.bufferId, 0)
              else
                match if !streamingMultiLap && pol.queuePolicy.forbidInFlightCollision then
                        newSlots.find? (fun s => curSt.deviceOwnedSlots.contains s)
                      else none with
                | some badSlot => some (.slotAlreadyDeviceOwned badSlot, 0)
                | none =>
                  if pol.queuePolicy.forbidBufferSelfAliasing &&
                      !packedCrossReqNoAlias curSt.inFlight vc then
                    some (.bufferSelfAliasing, 0)
                  else
                    none
            let req : PackedInFlightReq :=
              { wireId      := vc.wireId
                headSlot    := curSt.availCursor.index
                slotCount   := slotCount
                readable    := vc.readable
                writable    := vc.writable
                writableCap := totalRangeBytes vc.writable }
            let filtered :=
              if f1.isSome then curSt.inFlight.filter (fun r => r.bufferId != vc.bufferId)
              else curSt.inFlight
            some ({ curSt with
                    availCursor      := vc.nextAvail
                    inFlight         := filtered ++ [req]
                    deviceOwnedSlots := curSt.deviceOwnedSlots ++ newSlots },
                  curFault.orElse (fun () => f1), vc.bufferId)
          | .error (fReason, fSub) =>
            match extractPermissivePackedChain cfg ram packedRing packedInds streamingMultiLap curSt.availCursor with
            | none => none
            | some (bid, slotCnt, nxtAvail, ws, wCap) =>
              let newSlots := packedChainSlots cfg.size curSt.availCursor.index slotCnt
              let req : PackedInFlightReq :=
                { wireId := bid, headSlot := curSt.availCursor.index, slotCount := slotCnt,
                  readable := [], writable := ws, writableCap := wCap }
              let filtered := curSt.inFlight.filter (fun r => r.bufferId != bid.toNat)
              some ({ curSt with
                      availCursor      := nxtAvail
                      inFlight         := filtered ++ [req]
                      deviceOwnedSlots := curSt.deviceOwnedSlots ++ newSlots },
                    curFault.orElse (fun () => some (fReason, fSub)), bid.toNat)

      let maxTotalPops := if streamingMultiLap then usedObs.length + cfg.size else cfg.size

      let rec popUntilBufferId (fuel : Nat) (popsUsed : Nat) (targetBid : Nat)
          (curSt : PackedDevState) (curFault : Option (QueueFaultReason × UInt8)) :
          PackedDevState × Option (QueueFaultReason × UInt8) × Nat :=
        match fuel with
        | 0 => (curSt, curFault, popsUsed)
        | f + 1 =>
          if popsUsed >= maxTotalPops then
            (curSt, curFault, popsUsed)
          else
            match popOnePacked curSt curFault with
            | none => (curSt, curFault, popsUsed)
            | some (st1, fault1, poppedBid) =>
              if poppedBid == targetBid then
                (st1, fault1, popsUsed + 1)
              else
                popUntilBufferId f (popsUsed + 1) targetBid st1 fault1

      let rec findIndexBufferId (bid : Nat) : List PackedInFlightReq → Nat → Option Nat
        | [], _ => none
        | r :: rs, k => if r.bufferId == bid then some k else findIndexBufferId bid rs (k + 1)

      -- Used-len violations: as for split rings (see `processUsedObs`).
      let rec processPackedUsed
          : List (Nat × Nat × Option Nat) → PackedDevState → Option (QueueFaultReason × UInt8) → Nat →
              List GuestRange → (UInt32 × UInt32 × UInt32) → UInt16 → Option SessionStepVerdict →
              Except SessionStepVerdict
                (PackedDevState × Option (QueueFaultReason × UInt8) × List GuestRange × (UInt32 × UInt32 × UInt32) × UInt16 ×
                 Option SessionStepVerdict)
        | [], curSt, curFault, _, authWRev, lastStats, popClause, lenErr =>
          .ok (curSt, curFault, authWRev.reverse, lastStats, popClause, lenErr)
        | (uid, ulen, optSlots) :: rest, curSt, curFault, popsUsed, authWRev, _, popClause, lenErr =>
          if uid >= U16_MOD then
            .error {
              outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 13, obligation := .may,
              err := 30, clauses := (33, LV_CLAUSE_EMPTY, 63, 56),
              usedId := clampNatToU32 uid, usedLen := clampNatToU32 ulen, writableCap := 0,
              reason := "oob_used_id" }
          else
            let (stAfterPop, faultAfterPop, popsUsed') :=
              match curSt.inFlight.find? (fun r => r.bufferId == uid) with
              | some _ => (curSt, curFault, popsUsed)
              | none => popUntilBufferId cfg.size popsUsed uid curSt curFault
            match findIndexBufferId uid stAfterPop.inFlight 0 with
            | none =>
              .error {
                outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 13, obligation := .may,
                err := 30, clauses := (40, LV_CLAUSE_EMPTY, 63, 56),
                usedId := clampNatToU32 uid, usedLen := clampNatToU32 ulen, writableCap := 0,
                reason := "unpopped_or_dup_used_id" }
            | some reqIdx =>
              let req := (stAfterPop.inFlight[reqIdx]?).getD
                { wireId := BitVec.ofNat 16 uid, headSlot := 0, slotCount := 1, readable := [], writable := [], writableCap := 0 }
              let wCapU32 := clampNatToU32 req.writableCap
              let lenErr' : Option SessionStepVerdict :=
                if lenErr.isSome || ulen <= req.writableCap then lenErr
                else some {
                  outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 15, obligation := .may,
                  err := 32, clauses := (33, 38, 63, 56),
                  usedId := clampNatToU32 uid, usedLen := clampNatToU32 ulen, writableCap := wCapU32,
                  reason := "used_len_exceeds_writable_cap" }
              do
                -- Check `VIRTIO_F_IN_ORDER`: distinguish §2.8.8 coalesced batch vs out-of-order violation!
                let earlierInFlight := stAfterPop.inFlight.take reqIdx
                let earlierCompletedLater :=
                  earlierInFlight.any (fun er => rest.any (fun (laterId, _, _) => laterId == er.bufferId))
                let isBatchCoalesced := cfg.features.inOrder && reqIdx > 0 && !earlierCompletedLater
                let inOrdFault :=
                  if !latchedViol && cfg.features.inOrder && reqIdx > 0 && earlierCompletedLater then
                    let expId := (earlierInFlight.head?.map PackedInFlightReq.bufferId).getD 0
                    faultAfterPop.orElse (fun () => some (.inOrderCompletionViolation expId uid, 0))
                  else
                    faultAfterPop
                let (stComp, batchWritable, expSlotAdv) :=
                  if isBatchCoalesced then
                    let batch := stAfterPop.inFlight.take (reqIdx + 1)
                    let batchSlots := (batch.map PackedInFlightReq.slotCount).sum
                    let nextUsed := stAfterPop.usedCursor.advanceClosed cfg.size batchSlots
                    let releasedSlots := packedChainSlots cfg.size stAfterPop.usedCursor.index batchSlots
                    let stC : PackedDevState :=
                      { stAfterPop with
                        usedCursor          := nextUsed
                        completedSinceCheck := stAfterPop.completedSinceCheck + batchSlots
                        inFlight            := stAfterPop.inFlight.drop (reqIdx + 1)
                        deviceOwnedSlots    := stAfterPop.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s) }
                    (stC, batch.flatMap PackedInFlightReq.writable, batchSlots)
                  else
                    let nextUsed := stAfterPop.usedCursor.advanceClosed cfg.size req.slotCount
                    let releasedSlots := packedChainSlots cfg.size stAfterPop.usedCursor.index req.slotCount
                    let stC : PackedDevState :=
                      { stAfterPop with
                        usedCursor          := nextUsed
                        completedSinceCheck := stAfterPop.completedSinceCheck + req.slotCount
                        inFlight            := stAfterPop.inFlight.erase req
                        deviceOwnedSlots    := stAfterPop.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s) }
                    (stC, req.writable, req.slotCount)
                let slotAdvFault :=
                  match optSlots with
                  | none => inOrdFault
                  | some obsSl =>
                    if !latchedViol && obsSl != expSlotAdv then
                      inOrdFault.orElse (fun () => some (.invalidCompletionId uid, 0))
                    else
                      inOrdFault
                let authWRev' :=
                  if dirtyRanges.isEmpty then authWRev
                  else pushUniqueRanges authWRev batchWritable
                let c0' : UInt16 :=
                  if !packedInds.isEmpty && cfg.features.indirectDesc then 49
                  else if !req.readable.isEmpty && !req.writable.isEmpty then 44
                  else if req.slotCount > 1 then 33
                  else 31
                processPackedUsed rest stComp slotAdvFault popsUsed'
                  authWRev' (clampNatToU32 uid, clampNatToU32 ulen, wCapU32)
                  (if popClause == 41 then c0' else popClause) lenErr'

      match processPackedUsed usedObs st0 initFault 0 [] (0, 0, 0) 41 none with
      | .error errVerdict =>
        let sess' := { sessShadow with obsNeedsResetLatched := sess.obsNeedsResetLatched || obsNeedsReset }
        (sess', errVerdict)
      | .ok (stAfterUsed, faultAfterUsed, completedWritable, (lastUid, lastUlen, lastWcap), c0Base, lenErr) =>
        -- 4. Fast `O(#intervals)` guest-RAM write confinement audit (`consumerAccessTraceCheckFast`).
        let inFlWritable :=
          if dirtyRanges.isEmpty then []
          else stAfterUsed.inFlight.flatMap PackedInFlightReq.writable
        let exposedWritable :=
          if dirtyRanges.isEmpty then []
          else collectExposedPackedWritable cfg ram packedRing packedInds stAfterUsed.availCursor
        let authorizedWritable := completedWritable ++ inFlWritable ++ exposedWritable
        let memConfined :=
          dirtyRanges.isEmpty || consumerAccessTraceCheckFast [] authorizedWritable dirtyOps
        -- 5. If `usedObs` is empty and `!latchedViol`, check whether next Packed chain at `availCursor` faults.
        let finalSpecFault : Option (QueueFaultReason × UInt8) :=
          if !usedObs.isEmpty || latchedViol || faultAfterUsed.isSome then
            faultAfterUsed
          else if obsNeedsReset || pol.strictOasis then
            match validateSessionPackedChain cfg ram pol packedRing packedInds false stAfterUsed.availCursor with
            | .ok _ => none
            | .error fe => some fe
          else
            faultAfterUsed

        -- 6. Pre-transition 3-valued Packed notification obligation BEFORE resetting `completedSinceCheck := 0`!
        let rawObligation := packedSessionNotifyObligation3 stAfterUsed evMode evOff
        let c3 := packedNotifyClauseId cfg stAfterUsed evMode rawObligation
        let stPostNotify : PackedDevState :=
          { stAfterUsed with
            lastCheckedUsed     := stAfterUsed.usedCursor
            completedSinceCheck := 0
            needsReset          := stAfterUsed.needsReset || obsNeedsReset || finalSpecFault.isSome
            faultReason         := stAfterUsed.faultReason.orElse (fun () => finalSpecFault.map Prod.fst) }

        let sessNext : InspectorSession :=
          { sessShadow with
            packedDev            := stPostNotify
            obsNeedsResetLatched := sess.obsNeedsResetLatched || obsNeedsReset }

        -- A write outside the authorized buffers is reported ahead of a used-len violation:
        -- the stray write is the actual corruption, and an oversized `len` in the same batch
        -- must not hide it. Either way the step is committed.
        if !memConfined then
          (sessNext,
           { outcome := .safetyOrContractBug, needsReset := obsNeedsReset, fault := 0, obligation := .may,
             err := 31,
             clauses := (c0Base, 62, if usedObs.isEmpty then LV_CLAUSE_EMPTY else 37, 56),
             usedId := lastUid, usedLen := lastUlen, writableCap := lastWcap,
             reason := "dirty_outside_writable" })
        else
          let c1 : UInt16 :=
            if !dirtyRanges.isEmpty then 38
            else if !usedObs.isEmpty then 38
            else LV_CLAUSE_EMPTY
          let c2 : UInt16 :=
            if usedObs.isEmpty then LV_CLAUSE_EMPTY
            else if cfg.features.inOrder then 59
            else 37

          let effNeedsReset := obsNeedsReset || stPostNotify.needsReset
          let faultU8 : UInt8 :=
            match finalSpecFault with
            | some (_, 20) => 20
            | some (fr, _) => faultReasonToU8 (some fr)
            | none         => faultReasonToU8 stPostNotify.faultReason
          let subErrU8 : UInt8 :=
            match finalSpecFault with
            | some (_, sub) => if sub != 0 then sub else faultReasonSubErr (finalSpecFault.map Prod.fst)
            | none          => 0

          if let some lenVerdict := lenErr then (sessNext, lenVerdict)
          else if latchedViol then
            (sessNext,
             { outcome     := .driverViolationTolerated
               needsReset  := effNeedsReset
               fault       := faultU8
               obligation  := .may
               err         := subErrU8
               clauses     := (c0Base, c1, c2, c3)
               usedId      := lastUid
               usedLen     := lastUlen
               writableCap := lastWcap
               reason      := "driver_violation_tolerated" })
          else
            match finalSpecFault with
            | some (fReason, fSub) =>
              let cFault : UInt16 := if fSub == 20 then 44 else packedFaultClauseId fReason
              if obsNeedsReset && usedObs.isEmpty then
                (sessNext,
                 { outcome     := .driverViolationTolerated
                   needsReset  := true
                   fault       := faultU8
                   obligation  := .may
                   err         := subErrU8
                   clauses     := (cFault, 60, c2, c3)
                   usedId      := lastUid
                   usedLen     := lastUlen
                   writableCap := lastWcap
                   reason      := "fault_latched_needs_reset" })
              else
                (sessNext,
                 { outcome     := .specViolation
                   needsReset  := effNeedsReset
                   fault       := faultU8
                   obligation  := rawObligation
                   err         := subErrU8
                   clauses     := (cFault, c1, 60, c3)
                   usedId      := lastUid
                   usedLen     := lastUlen
                   writableCap := lastWcap
                   reason      := faultReasonToken fReason })
            | none =>
              if obsNeedsReset then
                (sessNext,
                 { outcome     := .specViolation
                   needsReset  := true
                   fault       := 0
                   obligation  := rawObligation
                   err         := 37
                   clauses     := (60, c1, c2, c3)
                   usedId      := lastUid
                   usedLen     := lastUlen
                   writableCap := lastWcap
                   reason      := "unexpected_needs_reset" })
              else if rawObligation == .must && !irqFired then
                (sessNext,
                 { outcome     := .safetyOrContractBug
                   needsReset  := false
                   fault       := 0
                   obligation  := .must
                   err         := 33
                   clauses     := (c0Base, c1, c2, 63)
                   usedId      := lastUid
                   usedLen     := lastUlen
                   writableCap := lastWcap
                   reason      := "missed_must_irq" })
              else if rawObligation == .mustNot && irqFired then
                (sessNext,
                 { outcome     := .safetyOrContractBug
                   needsReset  := false
                   fault       := 0
                   obligation  := .mustNot
                   err         := 34
                   clauses     := (c0Base, c1, c2, 63)
                   usedId      := lastUid
                   usedLen     := lastUlen
                   writableCap := lastWcap
                   reason      := "spurious_must_not_irq" })
              else
                (sessNext,
                 { outcome     := .ok
                   needsReset  := false
                   fault       := 0
                   obligation  := rawObligation
                   err         := 0
                   clauses     := (c0Base, c1, c2, c3)
                   usedId      := lastUid
                   usedLen     := lastUlen
                   writableCap := lastWcap
                   reason      := if usedObs.isEmpty then "idle" else "ok" })

/-! ## 6. Shared `ByteArray` Parsers & Line-Oriented Stateful `SESSION_*` Dispatcher -/

/-- Validate & construct an `InspectorSession` from parsed init slices (`forcePacked` for `SESSION_INIT_PACKED`). -/
def initInspectorSessionSlices (forcePacked : Bool) (args : List ByteSlice) :
    Except String InspectorSession :=
  match args with
  | [qSizeS, featS, descS, drvS, devS, ramS, polS] =>
    match parseSliceNat? qSizeS, parseU64NatSlice? featS, parseU64NatSlice? descS,
          parseU64NatSlice? drvS, parseU64NatSlice? devS, parseColonRangesSlice? ramS,
          parseU32Slice? polS with
    | some qSize, some featRaw, some descGpa, some drvGpa, some devGpa, some ramRanges, some polFlags =>
      let pol := decodeSessionPolicy polFlags
      let decodedFeat := decodeVqFeaturesU64 featRaw
      let isPacked := forcePacked || decodedFeat.ringPacked
      let features := if isPacked then { decodedFeat with ringPacked := true } else decodedFeat
      if qSize == 0 || qSize > MAX_QUEUE_SIZE then
        .error "invalid_queue_size"
      else if pol.requirePow2 && !isPowerOfTwo qSize then
        .error "non_pow2_queue_size"
      else
        let cfg : VqConfig :=
          { size           := qSize
            descAddr       := descGpa
            driverAreaAddr := drvGpa
            deviceAreaAddr := devGpa
            features       := features }
        let ram : RamLayout := { ranges := ramRanges }
        if isPacked then
          if !cfg.packedDescArea.wfCheck || !cfg.packedDriverArea.wfCheck || !cfg.packedDeviceArea.wfCheck then
            .error "ring_u64_overflow"
          else if pol.strictOasis &&
              (descGpa % 16 != 0 || drvGpa % 4 != 0 || devGpa % 4 != 0) then
            .error "unaligned_ring_layout"
          else if pol.strictOasis &&
              (!ram.validRange cfg.packedDescArea ||
               !ram.validRange cfg.packedDriverArea ||
               !ram.validRange cfg.packedDeviceArea) then
            .error "ring_outside_ram"
          else if pol.strictOasis && !cfg.packedAreasDisjoint then
            .error "overlapping_ring_areas"
          else
            .ok (mkInitialInspectorSession true cfg ram pol)
        else
          if !cfg.splitDescArea.wfCheck || !cfg.splitAvailArea.wfCheck || !cfg.splitUsedArea.wfCheck then
            .error "ring_u64_overflow"
          else if pol.strictOasis &&
              (descGpa % 16 != 0 || drvGpa % 2 != 0 || devGpa % 4 != 0) then
            .error "unaligned_ring_layout"
          else if pol.strictOasis &&
              (!ram.validRange cfg.splitDescArea ||
               !ram.validRange cfg.splitAvailArea ||
               !ram.validRange cfg.splitUsedArea) then
            .error "ring_outside_ram"
          else if pol.strictOasis && !cfg.splitAreasDisjoint then
            .error "overlapping_ring_areas"
          else
            .ok (mkInitialInspectorSession false cfg ram pol)
    | _, _, _, _, _, _, _ =>
      .error "invalid_init_args"
  | _ =>
    .error "init_arity_mismatch"

/-- Parse `lv_so_session_init` `ByteArray` args (accepting bare 7-arg init, `SESSION_INIT ...`,
    `SESSION_INIT_PACKED ...`, or `PACKED ...`). -/
def initInspectorSessionBytes (bs : ByteArray) : Except String InspectorSession :=
  match splitWsSlices bs with
  | [] => .error "empty_init_args"
  | first :: rest =>
    if sliceEqAscii first "SESSION_INIT_PACKED" || sliceEqAscii first "PACKED" then
      initInspectorSessionSlices true rest
    else if sliceEqAscii first "SESSION_INIT" || sliceEqAscii first "SPLIT" then
      initInspectorSessionSlices false rest
    else
      initInspectorSessionSlices false (first :: rest)

/-- Evaluate Split step slices (10 tail tokens after `<sid>`) on `sess`. -/
def stepSplitSessionSlices (sess : InspectorSession) (tail : List ByteSlice) :
    InspectorSession × SessionStepVerdict :=
  match tail with
  | [drvViolS, avFlS, avIdxS, uEvS, descsS, avRingS, usedObsS, dirtyS, irqS, nrS] =>
    match parseBool01Slice? drvViolS, parseU16Slice? avFlS, parseU16Slice? avIdxS, parseU16Slice? uEvS,
          parseSessionDescsSlice? descsS, parseSessionAvailRingSlice? avRingS,
          parseSessionUsedObsSlice? usedObsS, parseColonRangesSlice? dirtyS,
          parseBool01Slice? irqS, parseBool01Slice? nrS with
    | some drvViol, some avFl, some avIdx, some uEv,
      some descs, some avRing, some usedObs, some dirty,
      some irqFired, some needsReset =>
      stepInspectorSession sess drvViol avFl avIdx uEv descs avRing usedObs dirty irqFired needsReset
    | _, _, _, _, _, _, _, _, _, _ =>
      (sess, mkProtocolErrVerdict 40 "parse_or_range_error")
  | _ =>
    (sess, mkProtocolErrVerdict 40 "step_arity_mismatch")

/-- Evaluate Packed step slices (8 tail tokens, or 9 tail tokens with `<kick_spec>`) on `sess`. -/
def stepPackedSessionSlices (sess : InspectorSession) (tail : List ByteSlice) :
    InspectorSession × SessionStepVerdict :=
  match tail with
  | [drvViolS, evOffWrapS, evFlS, descsS, usedObsS, dirtyS, irqS, nrS] =>
    match parseBool01Slice? drvViolS, parseU16Slice? evOffWrapS, parseU16Slice? evFlS,
          parsePackedDescsSlice? descsS, parsePackedUsedObsSlice? usedObsS,
          parseColonRangesSlice? dirtyS, parseBool01Slice? irqS, parseBool01Slice? nrS with
    | some drvViol, some evOffWrap, some evFl,
      some descs, some usedObs, some dirty, some irqFired, some needsReset =>
      stepPackedInspectorSession sess drvViol evOffWrap evFl none descs usedObs dirty irqFired needsReset
    | _, _, _, _, _, _, _, _ =>
      (sess, mkProtocolErrVerdict 40 "parse_or_range_error")
  | [drvViolS, evOffWrapS, evFlS, kickS, descsS, usedObsS, dirtyS, irqS, nrS] =>
    match parseBool01Slice? drvViolS, parseU16Slice? evOffWrapS, parseU16Slice? evFlS,
          parsePackedKickSlice? kickS, parsePackedDescsSlice? descsS,
          parsePackedUsedObsSlice? usedObsS, parseColonRangesSlice? dirtyS,
          parseBool01Slice? irqS, parseBool01Slice? nrS with
    | some drvViol, some evOffWrap, some evFl, some kickOpt,
      some descs, some usedObs, some dirty, some irqFired, some needsReset =>
      stepPackedInspectorSession sess drvViol evOffWrap evFl kickOpt descs usedObs dirty irqFired needsReset
    | _, _, _, _, _, _, _, _, _ =>
      (sess, mkProtocolErrVerdict 40 "parse_or_range_error")
  | _ =>
    (sess, mkProtocolErrVerdict 40 "step_arity_mismatch")

/-- Zero-copy `ByteArray` Split step entrypoint for `lv_so_session_step` (accepts bare 10-arg tail
    or full `SESSION_STEP <sid> ...`; also auto-dispatches Packed if `sess.isPacked` and Packed arity). -/
def stepSessionBytesAuto (forcePacked : Bool) (sess : InspectorSession) (bs : ByteArray) :
    InspectorSession × SessionStepVerdict :=
  let toks := splitWsSlices bs
  match toks with
  | cmd :: _ :: rest =>
    if sliceEqAscii cmd "SESSION_STEP_PACKED" then
      stepPackedSessionSlices sess rest
    else if sliceEqAscii cmd "SESSION_STEP" then
      if forcePacked then
        (sess, mkProtocolErrVerdict 42 "session_mode_mismatch")
      else
        stepSplitSessionSlices sess rest
    else if forcePacked || sess.isPacked then
      stepPackedSessionSlices sess toks
    else
      stepSplitSessionSlices sess toks
  | _ =>
    if forcePacked || sess.isPacked then
      stepPackedSessionSlices sess toks
    else
      stepSplitSessionSlices sess toks

/-- Execute a `SESSION_*` command line against `store`, returning the updated `SessionStore`
    and wire response string. -/
def dispatchSessionCommand (store : SessionStore) (line : String) : SessionStore × String :=
  match splitWsSlices line.toUTF8 with
  | cmd :: args =>
    if sliceEqAscii cmd "SESSION_INIT" then
      match initInspectorSessionSlices false args with
      | .ok sess =>
        let (store', sid) := store.alloc sess
        (store', s!"OK {sid}")
      | .error reason =>
        (store, s!"ERR {reason}")
    else if sliceEqAscii cmd "SESSION_INIT_PACKED" then
      match initInspectorSessionSlices true args with
      | .ok sess =>
        let (store', sid) := store.alloc sess
        (store', s!"OK {sid}")
      | .error reason =>
        (store, s!"ERR {reason}")
    else if sliceEqAscii cmd "SESSION_RESET" then
      match args with
      | [sidS] =>
        match parseSliceNat? sidS with
        | none => (store, "ERR invalid_session_id")
        | some sid =>
          match store.find? sid with
          | none => (store, "ERR unknown_session")
          | some sess =>
            (store.insert sid (resetInspectorSession sess), s!"OK {sid}")
      | _ =>
        (store, "ERR reset_arity_mismatch")
    else if sliceEqAscii cmd "SESSION_FREE" then
      match args with
      | [sidS] =>
        match parseSliceNat? sidS with
        | none => (store, "ERR invalid_session_id")
        | some sid =>
          match store.find? sid with
          | none => (store, "ERR unknown_session")
          | some _ => (store.erase sid, "OK")
      | _ =>
        (store, "ERR free_arity_mismatch")
    else if sliceEqAscii cmd "SESSION_STEP" then
      match args with
      | sidS :: tail =>
        match parseSliceNat? sidS with
        | none =>
          (store, (mkProtocolErrVerdict 40 "bad_session_id").formatWire)
        | some sid =>
          match store.find? sid with
          | none =>
            (store, (mkProtocolErrVerdict 41 "unknown_session").formatWire)
          | some sess =>
            let (sess', verdict) := stepSplitSessionSlices sess tail
            (store.insert sid sess', verdict.formatWire)
      | [] =>
        (store, (mkProtocolErrVerdict 40 "step_arity_mismatch").formatWire)
    else if sliceEqAscii cmd "SESSION_STEP_PACKED" then
      match args with
      | sidS :: tail =>
        match parseSliceNat? sidS with
        | none =>
          (store, (mkProtocolErrVerdict 40 "bad_session_id").formatWire)
        | some sid =>
          match store.find? sid with
          | none =>
            (store, (mkProtocolErrVerdict 41 "unknown_session").formatWire)
          | some sess =>
            let (sess', verdict) := stepPackedSessionSlices sess tail
            (store.insert sid sess', verdict.formatWire)
      | [] =>
        (store, (mkProtocolErrVerdict 40 "step_arity_mismatch").formatWire)
    else
      (store, "ERR unknown_session_command")
  | [] =>
    (store, "")

/-- Help synopsis lines for stateful `SESSION_*` and `CLAUSE_CATALOG` commands. -/
def sessionHelpSynopses : List String :=
  [ "SESSION_INIT <queue_size> <features_u64> <desc_gpa> <avail_gpa> <used_gpa> <ram_regions_csv> <policy_flags_u32>"
  , "SESSION_INIT_PACKED <queue_size> <features_u64> <desc_gpa> <driver_event_gpa> <device_event_gpa> <ram_regions_csv> <policy_flags_u32>"
  , "SESSION_RESET <session_id>"
  , "SESSION_FREE <session_id>"
  , "SESSION_STEP <session_id> <driver_violated:0|1> <avail_flags_u16> <avail_idx_u16> <used_event_u16> <descs_spec> <avail_ring_spec> <used_obs_spec> <dirty_ranges_spec> <irq_fired:0|1> <needs_reset:0|1>"
  , "SESSION_STEP_PACKED <session_id> <driver_violated:0|1> <event_off_wrap_u16> <event_flags_u16> [<kick_off_wrap_spec>] <descs_spec> <used_obs_spec> <dirty_ranges_spec> <irq_fired:0|1> <needs_reset:0|1>"
  , "CLAUSE_CATALOG [<clause_id>]" ]

end LeanVirtio.Oracle
