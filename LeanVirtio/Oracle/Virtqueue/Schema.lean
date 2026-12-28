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
VMM-Independent Differential Oracle Schema:
Enumerates the complete wire command set and metadata supported by `lean_virtio_oracle`
for exchanging Virtqueue test vectors and evaluation traces across hypervisors,
emulators, and conformance test harnesses.
-/

module

public import LeanVirtio.Spec.Virtqueue
import all LeanVirtio.Spec.Virtqueue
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

@[expose] public section

namespace LeanVirtio.Oracle

/-- Complete enumeration of protocol commands supported by `lean_virtio_oracle`. -/
inductive CommandKind where
  | VirtqNeedEvent
  | PackedCursorAdvance
  | PackedNotifyObligation
  | SplitLayoutWf
  | PackedLayoutWf
  | DecodeSplitDescLe
  | DecodePackedDescLe
  | SplitIndirectChainWalk
  | PackedIndirectChainWalk
  | SplitStatefulNotify
  | PackedStatefulNotify
  | SplitQueueTrace
  | PackedQueueTrace
  | PackedChainWalk
  | PackedStatefulTrace
  | ConsumerAccessAudit
  | SplitConsumerStep
  | ConsumerWorkerTrace
  deriving DecidableEq, Repr, Inhabited

namespace CommandKind

/-- Canonical pipe-delimited wire opcode string for each `CommandKind`. -/
def wireTag : CommandKind → String
  | .VirtqNeedEvent          => "VIRTQ_NEED_EVENT"
  | .PackedCursorAdvance     => "PACKED_CURSOR_ADVANCE"
  | .PackedNotifyObligation  => "PACKED_NOTIFY_OBLIGATION"
  | .SplitLayoutWf           => "SPLIT_LAYOUT_WF"
  | .PackedLayoutWf          => "PACKED_LAYOUT_WF"
  | .DecodeSplitDescLe       => "DECODE_SPLIT_DESC_LE"
  | .DecodePackedDescLe      => "DECODE_PACKED_DESC_LE"
  | .SplitIndirectChainWalk  => "SPLIT_INDIRECT_CHAIN_WALK"
  | .PackedIndirectChainWalk => "PACKED_INDIRECT_CHAIN_WALK"
  | .SplitStatefulNotify     => "SPLIT_STATEFUL_NOTIFY"
  | .PackedStatefulNotify    => "PACKED_STATEFUL_NOTIFY"
  | .SplitQueueTrace         => "SPLIT_QUEUE_TRACE"
  | .PackedQueueTrace        => "PACKED_QUEUE_TRACE"
  | .PackedChainWalk         => "PACKED_CHAIN_WALK"
  | .PackedStatefulTrace     => "PACKED_STATEFUL_TRACE"
  | .ConsumerAccessAudit     => "CONSUMER_ACCESS_AUDIT"
  | .SplitConsumerStep       => "SPLIT_CONSUMER_STEP"
  | .ConsumerWorkerTrace     => "CONSUMER_WORKER_TRACE"

/-- Parse a wire opcode token into a typed `CommandKind`. -/
def fromWireTag? : String → Option CommandKind
  | "VIRTQ_NEED_EVENT"           => some .VirtqNeedEvent
  | "PACKED_CURSOR_ADVANCE"      => some .PackedCursorAdvance
  | "PACKED_NOTIFY_OBLIGATION"   => some .PackedNotifyObligation
  | "SPLIT_LAYOUT_WF"            => some .SplitLayoutWf
  | "PACKED_LAYOUT_WF"           => some .PackedLayoutWf
  | "DECODE_SPLIT_DESC_LE"       => some .DecodeSplitDescLe
  | "DECODE_PACKED_DESC_LE"      => some .DecodePackedDescLe
  | "SPLIT_INDIRECT_CHAIN_WALK"  => some .SplitIndirectChainWalk
  | "PACKED_INDIRECT_CHAIN_WALK" => some .PackedIndirectChainWalk
  | "SPLIT_STATEFUL_NOTIFY"      => some .SplitStatefulNotify
  | "PACKED_STATEFUL_NOTIFY"     => some .PackedStatefulNotify
  | "SPLIT_QUEUE_TRACE"          => some .SplitQueueTrace
  | "PACKED_QUEUE_TRACE"         => some .PackedQueueTrace
  | "PACKED_CHAIN_WALK"          => some .PackedChainWalk
  | "PACKED_STATEFUL_TRACE"      => some .PackedStatefulTrace
  | "CONSUMER_ACCESS_AUDIT"      => some .ConsumerAccessAudit
  | "SPLIT_CONSUMER_STEP"        => some .SplitConsumerStep
  | "CONSUMER_WORKER_TRACE"     => some .ConsumerWorkerTrace
  | _                            => none

/-- Usage synopsis line displayed by `lean_virtio_oracle --help`. -/
def helpSynopsis : CommandKind → String
  | .VirtqNeedEvent =>
    "VIRTQ_NEED_EVENT|<eventIdx:u16>|<newIdx:u16>|<oldIdx:u16>"
  | .PackedCursorAdvance =>
    "PACKED_CURSOR_ADVANCE|<curIdx>|<curWrap:0|1>|<addVal>|<size>"
  | .PackedNotifyObligation =>
    "PACKED_NOTIFY_OBLIGATION|<eventIdxFeat:0|1>|<mode:0..3>|<size>|<eIdx>|<eWrap:0|1>|<oIdx>|<oWrap:0|1>|<nIdx>|<nWrap:0|1>"
  | .SplitLayoutWf =>
    "SPLIT_LAYOUT_WF|<size>|<descAddr>|<driverAreaAddr>|<deviceAreaAddr>|<ranges>"
  | .PackedLayoutWf =>
    "PACKED_LAYOUT_WF|<size>|<descAddr>|<driverAreaAddr>|<deviceAreaAddr>|<ranges>"
  | .DecodeSplitDescLe =>
    "DECODE_SPLIT_DESC_LE|<32-hex-chars | b0,b1,...,b15>"
  | .DecodePackedDescLe =>
    "DECODE_PACKED_DESC_LE|<32-hex-chars | b0,b1,...,b15>"
  | .SplitIndirectChainWalk =>
    "SPLIT_INDIRECT_CHAIN_WALK|<size>|<indFeat:0|1>|<inOrder:0|1>|<head>|<directDescs>|<indDescs>[|<strict|amb01_perm>]"
  | .PackedIndirectChainWalk =>
    "PACKED_INDIRECT_CHAIN_WALK|<size>|<indFeat:0|1>|<avIdx>|<avWrap:0|1>|<directDescs>|<indDescs>[|<strict|amb01_perm>]"
  | .SplitStatefulNotify =>
    "SPLIT_STATEFUL_NOTIFY|<eventIdxFeat:0|1>|<availFlags:u16>|<usedEvent:u16>|<nextUsed:u16>|<lastChecked:u16>|<count>"
  | .PackedStatefulNotify =>
    "PACKED_STATEFUL_NOTIFY|<eventIdxFeat:0|1>|<mode:0..3>|<size>|<eIdx>|<eWrap:0|1>|<sIdx>|<sWrap:0|1>|<uIdx>|<uWrap:0|1>|<count>"
  | .SplitQueueTrace =>
    "SPLIT_QUEUE_TRACE|oasis[,mod...]|<size>|<actions>"
  | .PackedQueueTrace =>
    "PACKED_QUEUE_TRACE|oasis[,mod...]|<size>|<actions>"
  | .PackedChainWalk =>
    "PACKED_CHAIN_WALK|<size>|<indFeat:0|1>|<avIdx>|<avWrap:0|1>|<ranges>|<descs>|<indDescs>"
  | .PackedStatefulTrace =>
    "PACKED_STATEFUL_TRACE|<size>|<steps>"
  | .ConsumerAccessAudit =>
    "CONSUMER_ACCESS_AUDIT|<readableRegs>|<writableRegs>|<payloadLen>|<reportedUsedLen>|<ops>[|exec]"
  | .SplitConsumerStep =>
    "SPLIT_CONSUMER_STEP|<size>|<head>|<readReqLen>|<writeRespLen>|<maxAlloc>|<splitOff>|<ranges>|<descs>"
  | .ConsumerWorkerTrace =>
    "CONSUMER_WORKER_TRACE|<split|packed|split_exec|packed_exec>|<size>|<inOrderOrEventIdx:0|1>|<initAvail>|<initUsed>|<initWrap:0|1>|<steps>"

/-- Complete ordered catalog of all supported `CommandKind` variants. -/
def all : List CommandKind :=
  [ .VirtqNeedEvent
  , .PackedCursorAdvance
  , .PackedNotifyObligation
  , .SplitLayoutWf
  , .PackedLayoutWf
  , .DecodeSplitDescLe
  , .DecodePackedDescLe
  , .SplitIndirectChainWalk
  , .PackedIndirectChainWalk
  , .SplitStatefulNotify
  , .PackedStatefulNotify
  , .SplitQueueTrace
  , .PackedQueueTrace
  , .PackedChainWalk
  , .PackedStatefulTrace
  , .ConsumerAccessAudit
  , .SplitConsumerStep
  , .ConsumerWorkerTrace ]

@[oasis_helper] theorem fromWireTag?_wireTag (k : CommandKind) :
    fromWireTag? k.wireTag = some k := by
  cases k <;> rfl

end CommandKind

/-! ## Shared Wire Formatters, Parsers, and Outcome Tags -/

def b2s (b : Bool) : String := if b then "1" else "0"

/-- Structured input validation error category mapped to `ERR|<TAG>`. -/
inductive ParseErr where
  | parse
  | range
  | divZero
  deriving DecidableEq, Repr

abbrev ParseM (α : Type) := Except ParseErr α

def fmtParseErr : ParseErr → String
  | .parse   => "ERR|PARSE"
  | .range   => "ERR|RANGE"
  | .divZero => "ERR|DIV_ZERO"

/-- Trim leading and trailing ASCII whitespace ONLY (preserving internal spaces so
    malformed tokens like `"6 5"` fail integer parsing instead of coalescing to `65`). -/
def trimToken (s : String) : String :=
  s.trimAscii.toString

def parseNatM (s : String) : ParseM Nat :=
  let t := trimToken s
  if t.isEmpty then .error .parse
  else
    match t.toNat? with
    | some n => .ok n
    | none   => .error .parse

def parseBool01M (s : String) : ParseM Bool :=
  let t := trimToken s
  if t == "0" then .ok false
  else if t == "1" then .ok true
  else
    match t.toNat? with
    | some _ => .error .range
    | none   => .error .parse

def parseU8NatM (s : String) : ParseM UInt8 := do
  let n ← parseNatM s
  if n < 256 then .ok (UInt8.ofNat n) else .error .range

def parseU16NatM (s : String) : ParseM Nat := do
  let n ← parseNatM s
  if n < U16_MOD then .ok n else .error .range

def parseU16M (s : String) : ParseM (BitVec 16) := do
  let n ← parseU16NatM s
  .ok (BitVec.ofNat 16 n)

def parseU32NatM (s : String) : ParseM Nat := do
  let n ← parseNatM s
  if n < U32_MOD then .ok n else .error .range

def parseU64NatM (s : String) : ParseM Nat := do
  let n ← parseNatM s
  if n < U64_MOD then .ok n else .error .range

def parseModeM (s : String) : ParseM RingEventMode := do
  let m ← parseNatM s
  match m with
  | 0 => .ok .Enable
  | 1 => .ok .Disable
  | 2 => .ok .Desc
  | 3 => .ok .Reserved
  | _ => .error .range

def parseChainPolicyM (s : String) : ParseM ChainPolicy :=
  match trimToken s with
  | "strict"       => .ok (ChainPolicy.oasis true)
  | "amb01_strict" => .ok (ChainPolicy.oasis true)
  | "amb01_perm"   => .ok (ChainPolicy.oasis false)
  | _              => .error .parse

def parseSplitEntryM (s : String) : ParseM (Nat × SplitDesc) := do
  match (trimToken s).splitOn "," with
  | [idxS, addrS, lenS, flagsS, nextS] =>
    let idx ← parseU16NatM idxS
    let addr ← parseU64NatM addrS
    let len ← parseU32NatM lenS
    let flags ← parseU16NatM flagsS
    let next ← parseU16NatM nextS
    .ok (idx, { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len,
                flags := BitVec.ofNat 16 flags, next := BitVec.ofNat 16 next })
  | _ => .error .parse

def parseSplitEntriesSepM (sep : String) (s : String) : ParseM (List (Nat × SplitDesc)) :=
  let clean := trimToken s
  if clean.isEmpty || clean == "NONE" || clean == "-" then
    .ok []
  else
    (clean.splitOn sep).mapM parseSplitEntryM

def parsePackedEntryM (s : String) : ParseM (Nat × PackedDesc) := do
  match (trimToken s).splitOn "," with
  | [idxS, addrS, lenS, idS, flagsS] =>
    let idx ← parseU16NatM idxS
    let addr ← parseU64NatM addrS
    let len ← parseU32NatM lenS
    let id ← parseU16NatM idS
    let flags ← parseU16NatM flagsS
    .ok (idx, { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len, id := BitVec.ofNat 16 id, flags := BitVec.ofNat 16 flags })
  | _ => .error .parse

def parsePackedEntriesSepM (sep : String) (s : String) : ParseM (List (Nat × PackedDesc)) :=
  let clean := trimToken s
  if clean.isEmpty || clean == "NONE" || clean == "-" then
    .ok []
  else
    (clean.splitOn sep).mapM parsePackedEntryM

def parseRangesM (raw : String) : ParseM (List GuestRange) :=
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" then
    .ok []
  else
    (clean.splitOn ";").mapM fun pair => do
      match (trimToken pair).splitOn "," with
      | [aS, lS] =>
        let a ← parseU64NatM aS
        let l ← parseU64NatM lS
        .ok { addr := a, len := l }
      | _ => .error .parse

def fmtRanges : List GuestRange → String
  | [] => "-"
  | rs => String.intercalate ";" (rs.map fun r => s!"{r.addr},{r.len}")

def parseSplitTableM (raw : String) : ParseM (Array SplitDesc) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok #[]
  else
    let list ← (clean.splitOn ";").mapM fun q => do
      match (trimToken q).splitOn "," with
      | [aS, lS, fS, nS] =>
        let a ← parseU64NatM aS
        let l ← parseU32NatM lS
        let f ← parseU16NatM fS
        let n ← parseU16NatM nS
        .ok ({ addr := BitVec.ofNat 64 a, len := BitVec.ofNat 32 l,
               flags := BitVec.ofNat 16 f, next := BitVec.ofNat 16 n } : SplitDesc)
      | _ => .error .parse
    .ok list.toArray

def parsePackedTableM (raw : String) : ParseM (Array PackedDesc) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok #[]
  else
    let list ← (clean.splitOn ";").mapM fun q => do
      match (trimToken q).splitOn "," with
      | [aS, lS, idS, fS] =>
        let a ← parseU64NatM aS
        let l ← parseU32NatM lS
        let id ← parseU16NatM idS
        let f ← parseU16NatM fS
        .ok ({ addr := BitVec.ofNat 64 a, len := BitVec.ofNat 32 l, id := BitVec.ofNat 16 id, flags := BitVec.ofNat 16 f } : PackedDesc)
      | _ => .error .parse
    .ok list.toArray

def parsePackedTraceStepM (rsz : Nat) (s : String) : ParseM (Nat × RingEventMode × Nat × Bool) := do
  match (trimToken s).splitOn "," with
  | [uS, mS, eiS, ewS] =>
    let u ← parseNatM uS
    let mode ← parseModeM mS
    let ei ← parseNatM eiS
    let ew ← parseBool01M ewS
    if ei >= rsz then .error .range
    else .ok (u, mode, ei, ew)
  | _ => .error .parse

/-- Parse `oasis[,modifier...]` into `(QueuePolicy, VqFeatures)` anchored on `QueuePolicy.oasisStrict`.
    Supported modifiers:
    - `ind` / `no_ind`: toggle `VIRTIO_F_INDIRECT_DESC`
    - `ei` / `no_ei`: toggle `VIRTIO_F_EVENT_IDX`
    - `in_order`: enable `VIRTIO_F_IN_ORDER` (`feat.inOrder := true`)
    - `amb01_perm` / `amb01_strict`: toggle `AMB-01` zero-len read-after-write check
    - `allow_self_alias` / `forbid_self_alias`: toggle `pol.forbidBufferSelfAliasing`
    - `allow_ring_alias` / `forbid_ring_alias`: toggle `pol.forbidBufferRingAliasing`
    - `allow_inflight_collision` / `forbid_inflight_collision`: toggle `pol.forbidInFlightCollision`
    - `allow_kick_wrap` / `forbid_kick_wrap`: toggle `pol.checkPackedNotifyPayload`
    - `allow_avail_bounds` / `forbid_avail_bounds`: toggle `pol.checkAvailIdxBounds`
    - `allow_drv_event_check` / `forbid_drv_event_check`: toggle `pol.checkDriverEventParams`
    - `max_descs=<k>`: set `pol.maxChainDescriptors := some k` -/
def parseQueueTraceConfigM (isPacked : Bool) (spec : String) : ParseM (QueuePolicy × VqFeatures) := do
  let tokens := (trimToken spec).splitOn ","
  match tokens with
  | [] => .error .parse
  | baseTok :: mods =>
    if trimToken baseTok != "oasis" then
      .error .parse
    else
      let initPol := QueuePolicy.oasisStrict
      let initFeat : VqFeatures := { eventIdx := true, indirectDesc := false, ringPacked := isPacked }
      mods.foldlM (fun (pol, feat) rawMod => do
        let m := trimToken rawMod
        if m == "ind" then
          .ok (pol, { feat with indirectDesc := true })
        else if m == "no_ind" then
          .ok (pol, { feat with indirectDesc := false })
        else if m == "ei" then
          .ok (pol, { feat with eventIdx := true })
        else if m == "no_ei" then
          .ok (pol, { feat with eventIdx := false })
        else if m == "in_order" then
          .ok (pol, { feat with inOrder := true })
        else if m == "amb01_perm" then
          .ok ({ pol with chainPolicy := { pol.chainPolicy with zeroLenReadAfterWriteIsViolation := false } }, feat)
        else if m == "amb01_strict" then
          .ok ({ pol with chainPolicy := { pol.chainPolicy with zeroLenReadAfterWriteIsViolation := true } }, feat)
        else if m == "allow_self_alias" then
          .ok ({ pol with forbidBufferSelfAliasing := false }, feat)
        else if m == "forbid_self_alias" then
          .ok ({ pol with forbidBufferSelfAliasing := true }, feat)
        else if m == "allow_ring_alias" then
          .ok ({ pol with forbidBufferRingAliasing := false }, feat)
        else if m == "forbid_ring_alias" then
          .ok ({ pol with forbidBufferRingAliasing := true }, feat)
        else if m == "allow_inflight_collision" then
          .ok ({ pol with forbidInFlightCollision := false }, feat)
        else if m == "forbid_inflight_collision" then
          .ok ({ pol with forbidInFlightCollision := true }, feat)
        else if m == "allow_kick_wrap" then
          .ok ({ pol with checkPackedNotifyPayload := false }, feat)
        else if m == "forbid_kick_wrap" then
          .ok ({ pol with checkPackedNotifyPayload := true }, feat)
        else if m == "allow_avail_bounds" then
          .ok ({ pol with checkAvailIdxBounds := false }, feat)
        else if m == "forbid_avail_bounds" then
          .ok ({ pol with checkAvailIdxBounds := true }, feat)
        else if m == "allow_drv_event_check" then
          .ok ({ pol with checkDriverEventParams := false }, feat)
        else if m == "forbid_drv_event_check" then
          .ok ({ pol with checkDriverEventParams := true }, feat)
        else if m.startsWith "max_descs=" then
          let k ← parseNatM ((m.drop 10).toString)
          .ok ({ pol with maxChainDescriptors := some k }, feat)
        else
          .error .parse
      ) (initPol, initFeat)

def splitOutcomeTag : SplitStepOutcome → String
  | .haltedNeedsReset => "HALTED"
  | .spuriousKick     => "SPURIOUS"
  | .popped _         => "POPPED"
  | .completed _ _    => "COMPLETED"
  | .notified true    => "NOTIFY_1"
  | .notified false   => "NOTIFY_0"
  | .eventIdxUpdated  => "EVENT_IDX_UPDATED"
  | .resetDone        => "RESET"
  | .faultTriggered _ => "FAULT"

def packedOutcomeTag : PackedStepOutcome → String
  | .haltedNeedsReset => "HALTED"
  | .spuriousKick     => "SPURIOUS"
  | .noAvail          => "NO_AVAIL"
  | .popped _         => "POPPED"
  | .completed _ _ _  => "COMPLETED"
  | .notified true    => "NOTIFY_1"
  | .notified false   => "NOTIFY_0"
  | .resetDone        => "RESET"
  | .faultTriggered _ => "FAULT"

def parseSplitTraceActionM (s : String) : ParseM SplitQueueAction := do
  match (trimToken s).splitOn ":" with
  | ["K", avS] =>
    let av ← parseU16M avS
    .ok (.kick av)
  | ["P", avS, hdS, addrS, lenS, flS] =>
    let av ← parseU16M avS
    let hdNat ← parseU16NatM hdS
    let addr ← parseU64NatM addrS
    let len ← parseU32NatM lenS
    let fl ← parseU16NatM flS
    .ok (.popAvail av (BitVec.ofNat 16 hdNat)
      [(hdNat, { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len,
                 flags := BitVec.ofNat 16 fl, next := 0#16 })] [])
  | ["PM", avS, hdS, dirS, indS] =>
    let av ← parseU16M avS
    let hd ← parseU16M hdS
    let dirEntries ← parseSplitEntriesSepM "+" dirS
    let indEntries ← parseSplitEntriesSepM "+" indS
    .ok (.popAvail av hd dirEntries indEntries)
  | ["C", hdS, bwS] =>
    let hd ← parseU16M hdS
    let bw ← parseNatM bwS
    .ok (.completeUsed hd bw)
  | ["N", afS, ueS] =>
    let af ← parseU16M afS
    let ue ← parseU16M ueS
    .ok (.checkUsedNotify af ue)
  | ["E", ufS, aeS] =>
    let uf ← parseU16M ufS
    let ae ← parseU16M aeS
    .ok (.updateAvailEvent uf ae)
  | ["R"] =>
    .ok .resetQueue
  | _ => .error .parse

def parsePackedTraceActionM (sz : Nat) (s : String) : ParseM PackedQueueAction := do
  match (trimToken s).splitOn ":" with
  | ["K", offS, wS] =>
    let off ← parseU16NatM offS
    let w ← parseBool01M wS
    .ok (.kick off w)
  | ["P", idxS, addrS, lenS, idS, flS] =>
    let idx ← parseU16NatM idxS
    let addr ← parseU64NatM addrS
    let len ← parseU32NatM lenS
    let id ← parseU16NatM idS
    let fl ← parseU16NatM flS
    .ok (.popAvail [(idx, { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len,
                            id := BitVec.ofNat 16 id, flags := BitVec.ofNat 16 fl })] [])
  | ["PM", dirS, indS] =>
    let dirEntries ← parsePackedEntriesSepM "+" dirS
    let indEntries ← parsePackedEntriesSepM "+" indS
    .ok (.popAvail dirEntries indEntries)
  | ["C", bidS, bwS] =>
    let bid ← parseU16NatM bidS
    let bw ← parseNatM bwS
    .ok (.completeUsed bid bw)
  | ["N", mS, eIdxS, ewS] =>
    let mode ← parseModeM mS
    let eIdx ← parseNatM eIdxS
    let ew ← parseBool01M ewS
    if eIdx >= sz then .error .range
    else .ok (.checkUsedNotify mode { index := eIdx, wrapCounter := ew })
  | ["R"] =>
    .ok .resetQueue
  | _ => .error .parse

/-- Compute per-step `(shouldSend, NotifyObligation)` for a `PACKED_STATEFUL_TRACE` sequence. -/
def evalPackedNotifyTraceSteps (rsz : Nat)
    (steps : List (Nat × RingEventMode × Nat × Bool)) : List (Bool × NotifyObligation) :=
  let cfg : VqConfig := {
    size := rsz
    descAddr := 0x1000
    driverAreaAddr := if rsz > 128 then 0x400000 else 0x3000
    deviceAreaAddr := if rsz > 128 then 0x800000 else 0x3010
    features := { eventIdx := true, ringPacked := true }
  }
  let rec go (st : PackedDevState)
      : List (Nat × RingEventMode × Nat × Bool) → List (Bool × NotifyObligation)
    | [] => []
    | (u, mode, ei, ew) :: rest =>
      let nextUsed := st.usedCursor.advanceClosed rsz u
      let st1 : PackedDevState := {
        st with
        usedCursor := nextUsed
        completedSinceCheck := st.completedSinceCheck + u
      }
      let evOff : PackedIndex := { index := ei, wrapCounter := ew }
      let b := packedStatefulShouldNotify st1 mode evOff
      let ob : NotifyObligation :=
        match mode with
        | .Reserved => .mayNotify
        | _ => if b then .mustNotify else .shouldNotNotify
      let st2 : PackedDevState := {
        st1 with
        lastCheckedUsed := st1.usedCursor
        completedSinceCheck := 0
      }
      (b, ob) :: go st2 rest
  go (initPackedDevState cfg) steps

end LeanVirtio.Oracle
