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
# Transport State Machine Differential Oracle Evaluator & Self-Tests

Fail-closed command parsers, protocol evaluators, and built-in self-tests for all 6
OASIS VIRTIO 1.4 transport commands:
- `TRANSPORT_LIFECYCLE`
- `TRANSPORT_PCI_TRACE`
- `TRANSPORT_MMIO_TRACE`
- `TRANSPORT_FEATURE_NEGOTIATE`
- `TRANSPORT_NOTIFY_DECODE`
- `TRANSPORT_CONFIG_TRACE`
-/

module

public import LeanVirtio.Spec.Transport
public import LeanVirtio.Oracle.Virtqueue.Schema
public import LeanVirtio.Oracle.Virtqueue.Eval
public import LeanVirtio.Oracle.Transport.Schema

public section

open LeanVirtio
open LeanVirtio.Transport

namespace LeanVirtio.Oracle

/-- Format a natural number as lowercase `0x...` hexadecimal. -/
def fmtHexNat (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

private def hexNibbleChar (n : Nat) : Char :=
  match n % 16 with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

/-- Format a byte list as lowercase hex (`"-"` when empty). -/
def fmtHexBytes (bs : List UInt8) : String :=
  if bs.isEmpty then
    "-"
  else
    String.ofList (bs.flatMap fun b => [hexNibbleChar (b.toNat / 16), hexNibbleChar (b.toNat % 16)])

/-- Strict decimal or `0x`-prefixed hexadecimal parser with zero whitespace tolerance. -/
def parseNatOrHexM (raw : String) : ParseM Nat := do
  let s := trimToken raw
  if s.isEmpty then
    .error .parse
  else if s.startsWith "0x" || s.startsWith "0X" then
    let digits := (s.drop 2).toString.toList
    if digits.isEmpty then
      .error .parse
    else
      digits.foldlM (fun acc c =>
        match hexDigitVal? c with
        | some d => .ok (acc * 16 + d)
        | none   => .error .parse) 0
  else
    parseNatM s

/-- Parse a 16-bit unsigned Nat (decimal or `0x...` hex). -/
def parseU16OrHexM (raw : String) : ParseM Nat := do
  let n ← parseNatOrHexM raw
  if n < U16_MOD then .ok n else .error .range

/-- Parse a 32-bit unsigned Nat (decimal or `0x...` hex). -/
def parseU32OrHexM (raw : String) : ParseM Nat := do
  let n ← parseNatOrHexM raw
  if n < U32_MOD then .ok n else .error .range

/-- Parse a 64-bit unsigned Nat (decimal or `0x...` hex). -/
def parseU64OrHexM (raw : String) : ParseM Nat := do
  let n ← parseNatOrHexM raw
  if n < U64_MOD then .ok n else .error .range

/-- Parse a feature bitmask up to 160 bits (allows testing reserved bits `≥ 128` while bounding range). -/
def parseFeatureMaskM (raw : String) : ParseM Nat := do
  let n ← parseNatOrHexM raw
  if n < (1 <<< 160) then .ok n else .error .range

/-- Parse even-length hex string (e.g. `0102ff`) into bytes. -/
def parseHexBytesM (raw : String) : ParseM (List UInt8) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    let chars := clean.toList
    if chars.length % 2 != 0 then
      .error .parse
    else
      let rec go : List Char → ParseM (List UInt8)
        | [] => .ok []
        | hi :: lo :: rest =>
          match hexDigitVal? hi, hexDigitVal? lo with
          | some h, some l => do
            let tail ← go rest
            .ok (UInt8.ofNat (h * 16 + l) :: tail)
          | _, _ => .error .parse
        | [_] => .error .parse
      go chars

/-- Parse `pci` or `mmio` transport kind. -/
def parseTransportKindM (raw : String) : ParseM TransportKind :=
  match trimToken raw with
  | "pci"  => .ok .pci
  | "mmio" => .ok .mmio
  | _      => .error .parse

/-- Parse semicolon-separated `req:dep` feature dependency pairs (or `-`/`NONE`). -/
def parseFeatureDepsM (raw : String) : ParseM (List FeatureDep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn ":" with
      | [reqS, depS] =>
        let req ← parseNatOrHexM reqS
        let dep ← parseNatOrHexM depS
        if req < 128 && dep < 128 then
          .ok (req, dep)
        else
          .error .range
      | _ => .error .parse

/-- Parse comma-separated queue max sizes (or `NONE`/`-` for empty). -/
def parseQueueMaxSizesM (raw : String) : ParseM (List Nat) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ",").mapM fun tok => do
      let n ← parseNatOrHexM tok
      if n ≤ MAX_QUEUE_SIZE then .ok n else .error .range

/-- Parse semicolon-separated `base,len` RAM ranges allowing decimal or hex endpoints. -/
def parseTransportRamRangesM (raw : String) : ParseM RamLayout := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok { ranges := [] }
  else
    let ranges ← (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn "," with
      | [aS, lS] =>
        let a ← parseU64OrHexM aS
        let l ← parseU64OrHexM lS
        .ok ({ addr := a, len := l } : GuestRange)
      | _ => .error .parse
    .ok { ranges := ranges }

/-- Parse semicolon-separated `base,len` MMIO SHM region pairs. -/
def parseShmRegionsM (raw : String) : ParseM (List (BitVec 64 × BitVec 64)) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn "," with
      | [bS, lS] =>
        let b ← parseU64OrHexM bS
        let l ← parseU64OrHexM lS
        .ok (BitVec.ofNat 64 b, BitVec.ofNat 64 l)
      | _ => .error .parse

/-- Parse optional PCI extended config: `sriovCap:adminIdx:adminNum:notifyMult`. -/
def parsePciExtCfgM (raw : String) : ParseM (Bool × BitVec 16 × BitVec 16 × BitVec 32) := do
  match (trimToken raw).splitOn ":" with
  | [srS, aIdxS, aNumS, nMultS] =>
    let sr ← parseBool01M srS
    let aIdx ← parseU16OrHexM aIdxS
    let aNum ← parseU16OrHexM aNumS
    let nMult ← parseU32OrHexM nMultS
    .ok (sr, BitVec.ofNat 16 aIdx, BitVec.ofNat 16 aNum, BitVec.ofNat 32 nMult)
  | _ => .error .parse

/-- Parse optional MMIO extended config: `<deviceId>` or `<deviceId>@<base,len;...>`. -/
def parseMmioExtCfgM (raw : String) : ParseM (Nat × List (BitVec 64 × BitVec 64)) := do
  let clean := trimToken raw
  match clean.splitOn "@" with
  | [devS] =>
    let devId ← parseU32OrHexM devS
    .ok (devId, [])
  | [devS, shmS] =>
    let devId ← parseU32OrHexM devS
    let shms ← parseShmRegionsM shmS
    .ok (devId, shms)
  | _ => .error .parse

/-- Canonical wire tag for a `StatusTransitionError`. -/
def statusErrTag : StatusTransitionError → String
  | .undefinedBits _               => "UNDEF_BITS"
  | .driverWroteDeviceNeedsReset _ => "DRIVER_WROTE_NEEDS_RESET"
  | .clearedBit _ _                => "CLEARED_BITS"
  | .failedRequiresReset _ _       => "AFTER_FAILED"
  | .needsResetRequiresReset _ _   => "AFTER_NEEDS_RESET"
  | .suspendNotNegotiated _ _      => "SUSPEND_UNNEGOTIATED"
  | .invalidSequence _ _           => "BAD_TRANS"

/-- Canonical wire tag for a `LifecycleError`. -/
def lifecycleErrTag : LifecycleError → String
  | .statusError err               => statusErrTag err
  | .featureWriteNotAllowed _      => "FEAT_WRITE_DISALLOWED"
  | .suspendTransitionNotPending _ => "SUSPEND_NOT_PENDING"

/-- Canonical wire tag for a `PciError`. -/
def pciErrTag : PciError → String
  | .invalidAccess _ _            => "INVALID_ACCESS"
  | .readOnlyRegister _           => "READ_ONLY"
  | .featureWriteNotAllowed _     => "FEAT_WRITE_DISALLOWED"
  | .statusError err              => statusErrTag err
  | .invalidQueueSelect _         => "BAD_QSEL"
  | .queueConfigNotAllowed _ _    => "QCFG_DISALLOWED"
  | .queueAlreadyEnabled _        => "Q_ALREADY_ENABLED"
  | .invalidQueueSize _ _         => "BAD_QSIZE"
  | .queueEnableZeroForbidden _   => "QENABLE_ZERO_FORBIDDEN"
  | .invalidQueueEnableValue _ _  => "BAD_QENABLE_VAL"
  | .queueLayoutInvalid _         => "BAD_QLAYOUT"
  | .ringResetNotNegotiated       => "RING_RESET_UNNEGOTIATED"
  | .invalidQueueResetValue _     => "BAD_QRESET_VAL"
  | .notifyBeforeDriverOk _       => "NOTIFY_BEFORE_DRIVER_OK"
  | .notifyInactiveQueue _        => "NOTIFY_INACTIVE_Q"
  | .notifyWidthMismatch _ _      => "NOTIFY_WIDTH_MISMATCH"
  | .configAccessNotAllowed _     => "CFG_DISALLOWED"
  | .configOutOfBounds _ _        => "CFG_OOB"
  | .suspendTransitionNotPending _ => "SUSPEND_NOT_PENDING"
  | .suspendDrainIncomplete _      => "SUSPEND_DRAIN_INCOMPLETE"

/-- Canonical wire tag for an `MmioError`. -/
def mmioErrTag : MmioError → String
  | .placeholderDevice              => "PLACEHOLDER_DEVICE"
  | .invalidControlWidthOrAlign _ _ => "BAD_WIDTH_OR_ALIGN"
  | .unknownRegister _              => "UNKNOWN_REG"
  | .readFromWriteOnlyRegister _    => "READ_WRITE_ONLY"
  | .writeToReadOnlyRegister _      => "WRITE_READ_ONLY"
  | .featureWriteNotAllowed _       => "FEAT_WRITE_DISALLOWED"
  | .statusError err                => statusErrTag err
  | .invalidQueueSelect _           => "BAD_QSEL"
  | .queueConfigNotAllowed _ _      => "QCFG_DISALLOWED"
  | .queueAlreadyReady _            => "Q_ALREADY_READY"
  | .invalidQueueSize _ _           => "BAD_QSIZE"
  | .invalidQueueReadyValue _ _     => "BAD_QREADY_VAL"
  | .queueLayoutInvalid _           => "BAD_QLAYOUT"
  | .invalidInterruptAckBits _      => "BAD_INT_ACK"
  | .ringResetNotNegotiated         => "RING_RESET_UNNEGOTIATED"
  | .invalidQueueResetValue _       => "BAD_QRESET_VAL"
  | .notifyBeforeDriverOk _         => "NOTIFY_BEFORE_DRIVER_OK"
  | .notifyInactiveQueue _          => "NOTIFY_INACTIVE_Q"
  | .configAccessNotAllowed _       => "CFG_DISALLOWED"
  | .configOutOfBounds _ _          => "CFG_OOB"
  | .suspendTransitionNotPending _  => "SUSPEND_NOT_PENDING"
  | .suspendDrainIncomplete _       => "SUSPEND_DRAIN_INCOMPLETE"

/-- Parse semicolon-separated `LifecycleAction` list (`WS:s`, `WF:w:v`, `NR`, `ACK`, `DC`, `CS:0|1`, `CR:0|1`). -/
def parseLifecycleActionsM (raw : String) : ParseM (List LifecycleAction) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn ":" with
      | ["WS", sStr] =>
        let s ← parseU32OrHexM sStr
        .ok (.writeStatus s)
      | ["WF", wStr, vStr] =>
        let w ← parseNatOrHexM wStr
        if w ≥ 4 then .error .range
        else
          let v ← parseU32OrHexM vStr
          .ok (.writeDriverFeatureWord w v)
      | ["NR"]  => .ok .deviceSignalNeedsReset
      | ["ACK"] => .ok .ackConfigChange
      | ["DC"]  => .ok .deviceConfigChange
      | ["CS", bStr] =>
        let b ← parseBool01M bStr
        .ok (.deviceCompleteSuspend b)
      | ["CR", bStr] =>
        let b ← parseBool01M bStr
        .ok (.deviceCompleteResume b)
      | _ => .error .parse

/-- Extended PCI trace step supporting standard `PciAction`, BAR doorbell probes, and bridged Phase 1a ops. -/
inductive PciTraceStep where
  | action (act : PciAction)
  | resolveNotifyBar (barOff widthBytes rawVal : Nat)
  | bridgedOp (qIdx : Nat) (op : BridgedQueueOp)
  deriving DecidableEq, Repr

/-- Parse a compact bridged Phase 1a Split (`BS`) or Packed (`BP`) step token. -/
private def parseBridgedOpM (sp : List String) : ParseM (Nat × BridgedQueueOp) := do
  match sp with
  | ["BS", qStr, "R"] =>
    let q ← parseNatOrHexM qStr
    .ok (q, .split .resetQueue)
  | ["BS", qStr, "K", avStr] =>
    let q ← parseNatOrHexM qStr
    let av ← parseU16OrHexM avStr
    .ok (q, .split (.kick (BitVec.ofNat 16 av)))
  | ["BS", qStr, "P", avStr, headStr, addrStr, lenStr, flStr] =>
    let q ← parseNatOrHexM qStr
    let av ← parseU16OrHexM avStr
    let head ← parseU16OrHexM headStr
    let addr ← parseU64OrHexM addrStr
    let len ← parseU32OrHexM lenStr
    let fl ← parseU16OrHexM flStr
    let d : SplitDesc :=
      { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len, flags := BitVec.ofNat 16 fl, next := 0 }
    .ok (q, .split (.popAvail (BitVec.ofNat 16 av) (BitVec.ofNat 16 head) [(head, d)] []))
  | ["BS", qStr, "C", headStr, wrStr] =>
    let q ← parseNatOrHexM qStr
    let head ← parseU16OrHexM headStr
    let wr ← parseU32OrHexM wrStr
    .ok (q, .split (.completeUsed (BitVec.ofNat 16 head) wr))
  | ["BS", qStr, "N", flStr, ueStr] =>
    let q ← parseNatOrHexM qStr
    let fl ← parseU16OrHexM flStr
    let ue ← parseU16OrHexM ueStr
    .ok (q, .split (.checkUsedNotify (BitVec.ofNat 16 fl) (BitVec.ofNat 16 ue)))
  | ["BP", qStr, "R"] =>
    let q ← parseNatOrHexM qStr
    .ok (q, .packed .resetQueue)
  | ["BP", qStr, "K", offStr, wrStr] =>
    let q ← parseNatOrHexM qStr
    let off ← parseU16OrHexM offStr
    let wr ← parseBool01M wrStr
    .ok (q, .packed (.kick off wr))
  | _ => .error .parse

/-- Parse semicolon-separated `PciTraceStep` list. -/
def parsePciTraceStepsM (raw : String) : ParseM (List PciTraceStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      let sp := (trimToken item).splitOn ":"
      match sp with
      | ["RC", offStr, wStr] =>
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        .ok (.action (.driver (.readCommon off w)))
      | ["WC", offStr, wStr, vStr] =>
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        let v ← parseU64OrHexM vStr
        .ok (.action (.driver (.writeCommon off w v)))
      | ["ISR"] => .ok (.action (.driver .readIsr))
      | ["N", wStr, vStr] =>
        let w ← parseNatOrHexM wStr
        let v ← parseU32OrHexM vStr
        .ok (.action (.driver (.notifyQueue w v)))
      | ["NB", barOffStr, wStr, vStr] =>
        let barOff ← parseU32OrHexM barOffStr
        let w ← parseNatOrHexM wStr
        let v ← parseU32OrHexM vStr
        .ok (.resolveNotifyBar barOff w v)
      | ["RDC", offStr, wStr] =>
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        .ok (.action (.driver (.readDeviceConfig off w)))
      | ["WDC", offStr, wStr, vStr] =>
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        let v ← parseU64OrHexM vStr
        .ok (.action (.driver (.writeDeviceConfig off w v)))
      | ["SU", qStr] =>
        let q ← parseNatOrHexM qStr
        .ok (.action (.device (.signalUsed q)))
      | ["UC", offStr, hexStr] =>
        let off ← parseNatOrHexM offStr
        let bs ← parseHexBytesM hexStr
        .ok (.action (.device (.updateConfig off bs)))
      | ["NR"] => .ok (.action (.device .signalNeedsReset))
      | ["CQR", qStr] =>
        let q ← parseNatOrHexM qStr
        .ok (.action (.device (.completeQueueReset q)))
      | ["CS", bStr] =>
        let b ← parseBool01M bStr
        .ok (.action (.device (.completeSuspend b)))
      | ["CR", bStr] =>
        let b ← parseBool01M bStr
        .ok (.action (.device (.completeResume b)))
      | "BS" :: _ | "BP" :: _ =>
        let (q, op) ← parseBridgedOpM sp
        .ok (.bridgedOp q op)
      | _ => .error .parse

/-- Extended MMIO trace step supporting standard `MmioAction`, probe/access checks, and bridged Phase 1a ops. -/
inductive MmioTraceStep where
  | action (act : MmioAction)
  | probe (magic version devId : Nat)
  | checkDriverAccess (isWrite : Bool) (offset width : Nat)
  | bridgedOp (qIdx : Nat) (op : BridgedQueueOp)
  deriving DecidableEq, Repr

/-- Parse semicolon-separated `MmioTraceStep` list. -/
def parseMmioTraceStepsM (raw : String) : ParseM (List MmioTraceStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      let sp := (trimToken item).splitOn ":"
      match sp with
      | ["R", offStr, wStr] =>
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        .ok (.action (.driver (.readReg off w)))
      | ["W", offStr, wStr, vStr] =>
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        let v ← parseU64OrHexM vStr
        .ok (.action (.driver (.writeReg off w v)))
      | ["SU", qStr] =>
        let q ← parseNatOrHexM qStr
        .ok (.action (.device (.signalUsed q)))
      | ["UC", offStr, hexStr] =>
        let off ← parseNatOrHexM offStr
        let bs ← parseHexBytesM hexStr
        .ok (.action (.device (.updateConfig off bs)))
      | ["NR"] => .ok (.action (.device .signalNeedsReset))
      | ["CQR", qStr] =>
        let q ← parseNatOrHexM qStr
        .ok (.action (.device (.completeQueueReset q)))
      | ["CS", bStr] =>
        let b ← parseBool01M bStr
        .ok (.action (.device (.completeSuspend b)))
      | ["CR", bStr] =>
        let b ← parseBool01M bStr
        .ok (.action (.device (.completeResume b)))
      | ["PROBE", magStr, verStr, devStr] =>
        let mag ← parseU32OrHexM magStr
        let ver ← parseU32OrHexM verStr
        let dev ← parseU32OrHexM devStr
        .ok (.probe mag ver dev)
      | ["DCHK", rwStr, offStr, wStr] =>
        let isW ←
          match trimToken rwStr with
          | "R" => .ok false
          | "W" => .ok true
          | _   => .error .parse
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        .ok (.checkDriverAccess isW off w)
      | "BS" :: _ | "BP" :: _ =>
        let (q, op) ← parseBridgedOpM sp
        .ok (.bridgedOp q op)
      | _ => .error .parse

/-- Step-indexed mutation `(stepIdx, byteOffset, newBytes)` for `SNAP64` retry-loop testing. -/
structure ConfigSnapMut where
  stepIdx : Nat
  offset  : Nat
  bytes   : List UInt8
  deriving DecidableEq, Repr

/-- Operations supported by `TRANSPORT_CONFIG_TRACE`. -/
inductive ConfigTraceStep where
  | readLE (offset width : Nat)
  | writeLE (offset width val : Nat)
  | deviceUpdate (offset : Nat) (newBytes : List UInt8)
  | bumpGen (count : Nat)
  | readGen
  | snap64 (offset fuel : Nat) (muts : List ConfigSnapMut)
  deriving DecidableEq, Repr

private def parseConfigSnapMutsM (raw : String) : ParseM (List ConfigSnapMut) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ",").mapM fun item => do
      match (trimToken item).splitOn "=" with
      | [stepStr, rhsStr] =>
        let stepIdx ← parseNatOrHexM stepStr
        if stepIdx > 1024 then .error .range
        else
          match rhsStr.splitOn "@" with
          | [offStr, hexStr] =>
            let off ← parseNatOrHexM offStr
            let bs ← parseHexBytesM hexStr
            .ok { stepIdx := stepIdx, offset := off, bytes := bs }
          | _ => .error .parse
      | _ => .error .parse

/-- Parse semicolon-separated `ConfigTraceStep` list. -/
def parseConfigTraceStepsM (raw : String) : ParseM (List ConfigTraceStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn ":" with
      | ["R", offStr, wStr] =>
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        .ok (.readLE off w)
      | ["W", offStr, wStr, vStr] =>
        let off ← parseNatOrHexM offStr
        let w ← parseNatOrHexM wStr
        let v ← parseU64OrHexM vStr
        .ok (.writeLE off w v)
      | ["UC", offStr, hexStr] =>
        let off ← parseNatOrHexM offStr
        let bs ← parseHexBytesM hexStr
        .ok (.deviceUpdate off bs)
      | ["BUMP", cntStr] =>
        let cnt ← parseNatOrHexM cntStr
        if cnt > 1000000 then .error .range else .ok (.bumpGen cnt)
      | ["GEN"] =>
        .ok .readGen
      | ["SNAP64", offStr, fuelStr, mutsStr] =>
        let off ← parseNatOrHexM offStr
        let fuel ← parseNatOrHexM fuelStr
        if fuel > 64 then .error .range
        else
          let muts ← parseConfigSnapMutsM mutsStr
          .ok (.snap64 off fuel muts)
      | _ => .error .parse

/-- Materialize the observed states of the isolated SNAP64 probe. Each attempt reads
    generation, low word, high word, generation. Only successful data reads clear the dirty flag. -/
private def buildConfigSnapshotTrace {kind : TransportKind}
    (cs0 : ConfigSpaceState kind) (offset fuel : Nat)
    (muts : List ConfigSnapMut) : StepIdx → ConfigSpaceState kind :=
  let (_, observed, states) := (List.range (4 * fuel)).foldl (fun (cs, observed, states) t =>
    let cs := muts.foldl (fun cur m =>
      if m.stepIdx == t then (cur.deviceUpdate? m.offset m.bytes).getD cur else cur) cs
    let readsData := match t % 4 with
      | 1 => cs.accessValid offset 4
      | 2 => cs.accessValid (offset + 4) 4
      | _ => false
    if readsData then
      let next := cs.afterRead
      (next, next, states.push next)
    else
      -- A generation read does not observe bytes changed after the last data read.
      (cs, observed, states.push observed)) (cs0, cs0, #[])
  fun t => states[t]?.getD observed

private def fmtLifecycleOutcome : LifecycleOutcome → String
  | .ok _               => "OK"
  | .featuresRejected _ => "FOK_REJ"
  | .rejected err _     => s!"E:{lifecycleErrTag err}"

private def fmtPciOutcome : PciStepOutcome → String
  | .ok _               => "OK"
  | .readOk val _       => s!"R:{val}"
  | .featuresRejected _ => "FOK_REJ"
  | .rejected err _     => s!"E:{pciErrTag err}"

private def fmtMmioOutcome : MmioStepOutcome → String
  | .ok _               => "OK"
  | .readOk val _       => s!"R:{val}"
  | .featuresRejected _ => "FOK_REJ"
  | .rejected err _     => s!"E:{mmioErrTag err}"

private def fmtMmioProbeOutcome : MmioProbeOutcome → String
  | .validDevice devId       => s!"PROBE_OK:{devId.toNat}"
  | .placeholderAbortNoError => "PROBE_PLACEHOLDER"
  | .invalidMagic            => "PROBE_BAD_MAGIC"
  | .unsupportedVersion      => "PROBE_BAD_VERSION"

private def fmtNotifyDecodeResult : Except NotifyDecodeErr DecodedNotifyData → String
  | .ok (.vqOnly tok) =>
    s!"RES|OK|VQ_ONLY|{tok.toNat}"
  | .ok (.splitWithData tok availIdx) =>
    s!"RES|OK|SPLIT_DATA|{tok.toNat}|{availIdx.toNat}"
  | .ok (.packedWithData tok nextOff nextWrap) =>
    s!"RES|OK|PACKED_DATA|{tok.toNat}|{nextOff.toNat}|{b2s nextWrap}"
  | .error .notifConfigDataUnsupportedOnMmio =>
    "RES|ERR|NOTIF_CFG_DATA_UNSUPPORTED_ON_MMIO"
  | .error (.invalidAccessWidth w) =>
    s!"RES|ERR|INVALID_WIDTH:{w}"
  | .error (.highBitsNonZeroWithoutNotifData _) =>
    "RES|ERR|HIGH_BITS_NONZERO"
  | .error (.tokenMismatch exp act) =>
    s!"RES|ERR|TOKEN_MISMATCH:{exp.toNat}:{act.toNat}"

private def joinOrDash (xs : List String) : String :=
  if xs.isEmpty then "-" else String.intercalate "," xs

private def fmtPciQueueSlot (q : QueueSlotConfig) : String :=
  s!"{q.size}:{b2s q.enabled}:{b2s q.resetting}:{fmtHexNat q.descAddr.toNat}:{fmtHexNat q.driverAreaAddr.toNat}:{fmtHexNat q.deviceAreaAddr.toNat}:{q.msixVector.toNat}"

private def fmtMmioQueueSlot (q : QueueSlotConfig) : String :=
  s!"{q.size}:{b2s q.enabled}:{b2s q.resetting}:{fmtHexNat q.descAddr.toNat}:{fmtHexNat q.driverAreaAddr.toNat}:{fmtHexNat q.deviceAreaAddr.toNat}"

private def fmtSplitOutcomeTag : SplitStepOutcome → String
  | .haltedNeedsReset => "HALTED"
  | .spuriousKick     => "SPURIOUS"
  | .popped _         => "POPPED"
  | .completed _ _    => "COMPLETED"
  | .notified b       => s!"NOTIFY_{b2s b}"
  | .eventIdxUpdated  => "EV_UPD"
  | .resetDone        => "RESET"
  | .faultTriggered _ => "FAULT"

private def fmtPackedOutcomeTag : PackedStepOutcome → String
  | .haltedNeedsReset => "HALTED"
  | .spuriousKick     => "SPURIOUS"
  | .noAvail          => "NO_AVAIL"
  | .popped _         => "POPPED"
  | .completed _ _ _  => "COMPLETED"
  | .notified b       => s!"NOTIFY_{b2s b}"
  | .resetDone        => "RESET"
  | .faultTriggered _ => "FAULT"

private def fmtBridgeOutcome : BridgeStepOutcome → String
  | .splitStep out u f c  => s!"B_SPLIT_{fmtSplitOutcomeTag out}_U{b2s u}_F{b2s f}_C{b2s c}"
  | .packedStep out u f c => s!"B_PACKED_{fmtPackedOutcomeTag out}_U{b2s u}_F{b2s f}_C{b2s c}"
  | .blockedNotOperational => "B_BLOCKED_NOT_LIVE"
  | .blockedQueueDisabled  => "B_BLOCKED_DISABLED"
  | .invalidQueueOrMode    => "B_INVALID"

private def fmtTransportKickOutcome? (baseTag : String) : Option BridgeStepOutcome → String
  | none => baseTag
  | some (.splitStep (.faultTriggered _) _ _ cfgIrq)  => s!"{baseTag}:KFAULT:C{b2s cfgIrq}"
  | some (.packedStep (.faultTriggered _) _ _ cfgIrq) => s!"{baseTag}:KFAULT:C{b2s cfgIrq}"
  | some .blockedNotOperational                       => s!"{baseTag}:KBLOCKED_NOT_LIVE"
  | some .blockedQueueDisabled                        => s!"{baseTag}:KBLOCKED_DISABLED"
  | some .invalidQueueOrMode                          => s!"{baseTag}:KINVALID"
  | some _                                            => baseTag

private def evalPciTraceHelper
    (offeredStr maxSzStr ramStr msixEnStr msixCntStr stepsStr : String)
    (extCfg : Bool × BitVec 16 × BitVec 16 × BitVec 32) : ParseM String := do
  let offered ← parseFeatureMaskM offeredStr
  let maxSizes ← parseQueueMaxSizesM maxSzStr
  let ram ← parseTransportRamRangesM ramStr
  let msixEn ← parseBool01M msixEnStr
  let msixCnt ← parseNatOrHexM msixCntStr
  if msixCnt > 0x800 then
    .error .range
  else
    let steps ← parsePciTraceStepsM stepsStr
    let (sriovCap, adminIdx, adminNum, notifyMult) := extCfg
    let cfg : PciDeviceConfig :=
      { offeredFeatures     := offered
        queueMaxSizes       := maxSizes
        ram                 := ram
        msixEnabled         := msixEn
        msixTableSize       := msixCnt
        notifyOffMultiplier := notifyMult
        sriovCap            := sriovCap
        adminQueueIndex     := adminIdx
        adminQueueNum       := adminNum }
    let hasBridged := steps.any fun
      | .bridgedOp _ _ => true
      | _ => false
    let (st, revOuts) :=
      if hasBridged then
        let (bsF, rOuts) := steps.foldl (fun (bs, acc) stp =>
          match stp with
          | .action act =>
            let (bs', out, kOut) := stepPciBridged cfg QueuePolicy.oasisStrict bs act
            (bs', fmtTransportKickOutcome? (fmtPciOutcome out) kOut :: acc)
          | .resolveNotifyBar barOff w rawVal =>
            let tag :=
              match resolvePciNotifyTargetQueue cfg bs.transport barOff w rawVal with
              | some (qIdx, _) => s!"NB:{qIdx}"
              | none           => "E:BAD_NOTIFY_BAR"
            (bs, tag :: acc)
          | .bridgedOp qIdx op =>
            let (bs', bOut) := stepPciBridgedQueueOp cfg QueuePolicy.oasisStrict bs qIdx op
            (bs', fmtBridgeOutcome bOut :: acc)) (initPciBridgedState cfg, [])
        (bsF.transport, rOuts)
      else
        steps.foldl (fun (cur, acc) stp =>
          match stp with
          | .action act =>
            let out := stepPci cfg cur act
            (out.state, fmtPciOutcome out :: acc)
          | .resolveNotifyBar barOff w rawVal =>
            let tag :=
              match resolvePciNotifyTargetQueue cfg cur barOff w rawVal with
              | some (qIdx, _) => s!"NB:{qIdx}"
              | none           => "E:BAD_NOTIFY_BAR"
            (cur, tag :: acc)
          | .bridgedOp _ _ => (cur, "B_INVALID" :: acc)) (initPciState cfg, [])
    let qStr := joinOrDash (st.queues.map fmtPciQueueSlot)
    let msixStr := joinOrDash (st.msixDelivered.map (fun v => toString v.toNat))
    let outStr := joinOrDash revOuts.reverse
    .ok s!"RES|{st.status.toNat}|{fmtHexNat st.driverFeatures}|{b2s st.featuresLocked}|{b2s st.activated}|{st.isrStatus.toNat}|{st.configSpace.exposedGeneration}|{st.configMsixVector.toNat}|{qStr}|{msixStr}|{outStr}"

private def evalMmioTraceHelper
    (offeredStr maxSzStr ramStr stepsStr : String)
    (extCfg : Nat × List (BitVec 64 × BitVec 64)) : ParseM String := do
  let offered ← parseFeatureMaskM offeredStr
  let maxSizes ← parseQueueMaxSizesM maxSzStr
  let ram ← parseTransportRamRangesM ramStr
  let steps ← parseMmioTraceStepsM stepsStr
  let (devId, shmRegs) := extCfg
  let cfg : MmioDeviceConfig :=
    { deviceId        := BitVec.ofNat 32 devId
      offeredFeatures := offered
      queueMaxSizes   := maxSizes
      ram             := ram
      shmRegions      := shmRegs }
  let hasBridged := steps.any fun
    | .bridgedOp _ _ => true
    | _ => false
  let (st, revOuts) :=
    if hasBridged then
      let (bsF, rOuts) := steps.foldl (fun (bs, acc) stp =>
        match stp with
        | .action act =>
          let (bs', out, kOut) := stepMmioBridged cfg QueuePolicy.oasisStrict bs act
          (bs', fmtTransportKickOutcome? (fmtMmioOutcome out) kOut :: acc)
        | .probe mag ver dId =>
          (bs, fmtMmioProbeOutcome (mmioProbeDevice (BitVec.ofNat 32 mag) (BitVec.ofNat 32 ver) (BitVec.ofNat 32 dId)) :: acc)
        | .checkDriverAccess isW off w =>
          let ok := mmioDriverAccessCheck cfg bs.transport isW off w
          (bs, s!"DCHK:{b2s ok}" :: acc)
        | .bridgedOp qIdx op =>
          let (bs', bOut) := stepMmioBridgedQueueOp cfg QueuePolicy.oasisStrict bs qIdx op
          (bs', fmtBridgeOutcome bOut :: acc)) (initMmioBridgedState cfg, [])
      (bsF.transport, rOuts)
    else
      steps.foldl (fun (cur, acc) stp =>
        match stp with
        | .action act =>
          let out := stepMmio cfg cur act
          (out.state, fmtMmioOutcome out :: acc)
        | .probe mag ver dId =>
          (cur, fmtMmioProbeOutcome (mmioProbeDevice (BitVec.ofNat 32 mag) (BitVec.ofNat 32 ver) (BitVec.ofNat 32 dId)) :: acc)
        | .checkDriverAccess isW off w =>
          let ok := mmioDriverAccessCheck cfg cur isW off w
          (cur, s!"DCHK:{b2s ok}" :: acc)
        | .bridgedOp _ _ => (cur, "B_INVALID" :: acc)) (initMmioState cfg, [])
  let qStr := joinOrDash (st.queues.map fmtMmioQueueSlot)
  let outStr := joinOrDash revOuts.reverse
  .ok s!"RES|{st.status.toNat}|{fmtHexNat st.driverFeatures}|{b2s st.featuresLocked}|{b2s st.activated}|{st.interruptStatus.toNat}|{st.configSpace.exposedGeneration}|{st.queueSelect.toNat}|{qStr}|{outStr}"

/-- Evaluate one parsed transport oracle command. -/
def evalTransportCommandM (kind : TransportCommandKind) (args : List String) : ParseM String := do
  match kind, args with
  | .TransportLifecycle, [kindStr, offeredStr, stepsStr] =>
    let tk ← parseTransportKindM kindStr
    let offered ← parseFeatureMaskM offeredStr
    let acts ← parseLifecycleActionsM stepsStr
    let cfg : LifecycleConfig := { kind := tk, offeredFeatures := offered }
    let (st, outs) := runLifecycleTrace cfg initLifecycleState acts
    let outTags := joinOrDash (outs.map fmtLifecycleOutcome)
    .ok s!"RES|{st.status.toNat}|{fmtHexNat st.driverFeatures}|{b2s st.featuresLocked}|{b2s st.configChangePending}|{outTags}"

  | .TransportLifecycle, [kindStr, offeredStr, stepsStr, sriovStr] =>
    let tk ← parseTransportKindM kindStr
    let offered ← parseFeatureMaskM offeredStr
    let acts ← parseLifecycleActionsM stepsStr
    let sriov ← parseBool01M sriovStr
    let cfg : LifecycleConfig := { kind := tk, offeredFeatures := offered, sriovCap := sriov }
    let (st, outs) := runLifecycleTrace cfg initLifecycleState acts
    let outTags := joinOrDash (outs.map fmtLifecycleOutcome)
    .ok s!"RES|{st.status.toNat}|{fmtHexNat st.driverFeatures}|{b2s st.featuresLocked}|{b2s st.configChangePending}|{outTags}"

  | .TransportPciTrace, [offeredStr, maxSzStr, ramStr, msixEnStr, msixCntStr, stepsStr] =>
    evalPciTraceHelper offeredStr maxSzStr ramStr msixEnStr msixCntStr stepsStr (true, 0, 0, 4)

  | .TransportPciTrace, [offeredStr, maxSzStr, ramStr, msixEnStr, msixCntStr, stepsStr, extStr] =>
    let ext ← parsePciExtCfgM extStr
    evalPciTraceHelper offeredStr maxSzStr ramStr msixEnStr msixCntStr stepsStr ext

  | .TransportMmioTrace, [offeredStr, maxSzStr, ramStr, stepsStr] =>
    evalMmioTraceHelper offeredStr maxSzStr ramStr stepsStr (1, [])

  | .TransportMmioTrace, [offeredStr, maxSzStr, ramStr, stepsStr, extStr] =>
    let ext ← parseMmioExtCfgM extStr
    evalMmioTraceHelper offeredStr maxSzStr ramStr stepsStr ext

  | .TransportFeatureNegotiate, [kindStr, sriovStr, depsStr, offeredStr, acceptedStr] =>
    let tk ← parseTransportKindM kindStr
    let sriov ← parseBool01M sriovStr
    let deps ← parseFeatureDepsM depsStr
    let offered ← parseFeatureMaskM offeredStr
    let accepted ← parseFeatureMaskM acceptedStr
    let devOk := deviceOfferedFeaturesValid tk offered deps sriov
    let drvOk := driverAcceptedFeaturesValid tk offered accepted deps sriov
    let bothOk := devOk && drvOk
    let vq := toVqFeatures accepted
    let nd := hasFeatureBit accepted VIRTIO_F_NOTIFICATION_DATA
    let ncd := hasFeatureBit accepted VIRTIO_F_NOTIF_CONFIG_DATA
    let rr := hasFeatureBit accepted VIRTIO_F_RING_RESET
    let avq := hasFeatureBit accepted VIRTIO_F_ADMIN_VQ
    .ok s!"RES|{b2s devOk}|{b2s drvOk}|{b2s bothOk}|{b2s vq.indirectDesc}:{b2s vq.eventIdx}:{b2s vq.ringPacked}:{b2s vq.inOrder}|{b2s nd}:{b2s ncd}:{b2s rr}:{b2s avq}"

  | .TransportNotifyDecode, [kindStr, ndStr, ncdStr, pkStr, vqStr, qCfgStr, wStr, rawStr] =>
    let tk ← parseTransportKindM kindStr
    let nd ← parseBool01M ndStr
    let ncd ← parseBool01M ncdStr
    let pk ← parseBool01M pkStr
    let vqIdx ← parseU16OrHexM vqStr
    let qCfg ← parseU16OrHexM qCfgStr
    let widthBytes ← parseNatOrHexM wStr
    if widthBytes ≥ 256 then
      .error .range
    else
      let raw ← parseU32OrHexM rawStr
      .ok (fmtNotifyDecodeResult (decodeDriverNotify tk nd ncd pk (BitVec.ofNat 16 vqIdx) (BitVec.ofNat 16 qCfg) widthBytes (BitVec.ofNat 32 raw)))

  | .TransportConfigTrace, [kindStr, initHexStr, stepsStr] =>
    let tk ← parseTransportKindM kindStr
    let initBytes ← parseHexBytesM initHexStr
    let steps ← parseConfigTraceStepsM stepsStr
    let cs0 : ConfigSpaceState tk := { deviceConfig := initBytes }
    -- Keep the unwrapped increment count for the diagnostic output only.
    let (csF, count, revOuts) := steps.foldl (fun (cs, count, acc) stp =>
      match stp with
      | .readLE off w =>
        match cs.readLE? off w with
        | some v => (cs.afterRead, count + cs.dirty.toNat, s!"R:{v}" :: acc)
        | none   => (cs, count, "E:CFG_OOB" :: acc)
      | .writeLE off w val =>
        match cs.writeLE? off w val with
        | some cs' => (cs', count, "OK" :: acc)
        | none     => (cs, count, "E:CFG_OOB" :: acc)
      | .deviceUpdate off bs =>
        match cs.deviceUpdate? off bs with
        | some cs' => (cs', count, s!"UC:{cs'.exposedGeneration}" :: acc)
        | none     => (cs, count, "E:CFG_OOB" :: acc)
      | .bumpGen cnt =>
        let cs' := { cs with configGeneration := cs.configGeneration + BitVec.ofNat _ cnt }
        (cs', count + cnt, s!"GEN:{cs'.exposedGeneration}" :: acc)
      | .readGen =>
        (cs, count, s!"GEN:{cs.exposedGeneration}" :: acc)
      | .snap64 off fuel muts =>
        let trace := buildConfigSnapshotTrace cs off fuel muts
        let tag :=
          match readConfigU64Snapshot tk trace off fuel 0 with
          | some (val, tStart, tEnd) => s!"SNAP_OK:{fmtHexNat val}:{tStart}:{tEnd}"
          | none                     => "SNAP_FAIL"
        (cs, count, tag :: acc)) (cs0, 0, [])
    let outStr := joinOrDash revOuts.reverse
    .ok s!"RES|{count}|{csF.exposedGeneration}|{fmtHexBytes csF.deviceConfig}|{outStr}"

  | _, _ => .error .parse

/-- Dispatch a trimmed CLI line if its opcode belongs to `TransportCommandKind`. -/
def dispatchTransportLine? (trimmed : String) : Option String :=
  match trimmed.splitOn "|" with
  | [] => none
  | opStr :: args =>
    match TransportCommandKind.fromWireTag? (trimToken opStr) with
    | none => none
    | some kind =>
      match evalTransportCommandM kind args with
      | .ok out    => some out
      | .error err => some (fmtParseErr err)

/-- Built-in self-test suite for all 6 `TRANSPORT_*` commands. -/
def runTransportSelfTest : IO UInt32 := do
  let eval (ln : String) : String := (dispatchTransportLine? ln).getD "ERR|NO_DISPATCH"
  let checks : List (String × Bool) :=
    [ ("TRANSPORT_LIFECYCLE full modern handshake + reset",
        eval "TRANSPORT_LIFECYCLE|pci|0x100000000|WS:1;WS:3;WF:1:1;WS:11;WS:15;WS:0" ==
          "RES|0|0x0|0|0|OK,OK,OK,OK,OK,OK")
    , ("TRANSPORT_LIFECYCLE MMIO rejects PCI-only feature",
        eval "TRANSPORT_LIFECYCLE|mmio|0x2100000000|WS:1;WS:3;WF:1:0x21;WS:11" ==
          "RES|3|0x2100000000|0|0|OK,OK,OK,FOK_REJ")
    , ("TRANSPORT_LIFECYCLE PCI sriovCap=0 rejects SR_IOV",
        eval "TRANSPORT_LIFECYCLE|pci|0x2100000000|WS:1;WS:3;WF:1:0x21;WS:11|0" ==
          "RES|3|0x2100000000|0|0|OK,OK,OK,FOK_REJ")
    , ("TRANSPORT_PCI_TRACE split-write + enable + post-enable immutability + queue_enable=0 rejection",
        eval "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x18:2:8;WC:0x24:4:0;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x18:2:4;WC:0x1C:2:0" ==
          "RES|11|0x100000000|1|0|0|0|65535|8:1:0:0x1000:0x2000:0x3000:65535|-|OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,E:Q_ALREADY_ENABLED,E:QENABLE_ZERO_FORBIDDEN")
    , ("TRANSPORT_PCI_TRACE ADMIN_VQ read-only + notifyOffMultiplier=0 shared doorbell",
        eval "TRANSPORT_PCI_TRACE|0x20100000000|16,16|0,0x1000000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x201;WC:0x14:1:11;RC:0x3C:2;RC:0x3E:2;WC:0x3C:2:9;NB:0:2:1|1:2:1:0" ==
          "RES|11|0x20100000000|1|0|0|0|65535|16:0:0:0x0:0x0:0x0:65535,16:0:0:0x0:0x0:0x0:65535|-|OK,OK,OK,OK,OK,R:2,R:1,E:READ_ONLY,NB:1")
    , ("TRANSPORT_MMIO_TRACE 32-bit truncation protection on Status/QueueSize/QueueSel",
        eval "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;W:0x38:4:0x10010;W:0x70:4:0x100;W:0x30:4:0x10000;R:0x34:4" ==
          "RES|11|0x100000000|1|0|0|0|65536|0:0:0:0x0:0x0:0x0|OK,OK,OK,OK,OK,E:BAD_QSIZE,E:UNDEF_BITS,OK,R:0")
    , ("TRANSPORT_MMIO_TRACE DeviceID=0 placeholder abort + SHM discovery & sentinel",
        eval "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|R:0x00:4;R:0x08:4;R:0x0C:4;W:0x70:4:1|0" ==
          "RES|0|0x0|0|0|0|0|0|0:0:0:0x0:0x0:0x0|R:1953655158,R:0,E:PLACEHOLDER_DEVICE,E:PLACEHOLDER_DEVICE" &&
        eval "TRANSPORT_MMIO_TRACE|0x100000000|16|0,0x1000000|W:0xAC:4:0;R:0xB0:4;R:0xB8:4;R:0xBC:4;W:0xAC:4:1;R:0xB0:4|1@0x200000000,0x1000" ==
          "RES|0|0x0|0|0|0|0|0|0:0:0:0x0:0x0:0x0|OK,R:4096,R:0,R:2,OK,R:4294967295")
    , ("TRANSPORT_FEATURE_NEGOTIATE PCI NOTIF_CONFIG_DATA without NOTIFICATION_DATA, sriovCap, deps, toVqFeatures",
        eval "TRANSPORT_FEATURE_NEGOTIATE|pci|0|-|0x8100000000|0x8100000000" ==
          "RES|1|1|1|0:0:0:0|0:1:0:0" &&
        eval "TRANSPORT_FEATURE_NEGOTIATE|pci|0|-|0x2100000000|0x2100000000" ==
          "RES|0|0|0|0:0:0:0|0:0:0:0" &&
        eval "TRANSPORT_FEATURE_NEGOTIATE|pci|1|0:1|0x530000003|0x530000001" ==
          "RES|1|0|0|1:1:1:0|0:0:0:0")
    , ("TRANSPORT_NOTIFY_DECODE all 4 PCI combos, MMIO exclusion, Split vs Packed",
        eval "TRANSPORT_NOTIFY_DECODE|pci|0|1|0|1|0x135|2|0x135" ==
          "RES|OK|VQ_ONLY|309" &&
        eval "TRANSPORT_NOTIFY_DECODE|pci|1|1|0|1|0x135|4|0xbeef0135" ==
          "RES|OK|SPLIT_DATA|309|48879" &&
        eval "TRANSPORT_NOTIFY_DECODE|pci|1|0|1|2|0|4|0x80130002" ==
          "RES|OK|PACKED_DATA|2|19|1" &&
        eval "TRANSPORT_NOTIFY_DECODE|mmio|0|1|0|0|0|4|0" ==
          "RES|ERR|NOTIF_CFG_DATA_UNSUPPORTED_ON_MMIO")
    , ("TRANSPORT_CONFIG_TRACE PCI 256-wrap vs MMIO u32 + readConfigU64Snapshot torn-read retry",
        eval "TRANSPORT_CONFIG_TRACE|pci|0100000002000000|BUMP:256;GEN;SNAP64:0:3:2=0@0a0000000b000000" ==
          "RES|256|0|0100000002000000|GEN:0,GEN:0,SNAP_OK:0xb0000000a:4:7" &&
        eval "TRANSPORT_CONFIG_TRACE|mmio|0100000002000000|BUMP:256;GEN;SNAP64:0:1:2=0@0a0000000b000000" ==
          "RES|256|256|0100000002000000|GEN:256,GEN:256,SNAP_FAIL")
    , ("TRANSPORT_{PCI,MMIO}_TRACE bridged Phase 1a lifecycle, raw reset ban, pause/resume & fault propagation",
        eval "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;BS:0:K:1;WC:0x14:1:15;BS:0:R;BS:0:P:1:0:0x5000:64:0;BS:0:C:0:0;BS:0:N:0:0;ISR" ==
          "RES|15|0x100000000|1|1|0|0|65535|8:1:0:0x1000:0x2000:0x3000:65535|-|OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,B_BLOCKED_NOT_LIVE,OK,B_INVALID,B_SPLIT_POPPED_U0_F0_C0,B_SPLIT_COMPLETED_U0_F0_C0,B_SPLIT_NOTIFY_1_U1_F0_C0,R:1" &&
        eval "TRANSPORT_MMIO_TRACE|0x10100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x101;W:0x70:4:11;W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;W:0x70:4:15;BS:0:P:1:0:0x5000:64:0;W:0x44:4:0;BS:0:K:0;W:0x44:4:1;BS:0:C:0:0;BS:0:K:99;BS:0:K:0;R:0x60:4" ==
          "RES|79|0x10100000000|1|1|2|0|0|8:1:0:0x1000:0x2000:0x3000|OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,B_SPLIT_POPPED_U0_F0_C0,OK,B_BLOCKED_DISABLED,OK,B_SPLIT_COMPLETED_U0_F0_C0,B_SPLIT_FAULT_U0_F1_C1,B_BLOCKED_NOT_LIVE,R:2")
    , ("TRANSPORT_* VIRTIO 1.4 Device Suspend/Resume, deferred config IRQ & unnegotiated rejection",
        eval "TRANSPORT_LIFECYCLE|pci|0x80100000000|WS:1;WS:3;WF:1:0x801;WS:11;WS:15;WS:31;CS:1;DC;WS:31;CR:1" ==
          "RES|15|0x80100000000|1|1|OK,OK,OK,OK,OK,OK,OK,OK,OK,OK" &&
        eval "TRANSPORT_LIFECYCLE|mmio|0x100000000|WS:1;WS:3;WF:1:1;WS:11;WS:15;WS:31" ==
          "RES|15|0x100000000|1|0|OK,OK,OK,OK,OK,E:SUSPEND_UNNEGOTIATED" &&
        eval "TRANSPORT_PCI_TRACE|0x80100000000|16|0,0x1000000|0|0|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:0x801;WC:0x14:1:11;WC:0x14:1:15;WC:0x14:1:31;CS:1;WDC:0:1:1;UC:0:42;ISR;WC:0x14:1:31;CR:1;ISR" ==
          "RES|15|0x80100000000|1|1|0|0|65535|16:0:0:0x0:0x0:0x0:65535|-|OK,OK,OK,OK,OK,OK,OK,OK,E:CFG_DISALLOWED,OK,R:0,OK,OK,R:2" &&
        eval "TRANSPORT_MMIO_TRACE|0x80100000000|16|0,0x1000000|W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:0x801;W:0x70:4:11;W:0x70:4:15;W:0x70:4:31;CS:0" ==
          "RES|95|0x80100000000|1|1|2|0|0|0:0:0:0x0:0x0:0x0|OK,OK,OK,OK,OK,OK,OK,OK")
    , ("TRANSPORT_* strict parser & range rejection",
        eval "TRANSPORT_LIFECYCLE|bad|0x100000000|NONE" == "ERR|PARSE" &&
        eval "TRANSPORT_LIFECYCLE|pci|0x100000000|WF:4:1" == "ERR|RANGE" &&
        eval "TRANSPORT_PCI_TRACE|0x100000000|16|0,0x1000|0|9999|NONE" == "ERR|RANGE" &&
        eval "TRANSPORT_FEATURE_NEGOTIATE|pci|2|-|0x100000000|0x100000000" == "ERR|RANGE" &&
        eval "TRANSPORT_NOTIFY_DECODE|pci|0|0|0|65536|0|2|0" == "ERR|RANGE" &&
        eval "TRANSPORT_CONFIG_TRACE|pci|00|SNAP64:0:99:-" == "ERR|RANGE")
    ]
  for (label, ok) in checks do
    if !ok then
      IO.eprintln s!"Transport self-test failed: {label}"
      return 1
  return 0

end LeanVirtio.Oracle
