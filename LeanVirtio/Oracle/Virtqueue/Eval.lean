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
# Virtqueue Differential Oracle Evaluator & Self-Tests

Command parsers, protocol evaluators, and built-in self-test suite for
OASIS VIRTIO 1.4 Split (§2.7) and Packed (§2.8) Virtqueue oracle commands.
-/
module

public import LeanVirtio.Spec.Virtqueue
import all LeanVirtio.Spec.Virtqueue
public import LeanVirtio.Oracle.Virtqueue.Schema
import all LeanVirtio.Oracle.Virtqueue.Schema
public import LeanVirtio.Oracle.Virtqueue.FastEval
import all LeanVirtio.Oracle.Virtqueue.FastEval
public import LeanVirtio.Oracle.Virtqueue.Clauses
import all LeanVirtio.Oracle.Virtqueue.Clauses
public import LeanVirtio.Oracle.Virtqueue.Filter
import all LeanVirtio.Oracle.Virtqueue.Filter
public import LeanVirtio.Oracle.Virtqueue.Session
import all LeanVirtio.Oracle.Virtqueue.Session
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

private def sampleGuestRam256MiB : RamLayout :=
  { ranges := [⟨0x0, 0x1000_0000⟩] }

private def sampleSplitCfg : VqConfig :=
  { size           := 256
    descAddr       := 0x1000
    driverAreaAddr := 0x3000
    deviceAreaAddr := 0x4000
    features       := { eventIdx := true } }

private def samplePackedCfg : VqConfig :=
  { size           := 256
    descAddr       := 0x1000
    driverAreaAddr := 0x3000
    deviceAreaAddr := 0x3010
    features       := { eventIdx := true, ringPacked := true } }

private def sampleValidSplitOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x10000, len := 16,  flags := VIRTQ_DESC_F_NEXT, next := 1 }
  | 1, 1 => some { addr := 0x20000, len := 512, flags := VIRTQ_DESC_F_NEXT, next := 2 }
  | 2, 2 => some { addr := 0x30000, len := 1,   flags := VIRTQ_DESC_F_WRITE, next := 0 }
  | _, _ => none

private def sampleValidPackedOracle : PackedDescOracle
  | 0, 0 => some { addr := 0x10000#64, len := 32#32, id := 0#16,
                   flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_NEXT }
  | 1, 1 => some { addr := 0x20000#64, len := 64#32, id := 42#16,
                   flags := VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_WRITE }
  | _, _ => none

def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
  else none

def parseRaw16BytesM (raw : String) : ParseM (List UInt8) := do
  let clean := trimToken raw
  if clean.contains ',' then
    let parts := clean.splitOn ","
    if parts.length != 16 then .error .parse
    else parts.mapM parseU8NatM
  else
    let chars := clean.toList
    if chars.length != 32 then .error .parse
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

def parseFastConsumerMemOpsM (raw : String) : ParseM (List FastConsumerMemOp) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn ":" with
      | [kindTok, regTok] =>
        match (trimToken regTok).splitOn "," with
        | [aS, lS] =>
          let a ← parseU64NatM aS
          let l ← parseU32NatM lS
          let r : GuestRange := { addr := a, len := l }
          match trimToken kindTok with
          | "R" => .ok (.readRange r)
          | "W" => .ok (.writeRange r l)
          | "D" => .ok (.discardRange r)
          | _   => .error .parse
        | [aS, lS, pS] =>
          let a ← parseU64NatM aS
          let l ← parseU32NatM lS
          let payLen ← parseU32NatM pS
          let r : GuestRange := { addr := a, len := l }
          match trimToken kindTok with
          | "W" => .ok (.writeRange r payLen)
          | _   => .error .parse
        | _ => .error .parse
      | _ => .error .parse

def fnv1a64 (bs : List UInt8) : UInt64 :=
  bs.foldl (fun h b => (h ^^^ b.toUInt64) * 0x100000001b3) 0xcbf29ce484222325

def chainErrWireTag : ChainErr → String
  | .IndexOutOfBounds _   => "IndexOutOfBounds"
  | .ReadFault _ _        => "ReadFault"
  | .UnnegotiatedFlag _   => "UnnegotiatedFlag"
  | .WriteFollowedByRead _ => "WriteFollowedByRead"
  | .RangeInvalid _ _     => "RegionInvalid"
  | .TotalLenOverflow _ _ => "TotalLenOverflow"
  | .LoopOrTooLong _      => "LoopOrTooLong"
  | .MidChainUnavailable _ => "MidChainUnavailable"
  | .IndirectNotModelled _ => "IndirectNotModelled"

def evalSplitConsumerUnderPolicy
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle) (head readReqLen writeRespLen maxAlloc : Nat) : String :=
  match chainSpec pol cfg ram rd head with
  | .error err => s!"RES|ERR|{chainErrWireTag err}"
  | .ok vc =>
    let m0 : ByteMem := fun a => UInt8.ofNat (((a * 131) + 0x5A) % 256)
    let consumer := mkCanonicalEchoConsumer readReqLen writeRespLen maxAlloc
    let readCap := totalRangeBytes vc.readable
    let writeCap := totalRangeBytes vc.writable
    let reqAlloc := max readReqLen writeRespLen
    match execDeviceConsumer consumer () m0 vc.readable vc.writable with
    | .rejectedOverBudget _ m1 usedLen allocBytes =>
      let expAlloc := if readCap > maxAlloc then 0 else min (max readCap reqAlloc) maxAlloc
      let auditOk :=
        (usedLen == 0) &&
        (allocBytes ≤ maxAlloc) &&
        (allocBytes == expAlloc) &&
        ((flatRanges vc.writable).all fun a => m1 a == m0 a)
      s!"RES|BUDGET_CAP|{usedLen}|{b2s auditOk}"
    | .completed _ m1 usedLen allocBytes =>
      let reqSlice := (readByteStream m0 vc.readable).take readReqLen
      let elem : UsedElem := { id := BitVec.ofNat 32 head, len := BitVec.ofNat 32 usedLen }
      let writtenSlice := splitDrvConsumeUsedBytes elem (readByteStream m1 vc.writable)
      let expWrite := min writeRespLen writeCap
      let expAlloc := max readCap reqAlloc
      let writtenAddrs := (flatRanges vc.writable).take usedLen
      let auditOk :=
        consumerUsedLenCheck vc.writable writtenSlice.length usedLen &&
        (usedLen == expWrite) &&
        (allocBytes == expAlloc) &&
        (allocBytes ≤ maxAlloc) &&
        (((flatRanges vc.writable).drop usedLen).all fun a => writtenAddrs.contains a || m1 a == m0 a) &&
        ((flatRanges vc.readable).all fun a => writtenAddrs.contains a || m1 a == m0 a)
      let rHash := (fnv1a64 reqSlice).toNat
      let wHash := (fnv1a64 writtenSlice).toNat
      s!"RES|OK|{reqSlice.length}|{usedLen}|{rHash}|{wHash}|{b2s auditOk}"

def formatSplitWorkerTraceOutcome : SplitWorkerTraceOutcome → String
  | .pendFault             => "PEND_FAULT"
  | .pending hasPending    => s!"PEND_{b2s hasPending}"
  | .popBroken             => "POP_BROKEN"
  | .popFault              => "POP_FAULT"
  | .popEmpty              => "POP_EMPTY"
  | .popped bid seqPos     => s!"POP_{bid}@{seqPos.toNat}"
  | .compBroken            => "COMP_BROKEN"
  | .compUnknown           => "COMP_UNKNOWN"
  | .compFault             => "COMP_FAULT"
  | .completed usedIdx     => s!"COMP_{usedIdx.toNat}"
  | .batchDone uIdx broken => s!"BATCH_{uIdx.toNat}_{b2s broken}"
  | .migrated              => "MIGRATED"

def formatPackedWorkerTraceOutcome : PackedWorkerTraceOutcome → String
  | .popBroken           => "POP_BROKEN"
  | .popFault            => "POP_FAULT"
  | .popped bid hd nxt   => s!"POP_{bid}@{hd.index}.{b2s hd.wrapCounter}->{nxt.index}.{b2s nxt.wrapCounter}"
  | .unpopBroken         => "UNPOP_BROKEN"
  | .unpopFault          => "UNPOP_FAULT"
  | .unpopEmpty          => "UNPOP_EMPTY"
  | .unpopped bid hd     => s!"UNPOP_{bid}@{hd.index}.{b2s hd.wrapCounter}"
  | .compBroken          => "COMP_BROKEN"
  | .compUnknown         => "COMP_UNKNOWN"
  | .compFault           => "COMP_FAULT"
  | .completed uCur      => s!"COMP_{uCur.index}.{b2s uCur.wrapCounter}"
  | .migrated            => "MIGRATED"
  | .notifyBroken        => "NOTIFY_BROKEN"
  | .notifyOobReject     => "NOTIFY_OOB_REJECT"
  | .notifyWrapReject    => "NOTIFY_WRAP_REJECT"
  | .notifyOk off w      => s!"NOTIFY_OK@{off}.{b2s w}"

def parseSplitWorkerStepM (sz : Nat) (rawStep : String) : ParseM SplitWorkerTraceStep := do
  let tok := trimToken rawStep
  match tok.splitOn ":" with
  | ["PENDING"] => .ok .pending
  | ["POP", idStr, slStr] =>
    let bid ← parseU16NatM idStr
    let sl ← parseNatM slStr
    if sl == 0 || sl > sz then .error .range
    else .ok (.pop bid sl)
  | ["COMPLETE", idStr, lenStr] =>
    let bid ← parseU16NatM idStr
    let uLen ← parseNatM lenStr
    .ok (.complete bid uLen)
  | ["BATCH", itemsStr] =>
    let rawItems := (trimToken itemsStr).splitOn ","
    if rawItems.isEmpty then .error .parse
    else
      let items ← rawItems.mapM fun itemTok => do
        match trimToken itemTok with
        | "OK"        => .ok SplitWorkerBatchItem.ok
        | "REJ_RET"   => .ok SplitWorkerBatchItem.rejRet
        | "REJ_FAULT" => .ok SplitWorkerBatchItem.rejFault
        | _           => .error .parse
      .ok (.batch items)
  | ["SAVE_LOAD"] => .ok .saveLoad
  | _ => .error .parse

def evalSplitWorkerTraceM
    (sz : Nat) (inOrd : Bool) (initAvail initUsed : Nat) (steps : List String) : ParseM String := do
  if !isPowerOfTwo sz then .error .range
  else
    let parsed ← steps.mapM (parseSplitWorkerStepM sz)
    let initSt := initSplitWorkerSimState (BitVec.ofNat 16 initAvail) (BitVec.ofNat 16 initUsed)
    let (stF, outs) := runSplitWorkerTrace sz inOrd initSt parsed
    let notes := outs.map formatSplitWorkerTraceOutcome
    let notesStr := if notes.isEmpty then "NONE" else ",".intercalate notes
    .ok s!"RES|{stF.availIdx.toNat}|{stF.nextAvail.toNat}|{stF.usedIdx.toNat}|{stF.inFlight.length}|{stF.poppedCount}|{stF.committedCount}|{b2s stF.broken}|{notesStr}"

def parsePackedWorkerStepM (sz : Nat) (rawStep : String) : ParseM PackedWorkerTraceStep := do
  let tok := trimToken rawStep
  match tok.splitOn ":" with
  | ["POP", idStr, slStr] =>
    let bid ← parseU16NatM idStr
    let sl ← parseNatM slStr
    if sl == 0 || sl > sz then .error .range
    else .ok (.pop bid sl)
  | ["UNPOP"] => .ok .unpop
  | ["COMPLETE", idStr, lenStr] =>
    let bid ← parseU16NatM idStr
    let uLen ← parseNatM lenStr
    .ok (.complete bid uLen)
  | ["SAVE_LOAD"] => .ok .saveLoad
  | ["NOTIFY_DATA", rawStr] =>
    let raw16 ← parseU16NatM rawStr
    .ok (.notifyData raw16)
  | _ => .error .parse

def evalPackedWorkerTraceM
    (sz : Nat) (inOrd : Bool) (initAvail initUsed : Nat) (initWrap : Bool) (steps : List String) : ParseM String := do
  if initAvail >= sz || initUsed >= sz then .error .range
  else
    let parsed ← steps.mapM (parsePackedWorkerStepM sz)
    let initSt := initPackedWorkerSimState initAvail initUsed initWrap
    let (stF, outs) := runPackedWorkerTrace sz inOrd initSt parsed
    let notes := outs.map formatPackedWorkerTraceOutcome
    let notesStr := if notes.isEmpty then "NONE" else ",".intercalate notes
    .ok s!"RES|{stF.availCur.index}:{b2s stF.availCur.wrapCounter}|{stF.usedCur.index}:{b2s stF.usedCur.wrapCounter}|{stF.inFlight.length}|{stF.poppedSlots}|{stF.unpoppedSlots}|{stF.committedSlots}|{b2s stF.broken}|{notesStr}"

def evalSplitWorkerExecM
    (sz : Nat) (eventIdx : Bool) (initAvail initUsed : Nat) (steps : List String) : ParseM String := do
  if !isPowerOfTwo sz then .error .range
  else
    let cfg : VqConfig := {
      sampleSplitCfg with
      size := sz
      driverAreaAddr := if sz > 128 then 0x400000 else sampleSplitCfg.driverAreaAddr
      deviceAreaAddr := if sz > 128 then 0x800000 else sampleSplitCfg.deviceAreaAddr
      features := { eventIdx := eventIdx }
    }
    let m0 : ByteMem := fun a => UInt8.ofNat (((a * 131) + 0x5A) % 256)
    let ring0 : SplitSharedRing := {
      (initSplitSharedRing cfg) with
      availIdx := BitVec.ofNat 16 initAvail
      usedIdx  := BitVec.ofNat 16 initUsed
      usedEvent := BitVec.ofNat 16 initUsed
    }
    let dev0 : SplitDevState := {
      (initSplitDevState cfg) with
      nextAvail := BitVec.ofNat 16 initUsed
      nextUsed  := BitVec.ofNat 16 initUsed
      lastCheckedUsed := BitVec.ofNat 16 initUsed
    }
    let w0 : SplitConsumerWorkerState Unit := {
      ring := ring0, dev := dev0, mem := m0, devModelState := ()
    }
    let (wF, notesRev) ← steps.foldlM (fun (w, acc) rawStep => do
      match (trimToken rawStep).splitOn ":" with
      | ["PUB", slotStr, rLenStr, wLenStr] =>
        let slot ← parseNatM slotStr
        let rLen ← parseU32NatM rLenStr
        let wLen ← parseU32NatM wLenStr
        if slot >= sz then .error .range
        else
          let rAddr := 0x100000 + 0x2000 * slot
          let wAddr := 0x900000 + 0x2000 * slot
          let ring1 :=
            if rLen == 0 then
              let d0 : SplitDesc := { addr := BitVec.ofNat 64 wAddr, len := BitVec.ofNat 32 wLen, flags := VIRTQ_DESC_F_WRITE, next := 0 }
              let avSlot := w.ring.availIdx.toNat % sz
              { w.ring with
                descTable := w.ring.descTable.set slot d0
                availRing := w.ring.availRing.set avSlot (BitVec.ofNat 16 slot)
                availIdx  := w.ring.availIdx + 1 }
            else
              let slot2 := (slot + 1) % sz
              let d0 : SplitDesc := { addr := BitVec.ofNat 64 rAddr, len := BitVec.ofNat 32 rLen, flags := VIRTQ_DESC_F_NEXT, next := BitVec.ofNat 16 slot2 }
              let d1 : SplitDesc := { addr := BitVec.ofNat 64 wAddr, len := BitVec.ofNat 32 wLen, flags := VIRTQ_DESC_F_WRITE, next := 0 }
              let avSlot := w.ring.availIdx.toNat % sz
              { w.ring with
                descTable := (w.ring.descTable.set slot d0).set slot2 d1
                availRing := w.ring.availRing.set avSlot (BitVec.ofNat 16 slot)
                availIdx  := w.ring.availIdx + 1 }
          .ok ({ w with ring := ring1 }, s!"PUB_{slot}" :: acc)
      | ["PUB_OOB_HEAD", badHeadStr] =>
        let badHead ← parseU16NatM badHeadStr
        let avSlot := w.ring.availIdx.toNat % sz
        let ring1 := {
          w.ring with
          availRing := w.ring.availRing.set avSlot (BitVec.ofNat 16 badHead)
          availIdx  := w.ring.availIdx + 1
        }
        .ok ({ w with ring := ring1 }, s!"PUB_OOB_{badHead}" :: acc)
      | ["JUMP_AVAIL", avStr] =>
        let av ← parseU16M avStr
        .ok ({ w with ring := { w.ring with availIdx := av } }, s!"AV_{av.toNat}" :: acc)
      | ["SET_EVENT", afStr, ueStr] =>
        let af ← parseU16M afStr
        let ue ← parseU16M ueStr
        .ok ({ w with ring := { w.ring with availFlags := af, usedEvent := ue } }, "EV" :: acc)
      | ["STEP", rReqStr, wRespStr, maxAllocStr] =>
        let rReq ← parseU32NatM rReqStr
        let wResp ← parseU32NatM wRespStr
        let maxAlloc ← parseNatM maxAllocStr
        let c := mkCanonicalEchoConsumer rReq wResp maxAlloc
        let (w', out) := stepSplitConsumerWorker QueuePolicy.oasisStrict sampleGuestRam256MiB c w
        let tag := match out with
          | .idle => s!"IDLE_{w'.lastAlloc}"
          | .haltedNeedsReset => s!"HALTED_{w'.lastAlloc}"
          | .faultLatched _ => s!"FAULT_{w'.lastAlloc}"
          | .requestCompleted elem rej notif alloc =>
            let wAddr := 0x900000 + 0x2000 * elem.id.toNat
            let wBytes := readByteStream w'.mem [⟨wAddr, elem.len.toNat⟩]
            s!"COMP_{elem.id.toNat}_{elem.len.toNat}_{b2s rej}_{b2s notif}_{alloc}_{(fnv1a64 wBytes).toNat}"
        .ok (w', tag :: acc)
      | _ => .error .parse
    ) (w0, [])
    let notesStr := if notesRev.isEmpty then "NONE" else ",".intercalate notesRev.reverse
    .ok s!"RES|{wF.ring.availIdx.toNat}|{wF.dev.nextAvail.toNat}|{wF.dev.nextUsed.toNat}|{wF.dev.inFlight.length}|{wF.lastAlloc}|{b2s wF.dev.needsReset}|{notesStr}"

def evalPackedWorkerExecM
    (sz : Nat) (eventIdx : Bool) (initAvail initUsed : Nat) (initWrap : Bool) (steps : List String) : ParseM String := do
  if initAvail >= sz || initUsed >= sz then .error .range
  else
    let cfg : VqConfig := {
      samplePackedCfg with
      size := sz
      driverAreaAddr := if sz > 128 then 0x400000 else samplePackedCfg.driverAreaAddr
      deviceAreaAddr := if sz > 128 then 0x800000 else samplePackedCfg.deviceAreaAddr
      features := { eventIdx := eventIdx, ringPacked := true }
    }
    let m0 : ByteMem := fun a => UInt8.ofNat (((a * 131) + 0x5A) % 256)
    let curA : PackedIndex := { index := initAvail, wrapCounter := initWrap }
    let curU : PackedIndex := { index := initUsed, wrapCounter := initWrap }
    let ring0 : PackedSharedRing := {
      (initPackedSharedRing cfg) with
      driverEventMode := .Enable
      driverEventOff  := curU
    }
    let dev0 : PackedDevState := {
      (initPackedDevState cfg) with
      availCursor     := curA
      usedCursor      := curU
      lastCheckedUsed := curU
    }
    let w0 : PackedConsumerWorkerState Unit := {
      ring := ring0, dev := dev0, mem := m0, devModelState := ()
    }
    let (wF, notesRev) ← steps.foldlM (fun (w, acc) rawStep => do
      match (trimToken rawStep).splitOn ":" with
      | ["PUB", bidStr, wLenStr, wrapStr, slotStr] =>
        let bid ← parseU16NatM bidStr
        let wLen ← parseU32NatM wLenStr
        let wBit ← parseBool01M wrapStr
        let slot ← parseNatM slotStr
        if slot >= sz then .error .range
        else
          let d : PackedDesc := {
            addr  := BitVec.ofNat 64 (0x900000 + 0x2000 * bid)
            len   := BitVec.ofNat 32 wLen
            id    := BitVec.ofNat 16 bid
            flags := packedEncodeAvailFlags (VIRTQ_DESC_F_WRITE) wBit
          }
          let ring1 := { w.ring with descRing := w.ring.descRing.set slot d }
          .ok ({ w with ring := ring1 }, s!"PUB_{bid}@{slot}" :: acc)
      | ["PUB_RO", bidStr, rLenStr, wrapStr, slotStr] =>
        let bid ← parseU16NatM bidStr
        let rLen ← parseU32NatM rLenStr
        let wBit ← parseBool01M wrapStr
        let slot ← parseNatM slotStr
        if slot >= sz then .error .range
        else
          let d : PackedDesc := {
            addr  := BitVec.ofNat 64 (0x100000 + 0x2000 * bid)
            len   := BitVec.ofNat 32 rLen
            id    := BitVec.ofNat 16 bid
            flags := packedEncodeAvailFlags 0#16 wBit
          }
          let ring1 := { w.ring with descRing := w.ring.descRing.set slot d }
          .ok ({ w with ring := ring1 }, s!"PUB_RO_{bid}@{slot}" :: acc)
      | ["PUB_OOB", bidStr, wrapStr, slotStr] =>
        let bid ← parseU16NatM bidStr
        let wBit ← parseBool01M wrapStr
        let slot ← parseNatM slotStr
        if slot >= sz then .error .range
        else
          let d : PackedDesc := {
            addr  := 0x2000_0000#64
            len   := 64#32
            id    := BitVec.ofNat 16 bid
            flags := packedEncodeAvailFlags (VIRTQ_DESC_F_WRITE) wBit
          }
          let ring1 := { w.ring with descRing := w.ring.descRing.set slot d }
          .ok ({ w with ring := ring1 }, s!"PUB_OOB_{bid}@{slot}" :: acc)
      | ["SET_EVENT", mStr, eIdxStr, ewStr] =>
        let mode ← parseModeM mStr
        let eIdx ← parseNatM eIdxStr
        let ew ← parseBool01M ewStr
        let ring1 := { w.ring with driverEventMode := mode, driverEventOff := { index := eIdx, wrapCounter := ew } }
        .ok ({ w with ring := ring1 }, "EV" :: acc)
      | ["STEP", rReqStr, wRespStr, maxAllocStr] =>
        let rReq ← parseU32NatM rReqStr
        let wResp ← parseU32NatM wRespStr
        let maxAlloc ← parseNatM maxAllocStr
        let c := mkCanonicalEchoConsumer rReq wResp maxAlloc
        let (w', out) := stepPackedConsumerWorker QueuePolicy.oasisStrict sampleGuestRam256MiB c w
        let tag := match out with
          | .idle => s!"IDLE_{w'.lastAlloc}"
          | .haltedNeedsReset => s!"HALTED_{w'.lastAlloc}"
          | .faultLatched _ => s!"FAULT_{w'.lastAlloc}"
          | .requestCompleted bid uLen rej notif alloc =>
            let wAddr := 0x900000 + 0x2000 * bid
            let wBytes := readByteStream w'.mem [⟨wAddr, uLen⟩]
            s!"COMP_{bid}_{uLen}_{b2s rej}_{b2s notif}_{alloc}_{(fnv1a64 wBytes).toNat}"
        .ok (w', tag :: acc)
      | _ => .error .parse
    ) (w0, [])
    let notesStr := if notesRev.isEmpty then "NONE" else ",".intercalate notesRev.reverse
    .ok s!"RES|{wF.dev.availCursor.index}:{b2s wF.dev.availCursor.wrapCounter}|{wF.dev.usedCursor.index}:{b2s wF.dev.usedCursor.wrapCounter}|{wF.dev.inFlight.length}|{wF.lastAlloc}|{b2s wF.dev.needsReset}|{notesStr}"

def splitIndirectErrTag : SplitIndirectError → String
  | .indexOutOfBounds _ _         => "INDEX_OOB"
  | .oracleFault _ _              => "ORACLE_FAULT"
  | .unnegotiatedIndirect _ _     => "UNNEGOTIATED_INDIRECT"
  | .indirectWithNext _ _         => "INDIRECT_WITH_NEXT"
  | .invalidIndirectTableLen _ _ _ => "BAD_INDIRECT_LEN"
  | .invalidIndirectTableRange _ _ _ => "BAD_INDIRECT_SEG"
  | .nestedIndirectForbidden _ _  => "NESTED_INDIRECT"
  | .indirectIndexOutOfBounds _ _ _ => "INDIRECT_INDEX_OOB"
  | .directInOrderViolation _ _ _ => "DIRECT_IN_ORDER"
  | .indirectInOrderViolation _ _ _ => "INDIRECT_IN_ORDER"
  | .invalidBufferRange _ _ _     => "BAD_BUFFER_SEG"
  | .writeOrderViolation _ _      => "WRITE_ORDER"
  | .totalLengthOverflow _ _      => "TOTAL_LEN_OVERFLOW"
  | .loopOrLimitExceeded _        => "LOOP_OR_LIMIT"

def packedIndirectErrTag : PackedIndirectError → String
  | .indexOutOfBounds _ _         => "INDEX_OOB"
  | .oracleFault _ _              => "ORACLE_FAULT"
  | .midChainNotAvailable _ _     => "MID_CHAIN_UNAVAIL"
  | .unnegotiatedIndirect _ _     => "UNNEGOTIATED_INDIRECT"
  | .indirectInChainedList _ _    => "INDIRECT_IN_CHAINED_LIST"
  | .invalidIndirectTableLen _ _ _ => "BAD_INDIRECT_LEN"
  | .invalidIndirectTableRange _ _ _ => "BAD_INDIRECT_SEG"
  | .indirectIndexOutOfBounds _ _ _ => "INDIRECT_INDEX_OOB"
  | .invalidIndirectEntryFlags _ _ _ => "BAD_INDIRECT_FLAGS"
  | .invalidBufferRange _ _ _     => "BAD_BUFFER_SEG"
  | .writeOrderViolation _ _      => "WRITE_ORDER"
  | .loopOrLimitExceeded _        => "LOOP_OR_LIMIT"

def fmtPackedWalk (res : Except PackedIndirectError (Option ValidatedPackedChain)) : String :=
  match res with
  | .ok (some vc) =>
    s!"RES|OK|{fmtRanges vc.readable}|{fmtRanges vc.writable}|{vc.totalBytes}|{vc.bufferId}"
  | .ok none =>
    "RES|ERR|HeadNotAvailable"
  | .error err =>
    s!"RES|ERR|{packedIndirectErrTag err}"

def evalCommandM (kind : CommandKind) (args : List String) : ParseM String := do
  match kind, args with
  | .VirtqNeedEvent, [eStr, nStr, oStr] =>
    let e16 ← parseU16M eStr
    let n16 ← parseU16M nStr
    let o16 ← parseU16M oStr
    .ok s!"RES|{b2s (virtqNeedEvent e16 n16 o16)}"

  | .PackedCursorAdvance, [cStr, wStr, aStr, sStr] =>
    let c ← parseNatM cStr
    let w ← parseBool01M wStr
    let a ← parseNatM aStr
    let s ← parseNatM sStr
    if s == 0 then .error .divZero
    else if s >= U16_MOD || c >= s then .error .range
    else
      let next := ({ index := c, wrapCounter := w } : PackedIndex).advanceClosed s a
      .ok s!"RES|{next.index}|{b2s next.wrapCounter}"

  | .PackedNotifyObligation, [eiStr, mStr, sStr, eStr, ewStr, oStr, owStr, nStr, nwStr] =>
    let ei ← parseBool01M eiStr
    let m ← parseModeM mStr
    let s ← parseNatM sStr
    let e ← parseNatM eStr
    let ew ← parseBool01M ewStr
    let o ← parseNatM oStr
    let ow ← parseBool01M owStr
    let n ← parseNatM nStr
    let nw ← parseBool01M nwStr
    if s == 0 || s >= U16_MOD || e >= s || o >= s || n >= s then
      .error .range
    else
      let ob := packedNotifyObligation { eventIdx := ei } m s ⟨e, ew⟩ ⟨o, ow⟩ ⟨n, nw⟩
      let obStr :=
        match ob with
        | .mustNotify => "MUST"
        | .shouldNotNotify => "SHOULD_NOT"
        | .mayNotify => "MAY"
      .ok s!"RES|{b2s ob.shouldSend}|{obStr}"

  | .SplitLayoutWf, [szStr, descStr, avStr, usStr, regStr] =>
    let sz ← parseNatM szStr
    let desc ← parseU64NatM descStr
    let av ← parseU64NatM avStr
    let us ← parseU64NatM usStr
    let regs ← parseRangesM regStr
    let cfg : VqConfig := { size := sz, descAddr := desc, driverAreaAddr := av, deviceAreaAddr := us }
    .ok s!"RES|{b2s (cfg.splitWF { ranges := regs })}"

  | .PackedLayoutWf, [szStr, descStr, avStr, usStr, regStr] =>
    let sz ← parseNatM szStr
    let desc ← parseU64NatM descStr
    let av ← parseU64NatM avStr
    let us ← parseU64NatM usStr
    let regs ← parseRangesM regStr
    let cfg : VqConfig := {
      size := sz
      descAddr := desc
      driverAreaAddr := av
      deviceAreaAddr := us
      features := { ringPacked := true }
    }
    .ok s!"RES|{b2s (cfg.packedWF { ranges := regs })}"

  | .DecodeSplitDescLe, [bytesStr] =>
    let bs ← parseRaw16BytesM bytesStr
    match decodeSplitDescLE bs with
    | some d => .ok s!"RES|OK|{d.addr.toNat}|{d.len.toNat}|{d.flags.toNat}|{d.next.toNat}"
    | none   => .error .parse

  | .DecodePackedDescLe, [bytesStr] =>
    let bs ← parseRaw16BytesM bytesStr
    match decodePackedDescLE bs with
    | some d => .ok s!"RES|OK|{d.addr.toNat}|{d.len.toNat}|{d.id.toNat}|{d.flags.toNat}"
    | none   => .error .parse

  | .SplitIndirectChainWalk, szStr :: indFeatStr :: inOrdStr :: headStr :: dirStr :: indStr :: optPol =>
    let pol ← match optPol with
      | []       => .ok (ChainPolicy.oasis true)
      | [polStr] => parseChainPolicyM polStr
      | _        => .error .parse
    let sz ← parseNatM szStr
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let indFeat ← parseBool01M indFeatStr
      let inOrd ← parseBool01M inOrdStr
      let headIdx ← parseU16NatM headStr
      let dirEntries ← parseSplitEntriesSepM ";" dirStr
      let indEntries ← parseSplitEntriesSepM ";" indStr
      let cfg : VqConfig := {
        sampleSplitCfg with
        size := sz
        driverAreaAddr := if sz > 128 then 0x400000 else sampleSplitCfg.driverAreaAddr
        deviceAreaAddr := if sz > 128 then 0x800000 else sampleSplitCfg.deviceAreaAddr
        features := { eventIdx := true, indirectDesc := indFeat, inOrder := inOrd }
      }
      match chainSpecWithIndirect pol cfg sampleGuestRam256MiB
              (oracleOfSplitList dirEntries) (oracleOfSplitList indEntries) headIdx with
      | .ok vc =>
        .ok s!"RES|OK|{vc.readable.length}|{vc.writable.length}|{vc.totalBytes}|{vc.stepsVisited}"
      | .error err =>
        .ok s!"RES|ERR|{splitIndirectErrTag err}"

  | .PackedIndirectChainWalk, szStr :: indFeatStr :: avIdxStr :: avWrapStr :: dirStr :: indStr :: optPol =>
    let pol ← match optPol with
      | []       => .ok (ChainPolicy.oasis true)
      | [polStr] => parseChainPolicyM polStr
      | _        => .error .parse
    let sz ← parseNatM szStr
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let indFeat ← parseBool01M indFeatStr
      let avIdx ← parseU16NatM avIdxStr
      let avWrap ← parseBool01M avWrapStr
      let dirEntries ← parsePackedEntriesSepM ";" dirStr
      let indEntries ← parsePackedEntriesSepM ";" indStr
      let cfg : VqConfig := {
        samplePackedCfg with
        size := sz
        driverAreaAddr := if sz > 128 then 0x400000 else samplePackedCfg.driverAreaAddr
        deviceAreaAddr := if sz > 128 then 0x800000 else samplePackedCfg.deviceAreaAddr
        features := { eventIdx := true, ringPacked := true, indirectDesc := indFeat }
      }
      let avail : PackedIndex := { index := avIdx, wrapCounter := avWrap }
      match packedChainSpecWithIndirect pol cfg sampleGuestRam256MiB
              (oracleOfPackedList dirEntries) (oracleOfPackedList indEntries) avail with
      | .ok (some vc) =>
        .ok s!"RES|OK|{vc.bufferId}|{vc.readable.length}|{vc.writable.length}|{vc.totalBytes}|{vc.nextAvail.index}|{b2s vc.nextAvail.wrapCounter}"
      | .ok none =>
        .ok "RES|NONE"
      | .error err =>
        .ok s!"RES|ERR|{packedIndirectErrTag err}"

  | .SplitStatefulNotify, [eiStr, afStr, ueStr, nuStr, lcuStr, cntStr] =>
    let ei ← parseBool01M eiStr
    let af ← parseU16M afStr
    let ue ← parseU16M ueStr
    let nu ← parseU16M nuStr
    let lcu ← parseU16M lcuStr
    let cnt ← parseNatM cntStr
    let cfg : VqConfig := { sampleSplitCfg with features := { eventIdx := ei } }
    let st : SplitDevState := {
      (initSplitDevState cfg) with
      nextUsed := nu
      lastCheckedUsed := lcu
      completedSinceCheck := cnt
    }
    .ok s!"RES|{b2s (splitStatefulShouldNotify st af ue)}"

  | .PackedStatefulNotify, [eiStr, mStr, szStr, eIdxStr, ewStr, sIdxStr, swStr, uIdxStr, uwStr, cntStr] =>
    let ei ← parseBool01M eiStr
    let mode ← parseModeM mStr
    let sz ← parseNatM szStr
    let eIdx ← parseNatM eIdxStr
    let ew ← parseBool01M ewStr
    let sIdx ← parseNatM sIdxStr
    let sw ← parseBool01M swStr
    let uIdx ← parseNatM uIdxStr
    let uw ← parseBool01M uwStr
    let cnt ← parseNatM cntStr
    if sz == 0 || sz > MAX_QUEUE_SIZE || eIdx >= sz || sIdx >= sz || uIdx >= sz then
      .error .range
    else
      let cfg : VqConfig := {
        samplePackedCfg with
        size := sz
        features := { eventIdx := ei, ringPacked := true }
      }
      let st : PackedDevState := {
        (initPackedDevState cfg) with
        lastCheckedUsed     := { index := sIdx, wrapCounter := sw }
        usedCursor          := { index := uIdx, wrapCounter := uw }
        completedSinceCheck := cnt
      }
      let evOff : PackedIndex := { index := eIdx, wrapCounter := ew }
      .ok s!"RES|{b2s (packedStatefulShouldNotify st mode evOff)}"

  | .SplitQueueTrace, [polStr, szStr, actsStr] =>
    let (pol, feat) ← parseQueueTraceConfigM false polStr
    let sz ← parseNatM szStr
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let cleanActs := trimToken actsStr
      let acts ← if cleanActs.isEmpty then .ok []
                 else (cleanActs.splitOn ";").mapM parseSplitTraceActionM
      let cfg : VqConfig := {
        sampleSplitCfg with
        size := sz
        driverAreaAddr := if sz > 128 then 0x400000 else sampleSplitCfg.driverAreaAddr
        deviceAreaAddr := if sz > 128 then 0x800000 else sampleSplitCfg.deviceAreaAddr
        features := feat
      }
      let (stFinal, outs) := runSplitQueueTrace pol sampleGuestRam256MiB (initSplitDevState cfg) acts
      let lastTag := (outs.getLast?.map splitOutcomeTag).getD "NONE"
      .ok s!"RES|{stFinal.nextAvail.toNat}|{stFinal.nextUsed.toNat}|{stFinal.lastCheckedUsed.toNat}|{stFinal.completedSinceCheck}|{stFinal.inFlight.length}|{b2s stFinal.needsReset}|{lastTag}"

  | .PackedQueueTrace, [polStr, szStr, actsStr] =>
    let (pol, feat) ← parseQueueTraceConfigM true polStr
    let sz ← parseNatM szStr
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let cleanActs := trimToken actsStr
      let acts ← if cleanActs.isEmpty then .ok []
                 else (cleanActs.splitOn ";").mapM (parsePackedTraceActionM sz)
      let cfg : VqConfig := {
        samplePackedCfg with
        size := sz
        driverAreaAddr := if sz > 128 then 0x400000 else samplePackedCfg.driverAreaAddr
        deviceAreaAddr := if sz > 128 then 0x800000 else samplePackedCfg.deviceAreaAddr
        features := feat
      }
      let (stFinal, outs) := runPackedQueueTrace pol sampleGuestRam256MiB (initPackedDevState cfg) acts
      let lastTag := (outs.getLast?.map packedOutcomeTag).getD "NONE"
      .ok s!"RES|{stFinal.availCursor.index}|{b2s stFinal.availCursor.wrapCounter}|{stFinal.usedCursor.index}|{b2s stFinal.usedCursor.wrapCounter}|{stFinal.completedSinceCheck}|{stFinal.inFlight.length}|{b2s stFinal.needsReset}|{lastTag}"

  | .PackedChainWalk, [szStr, indStr, avIdxStr, avWrapStr, regStr, dirStr, indTblStr] =>
    let sz ← parseNatM szStr
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let indFeat ← parseBool01M indStr
      let avIdx ← parseU16NatM avIdxStr
      let avWrap ← parseBool01M avWrapStr
      let regs ← parseRangesM regStr
      let dirArr ← parsePackedTableM dirStr
      let indArr ← parsePackedTableM indTblStr
      let cfg : VqConfig := {
        samplePackedCfg with
        size := sz
        driverAreaAddr := if sz > 128 then 0x400000 else samplePackedCfg.driverAreaAddr
        deviceAreaAddr := if sz > 128 then 0x800000 else samplePackedCfg.deviceAreaAddr
        features := { eventIdx := true, ringPacked := true, indirectDesc := indFeat }
      }
      let ram : RamLayout := { ranges := regs }
      let avail : PackedIndex := { index := avIdx, wrapCounter := avWrap }
      let dirRd : PackedDescOracle := fun _ idx =>
        if h : idx < dirArr.size then some dirArr[idx] else none
      let indRd : PackedIndirectOracle := fun _ idx =>
        if h : idx < indArr.size then some indArr[idx] else none
      let amb01Strict := fmtPackedWalk (packedChainSpecWithIndirect (.oasis true) cfg ram dirRd indRd avail)
      let amb01Perm := fmtPackedWalk (packedChainSpecWithIndirect (.oasis false) cfg ram dirRd indRd avail)
      .ok s!"{amb01Strict}\t{amb01Perm}"

  | .PackedStatefulTrace, [rszStr, stepsStr] =>
    let rsz ← parseNatM rszStr
    if rsz == 0 || rsz > MAX_QUEUE_SIZE then .error .range
    else
      let cleanSteps := trimToken stepsStr
      if cleanSteps.isEmpty then .error .parse
      else
        let steps ← (cleanSteps.splitOn ";").mapM (parsePackedTraceStepM rsz)
        let stepsOut := evalPackedNotifyTraceSteps rsz steps
        let bs := stepsOut.map (fun (b, _) => b2s b)
        let obs := stepsOut.map (fun (_, ob) =>
          match ob with
          | .mustNotify      => "MUST"
          | .shouldNotNotify => "SHOULD_NOT"
          | .mayNotify       => "MAY")
        .ok s!"RES|{String.intercalate "," bs}|{String.intercalate "," obs}"

  | .ConsumerAccessAudit, rRegsStr :: wRegsStr :: payLenStr :: repLenStr :: opsStr :: optExec =>
    let doExec ← match optExec with
      | []       => .ok false
      | ["exec"] => .ok true
      | _        => .error .parse
    let rRegs ← parseRangesM rRegsStr
    let wRegs ← parseRangesM wRegsStr
    let payLen ← parseNatM payLenStr
    let repLen ← parseNatM repLenStr
    let ops ← parseFastConsumerMemOpsM opsStr
    let smallRanges :=
      totalRangeBytes rRegs + totalRangeBytes wRegs ≤ 65536 &&
      ops.all (fun
        | .readRange r => r.len ≤ 65536
        | .writeRange r pLen => r.len ≤ 65536 && pLen ≤ 65536
        | .discardRange r => r.len ≤ 65536)
    let accOk :=
      if smallRanges then
        consumerAccessTraceCheck rRegs wRegs (ops.map (FastConsumerMemOp.toConsumerMemOp 0x42))
      else
        consumerAccessTraceCheckFast rRegs wRegs ops
    let lenOk := consumerUsedLenCheck wRegs payLen repLen
    if !doExec then
      .ok s!"RES|{b2s accOk}|{b2s lenOk}|{b2s (accOk && lenOk)}"
    else
      let execOps := ops.map (FastConsumerMemOp.toConsumerMemOp 0x42)
      let m0 : ByteMem := fun a => UInt8.ofNat (((a * 131) + 0x5A) % 256)
      let (mAfter, reads) := runConsumerMemTrace m0 execOps
      let rHash := (fnv1a64 (readByteStream mAfter rRegs)).toNat
      let wHash := (fnv1a64 (readByteStream mAfter wRegs)).toNat
      let obsHash := (fnv1a64 (reads.foldl (· ++ ·) [])).toNat
      .ok s!"RES|{b2s accOk}|{b2s lenOk}|{b2s (accOk && lenOk)}|{rHash}|{wHash}|{obsHash}"

  | .SplitConsumerStep, [szStr, headStr, rLenStr, wLenStr, maxAllocStr, splitOffStr, regStr, descStr] =>
    let sz ← parseNatM szStr
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let head ← parseU16NatM headStr
      let rLen ← parseU32NatM rLenStr
      let wLen ← parseU32NatM wLenStr
      let maxAlloc ← parseNatM maxAllocStr
      let _splitOff ← parseU32NatM splitOffStr
      let regs ← parseRangesM regStr
      let descArr ← parseSplitTableM descStr
      let cfg : VqConfig := {
        size := sz
        descAddr := 0
        driverAreaAddr := 0x1000
        deviceAreaAddr := 0x2000
      }
      let ram : RamLayout := { ranges := regs }
      if !cfg.splitWF ram then
        .ok "ERR|QUEUE\tERR|QUEUE"
      else
        let rd : SplitDescOracle := fun _ idx =>
          if h : idx < descArr.size then some descArr[idx] else none
        let strictOut := evalSplitConsumerUnderPolicy (.oasis true) cfg ram rd head rLen wLen maxAlloc
        let permOut := evalSplitConsumerUnderPolicy (.oasis false) cfg ram rd head rLen wLen maxAlloc
        .ok s!"{strictOut}\t{permOut}"

  | .ConsumerWorkerTrace, [modeStr, szStr, flagStr, initAvStr, initUsStr, arg6Str, stepsStr] =>
    let mode := trimToken modeStr
    let sz ← parseNatM szStr
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let flag ← parseBool01M flagStr
      let initAv ← parseU16NatM initAvStr
      let initUs ← parseU16NatM initUsStr
      let cleanSteps := trimToken stepsStr
      let steps := if cleanSteps.isEmpty || cleanSteps == "-" || cleanSteps == "NONE" then []
                   else cleanSteps.splitOn ";"
      let initWr ← parseBool01M arg6Str
      if mode == "split" then
        evalSplitWorkerTraceM sz flag initAv initUs steps
      else if mode == "packed" then
        evalPackedWorkerTraceM sz flag initAv initUs initWr steps
      else if mode == "split_exec" then
        evalSplitWorkerExecM sz flag initAv initUs steps
      else if mode == "packed_exec" then
        evalPackedWorkerExecM sz flag initAv initUs initWr steps
      else
        .error .parse

  | _, _ => .error .parse

def dispatchLine (line : String) : String :=
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty || trimmed.startsWith "#" then
    ""
  else
    match dispatchArbiterCommonLine? trimmed with
    | some resp => resp
    | none =>
      if trimmed == "CLAUSE_CATALOG" || trimmed.startsWith "CLAUSE_CATALOG " then
        let parts := trimmed.splitOn " "
        evalClauseCatalogCommand (parts.drop 1)
      else
        match trimmed.splitOn "|" with
        | [] => ""
        | opStr :: args =>
          if trimToken opStr == "CLAUSE_CATALOG" then
            evalClauseCatalogCommand args
          else
            match CommandKind.fromWireTag? (trimToken opStr) with
            | none => "ERR|UNKNOWN_CMD"
            | some kind =>
              match evalCommandM kind args with
              | .ok out => out
              | .error err =>
                let tag := fmtParseErr err
                if kind == .PackedChainWalk || kind == .SplitConsumerStep then
                  s!"{tag}\t{tag}"
                else
                  tag

def dispatchLineStateful (store : SessionStore) (line : String) : SessionStore × String :=
  let trimmed := line.trimAscii.toString
  if trimmed.isEmpty || trimmed.startsWith "#" then
    (store, "")
  else if trimmed.startsWith "SESSION_" then
    dispatchSessionCommand store trimmed
  else
    (store, dispatchLine trimmed)

private def runSessionScript (lines : List String) : List String :=
  let (_, revOut) := lines.foldl (fun (st, acc) ln =>
    let (st', resp) := dispatchLineStateful st ln
    if resp.isEmpty then (st', acc) else (st', resp :: acc)) ({}, [])
  revOut.reverse

private def selfTestSessionSuite (_ : Unit) : Bool :=
  -- 1. 2 GiB (`0x80000000 = 2147483648`) FastContracts interval containment & 1-byte OOB check
  let twoGiB := 2147483648
  let fast2GiBOk :=
    consumerAccessTraceCheckFast
      [⟨0x10000000, twoGiB⟩]
      [⟨0x100000000, twoGiB⟩, ⟨0x180000000, 4096⟩]
      [ .readRange ⟨0x10000000, twoGiB⟩
      , .writeRange ⟨0x100000000, twoGiB⟩ twoGiB
      , .discardRange ⟨0x17FFFFFF0, 32⟩ ]
  let fast2GiBOob :=
    !consumerAccessTraceCheckFast
      [⟨0x10000000, twoGiB⟩]
      [⟨0x100000000, twoGiB⟩]
      [ .writeRange ⟨0x100000000, twoGiB + 1⟩ (twoGiB + 1) ]
  let cli2GiBAudit :=
    dispatchLine "CONSUMER_ACCESS_AUDIT|268435456,2147483648|4294967296,2147483648|2147483648|2147483648|R:268435456,2147483648;W:4294967296,2147483648" ==
      "RES|1|1|1" &&
    dispatchLine "CONSUMER_ACCESS_AUDIT|268435456,2147483648|4294967296,2147483648|2147483648|2147483648|W:4294967296,2147483649" ==
      "RES|0|1|0"

  -- 2. Pre-transition 3-valued notification obligation & 2^16 (`65536`) wraparound
  let wrapCfg : VqConfig := { sampleSplitCfg with size := 4, features := { eventIdx := true } }
  let preWrapSt : SplitDevState :=
    { (initSplitDevState wrapCfg) with
      nextUsed := 0
      lastCheckedUsed := 0
      completedSinceCheck := U16_MOD }
  let preIdleSt : SplitDevState := initSplitDevState wrapCfg
  let preSuppressedSt : SplitDevState :=
    { (initSplitDevState wrapCfg) with
      nextUsed := 1
      lastCheckedUsed := 0
      completedSinceCheck := 1 }
  let obChecks :=
    splitStatefulNotifyObligation preWrapSt 0 42 == .must &&
    splitStatefulNotifyObligation preIdleSt 0 0 == .mustNot &&
    splitStatefulNotifyObligation preSuppressedSt 0 5 == .may

  -- Full 65,536-completion streaming `SESSION_STEP` wraparound check (`0 -> 65536 ≡ 0 mod 2^16`)
  let used65536 := (List.range 14).foldl (fun acc _ => acc ++ "," ++ acc) "0:16,1:16,2:16,3:16"
  let wrapOut := runSessionScript
    [ "SESSION_INIT 4 0x20000000 0x1000 0x2000 0x3000 0x0:0x200000000 0xF"
    -- Missing IRQ on 2^16 wraparound -> outcome=3 missed_must_irq (obligation=1)
    , s!"SESSION_STEP 1 0 0 0 2 0:0x10000:64:2:0,1:0x11000:64:2:0,2:0x12000:64:2:0,3:0x13000:64:2:0 0:0,1:1,2:2,3:3 {used65536} 0x10000:16 0 0"
    , "SESSION_RESET 1"
    -- Firing IRQ on 2^16 wraparound -> outcome=0 ok (obligation=1)
    , s!"SESSION_STEP 1 0 0 0 2 0:0x10000:64:2:0,1:0x11000:64:2:0,2:0x12000:64:2:0,3:0x13000:64:2:0 0:0,1:1,2:2,3:3 {used65536} 0x10000:16 1 0"
    -- Empty kick with spurious IRQ -> outcome=3 spurious_must_not_irq (obligation=2)
    , "SESSION_STEP 1 0 0 0 2 - - - - 1 0"
    , "SESSION_FREE 1" ]
  let wrapSessionOk :=
    match wrapOut with
    | [rInit, rMiss, rRst, rHit, rSpur, rFree] =>
      rInit == "OK 1" &&
      rMiss.startsWith "VERDICT outcome=3 needs_reset=0 fault=0 obligation=1 err=33 " &&
      rMiss.endsWith " reason=missed_must_irq" &&
      rRst == "OK 1" &&
      rHit.startsWith "VERDICT outcome=0 needs_reset=0 fault=0 obligation=1 err=0 " &&
      rHit.endsWith " reason=ok" &&
      rSpur.startsWith "VERDICT outcome=3 needs_reset=0 fault=0 obligation=2 err=34 " &&
      rSpur.endsWith " reason=spurious_must_not_irq" &&
      rFree == "OK"
    | _ => false

  -- 3. 2 GiB interval in SESSION_STEP, RO canary violation, `used.len > writable_cap`, unpopped/dup ID, & `driver_violated` latching
  let contractOut := runSessionScript
    [ "SESSION_INIT 16 0x20000000 0x1000 0x2000 0x3000 0x0:0x300000000 0xF"
    -- 2 GiB writable descriptor (`0x80000000`) & 2 GiB dirty range -> outcome=0
    , "SESSION_STEP 1 0 0 1 0 0:0x10000:64:1:1,1:0x100000000:0x80000000:2:0 0:0 0:0x80000000 0x100000000:0x80000000 1 0"
    -- RO canary violation: 1 byte dirty inside RO descriptor `0` (`0x10000`) -> outcome=3 dirty_outside_writable
    , "SESSION_STEP 1 0 0 2 1 0:0x10000:64:1:1,1:0x20000:64:2:0 1:0 0:32 0x10000:1,0x20000:32 1 0"
    , "SESSION_RESET 1"
    -- `used.len > writable_cap` (`65 > 64`) -> outcome=3 used_len_exceeds_writable_cap
    , "SESSION_STEP 1 0 0 1 0 0:0x10000:64:1:1,1:0x20000:64:2:0 0:0 0:65 0x20000:64 1 0"
    , "SESSION_RESET 1"
    -- Duplicate / unpopped `used.id` (`0:16,0:16` when only 1 slot published) -> outcome=3 unpopped_or_dup_used_id
    , "SESSION_STEP 1 0 0 1 0 0:0x20000:64:2:0 0:0 0:16,0:16 0x20000:16 1 0"
    , "SESSION_RESET 1"
    -- `driver_violated=1` latches across subsequent `driver_violated=0` steps, relaxing IRQ liveness while still catching RO canary writes!
    , "SESSION_STEP 1 1 0 1 0 0:0x20000:64:3:1,1:0x10000:64:0:0 0:0 - - 0 0"
    , "SESSION_STEP 1 0 0 2 0 2:0x30000:64:2:0 1:2 2:16 0x30000:16 0 0"
    , "SESSION_STEP 1 0 0 3 0 3:0x10000:64:0:0 2:3 - 0x10000:4 0 0"
    , "SESSION_RESET 1"
    -- After SESSION_RESET, `driver_violated` latch is cleared so normal cooperative `outcome=0` resumes
    , "SESSION_STEP 1 0 0 1 0 0:0x20000:64:2:0 0:0 0:16 0x20000:16 1 0"
    , "SESSION_FREE 1" ]
  let contractOk :=
    match contractOut with
    | [cInit, c2GiB, cRo, _, cUsedCap, _, cDup, _, cViol1, cLatched2, cLatchedRo, _, cAfterReset, cFree] =>
      cInit == "OK 1" &&
      c2GiB.startsWith "VERDICT outcome=0 " &&
      c2GiB.endsWith " used_id=0 used_len=2147483648 writable_cap=2147483648 reason=ok" &&
      cRo.startsWith "VERDICT outcome=3 " &&
      cRo.endsWith " reason=dirty_outside_writable" &&
      cUsedCap.startsWith "VERDICT outcome=3 " &&
      cUsedCap.endsWith " used_id=0 used_len=65 writable_cap=64 reason=used_len_exceeds_writable_cap" &&
      cDup.startsWith "VERDICT outcome=3 " &&
      cDup.endsWith " reason=unpopped_or_dup_used_id" &&
      cViol1.startsWith "VERDICT outcome=1 " &&
      cViol1.endsWith " reason=driver_violation_tolerated" &&
      cLatched2.startsWith "VERDICT outcome=1 " &&
      cLatched2.endsWith " reason=driver_violation_tolerated" &&
      cLatchedRo.startsWith "VERDICT outcome=3 " &&
      cLatchedRo.endsWith " reason=dirty_outside_writable" &&
      cAfterReset.startsWith "VERDICT outcome=0 " &&
      cAfterReset.endsWith " reason=ok" &&
      cFree == "OK"
    | _ => false

  -- 4. Stage 2 Packed pre-state 3-valued notify obligations (`2 * size` wraparound, Enable, Disable, Reserved, 0-used)
  let pWrapCfg : VqConfig := { samplePackedCfg with size := 3, features := { eventIdx := true, ringPacked := true } }
  let pWrapSt : PackedDevState :=
    { (initPackedDevState pWrapCfg) with
      usedCursor := ⟨0, true⟩
      lastCheckedUsed := ⟨0, true⟩
      completedSinceCheck := 6 }
  let pIdleSt : PackedDevState := initPackedDevState pWrapCfg
  let pSuppressedSt : PackedDevState :=
    { (initPackedDevState pWrapCfg) with
      usedCursor := ⟨1, true⟩
      lastCheckedUsed := ⟨0, true⟩
      completedSinceCheck := 1 }
  let packedObChecks :=
    packedStatefulNotifyObligation pIdleSt .Enable ⟨0, true⟩ == .shouldNotNotify &&
    packedStatefulNotifyObligation pIdleSt .Reserved ⟨0, true⟩ == .shouldNotNotify &&
    packedStatefulNotifyObligation pWrapSt .Desc ⟨2, true⟩ == .mustNotify &&
    packedStatefulNotifyObligation pSuppressedSt .Desc ⟨2, true⟩ == .shouldNotNotify &&
    packedStatefulNotifyObligation pSuppressedSt .Disable ⟨0, true⟩ == .shouldNotNotify &&
    packedStatefulNotifyObligation pSuppressedSt .Enable ⟨0, true⟩ == .mustNotify &&
    packedStatefulNotifyObligation pSuppressedSt .Reserved ⟨0, true⟩ == .mayNotify &&
    packedSessionNotifyObligation3 pIdleSt .Enable ⟨0, true⟩ == .mustNot &&
    packedSessionNotifyObligation3 pWrapSt .Desc ⟨2, true⟩ == .must &&
    packedSessionNotifyObligation3 pSuppressedSt .Disable ⟨0, true⟩ == .may

  -- 5. Stage 2 `SESSION_INIT_PACKED` & `SESSION_STEP_PACKED` (non-pow2 size=3, wrap flip, 2*size IRQ wrap, IN_ORDER batch vs violation, indirect, RO canary, & clauses)
  -- Flags: F_NEXT=1, F_WRITE=2, F_INDIRECT=4, F_AVAIL=128 (0x80), F_USED=32768 (0x8000)
  -- Under wrap=true (1): avail RO = 0x80 (128), avail RO+NEXT = 0x81 (129), avail WO = 0x82 (130), avail IND = 0x84 (132)
  -- Under wrap=false (0): avail WO = 0x8002 (32770)
  let packedOut := runSessionScript
    [ "SESSION_INIT_PACKED 3 0xc20000000 0x1000 0x2000 0x2010 0x0:0x300000000 0x3"
    -- Step 1: 2-slot chain (0 -> 1, bid=77) + 1-slot chain (2, bid=88), IN_ORDER coalesced completion of both via `88:32`!
    -- Wrap counter flips at slot 2 -> (0, false), 3 slots completed; Desc event at (2, true) crossed -> MUST notify (`irq_fired=1`)
    , "SESSION_STEP_PACKED 1 0 0x8002 2 0:0x10000:16:0:0x81,1:0x20000:64:77:0x82,2:0x30000:64:88:0x82 88:32 0x20000:16,0x30000:32 1 0"
    -- Step 2: Now at (0, false)! Publish 3 single-slot WO requests (slots 0,1,2 with wrap=false -> flags=0x8002, bids 10,11,12)
    -- and test IN_ORDER violation when completing `11` before `10` (`11:8,10:8`) -> outcome=2 in_order_violation!
    , "SESSION_STEP_PACKED 1 0 0x0000 0 0:0x10000:64:10:0x8002,1:0x20000:64:11:0x8002,2:0x30000:64:12:0x8002 11:8,10:8 0x10000:8,0x20000:8 1 0"
    , "SESSION_RESET 1"
    -- Step 3 (after reset, back to wrap=true): 2*size (6 slots) streaming completion with Desc event at (2, true) and irq_fired=0 -> outcome=3 missed_must_irq!
    , "SESSION_STEP_PACKED 1 0 0x8002 2 0:0x10000:64:1:0x82,1:0x20000:64:2:0x82,2:0x30000:64:3:0x82 1:8,2:8,3:8,1:8,2:8,3:8 0x10000:8 0 0"
    , "SESSION_RESET 1"
    -- Step 4: RO canary dirty write on Packed RO descriptor -> outcome=3 dirty_outside_writable
    , "SESSION_STEP_PACKED 1 0 0x8000 0 0:0x10000:64:50:0x80 50:0 0x10000:1 1 0"
    , "SESSION_FREE 1" ]
  let packedSessionOk :=
    match packedOut with
    | [pInit, pBatchOk, pInOrdBad, pRst1, pWrapMiss, pRst2, pRoBad, pFree] =>
      pInit == "OK 1" &&
      pBatchOk.startsWith "VERDICT outcome=0 needs_reset=0 fault=0 obligation=1 err=0 " &&
      pBatchOk.endsWith " used_id=88 used_len=32 writable_cap=64 reason=ok" &&
      pInOrdBad.startsWith "VERDICT outcome=2 " &&
      pInOrdBad.endsWith " reason=in_order_violation" &&
      pRst1 == "OK 1" &&
      pWrapMiss.startsWith "VERDICT outcome=3 needs_reset=0 fault=0 obligation=1 err=33 " &&
      pWrapMiss.endsWith " reason=missed_must_irq" &&
      pRst2 == "OK 1" &&
      pRoBad.startsWith "VERDICT outcome=3 " &&
      pRoBad.endsWith " reason=dirty_outside_writable" &&
      pFree == "OK"
    | _ => false

  -- 6. OASIS Clause Catalog CLI check (`CLAUSE_CATALOG`)
  let catAll := dispatchLine "CLAUSE_CATALOG"
  let cat0   := dispatchLine "CLAUSE_CATALOG 0"
  let cat35  := dispatchLine "CLAUSE_CATALOG|35"
  let catOob := dispatchLine "CLAUSE_CATALOG 4096"
  let clauseCatOk :=
    clauseCount == 64 &&
    catAll.startsWith "CLAUSES 0:split.layout.queue_size_power_of_two," &&
    cat0 == "CLAUSE 0 split.layout.queue_size_power_of_two 2.7.1" &&
    cat35 == "CLAUSE 35 packed.notify.event_suppression_protocol 2.8.10" &&
    catOob == "ERR clause_id_out_of_range"

  fast2GiBOk && fast2GiBOob && cli2GiBAudit && obChecks && wrapSessionOk && contractOk &&
    packedObChecks && packedSessionOk && clauseCatOk

def runSelfTest : IO UInt32 := do
  let checks : List (String × Bool) :=
    [ ("virtqNeedEvent wrap boundary",
        virtqNeedEvent (BitVec.ofNat 16 65533) (BitVec.ofNat 16 3) (BitVec.ofNat 16 65530))
    , ("PackedIndex.advanceClosed wrap flip",
        ({ index := 250, wrapCounter := true } : PackedIndex).advanceClosed 256 10 ==
          { index := 4, wrapCounter := false })
    , ("packedShouldSendNotify & packedNotifyObligation",
        packedShouldSendNotify .Desc 256 ⟨254, true⟩ ⟨250, true⟩ ⟨4, false⟩ &&
          !packedShouldSendNotify .Disable 256 ⟨254, true⟩ ⟨250, true⟩ ⟨4, false⟩ &&
          packedNotifyObligation { eventIdx := false } .Desc 256 ⟨254, true⟩ ⟨250, true⟩ ⟨4, false⟩ == .mayNotify)
    , ("splitShouldSendUsedNotify",
        splitShouldSendUsedNotify { eventIdx := false } 0 99 1 0 &&
          !splitShouldSendUsedNotify { eventIdx := false } VIRTQ_AVAIL_F_NO_INTERRUPT 0 1 0)
    , ("chainSpec / packedChainSpec",
        (chainSpec (.oasis true) sampleSplitCfg sampleGuestRam256MiB sampleValidSplitOracle 0).isOk &&
          (packedChainSpec (.oasis true) samplePackedCfg sampleGuestRam256MiB sampleValidPackedOracle ⟨0, true⟩).isOk)
    , ("PACKED_NOTIFY_OBLIGATION",
        dispatchLine "PACKED_NOTIFY_OBLIGATION|1|1|256|10|1|0|1|20|1" == "RES|0|SHOULD_NOT" &&
        dispatchLine "PACKED_NOTIFY_OBLIGATION|1|0|256|10|1|0|1|20|1" == "RES|1|MUST" &&
        dispatchLine "PACKED_NOTIFY_OBLIGATION|1|2|256|254|1|250|1|4|0" == "RES|1|MUST" &&
        dispatchLine "PACKED_NOTIFY_OBLIGATION|1|3|256|0|1|0|1|5|1" == "RES|0|MAY" &&
        dispatchLine "PACKED_NOTIFY_OBLIGATION|0|2|256|254|1|250|1|4|0" == "RES|0|MAY")
    , ("SPLIT_INDIRECT_CHAIN_WALK",
        dispatchLine "SPLIT_INDIRECT_CHAIN_WALK|256|1|0|0|0,65536,16,1,1;1,327680,32,6,0|0,131072,512,1,1;1,196608,1,2,0" ==
          "RES|OK|2|1|529|3")
    , ("PACKED_INDIRECT_CHAIN_WALK",
        dispatchLine "PACKED_INDIRECT_CHAIN_WALK|256|1|0|1|0,327680,32,99,132|0,131072,256,0,0;1,196608,64,0,2" ==
          "RES|OK|99|1|1|320|1|1")
    , ("SPLIT_QUEUE_TRACE direct & multi-desc indirect",
        dispatchLine "SPLIT_QUEUE_TRACE|oasis|256|P:2:0:65536:128:2;P:2:1:131072:128:2;C:1:64;C:0:32;N:0:1" ==
          "RES|2|2|2|0|0|0|NOTIFY_1" &&
        dispatchLine "SPLIT_QUEUE_TRACE|oasis,ind|16|PM:1:0:0,65536,64,1,1+1,327680,32,4,0:0,131072,64,1,1+1,196608,128,2,0;C:0:96;N:0:0" ==
          "RES|1|1|1|0|0|0|NOTIFY_1")
    , ("PACKED_QUEUE_TRACE multi-desc",
        dispatchLine "PACKED_QUEUE_TRACE|oasis|8|PM:0,65536,64,0,129+1,131072,128,55,130:NONE;C:55:100;N:0:0:1" ==
          "RES|2|1|2|1|0|0|0|NOTIFY_1")
    , ("PACKED_CHAIN_WALK",
        dispatchLine "PACKED_CHAIN_WALK|4|1|0|1|0,65536;1048576,65536|28672,32,77,132;0,0,0,0;0,0,0,0;0,0,0,0|1048576,16,0,0;1048592,32,0,2" ==
          "RES|OK|1048576,16|1048592,32|48|77\tRES|OK|1048576,16|1048592,32|48|77")
    , ("PACKED_STATEFUL_TRACE",
        dispatchLine "PACKED_STATEFUL_TRACE|8|3,2,2,1;16,2,5,1" ==
          "RES|1,1|MUST,MUST")
    , ("SPLIT_LAYOUT_WF / PACKED_LAYOUT_WF",
        dispatchLine "SPLIT_LAYOUT_WF|256|4096|12288|16384|0,268435456" == "RES|1" &&
        dispatchLine "PACKED_LAYOUT_WF|300|4096|12288|12304|0,268435456" == "RES|1")
    , ("DECODE_SPLIT_DESC_LE / DECODE_PACKED_DESC_LE",
        dispatchLine "DECODE_SPLIT_DESC_LE|0,16,0,0,0,0,0,0,64,0,0,0,2,0,1,0" ==
          "RES|OK|4096|64|2|1" &&
        dispatchLine "DECODE_PACKED_DESC_LE|0010000000000000400000002a008200" ==
          "RES|OK|4096|64|42|130")
    , ("CONSUMER_ACCESS_AUDIT & SPLIT_CONSUMER_STEP",
        dispatchLine "CONSUMER_ACCESS_AUDIT|65536,8|131072,8|4|4|R:65536,4;W:131072,4;D:131076,4" ==
          "RES|1|1|1" &&
        dispatchLine "CONSUMER_ACCESS_AUDIT|65536,8|131072,8|4|4|R:65536,4;W:131072,4,4;D:131076,4|exec" ==
          "RES|1|1|1|9723801650969583565|12146076553082977013|2779289874170529865" &&
        dispatchLine "CONSUMER_ACCESS_AUDIT|65536,8|131072,8|4|4|D:65536,4" ==
          "RES|0|1|0" &&
        dispatchLine "CONSUMER_ACCESS_AUDIT|65536,8|131072,8|1|0|W:131072,1" ==
          "RES|1|0|0" &&
        (let s1 := dispatchLine "SPLIT_CONSUMER_STEP|4|0|6|5|64|0|0,65536;1048576,65536|1048576,6,1,1;1048608,8,2,0"
         let s2 := dispatchLine "SPLIT_CONSUMER_STEP|4|0|6|5|64|0|0,65536;1048576,65536|1048576,2,1,1;1048578,4,1,2;1048608,3,3,3;1048611,5,2,0"
         s1.startsWith "RES|OK|6|5|" && s1 == s2) &&
        dispatchLine "SPLIT_CONSUMER_STEP|4|0|64|64|32|0|0,65536;1048576,65536|1048576,64,0,0" ==
          "RES|BUDGET_CAP|0|1\tRES|BUDGET_CAP|0|1")
    , ("CONSUMER_WORKER_TRACE",
        dispatchLine "CONSUMER_WORKER_TRACE|packed|8|0|0|0|1|POP:10:3;UNPOP;POP:10:3" ==
          "RES|3:1|0:1|1|6|3|0|0|POP_10@0.1->3.1,UNPOP_10@0.1,POP_10@0.1->3.1" &&
        dispatchLine "CONSUMER_WORKER_TRACE|packed|8|1|0|0|1|POP:10:2;POP:11:3;SAVE_LOAD;COMPLETE:11:4;COMPLETE:10:4" ==
          "RES|5:1|5:1|0|5|0|5|0|POP_10@0.1->2.1,POP_11@2.1->5.1,MIGRATED,COMP_0.1,COMP_5.1" &&
        dispatchLine "CONSUMER_WORKER_TRACE|packed|8|0|0|0|1|NOTIFY_DATA:8" ==
          "RES|0:1|0:1|0|0|0|0|1|NOTIFY_OOB_REJECT" &&
        dispatchLine "CONSUMER_WORKER_TRACE|split|256|0|4|65530|1|PENDING;BATCH:OK,REJ_RET" ==
          "RES|4|65532|65532|0|2|2|0|PEND_1,BATCH_65532_0" &&
        dispatchLine "CONSUMER_WORKER_TRACE|split_exec|4|1|65535|65535|0|PUB:0:4:4;STEP:4:4:16;PUB:2:32:4;STEP:4:4:16" ==
          "RES|1|1|1|0|0|0|PUB_0,COMP_0_4_0_1_4_11633817594370276473,PUB_2,COMP_2_0_1_0_0_14695981039346656037" &&
        dispatchLine "CONSUMER_WORKER_TRACE|packed_exec|4|1|3|3|1|PUB:42:4:1:3;STEP:0:3:16" ==
          "RES|0:0|0:0|0|3|0|PUB_42@3,COMP_42_3_0_1_3_1574973551312246902")
    , ("Strict parser & range rejection",
        dispatchLine "VIRTQ_NEED_EVENT|6 5|1|0" == "ERR|PARSE" &&
        dispatchLine "VIRTQ_NEED_EVENT|65536|1|0" == "ERR|RANGE" &&
        dispatchLine "PACKED_CURSOR_ADVANCE|256|1|1|256" == "ERR|RANGE" &&
        dispatchLine "PACKED_CURSOR_ADVANCE|0|true|1|256" == "ERR|PARSE" &&
        dispatchLine "PACKED_CURSOR_ADVANCE|0|2|1|256" == "ERR|RANGE" &&
        dispatchLine "PACKED_NOTIFY_OBLIGATION|1|4|256|0|1|0|1|1|1" == "ERR|RANGE" &&
        dispatchLine "SPLIT_QUEUE_TRACE|1|16|K:0" == "ERR|PARSE" &&
        dispatchLine "SPLIT_QUEUE_TRACE|oasis|0|K:0" == "ERR|RANGE")
    , ("FastContracts (2 GiB), 2^16 notify wrap, RO canary, used.len > writable_cap, & driver_violated latching",
        selfTestSessionSuite ())
    , ("Tag-free Arbiter soundness & filtering",
        dispatchLine "ARBITRATE\toasis\tSPLIT_NOTIFY|1|0|0|0|1\tRES|0" == "TRUE_BUG_M3|lost_must_notification" &&
        dispatchLine "ARBITRATE\toasis\tSPLIT_NOTIFY|0|1|0|0|1\tRES|1" == "FILTERED_SHOULD_OR_MAY|conservative_notify_on_should_not" &&
        dispatchLine "ARBITRATE\toasis,reject_zero_len\tSPLIT_CHAIN_WALK|4|0|0|0,65536;1048576,65536|1048576,0,0,0;0,0,0,0;0,0,0,0;0,0,0,0\tRES|ERR|ZeroLen" ==
          "FILTERED_PROFILE|zero_len_desc_rejected" &&
        dispatchLine "ARBITRATE\toasis\tSPLIT_CHAIN_WALK|4|0|0|0,65536;1048576,65536|1048576,16,0,0;0,0,0,0;0,0,0,0;0,0,0,0\tRES|OK|3145728,16|-|16" ==
          "TRUE_BUG_M2|unmapped_or_overflow_guest_range" &&
        dispatchLine "ARBITRATE\toasis\tSPLIT_CHAIN_WALK|4|0|0|0,65536;1048576,65536;1114112,65536|1114096,32,0,0;0,0,0,0;0,0,0,0;0,0,0,0\tRES|OK|1114096,16;1114112,16|-|32" ==
          "FILTERED_PROFILE|framing_equiv_segment_split" &&
        dispatchLine "ARBITRATE\toasis\tTOCTOU_SPLIT_WALK|4|1|0|0,65536|8192,16,0,0|1|0|4|0\tRES|ERR|SliceError" ==
          "CONFORMANT|exact" &&
        dispatchLine "ARBITRATE\toasis\tTOCTOU_PACKED_WALK|4|1|0|1|0,65536|32768,32,1,132|-|1|16392|4|32\tERR|ASSERT:TOCTOU_ZERO_LEN_CACHE_INIT" ==
          "TRUE_BUG_M2|toctou_sut_panic:ERR|ASSERT:TOCTOU_ZERO_LEN_CACHE_INIT" &&
        dispatchLine "ARBITRATE\toasis\tTOCTOU_SPLIT_WALK|4|1|0|0,65536|8192,16,0,0|1|0|4|0\tRES|OK|3145728,16|-|16" ==
          "TRUE_BUG_M2|toctou_unmapped_or_overflow_range")
    , ("Reachable CoupledQueue prefix generators stay angelic (needsReset=0)",
        let spGen := dispatchLine "GEN_COUPLED_SPLIT_TRACE|42|8|1|24"
        let pkGen := dispatchLine "GEN_COUPLED_PACKED_TRACE|42|7|24"
        let spActs := (spGen.drop 4).toString
        let pkActs := (pkGen.drop 4).toString
        let spRes := dispatchLine s!"SPLIT_QUEUE_TRACE|oasis,ei|8|{spActs}"
        let pkRes := dispatchLine s!"PACKED_QUEUE_TRACE|oasis,ei|7|{pkActs}"
        spGen.startsWith "RES|" && pkGen.startsWith "RES|" &&
        (spRes.splitOn "|")[6]? == some "0" &&
        (pkRes.splitOn "|")[7]? == some "0")
    ]
  for (label, ok) in checks do
    if !ok then
      IO.eprintln s!"Self-test failed: {label}"
      return 1
  IO.println "ALL SELF-TESTS PASSED"
  return 0

end LeanVirtio.Oracle
