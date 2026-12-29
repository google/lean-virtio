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
# Device Specification Differential Oracle Evaluator & Self-Tests (§5.3 Console, §5.4 Entropy)

Fail-closed command parsers, protocol evaluators calling `LeanVirtio.Device.*` directly
with zero specification duplication, and built-in self-tests for all 6 OASIS VIRTIO 1.4
Chapter 5 Device commands:
- `DEVICE_ENTROPY_CONFIG`
- `DEVICE_ENTROPY_REQUEST`
- `DEVICE_ENTROPY_TRACE`
- `DEVICE_CONSOLE_CONFIG`
- `DEVICE_CONSOLE_CONTROL`
- `DEVICE_CONSOLE_TRACE`
-/

module

public import LeanVirtio.Spec.Device
public import LeanVirtio.Oracle.Virtqueue.Schema
public import LeanVirtio.Oracle.Virtqueue.Eval
public import LeanVirtio.Oracle.Transport.Eval
public import LeanVirtio.Oracle.Device.Schema

public section

open LeanVirtio
open LeanVirtio.Transport
open LeanVirtio.Device

namespace LeanVirtio.Oracle

private def devJoinOrDash (xs : List String) : String :=
  if xs.isEmpty then "-" else String.intercalate "," xs

/-- Parse semicolon-separated `addr,len` guest ranges supporting decimal or `0x`-prefixed hex
    (`-` or `NONE` denotes the empty list). -/
def parseDeviceRangesM (raw : String) : ParseM (List GuestRange) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn "," with
      | [aS, lS] =>
        let a ← parseU64OrHexM aS
        let l ← parseU64OrHexM lS
        .ok ({ addr := a, len := l } : GuestRange)
      | _ => .error .parse

/-- Configuration-space probe step for `DEVICE_ENTROPY_CONFIG`. -/
inductive EntropyCfgProbeStep where
  | readLE (offset width : Nat)
  | writeLE (offset width val : Nat)
  deriving DecidableEq, Repr

/-- Parse semicolon-separated `R:o:w` / `W:o:w:v` configuration-space steps (`NONE`/`-` for empty). -/
def parseEntropyCfgStepsM (raw : String) : ParseM (List EntropyCfgProbeStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn ":" with
      | ["R", offStr, wStr] =>
        let off ← parseU64OrHexM offStr
        let w ← parseNatOrHexM wStr
        if w ≥ 256 then .error .range else .ok (.readLE off w)
      | ["W", offStr, wStr, vStr] =>
        let off ← parseU64OrHexM offStr
        let w ← parseNatOrHexM wStr
        if w ≥ 256 then .error .range
        else
          let v ← parseU64OrHexM vStr
          .ok (.writeLE off w v)
      | _ => .error .parse

/-- Canonical wire tag for a `DeviceFaultReason`. -/
def deviceFaultTag : DeviceFaultReason → String
  | .unexpectedQueue q                    => s!"UNEXPECTED_Q:{q}"
  | .forbiddenReadableBuffers _           => "READABLE_FORBIDDEN"
  | .forbiddenWritableBuffers _           => "WRITABLE_FORBIDDEN"
  | .zeroWritableCapacity                 => "ZERO_WRITABLE_CAP"
  | .emptyEntropySource                   => "EMPTY_ENTROPY"
  | .invalidControlMessage code           => s!"INVALID_CTRL:{code}"
  | .responseExceedsWritableCapacity _ _  => "RESP_GT_CAP"
  | .responseLengthOverflow32 _           => "RESP_OVERFLOW32"

/-- Canonical wire tag for an optional `EntropyRequestError`. -/
def entropyRequestErrTag : Option EntropyRequestError → String
  | none                          => "OK"
  | some .readableForbidden       => "READABLE_FORBIDDEN"
  | some .zeroWritableCap         => "ZERO_WRITABLE_CAP"
  | some .emptyEntropy            => "EMPTY_ENTROPY"
  | some .zeroUsedLen             => "ZERO_USED_LEN"
  | some .usedLenExceedsCap       => "USED_LEN_GT_CAP"
  | some .usedLenOverflow32       => "USED_LEN_OVERFLOW32"
  | some .usedLenMismatchWritten  => "USED_LEN_NE_WRITTEN"

private def parseSplitDescHexEntryM (s : String) : ParseM (Nat × SplitDesc) := do
  match (trimToken s).splitOn "," with
  | [idxS, addrS, lenS, flagsS, nextS] =>
    let idx ← parseU16OrHexM idxS
    let addr ← parseU64OrHexM addrS
    let len ← parseU32OrHexM lenS
    let flags ← parseU16OrHexM flagsS
    let next ← parseU16OrHexM nextS
    .ok (idx, { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len,
                flags := BitVec.ofNat 16 flags, next := BitVec.ofNat 16 next })
  | _ => .error .parse

private def parseSplitDescHexListM (raw : String) : ParseM (List (Nat × SplitDesc)) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn "+").mapM parseSplitDescHexEntryM

private def parsePackedDescHexEntryM (s : String) : ParseM (Nat × PackedDesc) := do
  match (trimToken s).splitOn "," with
  | [idxS, addrS, lenS, idS, flagsS] =>
    let idx ← parseU16OrHexM idxS
    let addr ← parseU64OrHexM addrS
    let len ← parseU32OrHexM lenS
    let id ← parseU16OrHexM idS
    let flags ← parseU16OrHexM flagsS
    .ok (idx, { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len, id := BitVec.ofNat 16 id, flags := BitVec.ofNat 16 flags })
  | _ => .error .parse

private def parsePackedDescHexListM (raw : String) : ParseM (List (Nat × PackedDesc)) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn "+").mapM parsePackedDescHexEntryM

/-- Unified step token for `DEVICE_ENTROPY_TRACE` (PCI). -/
inductive EntropyPciTraceStep where
  | devAction (act : PciDeviceAction)
  | explicitFill (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
  deriving DecidableEq, Repr

/-- Unified step token for `DEVICE_ENTROPY_TRACE` (MMIO). -/
inductive EntropyMmioTraceStep where
  | devAction (act : MmioDeviceAction)
  | explicitFill (reqId : Nat) (payload : List UInt8) (reportedUsedLen : Nat)
  deriving DecidableEq, Repr

private def parseCommonDeviceQueueStepM (sp : List String) :
    ParseM (Option (Sum DeviceQueueAction (Nat × List UInt8 × Nat))) := do
  match sp with
  | ["EPOP_S", qStr, avStr, headStr, addrStr, lenStr, flStr] =>
    let q ← parseNatOrHexM qStr
    let av ← parseU16OrHexM avStr
    let head ← parseU16OrHexM headStr
    let addr ← parseU64OrHexM addrStr
    let len ← parseU32OrHexM lenStr
    let fl ← parseU16OrHexM flStr
    let d : SplitDesc := { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len, flags := BitVec.ofNat 16 fl, next := 0 }
    .ok (some (.inl (.popSplit q (BitVec.ofNat 16 av) (BitVec.ofNat 16 head) [(head, d)] [])))
  | ["EPOP_SM", qStr, avStr, headStr, dirStr, indStr] =>
    let q ← parseNatOrHexM qStr
    let av ← parseU16OrHexM avStr
    let head ← parseU16OrHexM headStr
    let dir ← parseSplitDescHexListM dirStr
    let ind ← parseSplitDescHexListM indStr
    .ok (some (.inl (.popSplit q (BitVec.ofNat 16 av) (BitVec.ofNat 16 head) dir ind)))
  | ["EPOP_P", qStr, idxStr, addrStr, lenStr, idStr, flStr] =>
    let q ← parseNatOrHexM qStr
    let idx ← parseU16OrHexM idxStr
    let addr ← parseU64OrHexM addrStr
    let len ← parseU32OrHexM lenStr
    let bid ← parseU16OrHexM idStr
    let fl ← parseU16OrHexM flStr
    let d : PackedDesc := { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len, id := BitVec.ofNat 16 bid, flags := BitVec.ofNat 16 fl }
    .ok (some (.inl (.popPacked q [(idx, d)] [])))
  | ["EPOP_PM", qStr, dirStr, indStr] =>
    let q ← parseNatOrHexM qStr
    let dir ← parsePackedDescHexListM dirStr
    let ind ← parsePackedDescHexListM indStr
    .ok (some (.inl (.popPacked q dir ind)))
  | ["ECOMP_S", qStr, headStr] =>
    let q ← parseNatOrHexM qStr
    let head ← parseU16OrHexM headStr
    .ok (some (.inl (.completeSplit q (BitVec.ofNat 16 head))))
  | ["ECOMP_P", qStr, bidStr] =>
    let q ← parseNatOrHexM qStr
    let bid ← parseU16OrHexM bidStr
    .ok (some (.inl (.completePacked q bid)))
  | ["ENOTIFY_S", qStr, flStr, ueStr] =>
    let q ← parseNatOrHexM qStr
    let fl ← parseU16OrHexM flStr
    let ue ← parseU16OrHexM ueStr
    .ok (some (.inl (.checkSplitNotify q (BitVec.ofNat 16 fl) (BitVec.ofNat 16 ue))))
  | ["ENOTIFY_P", qStr, modeStr, evIdxStr, evWrapStr] =>
    let q ← parseNatOrHexM qStr
    let mode ← parseModeM modeStr
    let evIdx ← parseU16OrHexM evIdxStr
    let evWrap ← parseBool01M evWrapStr
    .ok (some (.inl (.checkPackedNotify q mode { index := evIdx, wrapCounter := evWrap })))
  | ["ESERVE_S", qStr, avStr, headStr, addrStr, lenStr, flStr, avFlStr, ueStr] =>
    let q ← parseNatOrHexM qStr
    let av ← parseU16OrHexM avStr
    let head ← parseU16OrHexM headStr
    let addr ← parseU64OrHexM addrStr
    let len ← parseU32OrHexM lenStr
    let fl ← parseU16OrHexM flStr
    let avFl ← parseU16OrHexM avFlStr
    let ue ← parseU16OrHexM ueStr
    let d : SplitDesc := { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len, flags := BitVec.ofNat 16 fl, next := 0 }
    .ok (some (.inl (.serveSplit q (BitVec.ofNat 16 av) (BitVec.ofNat 16 head)
      [(head, d)] [] (BitVec.ofNat 16 avFl) (BitVec.ofNat 16 ue))))
  | ["ESERVE_P", qStr, idxStr, addrStr, lenStr, idStr, flStr, modeStr, evIdxStr, evWrapStr] =>
    let q ← parseNatOrHexM qStr
    let idx ← parseU16OrHexM idxStr
    let addr ← parseU64OrHexM addrStr
    let len ← parseU32OrHexM lenStr
    let bid ← parseU16OrHexM idStr
    let fl ← parseU16OrHexM flStr
    let mode ← parseModeM modeStr
    let evIdx ← parseU16OrHexM evIdxStr
    let evWrap ← parseBool01M evWrapStr
    let d : PackedDesc := { addr := BitVec.ofNat 64 addr, len := BitVec.ofNat 32 len, id := BitVec.ofNat 16 bid, flags := BitVec.ofNat 16 fl }
    .ok (some (.inl (.servePacked q [(idx, d)] [] mode { index := evIdx, wrapCounter := evWrap })))
  | ["EFILL", reqIdStr, hexStr, repLenStr] =>
    let reqId ← parseU16OrHexM reqIdStr
    let payload ← parseHexBytesM hexStr
    let repLen ← parseU64OrHexM repLenStr
    .ok (some (.inr (reqId, payload, repLen)))
  | _ => .ok none

/-- Parse semicolon-separated PCI Entropy trace steps. -/
def parseEntropyPciStepsM (raw : String) : ParseM (List EntropyPciTraceStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      let sp := (trimToken item).splitOn ":"
      match (← parseCommonDeviceQueueStepM sp) with
      | some (.inl qAct) => .ok (.devAction (.queue qAct))
      | some (.inr (reqId, payload, repLen)) => .ok (.explicitFill reqId payload repLen)
      | none =>
        match sp with
        | ["RC", offStr, wStr] =>
          let off ← parseNatOrHexM offStr
          let w ← parseNatOrHexM wStr
          .ok (.devAction (.transport (.driver (.readCommon off w)) none))
        | ["WC", offStr, wStr, vStr] =>
          let off ← parseNatOrHexM offStr
          let w ← parseNatOrHexM wStr
          let v ← parseU64OrHexM vStr
          .ok (.devAction (.transport (.driver (.writeCommon off w v)) none))
        | ["ISR"] =>
          .ok (.devAction (.transport (.driver .readIsr) none))
        | ["N", wStr, vStr] =>
          let w ← parseNatOrHexM wStr
          let v ← parseU32OrHexM vStr
          .ok (.devAction (.transport (.driver (.notifyQueue w v)) none))
        | ["RDC", offStr, wStr] =>
          let off ← parseNatOrHexM offStr
          let w ← parseNatOrHexM wStr
          .ok (.devAction (.transport (.driver (.readDeviceConfig off w)) none))
        | ["WDC", offStr, wStr, vStr] =>
          let off ← parseNatOrHexM offStr
          let w ← parseNatOrHexM wStr
          let v ← parseU64OrHexM vStr
          .ok (.devAction (.transport (.driver (.writeDeviceConfig off w v)) none))
        | ["UC", offStr, hexStr] =>
          let off ← parseNatOrHexM offStr
          let bs ← parseHexBytesM hexStr
          .ok (.devAction (.transport (.device (.updateConfig off bs)) none))
        | ["NR"] =>
          .ok (.devAction (.transport (.device .signalNeedsReset) none))
        | ["CQR", qStr] =>
          let q ← parseNatOrHexM qStr
          .ok (.devAction (.transport (.device (.completeQueueReset q)) none))
        | ["CS", bStr] =>
          let b ← parseBool01M bStr
          .ok (.devAction (.transport (.device (.completeSuspend b)) none))
        | ["CR", bStr] =>
          let b ← parseBool01M bStr
          .ok (.devAction (.transport (.device (.completeResume b)) none))
        | _ => .error .parse

/-- Parse semicolon-separated MMIO Entropy trace steps. -/
def parseEntropyMmioStepsM (raw : String) : ParseM (List EntropyMmioTraceStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      let sp := (trimToken item).splitOn ":"
      match (← parseCommonDeviceQueueStepM sp) with
      | some (.inl qAct) => .ok (.devAction (.queue qAct))
      | some (.inr (reqId, payload, repLen)) => .ok (.explicitFill reqId payload repLen)
      | none =>
        match sp with
        | ["R", offStr, wStr] =>
          let off ← parseNatOrHexM offStr
          let w ← parseNatOrHexM wStr
          .ok (.devAction (.transport (.driver (.readReg off w)) none))
        | ["W", offStr, wStr, vStr] =>
          let off ← parseNatOrHexM offStr
          let w ← parseNatOrHexM wStr
          let v ← parseU64OrHexM vStr
          .ok (.devAction (.transport (.driver (.writeReg off w v)) none))
        | ["UC", offStr, hexStr] =>
          let off ← parseNatOrHexM offStr
          let bs ← parseHexBytesM hexStr
          .ok (.devAction (.transport (.device (.updateConfig off bs)) none))
        | ["NR"] =>
          .ok (.devAction (.transport (.device .signalNeedsReset) none))
        | ["CQR", qStr] =>
          let q ← parseNatOrHexM qStr
          .ok (.devAction (.transport (.device (.completeQueueReset q)) none))
        | ["CS", bStr] =>
          let b ← parseBool01M bStr
          .ok (.devAction (.transport (.device (.completeSuspend b)) none))
        | ["CR", bStr] =>
          let b ← parseBool01M bStr
          .ok (.devAction (.transport (.device (.completeResume b)) none))
        | _ => .error .parse

private def parseOptMaxChunkM (raw : String) : ParseM (Option Nat) := do
  let clean := trimToken raw
  if clean == "-" || clean == "NONE" then
    .ok none
  else
    let n ← parseU32OrHexM clean
    .ok (some n)

private def parseEntropyPciExtCfgM (raw : String) : ParseM (Bool × Nat × Bool × Option Nat) := do
  match (trimToken raw).splitOn ":" with
  | [msixEnS, msixCntS, sriovS] =>
    let msixEn ← parseBool01M msixEnS
    let msixCnt ← parseNatOrHexM msixCntS
    if msixCnt > 0x800 then .error .range
    else
      let sriov ← parseBool01M sriovS
      .ok (msixEn, msixCnt, sriov, none)
  | [msixEnS, msixCntS, sriovS, chunkS] =>
    let msixEn ← parseBool01M msixEnS
    let msixCnt ← parseNatOrHexM msixCntS
    if msixCnt > 0x800 then .error .range
    else
      let sriov ← parseBool01M sriovS
      let mc ← parseOptMaxChunkM chunkS
      .ok (msixEn, msixCnt, sriov, mc)
  | _ => .error .parse

private def parseEntropyMmioExtCfgM (raw : String) : ParseM (Nat × Option Nat) := do
  match (trimToken raw).splitOn ":" with
  | [vidS] =>
    let vid ← parseU32OrHexM vidS
    .ok (vid, none)
  | [vidS, chunkS] =>
    let vid ← parseU32OrHexM vidS
    let mc ← parseOptMaxChunkM chunkS
    .ok (vid, mc)
  | _ => .error .parse

private def fmtDevPciOutcome : PciStepOutcome → String
  | .ok _               => "OK"
  | .readOk val _       => s!"R:{val}"
  | .featuresRejected _ => "FOK_REJ"
  | .rejected err _     => s!"E:{pciErrTag err}"

private def fmtDevMmioOutcome : MmioStepOutcome → String
  | .ok _               => "OK"
  | .readOk val _       => s!"R:{val}"
  | .featuresRejected _ => "FOK_REJ"
  | .rejected err _     => s!"E:{mmioErrTag err}"

private def fmtKickOutcome? (baseTag : String) : Option BridgeStepOutcome → String
  | none => baseTag
  | some (.splitStep (.faultTriggered _) _ _ cfgIrq)  => s!"{baseTag}:KFAULT:C{b2s cfgIrq}"
  | some (.packedStep (.faultTriggered _) _ _ cfgIrq) => s!"{baseTag}:KFAULT:C{b2s cfgIrq}"
  | some .blockedNotOperational                       => s!"{baseTag}:KBLOCKED_NOT_LIVE"
  | some .blockedQueueDisabled                        => s!"{baseTag}:KBLOCKED_DISABLED"
  | some .invalidQueueOrMode                          => s!"{baseTag}:KINVALID"
  | some _                                            => baseTag

private def fmtDeviceQueueOutcome : DeviceQueueOutcome → String
  | .blockedNotOperational            => "D_BLOCKED_NOT_LIVE"
  | .blockedQueueDisabled             => "D_BLOCKED_DISABLED"
  | .invalidQueueOrMode               => "D_INVALID"
  | .idle                             => "D_IDLE"
  | .deferred                         => "D_DEFERRED"
  | .poppedSplit req                  => s!"D_POP_S:{req.headIdx.toNat}:{totalRangeBytes req.writable}"
  | .poppedPacked req                 => s!"D_POP_P:{req.bufferId}:{totalRangeBytes req.writable}"
  | .completedSplit elem ulen         => s!"D_COMP_S:{elem.id.toNat}:{ulen}"
  | .completedPacked bid ulen uIdx    => s!"D_COMP_P:{bid}:{ulen}:{uIdx.index}.{b2s uIdx.wrapCounter}"
  | .notified sent irq                => s!"D_NOTIFY:{b2s sent}:{b2s irq}"
  | .servedSplit elem ulen irq        => s!"D_SERVE_S:{elem.id.toNat}:{ulen}:{b2s irq}"
  | .servedPacked bid ulen uIdx irq   => s!"D_SERVE_P:{bid}:{ulen}:{uIdx.index}.{b2s uIdx.wrapCounter}:{b2s irq}"
  | .queueFaulted _ cfgIrq            => s!"D_QFAULT:C{b2s cfgIrq}"
  | .deviceFaulted reason cfgIrq      => s!"D_DFAULT:{deviceFaultTag reason}:C{b2s cfgIrq}"

private def fmtExplicitFillOutcome : EntropyExplicitFillOutcome → String
  | .blockedNotOperational          => "EF_BLOCKED_NOT_LIVE"
  | .blockedQueueDisabled           => "EF_BLOCKED_DISABLED"
  | .invalidQueueOrMode             => "EF_INVALID"
  | .completedSplit elem ulen       => s!"EF_COMP_S:{elem.id.toNat}:{ulen}"
  | .completedPacked bid ulen uIdx  => s!"EF_COMP_P:{bid}:{ulen}:{uIdx.index}.{b2s uIdx.wrapCounter}"
  | .queueFaulted _ cfgIrq          => s!"EF_QFAULT:C{b2s cfgIrq}"
  | .entropyFaulted err cfgIrq      => s!"EF_FAULT:{entropyRequestErrTag (some err)}:C{b2s cfgIrq}"

private def traceEntropyByte (index : Nat) : UInt8 :=
  #v[0xA5, 0x5A, 0x3C, 0xC3][index % 4]

private def evalEntropyTraceM
    (kindStr offeredStr qMaxStr ramStr stepsStr : String)
    (extOpt : Option String) : ParseM String := do
  let tk ← parseTransportKindM kindStr
  let offered ← parseFeatureMaskM offeredStr
  let qMax ← parseNatOrHexM qMaxStr
  if qMax == 0 || qMax > MAX_QUEUE_SIZE then
    .error .range
  else
    let ram ← parseTransportRamRangesM ramStr
    match tk with
    | .pci =>
      let (msixEn, msixCnt, sriovCap, maxChunk) ←
        match extOpt with
        | none        => .ok (false, 0, false, none)
        | some extStr => parseEntropyPciExtCfgM extStr
      let steps ← parseEntropyPciStepsM stepsStr
      let entCfg : EntropyConfig := { source := some traceEntropyByte, maxChunk := maxChunk }
      let pciCfg : PciDeviceConfig :=
        { (mkEntropyPciConfig ram qMax 0 msixEn msixCnt sriovCap) with offeredFeatures := offered }
      let (dsF, revOuts) := steps.foldl (fun (ds, acc) stp =>
        match stp with
        | .devAction act =>
          let (ds', res) := stepEntropyPci entCfg pciCfg QueuePolicy.oasisStrict ds act
          let tag :=
            match res with
            | .transportStep tOut kOut => fmtKickOutcome? (fmtDevPciOutcome tOut) kOut
            | .queueStep qOut          => fmtDeviceQueueOutcome qOut
          (ds', tag :: acc)
        | .explicitFill reqId payload repLen =>
          let (ds', out) := stepEntropyPciExplicitFill
            pciCfg QueuePolicy.oasisStrict EntropyPolicy.oasisStrict ds reqId payload repLen
          (ds', fmtExplicitFillOutcome out :: acc))
        (initEntropyPciState entCfg pciCfg, [])
      let st := dsF.bridged.transport
      let inFlight := activeQueueInFlightCount dsF.bridged.activeQueues ENTROPY_REQUESTQ
      .ok s!"RES|{st.status.toNat}|{fmtHexNat st.driverFeatures}|{b2s st.featuresLocked}|{b2s st.activated}|{st.isrStatus.toNat}|{st.configSpace.exposedGeneration}|{inFlight}|{dsF.devState.totalBytesServed}|{devJoinOrDash revOuts.reverse}"
    | .mmio =>
      let (vendorId, maxChunk) ←
        match extOpt with
        | none        => .ok (0, none)
        | some extStr => parseEntropyMmioExtCfgM extStr
      let steps ← parseEntropyMmioStepsM stepsStr
      let entCfg : EntropyConfig := { source := some traceEntropyByte, maxChunk := maxChunk }
      let mmioCfg : MmioDeviceConfig :=
        { (mkEntropyMmioConfig ram qMax 0 (BitVec.ofNat 32 vendorId)) with offeredFeatures := offered }
      let (dsF, revOuts) := steps.foldl (fun (ds, acc) stp =>
        match stp with
        | .devAction act =>
          let (ds', res) := stepEntropyMmio entCfg mmioCfg QueuePolicy.oasisStrict ds act
          let tag :=
            match res with
            | .transportStep tOut kOut => fmtKickOutcome? (fmtDevMmioOutcome tOut) kOut
            | .queueStep qOut          => fmtDeviceQueueOutcome qOut
          (ds', tag :: acc)
        | .explicitFill reqId payload repLen =>
          let (ds', out) := stepEntropyMmioExplicitFill
            mmioCfg QueuePolicy.oasisStrict EntropyPolicy.oasisStrict ds reqId payload repLen
          (ds', fmtExplicitFillOutcome out :: acc))
        (initEntropyMmioState entCfg mmioCfg, [])
      let st := dsF.bridged.transport
      let inFlight := activeQueueInFlightCount dsF.bridged.activeQueues ENTROPY_REQUESTQ
      .ok s!"RES|{st.status.toNat}|{fmtHexNat st.driverFeatures}|{b2s st.featuresLocked}|{b2s st.activated}|{st.interruptStatus.toNat}|{st.configSpace.exposedGeneration}|{inFlight}|{dsF.devState.totalBytesServed}|{devJoinOrDash revOuts.reverse}"

/-- Control step token for `DEVICE_CONSOLE_CONTROL`. -/
inductive ConsoleCtrlStep where
  | devEmit (msg : ConsoleControlMsg)
  | drvApply (msg : ConsoleControlMsg)
  | devRx (cap : Nat)
  | wireCheck (bs : List UInt8)
  deriving DecidableEq, Repr

private def parseConsoleCtrlStepsM (raw : String) : ParseM (List ConsoleCtrlStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      match (trimToken item).splitOn ":" with
      | ["DADD", pidS] =>
        let pid ← parseU32OrHexM pidS
        .ok (.devEmit (.deviceAdd (BitVec.ofNat 32 pid)))
      | ["DREM", pidS] =>
        let pid ← parseU32OrHexM pidS
        .ok (.devEmit (.deviceRemove (BitVec.ofNat 32 pid)))
      | ["DCON", pidS, vS] =>
        let pid ← parseU32OrHexM pidS
        let v ← parseBool01M vS
        .ok (.devEmit (.consolePort (BitVec.ofNat 32 pid) v))
      | ["DRES", pidS, cS, rS] =>
        let pid ← parseU32OrHexM pidS
        let c ← parseU16OrHexM cS
        let r ← parseU16OrHexM rS
        .ok (.devEmit (.resize (BitVec.ofNat 32 pid) (BitVec.ofNat 16 c) (BitVec.ofNat 16 r)))
      | ["DOPEN", pidS, vS] =>
        let pid ← parseU32OrHexM pidS
        let v ← parseBool01M vS
        .ok (.devEmit (.portOpen (BitVec.ofNat 32 pid) v))
      | ["DNAME", pidS, hexS] =>
        let pid ← parseU32OrHexM pidS
        let bs ← parseHexBytesM hexS
        .ok (.devEmit (.portName (BitVec.ofNat 32 pid) bs))
      | ["GDEV", vS] =>
        let v ← parseBool01M vS
        .ok (.drvApply (.deviceReady v))
      | ["GPORT", pidS, vS] =>
        let pid ← parseU32OrHexM pidS
        let v ← parseBool01M vS
        .ok (.drvApply (.portReady (BitVec.ofNat 32 pid) v))
      | ["GOPEN", pidS, vS] =>
        let pid ← parseU32OrHexM pidS
        let v ← parseBool01M vS
        .ok (.drvApply (.portOpen (BitVec.ofNat 32 pid) v))
      | ["RXC", capS] =>
        let cap ← parseNatOrHexM capS
        .ok (.devRx cap)
      | ["WIRE", hexS] =>
        let bs ← parseHexBytesM hexS
        .ok (.wireCheck bs)
      | _ => .error .parse

/-- Trace step token for `DEVICE_CONSOLE_TRACE` (PCI). -/
inductive ConsolePciTraceStep where
  | devAction (act : PciDeviceAction)
  | emergWrite (offset width : Nat) (val : BitVec 32)
  | rxIn (portId : Nat) (bs : List UInt8)
  | devEmit (msg : ConsoleControlMsg)
  deriving DecidableEq, Repr

/-- Trace step token for `DEVICE_CONSOLE_TRACE` (MMIO). -/
inductive ConsoleMmioTraceStep where
  | devAction (act : MmioDeviceAction)
  | emergWrite (offset width : Nat) (val : BitVec 32)
  | rxIn (portId : Nat) (bs : List UInt8)
  | devEmit (msg : ConsoleControlMsg)
  deriving DecidableEq, Repr

private def parseConsolePciStepsM (raw : String) : ParseM (List ConsolePciTraceStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      let sp := (trimToken item).splitOn ":"
      match sp with
      | ["EMERG", offS, wS, valS] =>
        let off ← parseNatOrHexM offS
        let w ← parseNatOrHexM wS
        let v ← parseU32OrHexM valS
        .ok (.emergWrite off w (BitVec.ofNat 32 v))
      | ["RXIN", pidS, hexS] =>
        let pid ← parseNatOrHexM pidS
        let bs ← parseHexBytesM hexS
        .ok (.rxIn pid bs)
      | ["DADD", pidS] =>
        let pid ← parseU32OrHexM pidS
        .ok (.devEmit (.deviceAdd (BitVec.ofNat 32 pid)))
      | ["DREM", pidS] =>
        let pid ← parseU32OrHexM pidS
        .ok (.devEmit (.deviceRemove (BitVec.ofNat 32 pid)))
      | ["DCON", pidS, vS] =>
        let pid ← parseU32OrHexM pidS
        let v ← parseBool01M vS
        .ok (.devEmit (.consolePort (BitVec.ofNat 32 pid) v))
      | ["DRES", pidS, cS, rS] =>
        let pid ← parseU32OrHexM pidS
        let c ← parseU16OrHexM cS
        let r ← parseU16OrHexM rS
        .ok (.devEmit (.resize (BitVec.ofNat 32 pid) (BitVec.ofNat 16 c) (BitVec.ofNat 16 r)))
      | ["DOPEN", pidS, vS] =>
        let pid ← parseU32OrHexM pidS
        let v ← parseBool01M vS
        .ok (.devEmit (.portOpen (BitVec.ofNat 32 pid) v))
      | ["DNAME", pidS, hexS] =>
        let pid ← parseU32OrHexM pidS
        let bs ← parseHexBytesM hexS
        .ok (.devEmit (.portName (BitVec.ofNat 32 pid) bs))
      | _ =>
        match (← parseEntropyPciStepsM item) with
        | [.devAction act] => .ok (.devAction act)
        | _ => .error .parse

private def parseConsoleMmioStepsM (raw : String) : ParseM (List ConsoleMmioTraceStep) := do
  let clean := trimToken raw
  if clean.isEmpty || clean == "-" || clean == "NONE" then
    .ok []
  else
    (clean.splitOn ";").mapM fun item => do
      let sp := (trimToken item).splitOn ":"
      match sp with
      | ["EMERG", offS, wS, valS] =>
        let off ← parseNatOrHexM offS
        let w ← parseNatOrHexM wS
        let v ← parseU32OrHexM valS
        .ok (.emergWrite off w (BitVec.ofNat 32 v))
      | ["RXIN", pidS, hexS] =>
        let pid ← parseNatOrHexM pidS
        let bs ← parseHexBytesM hexS
        .ok (.rxIn pid bs)
      | ["DADD", pidS] =>
        let pid ← parseU32OrHexM pidS
        .ok (.devEmit (.deviceAdd (BitVec.ofNat 32 pid)))
      | ["DREM", pidS] =>
        let pid ← parseU32OrHexM pidS
        .ok (.devEmit (.deviceRemove (BitVec.ofNat 32 pid)))
      | ["DCON", pidS, vS] =>
        let pid ← parseU32OrHexM pidS
        let v ← parseBool01M vS
        .ok (.devEmit (.consolePort (BitVec.ofNat 32 pid) v))
      | ["DRES", pidS, cS, rS] =>
        let pid ← parseU32OrHexM pidS
        let c ← parseU16OrHexM cS
        let r ← parseU16OrHexM rS
        .ok (.devEmit (.resize (BitVec.ofNat 32 pid) (BitVec.ofNat 16 c) (BitVec.ofNat 16 r)))
      | ["DOPEN", pidS, vS] =>
        let pid ← parseU32OrHexM pidS
        let v ← parseBool01M vS
        .ok (.devEmit (.portOpen (BitVec.ofNat 32 pid) v))
      | ["DNAME", pidS, hexS] =>
        let pid ← parseU32OrHexM pidS
        let bs ← parseHexBytesM hexS
        .ok (.devEmit (.portName (BitVec.ofNat 32 pid) bs))
      | _ =>
        match (← parseEntropyMmioStepsM item) with
        | [.devAction act] => .ok (.devAction act)
        | _ => .error .parse

private def fmtEmergOutcome : ConsoleEmergWriteOutcome → String
  | .written ch                => s!"EMERG_OK:{fmtHexBytes [ch]}"
  | .rejectedFeatureNotOffered => "EMERG_NOFEAT"
  | .rejectedPlaceholderDevice => "EMERG_PLACEHOLDER"
  | .rejectedSuspended         => "EMERG_SUSPENDED"
  | .rejectedBadAccess off w   => s!"EMERG_BAD:{off}:{w}"

private def evalConsoleTraceM
    (kindStr mpStr maxPortsStr offeredStr qMaxStr ramStr stepsStr : String) : ParseM String := do
  let tk ← parseTransportKindM kindStr
  let mp ← parseBool01M mpStr
  let maxPorts ← parseNatOrHexM maxPortsStr
  let offered ← parseFeatureMaskM offeredStr
  let qMax ← parseNatOrHexM qMaxStr
  let ramRanges ← parseDeviceRangesM ramStr
  if maxPorts == 0 || maxPorts > 64 || qMax == 0 || qMax > MAX_QUEUE_SIZE then
    .error .range
  else
    let ram : RamLayout := { ranges := ramRanges }
    let conCfg : ConsoleConfig := { multiport := mp, maxNrPorts := maxPorts }
    match tk with
    | .pci =>
      let steps ← parseConsolePciStepsM stepsStr
      let pciCfg : PciDeviceConfig :=
        { (mkConsolePciConfig ram qMax mp maxPorts 0 false 0 false) with offeredFeatures := offered }
      let (dsF, revOuts) := steps.foldl (fun (ds, acc) stp =>
        match stp with
        | .devAction act =>
          let (ds', res) := stepConsolePci conCfg pciCfg QueuePolicy.oasisStrict ds act
          let tag :=
            match res with
            | .transportStep tOut kOut => fmtKickOutcome? (fmtDevPciOutcome tOut) kOut
            | .queueStep qOut          => fmtDeviceQueueOutcome qOut
          (ds', tag :: acc)
        | .emergWrite off w val =>
          let (ds', out) := stepConsolePciEmergWrite pciCfg ds off w val
          (ds', fmtEmergOutcome out :: acc)
        | .rxIn pid bs =>
          match stepConsolePciHost pciCfg ds (.enqueueRx pid bs) with
          | (ds', .rxEnqueued) => (ds', "RXIN_OK" :: acc)
          | (ds', _)           => (ds', "RXIN_ERR" :: acc)
        | .devEmit msg =>
          match stepConsolePciHost pciCfg ds (.emitControl msg) with
          | (ds', .controlEmitted _) => (ds', "CTRL_OK" :: acc)
          | (ds', _)                 => (ds', "CTRL_ERR" :: acc))
        (initConsolePciState conCfg pciCfg, [])
      let st := dsF.bridged.transport
      .ok s!"RES|{st.status.toNat}|{fmtHexNat st.driverFeatures}|{b2s st.featuresLocked}|{b2s st.activated}|{st.isrStatus.toNat}|{dsF.devState.rxBytesServed}|{dsF.devState.txBytesConsumed}|{fmtHexBytes dsF.devState.emergLog}|{devJoinOrDash revOuts.reverse}"
    | .mmio =>
      let steps ← parseConsoleMmioStepsM stepsStr
      let mmioCfg : MmioDeviceConfig :=
        { (mkConsoleMmioConfig ram qMax mp maxPorts 0 0) with offeredFeatures := offered }
      let (dsF, revOuts) := steps.foldl (fun (ds, acc) stp =>
        match stp with
        | .devAction act =>
          let (ds', res) := stepConsoleMmio conCfg mmioCfg QueuePolicy.oasisStrict ds act
          let tag :=
            match res with
            | .transportStep tOut kOut => fmtKickOutcome? (fmtDevMmioOutcome tOut) kOut
            | .queueStep qOut          => fmtDeviceQueueOutcome qOut
          (ds', tag :: acc)
        | .emergWrite off w val =>
          let (ds', out) := stepConsoleMmioEmergWrite mmioCfg ds off w val
          (ds', fmtEmergOutcome out :: acc)
        | .rxIn pid bs =>
          match stepConsoleMmioHost mmioCfg ds (.enqueueRx pid bs) with
          | (ds', .rxEnqueued) => (ds', "RXIN_OK" :: acc)
          | (ds', _)           => (ds', "RXIN_ERR" :: acc)
        | .devEmit msg =>
          match stepConsoleMmioHost mmioCfg ds (.emitControl msg) with
          | (ds', .controlEmitted _) => (ds', "CTRL_OK" :: acc)
          | (ds', _)                 => (ds', "CTRL_ERR" :: acc))
        (initConsoleMmioState conCfg mmioCfg, [])
      let st := dsF.bridged.transport
      .ok s!"RES|{st.status.toNat}|{fmtHexNat st.driverFeatures}|{b2s st.featuresLocked}|{b2s st.activated}|{st.interruptStatus.toNat}|{dsF.devState.rxBytesServed}|{dsF.devState.txBytesConsumed}|{fmtHexBytes dsF.devState.emergLog}|{devJoinOrDash revOuts.reverse}"

/-- Evaluate one parsed `DeviceCommandKind` oracle command. -/
def evalDeviceCommandM (kind : DeviceCommandKind) (args : List String) : ParseM String := do
  match kind, args with
  | .DeviceEntropyConfig, [kindStr, sriovStr, offeredStr, acceptedStr, cfgStepsStr] =>
    let tk ← parseTransportKindM kindStr
    let sriov ← parseBool01M sriovStr
    let offered ← parseFeatureMaskM offeredStr
    let accepted ← parseFeatureMaskM acceptedStr
    let cfgSteps ← parseEntropyCfgStepsM cfgStepsStr
    let devId := entropyProfile.deviceId
    let numQueues := entropyProfile.maxQueues.getD entropyProfile.minQueues
    let cfgSize := entropyProfile.minConfigSpaceSize
    let devFeatOk := entropyOfferedFeaturesCheck tk offered sriov
    let drvFeatOk := entropyAcceptedFeaturesCheck tk offered accepted sriov
    let bothOk := devFeatOk && drvFeatOk
    let cs0 : ConfigSpaceState tk := ConfigSpaceState.init cfgSize
    let (_, revTags) := cfgSteps.foldl (fun (cs, acc) stp =>
      match stp with
      | .readLE off w =>
        match cs.readLE? off w with
        | some v => (cs.afterRead, s!"R:{v}" :: acc)
        | none   => (cs, "E:CFG_OOB" :: acc)
      | .writeLE off w v =>
        match cs.writeLE? off w v with
        | some cs' => (cs', "OK" :: acc)
        | none     => (cs, "E:CFG_OOB" :: acc)) (cs0, [])
    .ok s!"RES|{devId}|{numQueues}|{cfgSize}|{b2s devFeatOk}|{b2s drvFeatOk}|{b2s bothOk}|{devJoinOrDash revTags.reverse}"

  | .DeviceEntropyRequest, rRegsStr :: wRegsStr :: entHexStr :: repLenStr :: optExec =>
    let doExec ←
      match optExec with
      | []       => .ok false
      | [tok]    => if trimToken tok == "exec" then .ok true else .error .parse
      | _        => .error .parse
    let readable ← parseDeviceRangesM rRegsStr
    let writable ← parseDeviceRangesM wRegsStr
    let payload ← parseHexBytesM entHexStr
    let reportedUsedLen ← parseU64OrHexM repLenStr
    let wCap := totalRangeBytes writable
    if !doExec then
      let drvOk := entropyDriverRequestCheck EntropyPolicy.oasisStrict readable writable
      let devOk := entropyDeviceResponseCheck writable payload.length reportedUsedLen
      let bothOk := drvOk && devOk
      let bytesWritten := if bothOk then payload.length else 0
      let err := classifyEntropyRequestError EntropyPolicy.oasisStrict readable writable payload.length reportedUsedLen
      .ok s!"RES|{b2s drvOk}|{b2s devOk}|{b2s bothOk}|{wCap}|{bytesWritten}|{entropyRequestErrTag err}"
    else if totalRangeBytes readable + wCap > 65536 then
      .error .range
    else
      let m0 : ByteMem := fun a => UInt8.ofNat (((a * 131) + 0x5A) % 256)
      let res := execEntropyExplicitFill EntropyPolicy.oasisStrict m0 readable writable payload reportedUsedLen
      let bothOk := res.drvReqOk && res.devRespOk
      let bytesWritten := if bothOk then payload.length else 0
      let writtenHash64 := (fnv1a64 res.received).toNat
      let writableAddrs := flatRanges writable
      let writtenAddrs := writableAddrs.take bytesWritten
      let tailAddrs := writableAddrs.drop bytesWritten
      let roUnchanged :=
        (flatRanges readable).all fun a => writtenAddrs.contains a || res.mem' a == m0 a
      let boundarySentinels : List Nat :=
        [0, 0xFFFF_FFF0] ++
        writable.flatMap (fun r => (if r.addr > 0 then [r.addr - 1] else []) ++ [r.addr + r.len])
      let outUnchanged :=
        (tailAddrs.all fun a => writtenAddrs.contains a || res.mem' a == m0 a) &&
        (boundarySentinels.all fun a => writableAddrs.contains a || res.mem' a == m0 a)
      let recvHex := fmtHexBytes res.received
      .ok s!"RES|{b2s res.drvReqOk}|{b2s res.devRespOk}|{b2s bothOk}|{wCap}|{bytesWritten}|{entropyRequestErrTag res.error}|{writtenHash64}|{b2s roUnchanged}|{b2s outUnchanged}|{recvHex}"

  | .DeviceEntropyTrace, [kindStr, offeredStr, qMaxStr, ramStr, stepsStr] =>
    evalEntropyTraceM kindStr offeredStr qMaxStr ramStr stepsStr none

  | .DeviceEntropyTrace, [kindStr, offeredStr, qMaxStr, ramStr, stepsStr, extStr] =>
    evalEntropyTraceM kindStr offeredStr qMaxStr ramStr stepsStr (some extStr)

  | .DeviceConsoleConfig, [kindStr, sriovStr, mpStr, maxPortsStr, offeredStr, acceptedStr, colsStr, rowsStr, emergStr] =>
    let tk ← parseTransportKindM kindStr
    let sriov ← parseBool01M sriovStr
    let mp ← parseBool01M mpStr
    let maxPorts ← parseNatOrHexM maxPortsStr
    let offered ← parseFeatureMaskM offeredStr
    let accepted ← parseFeatureMaskM acceptedStr
    let cols ← parseU16OrHexM colsStr
    let rows ← parseU16OrHexM rowsStr
    let emergWr ← parseU32OrHexM emergStr
    if maxPorts == 0 || maxPorts > 1024 then
      .error .range
    else
      let devId := consoleProfile.deviceId
      let numQueues := consoleNumQueues mp maxPorts
      let cfgSize := consoleProfile.minConfigSpaceSize
      let devFeatOk := consoleOfferedFeaturesCheck tk offered sriov
      let drvFeatOk := consoleAcceptedFeaturesCheck tk offered accepted sriov
      let bothOk := devFeatOk && drvFeatOk
      let cfgStruct : ConsoleConfigSpace :=
        { cols := BitVec.ofNat 16 cols
          rows := BitVec.ofNat 16 rows
          maxNrPorts := BitVec.ofNat 32 maxPorts
          emergWr := BitVec.ofNat 32 emergWr }
      let cfgBytes := encodeConsoleConfig cfgStruct
      let rtOk := decodeConsoleConfig? cfgBytes == some cfgStruct
      let emergAllowed := consoleEmergWriteAllowed offered (consoleConfigLayout.offsetOf .emergWr (by decide)) 4
      let emergByte := consoleEmergWrByte (BitVec.ofNat 32 emergWr)
      .ok s!"RES|{devId}|{numQueues}|{cfgSize}|{b2s devFeatOk}|{b2s drvFeatOk}|{b2s bothOk}|{fmtHexBytes cfgBytes}|{b2s rtOk}|{b2s emergAllowed}|{fmtHexBytes [emergByte]}"

  | .DeviceConsoleControl, [maxPortsStr, stepsStr] =>
    let maxPorts ← parseNatOrHexM maxPortsStr
    if maxPorts == 0 || maxPorts > 1024 then
      .error .range
    else
      let steps ← parseConsoleCtrlStepsM stepsStr
      let st0 := initConsoleState { multiport := true, maxNrPorts := maxPorts }
      let (stF, revTags, revEvents) := steps.foldl (fun (st, acc, events) stp =>
        match stp with
        | .devEmit msg =>
          match emitConsoleDeviceControl st msg with
          | some st' => (st', "OK" :: acc, events)
          | none     => (st, "ERR" :: acc, events)
        | .drvApply msg =>
          -- A driver transmission is observable independently of device acceptance.
          let events := match msg with
            | .portOpen pid opened => ConsolePortEvent.sentPortOpen pid opened :: events
            | _ => events
          match applyConsoleDriverControl st msg with
          | some st' => (st', "OK" :: acc, events)
          | none     => (st, "ERR" :: acc, events)
        | .devRx cap =>
          match handleConsoleChain { multiport := true, maxNrPorts := maxPorts } st
              CONSOLE_CONTROL_RXQ [] false (cap != 0) cap with
          | .complete st' bs =>
            let events := match decodeConsoleControlMsg? bs with
              | some (.consolePort pid _) => ConsolePortEvent.receivedConsolePort pid :: events
              | _ => events
            (st', s!"RX:{bs.length}" :: acc, events)
          | .fault st' _ => (st', "RX:ERR" :: acc, events)
        | .wireCheck bs =>
          match decodeConsoleControlMsg? bs with
          | some _ => (st, "W:OK" :: acc, events)
          | none   => (st, "W:BAD" :: acc, events)) (st0, [], [])
      let activePorts := devJoinOrDash (stF.ports.map (fun p => toString p.portId))
      let ids := (consoleUnansweredPorts revEvents.reverse).eraseDups
      let unanswered := devJoinOrDash (ids.map (fun p => toString p.toNat))
      .ok s!"RES|{b2s stF.driverDeviceReady}|{activePorts}|{unanswered}|{stF.pendingControlRx.length}|{devJoinOrDash revTags.reverse}"

  | .DeviceConsoleTrace, [kindStr, mpStr, maxPortsStr, offeredStr, qMaxStr, ramStr, stepsStr] =>
    evalConsoleTraceM kindStr mpStr maxPortsStr offeredStr qMaxStr ramStr stepsStr

  | _, _ => .error .parse

/-- Dispatch a trimmed CLI line if its opcode belongs to `DeviceCommandKind`. -/
def dispatchDeviceLine? (trimmed : String) : Option String :=
  match trimmed.splitOn "|" with
  | [] => none
  | opStr :: args =>
    match DeviceCommandKind.fromWireTag? (trimToken opStr) with
    | none => none
    | some kind =>
      match evalDeviceCommandM kind args with
      | .ok out    => some out
      | .error err => some (fmtParseErr err)

/-- Built-in self-test suite for all 6 `DEVICE_ENTROPY_*` and `DEVICE_CONSOLE_*` commands. -/
def runDeviceSelfTest : IO UInt32 := do
  let eval (ln : String) : String := (dispatchDeviceLine? ln).getD "ERR|NO_DISPATCH"
  let twinA := eval "DEVICE_ENTROPY_REQUEST|-|0x20000,8|deadbeef|4|exec"
  let twinB := eval "DEVICE_ENTROPY_REQUEST|-|0x30000,2;0x40000,2;0x50000,4|deadbeef|4|exec"
  let checks : List (String × Bool) :=
    [ ("DEVICE_ENTROPY_CONFIG valid PCI + 0-byte config space rejects R/W",
        eval "DEVICE_ENTROPY_CONFIG|pci|0|0x100000000|0x100000000|R:0:1;W:0:4:0x1234" ==
          "RES|4|1|0|1|1|1|E:CFG_OOB,E:CFG_OOB")
    , ("DEVICE_ENTROPY_CONFIG rejects device-specific bit 0 and PCI-only bit on MMIO",
        eval "DEVICE_ENTROPY_CONFIG|pci|0|0x100000001|0x100000000|NONE" ==
          "RES|4|1|0|0|1|0|-" &&
        eval "DEVICE_ENTROPY_CONFIG|mmio|0|0x2100000000|0x2100000000|NONE" ==
          "RES|4|1|0|0|0|0|-")
    , ("DEVICE_ENTROPY_REQUEST partial fill, scatter-gather framing twins, and error classification",
        twinA == twinB &&
        twinA == "RES|1|1|1|8|4|OK|2841847738195052947|1|1|deadbeef" &&
        eval "DEVICE_ENTROPY_REQUEST|0x10000,0|0x20000,8|aa|1" ==
          "RES|0|1|0|8|0|READABLE_FORBIDDEN" &&
        eval "DEVICE_ENTROPY_REQUEST|-|-|aa|1" ==
          "RES|0|0|0|0|0|ZERO_WRITABLE_CAP" &&
        eval "DEVICE_ENTROPY_REQUEST|-|0x20000,8|-|0" ==
          "RES|1|0|0|8|0|EMPTY_ENTROPY" &&
        eval "DEVICE_ENTROPY_REQUEST|-|0x20000,8|aabb|0" ==
          "RES|1|0|0|8|0|ZERO_USED_LEN" &&
        eval "DEVICE_ENTROPY_REQUEST|-|0x20000,4|aabb|5" ==
          "RES|1|0|0|4|0|USED_LEN_GT_CAP" &&
        eval "DEVICE_ENTROPY_REQUEST|-|0x20000,0x100000000|aa|0x100000000" ==
          "RES|1|0|0|4294967296|0|USED_LEN_OVERFLOW32" &&
        eval "DEVICE_ENTROPY_REQUEST|-|0x20000,8|aabb|1" ==
          "RES|1|0|0|8|0|USED_LEN_NE_WRITTEN")
    , ("DEVICE_ENTROPY_TRACE PCI Split lifecycle + explicit fill + IRQ + reset wipe",
        eval "DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x1000000|WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x14:1:15;EPOP_S:0:1:0:0x20000:16:2;EFILL:0:deadbeef:4;ENOTIFY_S:0:0:0;ISR;WC:0x14:1:0" ==
          "RES|0|0x0|0|0|0|0|0|0|OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,D_POP_S:0:16,EF_COMP_S:0:4,D_NOTIFY:1:1,R:1,OK")
    , ("DEVICE_ENTROPY_TRACE MMIO DeviceID=4, 0-byte config OOB, readable fault -> DEVICE_NEEDS_RESET",
        eval "DEVICE_ENTROPY_TRACE|mmio|0x100000000|16|0,0x1000000|R:0x08:4;W:0x70:4:1;W:0x70:4:3;W:0x24:4:1;W:0x20:4:1;W:0x70:4:11;R:0x100:4;W:0x38:4:8;W:0x80:4:0x1000;W:0x90:4:0x2000;W:0xA0:4:0x3000;W:0x44:4:1;W:0x70:4:15;ESERVE_S:0:1:0:0x20000:16:0:0:0;R:0x60:4" ==
          "RES|79|0x100000000|1|1|2|0|1|0|R:4,OK,OK,OK,OK,OK,E:CFG_OOB,OK,OK,OK,OK,OK,OK,D_DFAULT:READABLE_FORBIDDEN:C1,R:2")
    , ("DEVICE_ENTROPY_* strict parser & range rejection",
        eval "DEVICE_ENTROPY_CONFIG|usb|0|0x100000000|0x100000000|NONE" == "ERR|PARSE" &&
        eval "DEVICE_ENTROPY_CONFIG|pci|2|0x100000000|0x100000000|NONE" == "ERR|RANGE" &&
        eval "DEVICE_ENTROPY_REQUEST|-|0x20000,8|a|1" == "ERR|PARSE" &&
        eval "DEVICE_ENTROPY_REQUEST|-|0x20000,70000|aa|1|exec" == "ERR|RANGE" &&
        eval "DEVICE_ENTROPY_TRACE|pci|0x100000000|0|0,0x10000|NONE" == "ERR|RANGE" &&
        eval "DEVICE_ENTROPY_TRACE|pci|0x100000000|16|0,0x10000|BADSTEP" == "ERR|PARSE")
    , ("DEVICE_CONSOLE_CONFIG valid PCI/MMIO features, 12B LE encoding, and undefined bit rejection",
        eval "DEVICE_CONSOLE_CONFIG|pci|0|1|2|0x100000007|0x100000007|80|25|0x41" ==
          "RES|3|6|12|1|1|1|500019000200000041000000|1|1|41" &&
        eval "DEVICE_CONSOLE_CONFIG|pci|0|0|1|0x100000008|0x100000000|80|25|0" ==
          "RES|3|2|12|0|1|0|500019000100000000000000|1|0|00")
    , ("DEVICE_CONSOLE_CONTROL multiport handshake ordering, duplicate ADD and missing REMOVE rejection",
        eval "DEVICE_CONSOLE_CONTROL|2|DADD:0;GDEV:1;DADD:0;DNAME:0:74747930;DCON:0:1;DRES:0:80:25;GPORT:0:1;DRES:0:80:25;DCON:0:1;DRES:0:120:40;DNAME:0:74747930;DNAME:0:610062;DADD:0;DADD:2;DREM:1;GOPEN:0:1;DREM:0" ==
          "RES|1|-|-|5|ERR,OK,OK,ERR,ERR,ERR,OK,ERR,OK,OK,OK,ERR,ERR,ERR,ERR,OK,OK")
    , ("DEVICE_CONSOLE_TRACE pre-init EMERG_WRITE + single-port PCI RX/TX + directional fault",
        eval "DEVICE_CONSOLE_TRACE|pci|0|1|0x100000005|16|0,0x1000000|EMERG:8:4:0x41;WC:0x14:1:1;WC:0x14:1:3;WC:0x08:4:0;WC:0x0C:4:5;WC:0x08:4:1;WC:0x0C:4:1;WC:0x14:1:11;WC:0x16:2:0;WC:0x18:2:8;WC:0x20:4:0x1000;WC:0x28:4:0x2000;WC:0x30:4:0x3000;WC:0x1C:2:1;WC:0x16:2:1;WC:0x18:2:8;WC:0x20:4:0x5000;WC:0x28:4:0x6000;WC:0x30:4:0x7000;WC:0x1C:2:1;WC:0x14:1:15;RXIN:0:6869;ESERVE_S:0:1:0:0x20000:8:2:0:0;ESERVE_S:1:1:0:0x21000:4:0:0:0" ==
          "RES|15|0x100000005|1|1|1|2|4|41|EMERG_OK:41,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,OK,RXIN_OK,D_SERVE_S:0:2:1,D_SERVE_S:0:0:1")
    ]
  for (label, ok) in checks do
    if !ok then
      IO.eprintln s!"Device self-test failed: {label}"
      return 1
  return 0

end LeanVirtio.Oracle
