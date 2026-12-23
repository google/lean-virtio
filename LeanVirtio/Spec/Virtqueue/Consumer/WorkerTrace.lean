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
# Multi-Step Consumer Worker Trace State Machines (§2.7.6.1, §2.7.8.2, §2.7.9, §2.8.8, §2.8.12, §2.8.16)

Formalizes the multi-step Split and Packed device-worker cursor and in-flight tracking state
machines:
1. Split worker trace (`SplitWorkerSimState`, `stepSplitWorkerTrace`, `runSplitWorkerTrace`):
   16-bit wrapping pending-work checks (`splitHasPendingAvail`), slot-capacity and duplicate-ID
   bounded `pop` (across both active `inFlight` and buffered `readyInOrder` requests), 32-bit
   `used.len` bounds (`uLen < U32_MOD`), out-of-order vs. `VIRTIO_F_IN_ORDER` ordered-completion
   flushing, batch request outcomes (`ok`, `rejRet`, `rejFault`), and `saveLoad` transparency.
2. Packed worker trace (`PackedWorkerSimState`, `stepPackedWorkerTrace`, `runPackedWorkerTrace`):
   `PackedIndex` cursor advance with 1-bit wrap counter flips, `unpop` descriptor-chain rewind,
   `VIRTIO_F_IN_ORDER` ordered-completion flushing, 32-bit `used.len` bounds (`uLen < U32_MOD`),
   `saveLoad` transparency, and `VIRTIO_F_NOTIFICATION_DATA` offset/wrap reachability checks
   (`packedKickPayloadReachable`).
-/

module

public import LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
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

@[expose] public section

namespace LeanVirtio

/-! ## 1. Split Consumer Worker Trace State Machine (§2.7.6.1, §2.7.8.2, §2.7.9) -/

/-- Outcome classification of a single item in a Split device batch loop (§2.7.8.2). -/
inductive SplitWorkerBatchItem where
  | ok
  | rejRet
  | rejFault
  deriving DecidableEq, Repr

/-- Typed action in a multi-step Split consumer worker trace (§2.7.6.1, §2.7.8.2, §2.7.9). -/
inductive SplitWorkerTraceStep where
  | pending
  | pop (bufferId : Nat) (slotCount : Nat)
  | complete (bufferId : Nat) (usedLen : Nat)
  | batch (items : List SplitWorkerBatchItem)
  | saveLoad
  deriving DecidableEq, Repr

/-- Typed observable outcome of a single Split worker trace transition (§2.7.6.1, §2.7.8.2, §2.7.9). -/
inductive SplitWorkerTraceOutcome where
  | pendFault
  | pending (hasPending : Bool)
  | popBroken
  | popFault
  | popEmpty
  | popped (bufferId : Nat) (seqPos : BitVec 16)
  | compBroken
  | compUnknown
  | compFault
  | completed (usedIdx : BitVec 16)
  | batchDone (usedIdx : BitVec 16) (broken : Bool)
  | migrated
  deriving DecidableEq, Repr

/-- Multi-step Split consumer worker cursor and in-flight state (§2.7.6.1, §2.7.8.2, §2.7.9). -/
@[oasis "split.used.len_and_write_bounds" decision,
  oasis "split.avail.monotonic_idx" decision]
structure SplitWorkerSimState where
  availIdx       : BitVec 16
  nextAvail      : BitVec 16
  usedIdx        : BitVec 16
  inFlight       : List (BitVec 16 × Nat × Nat)
  readyInOrder   : List (BitVec 16 × Nat × Nat)
  poppedCount    : Nat := 0
  committedCount : Nat := 0
  broken         : Bool := false
  deriving DecidableEq, Repr

/-- Initial Split worker trace state with `nextAvail = usedIdx = initUsed`. -/
def initSplitWorkerSimState (initAvail initUsed : BitVec 16) : SplitWorkerSimState :=
  { availIdx     := initAvail
    nextAvail    := initUsed
    usedIdx      := initUsed
    inFlight     := []
    readyInOrder := [] }

/-- Total descriptor slots currently held by in-flight or buffered `inOrder` Split requests. -/
def splitWorkerActiveSlots (st : SplitWorkerSimState) : Nat :=
  (st.inFlight.map (fun (_, _, sl) => sl)).sum +
  (st.readyInOrder.map (fun (_, _, sl) => sl)).sum

/-- Extract the matching `bufferId` entry from `inFlight`, preserving order of remaining entries. -/
def removeSplitWorkerInFlight (bufId : Nat) :
    List (BitVec 16 × Nat × Nat) → Option ((BitVec 16 × Nat × Nat) × List (BitVec 16 × Nat × Nat))
  | [] => none
  | (seqPos, b, sl) :: rest =>
    if b == bufId then
      some ((seqPos, b, sl), rest)
    else
      match removeSplitWorkerInFlight bufId rest with
      | none => none
      | some (found, tail) => some (found, (seqPos, b, sl) :: tail)

/-- Extract a ready `VIRTIO_F_IN_ORDER` completion matching `seqPos` (`uIdx`). -/
def removeSplitWorkerReadyAt (seqPos : BitVec 16) :
    List (BitVec 16 × Nat × Nat) → Option ((Nat × Nat) × List (BitVec 16 × Nat × Nat))
  | [] => none
  | (s, b, sl) :: rest =>
    if s == seqPos then
      some ((b, sl), rest)
    else
      match removeSplitWorkerReadyAt seqPos rest with
      | none => none
      | some (found, tail) => some (found, (s, b, sl) :: tail)

/-- Contiguously flush ready `VIRTIO_F_IN_ORDER` Split completions starting from `uIdx` (§2.7.9). -/
def flushSplitWorkerInOrder :
    Nat → BitVec 16 → Nat → List (BitVec 16 × Nat × Nat) → BitVec 16 × Nat × List (BitVec 16 × Nat × Nat)
  | 0, uIdx, comm, rdy => (uIdx, comm, rdy)
  | fuel + 1, uIdx, comm, rdy =>
    match removeSplitWorkerReadyAt uIdx rdy with
    | none => (uIdx, comm, rdy)
    | some (_, rdy') => flushSplitWorkerInOrder fuel (uIdx + 1) (comm + 1) rdy'

/-- Execute one Split batch item inside `stepSplitWorkerTrace` (§2.7.6.1, §2.7.8.2). -/
def stepSplitWorkerBatchItem (sz : Nat) (cur : SplitWorkerSimState)
    (item : SplitWorkerBatchItem) : SplitWorkerSimState :=
  if cur.broken then
    cur
  else
    let delta := (cur.availIdx - cur.nextAvail).toNat
    if delta > sz then
      { cur with broken := true }
    else if !splitHasPendingAvail cur.availIdx cur.nextAvail then
      cur
    else
      match item with
      | .ok | .rejRet =>
        { cur with
          nextAvail      := cur.nextAvail + 1
          usedIdx        := cur.usedIdx + 1
          poppedCount    := cur.poppedCount + 1
          committedCount := cur.committedCount + 1 }
      | .rejFault =>
        { cur with
          nextAvail   := cur.nextAvail + 1
          poppedCount := cur.poppedCount + 1
          broken      := true }

/-- Execute one pure Split worker trace transition (§2.7.6.1, §2.7.8.2, §2.7.9). -/
@[oasis "split.used.len_and_write_bounds" decision,
  oasis "split.avail.monotonic_idx" decision]
def stepSplitWorkerTrace (sz : Nat) (inOrd : Bool) (st : SplitWorkerSimState) :
    SplitWorkerTraceStep → SplitWorkerSimState × SplitWorkerTraceOutcome
  | .pending =>
    let delta := (st.availIdx - st.nextAvail).toNat
    if st.broken || delta > sz then
      ({ st with broken := true }, .pendFault)
    else
      (st, .pending (splitHasPendingAvail st.availIdx st.nextAvail))
  | .pop bid sl =>
    let delta := (st.availIdx - st.nextAvail).toNat
    let dupBid :=
      st.inFlight.any (fun (_, b, _) => b == bid) ||
      st.readyInOrder.any (fun (_, b, _) => b == bid)
    if st.broken then
      (st, .popBroken)
    else if sl == 0 || sl > sz || delta > sz ||
        splitWorkerActiveSlots st + sl > sz || dupBid then
      ({ st with broken := true }, .popFault)
    else if !splitHasPendingAvail st.availIdx st.nextAvail then
      (st, .popEmpty)
    else
      let seqPos := st.nextAvail
      let st' : SplitWorkerSimState := {
        st with
        nextAvail   := st.nextAvail + 1
        inFlight    := st.inFlight ++ [(seqPos, bid, sl)]
        poppedCount := st.poppedCount + 1
      }
      (st', .popped bid seqPos)
  | .complete bid uLen =>
    if st.broken then
      (st, .compBroken)
    else if uLen ≥ U32_MOD then
      ({ st with broken := true }, .compFault)
    else
      match removeSplitWorkerInFlight bid st.inFlight with
      | none => ({ st with broken := true }, .compUnknown)
      | some ((seqPos, _, sl), restIf) =>
        if !inOrd then
          let u' := st.usedIdx + 1
          let st' : SplitWorkerSimState := {
            st with
            usedIdx        := u'
            inFlight       := restIf
            committedCount := st.committedCount + 1
          }
          (st', .completed u')
        else
          let rdy1 := st.readyInOrder ++ [(seqPos, bid, sl)]
          let (u', comm', rdy2) :=
            flushSplitWorkerInOrder (sz + 1) st.usedIdx st.committedCount rdy1
          let st' : SplitWorkerSimState := {
            st with
            usedIdx        := u'
            inFlight       := restIf
            readyInOrder   := rdy2
            committedCount := comm'
          }
          (st', .completed u')
  | .batch items =>
    let st' := items.foldl (stepSplitWorkerBatchItem sz) st
    (st', .batchDone st'.usedIdx st'.broken)
  | .saveLoad =>
    (st, .migrated)

/-- Run a sequence of `SplitWorkerTraceStep`s and collect typed outcomes in execution order. -/
def runSplitWorkerTrace (sz : Nat) (inOrd : Bool) (st : SplitWorkerSimState) :
    List SplitWorkerTraceStep → SplitWorkerSimState × List SplitWorkerTraceOutcome
  | [] => (st, [])
  | step :: rest =>
    let (st1, out) := stepSplitWorkerTrace sz inOrd st step
    let (stF, outs) := runSplitWorkerTrace sz inOrd st1 rest
    (stF, out :: outs)

/-! ## 2. Packed Consumer Worker Trace State Machine (§2.8.8, §2.8.12, §2.8.16) -/

/-- Typed action in a multi-step Packed consumer worker trace (§2.8.8, §2.8.12, §2.8.16). -/
inductive PackedWorkerTraceStep where
  | pop (bufferId : Nat) (slotCount : Nat)
  | unpop
  | complete (bufferId : Nat) (usedLen : Nat)
  | saveLoad
  | notifyData (raw16 : BitVec 16)
  deriving DecidableEq, Repr

/-- Typed observable outcome of a single Packed worker trace transition (§2.8.8, §2.8.12, §2.8.16). -/
inductive PackedWorkerTraceOutcome where
  | popBroken
  | popFault
  | popped (bufferId : Nat) (fromCur : PackedIndex) (toCur : PackedIndex)
  | unpopBroken
  | unpopFault
  | unpopEmpty
  | unpopped (bufferId : Nat) (restoredCur : PackedIndex)
  | compBroken
  | compUnknown
  | compFault
  | completed (usedCur : PackedIndex)
  | migrated
  | notifyBroken
  | notifyOobReject
  | notifyWrapReject
  | notifyOk (off : Nat) (wrapBit : Bool)
  deriving DecidableEq, Repr

/-- Multi-step Packed consumer worker cursor and in-flight state (§2.8.8, §2.8.12, §2.8.16). -/
@[oasis "packed.ring.processing_and_completion_order" decision]
structure PackedWorkerSimState where
  availCur       : PackedIndex
  usedCur        : PackedIndex
  inFlight       : List (Nat × PackedIndex × Nat)
  readyInOrder   : List (Nat × PackedIndex × Nat)
  poppedSlots    : Nat := 0
  unpoppedSlots  : Nat := 0
  committedSlots : Nat := 0
  broken         : Bool := false
  deriving DecidableEq, Repr

/-- Initial Packed worker trace state with shared initial wrap counter `initWrap`. -/
def initPackedWorkerSimState (initAvail initUsed : Nat) (initWrap : Bool) : PackedWorkerSimState :=
  { availCur     := { index := initAvail, wrapCounter := initWrap }
    usedCur      := { index := initUsed, wrapCounter := initWrap }
    inFlight     := []
    readyInOrder := [] }

/-- Total ring slots currently held by in-flight or buffered `inOrder` Packed requests. -/
def packedWorkerActiveSlots (st : PackedWorkerSimState) : Nat :=
  (st.inFlight.map (fun (_, _, sl) => sl)).sum +
  (st.readyInOrder.map (fun (_, _, sl) => sl)).sum

/-- Extract the matching `bufferId` entry from Packed `inFlight`. -/
def removePackedWorkerInFlight (bufId : Nat) :
    List (Nat × PackedIndex × Nat) →
      Option ((Nat × PackedIndex × Nat) × List (Nat × PackedIndex × Nat))
  | [] => none
  | (b, hd, sl) :: rest =>
    if b == bufId then
      some ((b, hd, sl), rest)
    else
      match removePackedWorkerInFlight bufId rest with
      | none => none
      | some (found, tail) => some (found, (b, hd, sl) :: tail)

/-- Extract a ready `VIRTIO_F_IN_ORDER` Packed completion matching `cur`. -/
def removePackedWorkerReadyAt (cur : PackedIndex) :
    List (Nat × PackedIndex × Nat) → Option ((Nat × Nat) × List (Nat × PackedIndex × Nat))
  | [] => none
  | (b, hd, sl) :: rest =>
    if hd == cur then
      some ((b, sl), rest)
    else
      match removePackedWorkerReadyAt cur rest with
      | none => none
      | some (found, tail) => some (found, (b, hd, sl) :: tail)

/-- Contiguously flush ready `VIRTIO_F_IN_ORDER` Packed completions starting from `uCur` (§2.8.8). -/
def flushPackedWorkerInOrder (sz : Nat) :
    Nat → PackedIndex → Nat → List (Nat × PackedIndex × Nat) →
      PackedIndex × Nat × List (Nat × PackedIndex × Nat)
  | 0, uCur, comm, rdy => (uCur, comm, rdy)
  | fuel + 1, uCur, comm, rdy =>
    match removePackedWorkerReadyAt uCur rdy with
    | none => (uCur, comm, rdy)
    | some ((_, sl), rdy') =>
      flushPackedWorkerInOrder sz fuel (uCur.advanceClosed sz sl) (comm + sl) rdy'

/-- Execute one pure Packed worker trace transition (§2.8.8, §2.8.12, §2.8.16). -/
@[oasis "packed.ring.processing_and_completion_order" decision]
def stepPackedWorkerTrace (sz : Nat) (inOrd : Bool) (st : PackedWorkerSimState) :
    PackedWorkerTraceStep → PackedWorkerSimState × PackedWorkerTraceOutcome
  | .pop bid sl =>
    let dupBid :=
      st.inFlight.any (fun (b, _, _) => b == bid) ||
      st.readyInOrder.any (fun (b, _, _) => b == bid)
    if st.broken then
      (st, .popBroken)
    else if sl == 0 || sl > sz || packedWorkerActiveSlots st + sl > sz || dupBid then
      ({ st with broken := true }, .popFault)
    else
      let hd := st.availCur
      let nxt := st.availCur.advanceClosed sz sl
      let st' : PackedWorkerSimState := {
        st with
        availCur    := nxt
        inFlight    := st.inFlight ++ [(bid, hd, sl)]
        poppedSlots := st.poppedSlots + sl
      }
      (st', .popped bid hd nxt)
  | .unpop =>
    if st.broken then
      (st, .unpopBroken)
    else if !st.readyInOrder.isEmpty then
      ({ st with broken := true }, .unpopFault)
    else
      match st.inFlight.reverse with
      | [] => (st, .unpopEmpty)
      | (bid, hd, sl) :: revRest =>
        let st' : PackedWorkerSimState := {
          st with
          availCur      := hd
          inFlight      := revRest.reverse
          unpoppedSlots := st.unpoppedSlots + sl
        }
        (st', .unpopped bid hd)
  | .complete bid uLen =>
    if st.broken then
      (st, .compBroken)
    else if uLen ≥ U32_MOD then
      ({ st with broken := true }, .compFault)
    else
      match removePackedWorkerInFlight bid st.inFlight with
      | none => ({ st with broken := true }, .compUnknown)
      | some ((_, hd, sl), restIf) =>
        if !inOrd then
          let u' := st.usedCur.advanceClosed sz sl
          let st' : PackedWorkerSimState := {
            st with
            usedCur        := u'
            inFlight       := restIf
            committedSlots := st.committedSlots + sl
          }
          (st', .completed u')
        else
          let rdy1 := st.readyInOrder ++ [(bid, hd, sl)]
          let (u', comm', rdy2) :=
            flushPackedWorkerInOrder sz (sz + 1) st.usedCur st.committedSlots rdy1
          let st' : PackedWorkerSimState := {
            st with
            usedCur        := u'
            inFlight       := restIf
            readyInOrder   := rdy2
            committedSlots := comm'
          }
          (st', .completed u')
  | .saveLoad =>
    (st, .migrated)
  | .notifyData raw16 =>
    let off := (raw16.extractLsb' 0 15).toNat
    let w := raw16.getLsbD 15
    if st.broken then
      (st, .notifyBroken)
    else if off >= sz then
      ({ st with broken := true }, .notifyOobReject)
    else if !packedKickPayloadReachable sz st.usedCur off w then
      ({ st with broken := true }, .notifyWrapReject)
    else
      (st, .notifyOk off w)

/-- Run a sequence of `PackedWorkerTraceStep`s and collect typed outcomes in execution order. -/
def runPackedWorkerTrace (sz : Nat) (inOrd : Bool) (st : PackedWorkerSimState) :
    List PackedWorkerTraceStep → PackedWorkerSimState × List PackedWorkerTraceOutcome
  | [] => (st, [])
  | step :: rest =>
    let (st1, out) := stepPackedWorkerTrace sz inOrd st step
    let (stF, outs) := runPackedWorkerTrace sz inOrd st1 rest
    (stF, out :: outs)

end LeanVirtio
