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
# Device-Queue Consumer Contracts (§2.7.4, §2.7.5, §2.7.6, §2.7.8, §2.8.4, §2.8.15)

Formalizes the four universal consumer invariants that hold for every VirtIO device
consuming Split (§2.7) or Packed (§2.8) Virtqueue buffers, independent of specific
Device Types protocols:
1. Write and page-discard permission plus declared `[addr, addr + len)` bounds (§2.7.5.1, §2.8.15).
2. Exact Used-ring `used.len` (and Packed used-descriptor `len`) soundness (§2.7.8.2, §2.8.4).
3. Device-level message framing independence across scatter-gather boundaries (§2.7.4.1).
4. Adversarial resilience: bounded per-request host memory allocation, total non-panicking
   worker execution, zero in-flight descriptor leaks, and 16-bit wraparound pending-work
   liveness (§2.7.5, §2.7.6.1).
-/

module

public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
import all LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
public import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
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

@[expose] public section

namespace LeanVirtio

/-! ## 1. Consumer Memory Access, Page-Discard, & Declared `[addr, addr + len)` Bounds (§2.7.5.1, §2.8.15) -/

/-- Write `vals` sequentially across physical byte addresses `addrs` using `writeByte`,
    stopping when either `addrs` or `vals` is exhausted (§2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision,
  oasis "split.used.len_and_write_bounds" decision]
def writeConsumerBytes (m : ByteMem) : List Nat → List UInt8 → ByteMem
  | a :: as, v :: vs => writeConsumerBytes (writeByte m a v) as vs
  | _, _ => m

/-- Write a device-produced response byte stream sequentially along the flattened
    device-writable ranges `flatRanges writable` (§2.7.4.1, §2.7.5.1, §2.7.8.2). -/
@[oasis "split.framing.representation_independence" decision,
  oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision,
  oasis "split.used.len_and_write_bounds" decision]
def writeConsumerStream (m : ByteMem) (writable : List GuestRange) (payload : List UInt8) : ByteMem :=
  writeConsumerBytes m (flatRanges writable) payload

/-- Zero-fill / page-discard a guest physical address range `r` (modeling page unmapping or
    anonymous zero-page remapping of `[r.addr, r.addr + r.len)`, §2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision]
def discardConsumerRange (m : ByteMem) (r : GuestRange) : ByteMem :=
  writeConsumerBytes m r.flat (List.replicate r.len 0)

/-- Elementary guest-memory or page-discard operation performed by a device consumer while
    processing an accepted descriptor chain (§2.7.5.1, §2.8.15). -/
inductive ConsumerMemOp where
  | readRange (range : GuestRange)
  | writeRange (range : GuestRange) (payload : List UInt8)
  | discardRange (range : GuestRange)
  deriving DecidableEq, Repr

/-- Declarative single-operation consumer permission and `[addr, addr + len)` bounds contract:
    - `readRange r`: every byte in `r.flat` lies within `flatRanges readable` (forbidding
      reads past declared descriptor lengths or reads from write-only descriptors).
    - `writeRange r payload`: `payload.length = r.len` and every byte in `r.flat` lies within
      `flatRanges writable` (forbidding writes to read-only descriptors or out-of-bounds writes).
    - `discardRange r`: every byte in `r.flat` lies within `flatRanges writable` (forbidding
      page unmapping / zero-discard on read-only descriptors or outside `[addr, addr + len)`). -/
@[oasis "split.desc.no_write_readable" interpretation,
  oasis "packed.desc.no_write_readable" interpretation]
def ConsumerMemOpValid (readable writable : List GuestRange) : ConsumerMemOp → Prop
  | .readRange r => ∀ a ∈ r.flat, a ∈ flatRanges readable
  | .writeRange r payload => payload.length = r.len ∧ ∀ a ∈ r.flat, a ∈ flatRanges writable
  | .discardRange r => ∀ a ∈ r.flat, a ∈ flatRanges writable

/-- Executable decision procedure for `ConsumerMemOpValid` (§2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision]
def consumerMemOpCheck (readable writable : List GuestRange) : ConsumerMemOp → Bool
  | .readRange r =>
    let rFlat := flatRanges readable
    r.flat.all (fun a => rFlat.contains a)
  | .writeRange r payload =>
    let wFlat := flatRanges writable
    decide (payload.length = r.len) && r.flat.all (fun a => wFlat.contains a)
  | .discardRange r =>
    let wFlat := flatRanges writable
    r.flat.all (fun a => wFlat.contains a)

/-- Declarative trace-level consumer memory permission and `[addr, addr + len)` bounds contract. -/
@[oasis "split.desc.no_write_readable" interpretation,
  oasis "packed.desc.no_write_readable" interpretation]
def ConsumerAccessTraceValid (readable writable : List GuestRange) (ops : List ConsumerMemOp) : Prop :=
  ∀ op ∈ ops, ConsumerMemOpValid readable writable op

/-- Executable decision procedure for `ConsumerAccessTraceValid` (§2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision]
def consumerAccessTraceCheck (readable writable : List GuestRange) (ops : List ConsumerMemOp) : Bool :=
  ops.all (consumerMemOpCheck readable writable)

/-- Operational byte-memory transition of a single `ConsumerMemOp` (§2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision]
def applyConsumerMemOp (m : ByteMem) : ConsumerMemOp → ByteMem
  | .readRange _ => m
  | .writeRange r payload => writeConsumerBytes m r.flat payload
  | .discardRange r => discardConsumerRange m r

/-- Operational byte-memory transition of a trace of `ConsumerMemOp`s (§2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision]
def applyConsumerMemTrace (m : ByteMem) (ops : List ConsumerMemOp) : ByteMem :=
  ops.foldl applyConsumerMemOp m

/-- Read the byte sequence across a single `GuestRange` `r` (§2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision]
def readConsumerBytes (m : ByteMem) (r : GuestRange) : List UInt8 :=
  r.flat.map m

/-- Execute a trace of `ConsumerMemOp`s while recording the ordered transcript of all
    `readRange` byte observations alongside the final `ByteMem` (§2.7.5.1, §2.8.15). -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "packed.desc.no_write_readable" decision]
def runConsumerMemTrace (m : ByteMem) : List ConsumerMemOp → ByteMem × List (List UInt8)
  | [] => (m, [])
  | op :: rest =>
    let m1 := applyConsumerMemOp m op
    let (mF, reads) := runConsumerMemTrace m1 rest
    match op with
    | .readRange r => (mF, readConsumerBytes m r :: reads)
    | _            => (mF, reads)

/-! ## 2. Exact `used.len` Soundness Contract (§2.7.8.2, §2.8.4) -/

/-- Declarative consumer completion contract (§2.7.8.2, §2.8.4):
    The reference consumer reports its exact response length. Split §2.7.8.2 also permits
    reporting a shorter written prefix (see `SplitPayloadWrittenPriorToIdx`). -/
@[oasis "split.used.len_and_write_bounds" definition]
structure ConsumerUsedLenSound (writable : List GuestRange)
    (payload : List UInt8) (reportedUsedLen : Nat) : Prop where
  exact_used_len  : reportedUsedLen = payload.length
  within_writable : payload.length ≤ totalRangeBytes writable
  fits_u32        : payload.length < U32_MOD

/-- Executable decision procedure for `ConsumerUsedLenSound` (§2.7.8.2, §2.8.4). -/
@[oasis "split.used.len_and_write_bounds" decision]
def consumerUsedLenCheck (writable : List GuestRange)
    (payloadLen : Nat) (reportedUsedLen : Nat) : Bool :=
  decide (reportedUsedLen = payloadLen) &&
  decide (payloadLen ≤ totalRangeBytes writable) &&
  decide (payloadLen < U32_MOD)

/-! ## 3. Device-Level Framing Independence (§2.7.4.1) -/

/-- Output of a deterministic device request handler parameterized over device state `σ`:
    - `nextState`: updated internal device state `σ`.
    - `respBytes`: logical response bytes to write sequentially into writable guest RAM.
    - `requestedAlloc`: host scratch memory bytes requested while handling this chain. -/
structure ConsumerHandlerOut (σ : Type) where
  nextState      : σ
  respBytes      : List UInt8
  requestedAlloc : Nat
  deriving DecidableEq, Repr

/-- Universal VirtIO device consumer parameterized by device state `σ` and fixed per-request
    host allocation cap `maxAllocBudget` (§2.7.4.1):
    `handle` takes ONLY the logical readable byte stream (`List UInt8`) and total writable
    byte capacity (`Nat`), never raw descriptor boundaries or segment counts. -/
structure DeviceConsumer (σ : Type) where
  maxAllocBudget : Nat
  handle         : σ → List UInt8 → Nat → ConsumerHandlerOut σ

/-- Declarative device-level framing independence (§2.7.4.1):
    A chain-level device execution `step` is framing-independent iff any two scatter-gather
    segmentations `(r1, w1)` and `(r2, w2)` framing identical readable and writable byte
    address sequences (`FramingEquiv r1 r2` and `FramingEquiv w1 w2`) yield identical results. -/
@[oasis "split.framing.representation_independence" definition]
def DeviceFramingIndependent {σ α : Type}
    (step : σ → ByteMem → List GuestRange → List GuestRange → α) : Prop :=
  ∀ (st : σ) (mem : ByteMem) (r1 r2 w1 w2 : List GuestRange),
    FramingEquiv r1 r2 →
    FramingEquiv w1 w2 →
    step st mem r1 w1 = step st mem r2 w2

/-- Outcome of executing `DeviceConsumer` over an accepted `(readable, writable)` chain with
    enforced host allocation bounds and exact `used.len` accounting. -/
inductive ConsumerExecOutcome (σ : Type) where
  | completed (nextState : σ) (mem' : ByteMem) (usedLen : Nat) (allocBytes : Nat)
  | rejectedOverBudget (preservedState : σ) (mem' : ByteMem) (usedLen : Nat) (allocBytes : Nat)

/-- Uniform projection `(nextState, mem', usedLen, allocBytes)` of `ConsumerExecOutcome`. -/
def ConsumerExecOutcome.tuple {σ : Type} : ConsumerExecOutcome σ → σ × ByteMem × Nat × Nat
  | .completed s m u a => (s, m, u, a)
  | .rejectedOverBudget s m u a => (s, m, u, a)

/-- Whether a `ConsumerExecOutcome` rejected the request at the consumer resource/bounds gate. -/
def ConsumerExecOutcome.isRejected {σ : Type} : ConsumerExecOutcome σ → Bool
  | .completed .. => false
  | .rejectedOverBudget .. => true

/-- A bounded response before any stores. A rejected request returns no payload. -/
structure ConsumerResponse (σ : Type) where
  nextState : σ
  payload : List UInt8
  allocBytes : Nat
  rejected : Bool

def prepareConsumerResponse {σ : Type}
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem)
    (readable writable : List GuestRange) : ConsumerResponse σ :=
  let readCap := totalRangeBytes readable
  let writeCap := totalRangeBytes writable
  if readCap > c.maxAllocBudget then
    ⟨st, [], 0, true⟩
  else
    let reqBytes := readByteStream mem readable
    let out := c.handle st reqBytes writeCap
    let totalAlloc := max readCap out.requestedAlloc
    if totalAlloc > c.maxAllocBudget || out.respBytes.length > writeCap ||
        out.respBytes.length ≥ U32_MOD then
      ⟨st, [], min totalAlloc c.maxAllocBudget, true⟩
    else
      ⟨out.nextState, out.respBytes, totalAlloc, false⟩

def ConsumerResponse.finish {σ : Type} (response : ConsumerResponse σ) (mem : ByteMem) :
    ConsumerExecOutcome σ :=
  if response.rejected then
    .rejectedOverBudget response.nextState mem 0 response.allocBytes
  else
    .completed response.nextState mem response.payload.length response.allocBytes

/-- Execute a `DeviceConsumer` on an accepted chain `(readable, writable)` over guest memory `mem`:
    1. Checks `totalRangeBytes readable ≤ c.maxAllocBudget` prior to materializing a host buffer,
       rejecting immediately with `allocBytes = 0` to prevent unbounded guest-triggered host allocations.
    2. Reads `reqBytes := readByteStream mem readable`, runs `c.handle st reqBytes writeCap`, and
       enforces `max readCap out.requestedAlloc ≤ c.maxAllocBudget`, `out.respBytes.length ≤ writeCap`,
       and `out.respBytes.length < U32_MOD`.
    3. On success, writes `out.respBytes` sequentially via `writeConsumerStream` and reports exact
       `usedLen := out.respBytes.length`; otherwise leaves `(st, mem)` intact and reports `usedLen = 0`
       with host allocation bounded by `c.maxAllocBudget`. -/
@[oasis "split.framing.representation_independence" decision]
def execDeviceConsumer {σ : Type}
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem)
    (readable writable : List GuestRange) : ConsumerExecOutcome σ :=
  let response := prepareConsumerResponse c st mem readable writable
  if response.rejected then response.finish mem
  else response.finish (writeConsumerStream mem writable response.payload)

/-! ## Split payload publication (§2.7.8.2) -/

/-- Stores for a single request, in execution order. -/
inductive SplitConsumerStore where
  | payload (addr : Nat) (value : UInt8)
  | used (event : SplitUsedCommitEvent)
  deriving DecidableEq, Repr

def SplitConsumerStore.apply (state : ByteMem × SplitSharedRing) (store : SplitConsumerStore) :
    ByteMem × SplitSharedRing :=
  let (mem, ring) := state
  match store with
  | .payload addr value => (writeByte mem addr value, ring)
  | .used event => (mem, applySplitUsedCommitEvent ring event)

/-- Addresses written before the first `used.idx` store, or `none` if never published. -/
def splitWritesBeforeIdx (stores : List SplitConsumerStore) : Option (List Nat) :=
  match stores with
  | [] => none
  | .used (.writeUsedIdx _) :: _ => some []
  | .used _ :: rest => splitWritesBeforeIdx rest
  | .payload addr _ :: rest => (splitWritesBeforeIdx rest).map (addr :: ·)

/-- §2.7.8.2 requires coverage of the reported prefix, not a particular order among
    payload stores. A store covers every prefix position that refers to its address.
    Extra writes are permitted. -/
@[oasis "split.used.payload_written_prior_to_idx" definition]
def SplitPayloadWrittenPriorToIdx (writable : List GuestRange) (elem : UsedElem)
    (stores : List SplitConsumerStore) : Prop :=
  match splitWritesBeforeIdx stores with
  | none => False
  | some written =>
    elem.len.toNat ≤ totalRangeBytes writable ∧
    let required := (flatRanges writable).take elem.len.toNat
    ∀ addr ∈ required, addr ∈ written

@[oasis "split.used.payload_written_prior_to_idx" decision]
def splitPayloadWrittenPriorToIdxCheck (writable : List GuestRange) (elem : UsedElem)
    (stores : List SplitConsumerStore) : Bool :=
  match splitWritesBeforeIdx stores with
  | none => false
  | some written =>
    let required := (flatRanges writable).take elem.len.toNat
    decide (elem.len.toNat ≤ totalRangeBytes writable) &&
      required.all written.contains

/-- Record each store as it is applied to guest memory or the shared ring. -/
def runSplitConsumerStores (state : ByteMem × SplitSharedRing) (stores : List SplitConsumerStore)
    (revLog : List SplitConsumerStore := []) : (ByteMem × SplitSharedRing) × List SplitConsumerStore :=
  match stores with
  | [] => (state, revLog.reverse)
  | store :: rest => runSplitConsumerStores (store.apply state) rest (store :: revLog)

structure SplitConsumerCompletion (σ : Type) where
  result : ConsumerExecOutcome σ
  ring : SplitSharedRing
  dev : SplitDevState
  outcome : SplitStepOutcome
  stores : List SplitConsumerStore

/-- Execute a single popped request. The response supplies both the data and the length.
    On failure there is no ring commit and the worker discards the tentative memory. -/
def completeSplitConsumerWithStores {σ : Type} (pol : QueuePolicy) (ram : RamLayout)
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem) (ring : SplitSharedRing)
    (dev : SplitDevState) (req : SplitInFlightReq) : SplitConsumerCompletion σ :=
  let response := prepareConsumerResponse c st mem req.readable req.writable
  let (dev', out) := stepSplitQueue pol ram dev (.completeUsed req.headIdx response.payload.length)
  let writes := if response.rejected then [] else
    List.zipWith SplitConsumerStore.payload (flatRanges req.writable) response.payload
  let commits := match out with
    | .completed elem _ =>
      let slot := if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size
      emitSplitUsedCommit slot elem dev'.nextUsed
    | _ => []
  let ((mem', ring'), stores) :=
    runSplitConsumerStores (mem, ring) (writes ++ commits.map SplitConsumerStore.used)
  ⟨response.finish mem', ring', dev', out, stores⟩

/-- Execute the payload and ring stores together, including zero-length completions on rejection. -/
def completeSplitConsumer {σ : Type} (pol : QueuePolicy) (ram : RamLayout)
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem) (ring : SplitSharedRing)
    (dev : SplitDevState) (req : SplitInFlightReq) :
    ConsumerExecOutcome σ × SplitSharedRing × SplitDevState × SplitStepOutcome :=
  let turn := completeSplitConsumerWithStores pol ram c st mem ring dev req
  (turn.result, turn.ring, turn.dev, turn.outcome)

/-! ## 4. Adversarial Resilience: Bounded Resources, Zero Leaks, & 16-Bit Wrap Liveness (§2.7.5, §2.7.6.1, §2.8.15) -/

/-- Wrapping 16-bit pending-work check (`availIdx != nextAvail`, §2.7.6.1):
    detects pending available buffers across all 16-bit wraparound boundaries (`65535 → 0`),
    avoiding the deadlock of non-wrapping `nextAvail < availIdx` comparisons. -/
@[oasis "split.avail.monotonic_idx" decision]
def splitHasPendingAvail (availIdx nextAvail : BitVec 16) : Bool :=
  availIdx != nextAvail

/-- Declarative specification for `splitHasPendingAvail`: non-zero 16-bit modular delta (§2.7.6.1). -/
@[oasis "split.avail.monotonic_idx" definition]
def SplitHasPendingAvailSpec (availIdx nextAvail : BitVec 16) : Prop :=
  (availIdx - nextAvail).toNat > 0

/-- Complete state of a Split Virtqueue consumer worker coupling shared ring state, device queue
    state, guest byte memory, device state `σ`, and per-step host allocation. -/
structure SplitConsumerWorkerState (σ : Type) where
  ring          : SplitSharedRing
  dev           : SplitDevState
  mem           : ByteMem
  devModelState : σ
  lastAlloc     : Nat := 0

/-- Observable outcome of a single Split consumer worker turn. -/
inductive SplitConsumerStepOutcome where
  | idle
  | haltedNeedsReset
  | faultLatched (reason : QueueFaultReason)
  | requestCompleted (elem : UsedElem) (rejectedByConsumer : Bool) (notified : Bool) (allocBytes : Nat)
  deriving DecidableEq, Repr

/-- Declarative safety invariant preserved on every Split consumer worker turn under arbitrary
    adversarial guest ring inputs: per-request host memory allocation never exceeds
    `maxAllocBudget` and no popped descriptor chain is leaked in `dev.inFlight` (`dev.inFlight = []`). -/
@[oasis "split.used.len_and_write_bounds" definition]
structure SplitConsumerWorkerSafe {σ : Type}
    (maxAllocBudget : Nat) (w : SplitConsumerWorkerState σ) : Prop where
  alloc_bounded     : w.lastAlloc ≤ maxAllocBudget
  no_inflight_leaks : w.dev.inFlight = []

/-- Execute one total, non-panicking Split Virtqueue consumer worker turn:
    - Pops at most one request via `stepSplitDevice pol ram w.ring w.dev .popAvail`.
    - On empty queue, halted queue, or malformed chain/ring fault, sets `lastAlloc = 0` and
      returns a classified `SplitConsumerStepOutcome` without terminating the worker.
    - On `.popped req`, executes `completeSplitConsumer` (including a zero-length completion
      on rejection), then checks `.checkUsedNotify`. -/
@[oasis "split.used.len_and_write_bounds" decision]
def stepSplitConsumerWorker {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : SplitConsumerWorkerState σ) : SplitConsumerWorkerState σ × SplitConsumerStepOutcome :=
  if w.dev.needsReset then
    ({ w with lastAlloc := 0 }, .haltedNeedsReset)
  else if !splitHasPendingAvail w.ring.availIdx w.dev.nextAvail then
    ({ w with lastAlloc := 0 }, .idle)
  else
    let (ring1, dev1, popOut) := stepSplitDevice pol ram w.ring w.dev .popAvail
    match popOut with
    | .haltedNeedsReset =>
      ({ w with ring := ring1, dev := dev1, lastAlloc := 0 }, .haltedNeedsReset)
    | .spuriousKick =>
      ({ w with ring := ring1, dev := dev1, lastAlloc := 0 }, .idle)
    | .faultTriggered reason =>
      ({ w with ring := ring1, dev := dev1, lastAlloc := 0 }, .faultLatched reason)
    | .popped req =>
      let (execOut, ring2, dev2, compOut) :=
        completeSplitConsumer pol ram c w.devModelState w.mem ring1 dev1 req
      let (st', mem', _, allocBytes) := execOut.tuple
      let rejected := execOut.isRejected
      match compOut with
      | .completed elem _ =>
        let (ring3, dev3, notifOut) := stepSplitDevice pol ram ring2 dev2 .checkUsedNotify
        match notifOut with
        | .notified sent =>
          ({ ring          := ring3
             dev           := dev3
             mem           := mem'
             devModelState := st'
             lastAlloc     := allocBytes },
           .requestCompleted elem rejected sent allocBytes)
        | .faultTriggered reason =>
          ({ ring          := ring3
             dev           := dev3
             mem           := mem'
             devModelState := st'
             lastAlloc     := allocBytes },
           .faultLatched reason)
        | _ =>
          ({ ring          := ring3
             dev           := dev3
             mem           := mem'
             devModelState := st'
             lastAlloc     := allocBytes },
           .requestCompleted elem rejected false allocBytes)
      | .faultTriggered reason =>
        ({ ring          := ring2
           dev           := dev2
           mem           := w.mem
           devModelState := w.devModelState
           lastAlloc     := allocBytes },
         .faultLatched reason)
      | _ =>
        ({ ring          := ring2
           dev           := dev2
           mem           := w.mem
           devModelState := w.devModelState
           lastAlloc     := allocBytes },
         .idle)
    | _ =>
      ({ w with ring := ring1, dev := dev1, lastAlloc := 0 }, .idle)

/-- Run a sequence of Split consumer worker turns interleaved with arbitrary adversarial guest
    mutations `adv : SplitSharedRing → SplitSharedRing` of shared ring memory. -/
def runSplitConsumerAdversarialSchedule {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : SplitConsumerWorkerState σ) :
    List (SplitSharedRing → SplitSharedRing) →
      SplitConsumerWorkerState σ × List SplitConsumerStepOutcome
  | [] => (w, [])
  | adv :: rest =>
    let wAdv := { w with ring := adv w.ring }
    let (w1, out) := stepSplitConsumerWorker pol ram c wAdv
    let (wFinal, outs) := runSplitConsumerAdversarialSchedule pol ram c w1 rest
    (wFinal, out :: outs)

/-- Complete state of a Packed Virtqueue consumer worker (§2.8). -/
structure PackedConsumerWorkerState (σ : Type) where
  ring          : PackedSharedRing
  dev           : PackedDevState
  mem           : ByteMem
  devModelState : σ
  lastAlloc     : Nat := 0

/-- Observable outcome of a single Packed consumer worker turn (§2.8). -/
inductive PackedConsumerStepOutcome where
  | idle
  | haltedNeedsReset
  | faultLatched (reason : QueueFaultReason)
  | requestCompleted (bufferId : Nat) (usedLen : Nat) (rejectedByConsumer : Bool) (notified : Bool) (allocBytes : Nat)
  deriving DecidableEq, Repr

/-- Declarative safety invariant preserved on every Packed consumer worker turn (§2.8). -/
@[oasis "packed.ring.processing_and_completion_order" definition]
structure PackedConsumerWorkerSafe {σ : Type}
    (maxAllocBudget : Nat) (w : PackedConsumerWorkerState σ) : Prop where
  alloc_bounded     : w.lastAlloc ≤ maxAllocBudget
  no_inflight_leaks : w.dev.inFlight = []

/-- Execute one total, non-panicking Packed Virtqueue consumer worker turn (§2.8.4, §2.8.12, §2.8.15). -/
@[oasis "packed.ring.processing_and_completion_order" decision]
def stepPackedConsumerWorker {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : PackedConsumerWorkerState σ) : PackedConsumerWorkerState σ × PackedConsumerStepOutcome :=
  let (ring1, dev1, popOut) := stepPackedDevice pol ram w.ring w.dev .popAvail
  match popOut with
  | .haltedNeedsReset =>
    ({ w with ring := ring1, dev := dev1, lastAlloc := 0 }, .haltedNeedsReset)
  | .spuriousKick =>
    ({ w with ring := ring1, dev := dev1, lastAlloc := 0 }, .idle)
  | .faultTriggered reason =>
    ({ w with ring := ring1, dev := dev1, lastAlloc := 0 }, .faultLatched reason)
  | .popped req =>
    let execOut := execDeviceConsumer c w.devModelState w.mem req.readable req.writable
    let (st', mem', usedLen, allocBytes) := execOut.tuple
    let rejected := execOut.isRejected
    let (ring2, dev2, compOut) :=
      stepPackedDevice pol ram ring1 dev1 (.completeUsed req.bufferId usedLen)
    match compOut with
    | .completed bid written _ =>
      let (ring3, dev3, notifOut) := stepPackedDevice pol ram ring2 dev2 .checkUsedNotify
      match notifOut with
      | .notified sent =>
        ({ ring          := ring3
           dev           := dev3
           mem           := mem'
           devModelState := st'
           lastAlloc     := allocBytes },
         .requestCompleted bid written rejected sent allocBytes)
      | .faultTriggered reason =>
        ({ ring          := ring3
           dev           := dev3
           mem           := mem'
           devModelState := st'
           lastAlloc     := allocBytes },
         .faultLatched reason)
      | _ =>
        ({ ring          := ring3
           dev           := dev3
           mem           := mem'
           devModelState := st'
           lastAlloc     := allocBytes },
         .requestCompleted bid written rejected false allocBytes)
    | .faultTriggered reason =>
      ({ ring          := ring2
         dev           := dev2
         mem           := w.mem
         devModelState := w.devModelState
         lastAlloc     := allocBytes },
       .faultLatched reason)
    | _ =>
      ({ ring          := ring2
         dev           := dev2
         mem           := w.mem
         devModelState := w.devModelState
         lastAlloc     := allocBytes },
       .idle)
  | _ =>
    ({ w with ring := ring1, dev := dev1, lastAlloc := 0 }, .idle)

/-- Run a sequence of Packed consumer worker turns interleaved with arbitrary adversarial guest
    mutations `adv : PackedSharedRing → PackedSharedRing` of shared ring memory (§2.8). -/
def runPackedConsumerAdversarialSchedule {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : PackedConsumerWorkerState σ) :
    List (PackedSharedRing → PackedSharedRing) →
      PackedConsumerWorkerState σ × List PackedConsumerStepOutcome
  | [] => (w, [])
  | adv :: rest =>
    let wAdv := { w with ring := adv w.ring }
    let (w1, out) := stepPackedConsumerWorker pol ram c wAdv
    let (wFinal, outs) := runPackedConsumerAdversarialSchedule pol ram c w1 rest
    (wFinal, out :: outs)

/-- Canonical deterministic request-response byte transformation used by the executable
    differential consumer oracle (`resp[i] = req[i % req.length] ^^^ 0x3C ^^^ i` when `req` is
    non-empty, or `0x7E ^^^ i` when `req` is empty). -/
def canonicalConsumerTransform (reqBytes : List UInt8) (respLen : Nat) : List UInt8 :=
  (List.range respLen).map fun i =>
    let base : UInt8 :=
      match h : reqBytes.length with
      | 0 => 0x7E
      | n + 1 => reqBytes[i % (n + 1)]'(by rw [h]; exact Nat.mod_lt _ (Nat.succ_pos n))
    base ^^^ (0x3C : UInt8) ^^^ UInt8.ofNat i

/-- Canonical deterministic `DeviceConsumer Unit` parameterized by `(readReqLen, writeRespLen, maxAllocBudget)`
    for cross-implementation consumer conformance testing. -/
def mkCanonicalEchoConsumer (readReqLen writeRespLen maxAllocBudget : Nat) : DeviceConsumer Unit :=
  { maxAllocBudget := maxAllocBudget
    handle := fun () reqStream writableCap =>
      let slice := reqStream.take readReqLen
      let targetWrite := min writeRespLen writableCap
      { nextState      := ()
        respBytes      := canonicalConsumerTransform slice targetWrite
        requestedAlloc := max readReqLen writeRespLen } }

end LeanVirtio
