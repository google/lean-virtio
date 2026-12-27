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
# Device Configuration Space & Generation Counter (§2.5, §2.3, §3.2.1)

Minimal specification of device-specific configuration space accesses,
generation-counter atomicity (`config_generation` / `ConfigGeneration`),
and configuration-change notification signaling.
-/

module

public import LeanVirtio.Spec.Features
public import LeanVirtio.Spec.Lifecycle.Status
public import LeanVirtio.Spec.Lifecycle.StateMachine
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Transport

/-- Width of the transport's generation register (§4.1.4.3, §4.2.2). -/
def TransportKind.generationWidth (kind : TransportKind) : Nat :=
  match kind with
  | .pci => 8
  | .mmio => 32

/-- Device configuration access state (§2.5), shared by PCI and MMIO.
    This is not a representation of `virtio_pci_common_cfg`. -/
structure ConfigSpaceState (kind : TransportKind) where
  /-- Device-specific configuration space (§4.1.4.6, §4.2.2). -/
  deviceConfig : List UInt8 := []
  /-- PCI `config_generation` or MMIO `ConfigGeneration`. -/
  configGeneration : BitVec kind.generationWidth := 0
  /-- Internal flag suggested by §4.1.4.3.1, cleared on the next successful data read. -/
  dirty : Bool := false
  deriving DecidableEq, Repr, Inhabited

variable {kind : TransportKind}

namespace ConfigSpaceState

/-- Initialize a zero-filled configuration space of `size` bytes. -/
def init (size : Nat) : ConfigSpaceState kind :=
  { deviceConfig := List.replicate size 0 }

/-- Reading the generation register does not acknowledge a configuration change. -/
def exposedGeneration (cs : ConfigSpaceState kind) : Nat :=
  cs.configGeneration.toNat

/-- Coalesce device updates between successful data reads (§4.1.4.3.1, §4.2.2.1). -/
def afterRead (cs : ConfigSpaceState kind) : ConfigSpaceState kind :=
  { cs with configGeneration := if cs.dirty then cs.configGeneration + 1 else cs.configGeneration, dirty := false }

/-- Check width (1, 2, or 4 bytes), natural alignment, and bounds (§4.1.3.1, §4.2.2.2). -/
def accessValid (cs : ConfigSpaceState kind) (offset width : Nat) : Bool :=
  (width == 1 || width == 2 || width == 4) &&
  (offset % width == 0) &&
  decide (offset + width ≤ cs.deviceConfig.length)

/-- Independent declarative specification matching `ConfigSpaceState.accessValid` (§4.1.3.1, §4.2.2.2). -/
structure AccessValidProp (cs : ConfigSpaceState kind) (offset width : Nat) : Prop where
  width_ok  : width = 1 ∨ width = 2 ∨ width = 4
  aligned   : offset % width = 0
  in_bounds : offset + width ≤ cs.deviceConfig.length

/-- Decode bytes without side effects. A successful driver data read also applies `afterRead`. -/
def readLE? (cs : ConfigSpaceState kind) (offset width : Nat) : Option Nat :=
  if !cs.accessValid offset width then
    none
  else
    match width with
    | 1 =>
      (cs.deviceConfig[offset]?).map UInt8.toNat
    | 2 => do
      let b0 ← cs.deviceConfig[offset]?
      let b1 ← cs.deviceConfig[offset + 1]?
      return (decodeLE16 b0 b1).toNat
    | 4 => do
      let b0 ← cs.deviceConfig[offset]?
      let b1 ← cs.deviceConfig[offset + 1]?
      let b2 ← cs.deviceConfig[offset + 2]?
      let b3 ← cs.deviceConfig[offset + 3]?
      return (decodeLE32 b0 b1 b2 b3).toNat
    | _ => none -- §4.1.3.1, §4.2.2.2: widths other than 1, 2, or 4 are invalid

/-- Helper: replace `vals.length` bytes starting at `offset` in `bs`. -/
def writeBytesAt (bs : List UInt8) (offset : Nat) (vals : List UInt8) : List UInt8 :=
  bs.take offset ++ vals ++ bs.drop (offset + vals.length)

/-- Driver write of a 1-, 2-, or 4-byte little-endian value at `offset` (§2.5, §3.1.1 step 7). -/
def writeLE? (cs : ConfigSpaceState kind) (offset width val : Nat) : Option (ConfigSpaceState kind) :=
  if !cs.accessValid offset width then
    none
  else
    let encoded : Option (List UInt8) :=
      match width with
      | 1 => some [UInt8.ofNat (val % 256)]
      | 2 => some (encodeLE16 (BitVec.ofNat 16 val))
      | 4 => some (encodeLE32 (BitVec.ofNat 32 val))
      | _ => none -- §4.1.3.1, §4.2.2.2: widths other than 1, 2, or 4 are invalid
    match encoded with
    | none => none
    | some enc => some { cs with deviceConfig := writeBytesAt cs.deviceConfig offset enc }

/-- Stage a device update without advancing the generation until the driver reads data. -/
def deviceUpdate? (cs : ConfigSpaceState kind) (offset : Nat) (newBytes : List UInt8) :
    Option (ConfigSpaceState kind) :=
  if offset + newBytes.length ≤ cs.deviceConfig.length then
    some { cs with deviceConfig := writeBytesAt cs.deviceConfig offset newBytes, dirty := true }
  else
    none

end ConfigSpaceState

/-! ## §2.5.1 `config_generation` Multi-Read Snapshot Consistency & Retry Loop -/

/-- §2.5.1, §4.2.2: Executable `before == after` `config_generation` snapshot check. -/
def configSnapshotConsistentCheck (genBefore genAfter : Nat) : Bool :=
  genBefore == genAfter

/-- §2.5.1, §4.2.2: Declarative `before = after` `config_generation` snapshot predicate. -/
def ConfigSnapshotConsistent (genBefore genAfter : Nat) : Prop :=
  genBefore = genAfter

/-- Execute a sequence of individual `(offset, width)` little-endian reads starting at step `t`
    against a trace of observed states, including the effect of each data read (§2.5.1). -/
def readConfigSeqAt
    (trace : StepIdx → ConfigSpaceState kind)
    (t : StepIdx) : List (Nat × Nat) → Option (List Nat)
  | [] => some []
  | (off, w) :: rest =>
    match (trace t).readLE? off w with
    | none => none -- §2.5.1: individual field read out-of-bounds or misaligned
    | some v =>
      match readConfigSeqAt trace (t + 1) rest with
      | none => none -- §2.5.1: subsequent field read failed
      | some vs => some (v :: vs)

/-- §2.5.1 (`do { before = get_config_generation(); read ...; after = get_config_generation(); } while (after != before)`):
    Fuel-bounded multi-read snapshot retry loop over a step-indexed configuration trace `trace`.
    On each attempt starting at step `t0`:
    1. Reads `genBefore` at `t0`.
    2. Reads `reqs` (`(offset, width)`) sequentially at steps `t0 + 1 .. t0 + reqs.length`.
    3. Reads `genAfter` at `tAfter := t0 + 1 + reqs.length`.
    4. Accepts `(vals, t0, tAfter)` iff `configSnapshotConsistentCheck genBefore genAfter == true`;
       otherwise retries at `tAfter + 1` with `fuel - 1`. -/
def readConfigSnapshotLoop
    (kind : TransportKind)
    (trace : StepIdx → ConfigSpaceState kind)
    (reqs : List (Nat × Nat)) :
    Nat → StepIdx → Option (List Nat × StepIdx × StepIdx)
  | 0,         _tExhausted => none -- §2.5.1: retry fuel exhausted
  | fuel' + 1, t0 =>
    let genBefore := (trace t0).exposedGeneration
    let tAfter := t0 + 1 + reqs.length
    match readConfigSeqAt trace (t0 + 1) reqs with
    | none => none
    | some vals =>
      let genAfter := (trace tAfter).exposedGeneration
      if configSnapshotConsistentCheck genBefore genAfter then
        some (vals, t0, tAfter)
      else
        readConfigSnapshotLoop kind trace reqs fuel' (tAfter + 1)

/-- Convenience wrapper reading a 64-bit little-endian configuration field at `offset` via two
    32-bit (`lo`, `hi`) accesses inside `readConfigSnapshotLoop` (§2.5.1, §4.1.3.1, §4.2.2.2). -/
def readConfigU64Snapshot
    (kind : TransportKind)
    (trace : StepIdx → ConfigSpaceState kind)
    (offset : Nat)
    (fuel : Nat)
    (t0 : StepIdx) : Option (Nat × StepIdx × StepIdx) :=
  match readConfigSnapshotLoop kind trace [(offset, 4), (offset + 4, 4)] fuel t0 with
  | some ([lo, hi], tStart, tEnd) => some ((lo % U32_MOD) + (hi % U32_MOD) * U32_MOD, tStart, tEnd)
  | _nonPair                      => none -- §2.5.1: failed or non-pair length mismatch


/-! ## Observable Configuration-Generation Predicates & Reader Conformance (§2.5.1, §4.1.4.3.1, §4.2.2.1) -/

/-- `ticks` counts dirty data reads, not writes. It is a proof index, not device state.
    The trace tracks observed versions, excluding pending writes not yet read. -/
structure MonotonicConfigTrace (trace : StepIdx → ConfigSpaceState kind)
    (ticks : StepIdx → Nat) : Prop where
  register : ∀ t, (trace t).configGeneration = BitVec.ofNat kind.generationWidth (ticks t)
  gen_mono : ∀ t1 t2, t1 ≤ t2 → ticks t1 ≤ ticks t2
  change_increments_gen : ∀ t1 t2, t1 ≤ t2 →
    (trace t1).deviceConfig ≠ (trace t2).deviceConfig → ticks t1 < ticks t2

namespace ConfigReader

/-- One observable operation performed by a configuration-space reader (§2.5.1). -/
inductive ConfigReadOp where
  | readGen (step : StepIdx) (val : Nat)
  | readData (step : StepIdx) (offset width val : Nat)
  deriving DecidableEq, Repr

/-- Observable execution trace (`1`) and decision (`2`) of a configuration-space reader (§2.5.1). -/
abbrev ConfigReadRun :=
  List ConfigReadOp × Option (List Nat × StepIdx × StepIdx)

/-- Sequential interaction program for a configuration-space reader (§2.5.1).
    Each step receives only the single response at the current step `t`, so a reader cannot peek
    at future steps, skip steps, omit reads from a self-reported log, or forge interval bounds. -/
inductive ConfigReaderProg where
  | done (result : Option (List Nat))
  | readGen (next : (generation : Nat) → ConfigReaderProg)
  | readData (offset width : Nat) (next : (value : Option Nat) → ConfigReaderProg)
  | retry (next : ConfigReaderProg)

/-- Sequential configuration reader parameterized only by requested fields and retry fuel. -/
abbrev Reader := (reqs : List (Nat × Nat)) → (fuel : Nat) → ConfigReaderProg

/-- Execute a `ConfigReaderProg` sequentially against `trace`, logging every observed read at
    consecutive step indices and recording the runner-controlled `[tStart, tEnd]` interval of the
    current attempt (reset by `.retry`). -/
def runReader (trace : StepIdx → ConfigSpaceState kind) (tStart t : StepIdx) :
    ConfigReaderProg → ConfigReadRun
  | .done none => ([], none)
  | .done (some vals) =>
    let tEnd := if t > tStart then t - 1 else tStart
    ([], some (vals, tStart, tEnd))
  | .readGen next =>
    let g := (trace t).exposedGeneration
    let (ops, res) := runReader trace tStart (t + 1) (next g)
    (.readGen t g :: ops, res)
  | .readData off w next =>
    let v? := (trace t).readLE? off w
    let (ops, res) := runReader trace tStart (t + 1) (next v?)
    match v? with
    | some v => (.readData t off w v :: ops, res)
    | none => (ops, res)
  | .retry next =>
    runReader trace t t next

/-- Read `reqs` sequentially, passing `none` immediately on failure or `some vals` on success. -/
def readConfigSeqProg :
    List (Nat × Nat) → List Nat → (Option (List Nat) → ConfigReaderProg) → ConfigReaderProg
  | [], acc, k => k (some acc.reverse)
  | (off, w) :: rest, acc, k =>
    .readData off w fun
      | none => k none
      | some v => readConfigSeqProg rest (v :: acc) k

/-- §2.5.1 generation-bracketed retry reader expressed as a sequential `ConfigReaderProg`. -/
def readConfigSnapshotLoopRun : Reader
  | _, 0 => .done none -- §2.5.1: retry fuel exhausted
  | reqs, fuel' + 1 =>
    .readGen fun genBefore =>
      readConfigSeqProg reqs [] fun
        | none => .done none
        | some vals =>
          .readGen fun genAfter =>
            if genBefore == genAfter then
              .done (some vals)
            else
              .retry (readConfigSnapshotLoopRun reqs fuel')

/-- Filter `readData` operations in `ops` whose step lies within `[tStart, tEnd]`. -/
def dataOpsIn (ops : List ConfigReadOp) (tStart tEnd : StepIdx) : List (Nat × Nat × Nat) :=
  ops.filterMap fun
    | .readData t off w v => if tStart ≤ t && t ≤ tEnd then some (off, w, v) else none
    | .readGen _ _ => none -- §2.5.1: generation reads carry no data payload

/-- Pair each `(offset, width)` request with its returned value. -/
def expectedDataOps (reqs : List (Nat × Nat)) (vals : List Nat) : List (Nat × Nat × Nat) :=
  (reqs.zip vals).map fun ((off, w), v) => (off, w, v)

/-- Sequential `readData` ops starting at step `t` match `reqs` and yield `vals`. -/
def dataOpsMatchAt (t : StepIdx) :
    List (Nat × Nat) → List ConfigReadOp → List Nat → Prop
  | [], [], [] => True
  | (off, w) :: reqs, .readData t' off' w' v :: ops, v' :: vals =>
    t' = t ∧ off' = off ∧ w' = w ∧ v' = v ∧ dataOpsMatchAt (t + 1) reqs ops vals
  | _, _, _ => False -- §2.5.1: mismatched request/op/value sequence

/-- Observable §2.5.1 bracket-and-retry attempts: each attempt reads generation, then `reqs`
    sequentially, then generation; mismatched attempts are discarded (and retried if continuing),
    and a result is accepted only when the closing generation matches the opening generation. -/
inductive BracketAttempts
    (trace : StepIdx → ConfigSpaceState kind)
    (reqs : List (Nat × Nat)) :
    StepIdx → List ConfigReadOp → Option (List Nat × StepIdx × StepIdx) → Prop where
  | empty (t0 : StepIdx) :
    BracketAttempts trace reqs t0 [] none
  | readError (t0 : StepIdx) (gBefore : Nat) (goodPrefix : List (Nat × Nat))
    (badOff badW : Nat) (restReqs : List (Nat × Nat))
    (dataOps : List ConfigReadOp) (vals : List Nat)
    (hSplit : reqs = goodPrefix ++ (badOff, badW) :: restReqs)
    (hData : dataOpsMatchAt (t0 + 1) goodPrefix dataOps vals)
    (hNone : (trace (t0 + 1 + goodPrefix.length)).readLE? badOff badW = none) :
    BracketAttempts trace reqs t0 (.readGen t0 gBefore :: dataOps) none
  | accept (t0 : StepIdx) (gBefore gAfter : Nat)
    (dataOps : List ConfigReadOp) (vals : List Nat)
    (hData : dataOpsMatchAt (t0 + 1) reqs dataOps vals)
    (hMatch : ConfigSnapshotConsistent gBefore gAfter) :
    BracketAttempts trace reqs t0
      (.readGen t0 gBefore :: dataOps ++ [.readGen (t0 + 1 + reqs.length) gAfter])
      (some (vals, t0, t0 + 1 + reqs.length))
  | retry (t0 : StepIdx) (gBefore gAfter : Nat)
    (dataOps : List ConfigReadOp) (vals : List Nat)
    (rest : List ConfigReadOp) (res : Option (List Nat × StepIdx × StepIdx))
    (hData : dataOpsMatchAt (t0 + 1) reqs dataOps vals)
    (hMismatch : ¬ ConfigSnapshotConsistent gBefore gAfter)
    (hRest : BracketAttempts trace reqs (t0 + 1 + reqs.length + 1) rest res) :
    BracketAttempts trace reqs t0
      (.readGen t0 gBefore :: dataOps ++ .readGen (t0 + 1 + reqs.length) gAfter :: rest)
      res

/-- Machine-level mandatory conformance for a sequential configuration reader (§2.5.1 MUST NOT
    assume atomicity of >32-bit or multi-field reads) across all admissible monotonic histories:
    every accepted result is backed by observed reads inside the runner-tracked `[tStart, tEnd]`
    and matches some snapshot `tSnap ∈ [tStart, tEnd]` whenever `ticks tEnd - ticks tStart < 2^width`.
    This states bounded snapshot safety only; it imposes no read-count cap and gives no general
    anti-wrap guarantee across `≥ 2^width` ticks. -/
def MustConformance (kind : TransportKind) (reader : Reader) : Prop :=
  ∀ (trace : StepIdx → ConfigSpaceState kind) (ticks : StepIdx → Nat)
    (reqs : List (Nat × Nat)) (fuel : Nat) (t0 : StepIdx),
    MonotonicConfigTrace trace ticks →
    let run := runReader trace t0 t0 (reader reqs fuel)
    ∀ vals tStart tEnd,
      run.2 = some (vals, tStart, tEnd) →
      vals.length = reqs.length ∧
      List.Sublist (expectedDataOps reqs vals) (dataOpsIn run.1 tStart tEnd) ∧
      (ticks tEnd - ticks tStart < 2 ^ kind.generationWidth →
        ∃ tSnap, tStart ≤ tSnap ∧ tSnap ≤ tEnd ∧
          readConfigSeqAt (fun _ => trace tSnap) 0 reqs = some vals)

/-- Machine-level recommended behavior for a sequential configuration reader (§2.5.1 SHOULD bracket
    reads with generation checks, discard mismatches, and retry if continuing) over all histories. -/
def ShouldConformance (kind : TransportKind) (reader : Reader) : Prop :=
  ∀ (trace : StepIdx → ConfigSpaceState kind)
    (reqs : List (Nat × Nat)) (fuel : Nat) (t0 : StepIdx),
    let run := runReader trace t0 t0 (reader reqs fuel)
    BracketAttempts trace reqs t0 run.1 run.2

/-- Strict conformance for a configuration reader combines mandatory safety and the §2.5.1
    recommended bracket-and-retry protocol. -/
def StrictConformance (kind : TransportKind) (reader : Reader) : Prop :=
  MustConformance kind reader ∧ ShouldConformance kind reader

end ConfigReader


/-! ## OASIS Traceability Bindings -/

attribute [oasis "config.generation.atomic_snapshot_retry" definition] ConfigReader.MustConformance
attribute [oasis "config.generation.bracket_and_retry" definition] ConfigSnapshotConsistent
attribute [oasis "config.generation.bracket_and_retry" decision] configSnapshotConsistentCheck
attribute [oasis "config.generation.bracket_and_retry" decision] readConfigSnapshotLoop
attribute [oasis "config.generation.bracket_and_retry" decision] readConfigU64Snapshot
attribute [oasis "config.generation.bracket_and_retry" definition] ConfigReader.ShouldConformance
attribute [oasis "config.generation.bracket_and_retry" definition] ConfigReader.BracketAttempts
attribute [oasis "config.generation.bracket_and_retry" decision] ConfigReader.readConfigSnapshotLoopRun
attribute [oasis "config.generation.device_bump_on_change" definition] ConfigSpaceState.deviceUpdate?
attribute [oasis "config.generation.device_bump_on_change" definition] ConfigSpaceState.afterRead
attribute [oasis "config.generation.device_bump_on_change" definition] ConfigSpaceState.exposedGeneration
attribute [oasis "config.access.width_alignment_and_bounds" definition] ConfigSpaceState.AccessValidProp
attribute [oasis "config.access.width_alignment_and_bounds" decision] ConfigSpaceState.accessValid
attribute [oasis "config.access.width_alignment_and_bounds" decision] ConfigSpaceState.readLE?
attribute [oasis "config.access.width_alignment_and_bounds" decision] ConfigSpaceState.writeLE?

end LeanVirtio.Transport
