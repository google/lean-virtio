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

/-- Modulus for PCI 8-bit `config_generation` (§4.1.4.3). -/
def PCI_CONFIG_GEN_MOD : Nat := 256
/-- Modulus for MMIO 32-bit `ConfigGeneration` (§4.2.2). -/
def MMIO_CONFIG_GEN_MOD : Nat := U32_MOD

/-- Device-specific configuration space state (§2.5). -/
structure ConfigSpaceState where
  /-- Current little-endian byte contents of the device configuration space. -/
  bytes      : List UInt8 := []
  /-- Monotonic update counter (exposed mod 256 on PCI, mod `2^32` on MMIO). -/
  generation : Nat := 0
  deriving DecidableEq, Repr, Inhabited

namespace ConfigSpaceState

/-- Initialize a zero-filled configuration space of `size` bytes at generation `0`. -/
def init (size : Nat) : ConfigSpaceState :=
  { bytes := List.replicate size 0, generation := 0 }

/-- Exposed transport-width generation value (`u8` for PCI, `u32` for MMIO). -/
def exposedGeneration (kind : TransportKind) (cs : ConfigSpaceState) : Nat :=
  match kind with
  | .pci  => cs.generation % PCI_CONFIG_GEN_MOD
  | .mmio => cs.generation % MMIO_CONFIG_GEN_MOD

/-- Check width (1, 2, or 4 bytes), natural alignment, and bounds (§4.1.3.1, §4.2.2.2). -/
def accessValid (cs : ConfigSpaceState) (offset width : Nat) : Bool :=
  (width == 1 || width == 2 || width == 4) &&
  (offset % width == 0) &&
  decide (offset + width ≤ cs.bytes.length)

/-- Independent declarative specification matching `ConfigSpaceState.accessValid` (§4.1.3.1, §4.2.2.2). -/
structure AccessValidProp (cs : ConfigSpaceState) (offset width : Nat) : Prop where
  width_ok  : width = 1 ∨ width = 2 ∨ width = 4
  aligned   : offset % width = 0
  in_bounds : offset + width ≤ cs.bytes.length

/-- Read a 1-, 2-, or 4-byte little-endian value from `cs` at `offset`. -/
def readLE? (cs : ConfigSpaceState) (offset width : Nat) : Option Nat :=
  if !cs.accessValid offset width then
    none
  else
    match width with
    | 1 =>
      (cs.bytes[offset]?).map UInt8.toNat
    | 2 => do
      let b0 ← cs.bytes[offset]?
      let b1 ← cs.bytes[offset + 1]?
      return decodeU16LE b0 b1
    | 4 => do
      let b0 ← cs.bytes[offset]?
      let b1 ← cs.bytes[offset + 1]?
      let b2 ← cs.bytes[offset + 2]?
      let b3 ← cs.bytes[offset + 3]?
      return decodeU32LE b0 b1 b2 b3
    | _ => none -- §4.1.3.1, §4.2.2.2: widths other than 1, 2, or 4 are invalid

/-- Helper: replace `vals.length` bytes starting at `offset` in `bs`. -/
def writeBytesAt (bs : List UInt8) (offset : Nat) (vals : List UInt8) : List UInt8 :=
  bs.take offset ++ vals ++ bs.drop (offset + vals.length)

/-- Driver write of a 1-, 2-, or 4-byte little-endian value at `offset` (§2.5, §3.1.1 step 7). -/
def writeLE? (cs : ConfigSpaceState) (offset width val : Nat) : Option ConfigSpaceState :=
  if !cs.accessValid offset width then
    none
  else
    let encoded : Option (List UInt8) :=
      match width with
      | 1 => some [UInt8.ofNat (val % 256)]
      | 2 => some (encodeU16LE val)
      | 4 => some (encodeU32LE val)
      | _ => none -- §4.1.3.1, §4.2.2.2: widths other than 1, 2, or 4 are invalid
    match encoded with
    | none => none
    | some enc => some { cs with bytes := writeBytesAt cs.bytes offset enc }

/-- Device-initiated configuration update: replaces bytes at `offset` and increments
    `generation` so concurrent multi-word driver reads detect the change (§2.5.1, §3.2.1). -/
def deviceUpdate? (cs : ConfigSpaceState) (offset : Nat) (newBytes : List UInt8) :
    Option ConfigSpaceState :=
  if offset + newBytes.length ≤ cs.bytes.length then
    some {
      bytes := writeBytesAt cs.bytes offset newBytes
      generation := cs.generation + 1
    }
  else
    none

/-- §2.5.1 atomic generation-bracketed read protocol:
    the driver reads `genBefore`, reads fields, then reads `genAfter`; the read is
    consistent iff `genBefore == genAfter` (assuming fewer than modulus updates occurred). -/
def atomicReadConsistent (csBefore csAfter : ConfigSpaceState) : Bool :=
  csBefore.generation == csAfter.generation

end ConfigSpaceState

/-! ## §2.5.1 `config_generation` Multi-Read Snapshot Consistency & Retry Loop -/

/-- §2.5.1, §4.2.2: Executable `before == after` `config_generation` snapshot check. -/
def configSnapshotConsistentCheck (genBefore genAfter : Nat) : Bool :=
  genBefore == genAfter

/-- §2.5.1, §4.2.2: Declarative `before = after` `config_generation` snapshot predicate. -/
def ConfigSnapshotConsistent (genBefore genAfter : Nat) : Prop :=
  genBefore = genAfter

/-- Execute a sequence of individual `(offset, width)` little-endian reads starting at step `t`
    against a step-indexed configuration-space trace `trace : StepIdx → ConfigSpaceState` (§2.5.1). -/
def readConfigSeqAt
    (trace : StepIdx → ConfigSpaceState)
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
    (trace : StepIdx → ConfigSpaceState)
    (reqs : List (Nat × Nat)) :
    Nat → StepIdx → Option (List Nat × StepIdx × StepIdx)
  | 0,         _tExhausted => none -- §2.5.1: retry fuel exhausted
  | fuel' + 1, t0 =>
    let genBefore := (trace t0).exposedGeneration kind
    let tAfter := t0 + 1 + reqs.length
    match readConfigSeqAt trace (t0 + 1) reqs with
    | none => none
    | some vals =>
      let genAfter := (trace tAfter).exposedGeneration kind
      if configSnapshotConsistentCheck genBefore genAfter then
        some (vals, t0, tAfter)
      else
        readConfigSnapshotLoop kind trace reqs fuel' (tAfter + 1)

/-- Convenience wrapper reading a 64-bit little-endian configuration field at `offset` via two
    32-bit (`lo`, `hi`) accesses inside `readConfigSnapshotLoop` (§2.5.1, §4.1.3.1, §4.2.2.2). -/
def readConfigU64Snapshot
    (kind : TransportKind)
    (trace : StepIdx → ConfigSpaceState)
    (offset : Nat)
    (fuel : Nat)
    (t0 : StepIdx) : Option (Nat × StepIdx × StepIdx) :=
  match readConfigSnapshotLoop kind trace [(offset, 4), (offset + 4, 4)] fuel t0 with
  | some ([lo, hi], tStart, tEnd) => some ((lo % U32_MOD) + (hi % U32_MOD) * U32_MOD, tStart, tEnd)
  | _nonPair                      => none -- §2.5.1: failed or non-pair length mismatch


/-! ## OASIS Traceability Bindings -/

attribute [oasis "config.generation.atomic_snapshot_retry" definition] ConfigSnapshotConsistent
attribute [oasis "config.generation.atomic_snapshot_retry" decision] configSnapshotConsistentCheck
attribute [oasis "config.generation.atomic_snapshot_retry" decision] readConfigSnapshotLoop
attribute [oasis "config.generation.atomic_snapshot_retry" decision] readConfigU64Snapshot
attribute [oasis "config.generation.device_bump_on_change" definition] ConfigSpaceState.deviceUpdate?
attribute [oasis "config.generation.device_bump_on_change" definition] ConfigSpaceState.exposedGeneration
attribute [oasis "config.access.width_alignment_and_bounds" definition] ConfigSpaceState.AccessValidProp
attribute [oasis "config.access.width_alignment_and_bounds" decision] ConfigSpaceState.accessValid
attribute [oasis "config.access.width_alignment_and_bounds" decision] ConfigSpaceState.readLE?
attribute [oasis "config.access.width_alignment_and_bounds" decision] ConfigSpaceState.writeLE?

end LeanVirtio.Transport
