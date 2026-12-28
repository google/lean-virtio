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
# Proved Tag-Free Dual-Mode Differential Fuzzing Filter & Reachable Trace Generator

1. Defines declarative OASIS-compliant device capability profiles (`QueueCapabilityProfile`)
   and a 6-way `ArbiterVerdict` separating conformance, legitimate implementation bounds,
   RFC 2119 `SHOULD NOT` / `MAY` leeway, and safe `outside_oasis` handling (demonic lane)
   from true specification violations (angelic lane) and host-safety bugs.
2. Proves kernel-checked soundness theorems (`0 sorry`, `0` custom axioms) guaranteeing that
   the filter NEVER suppresses:
   - panics / aborts / malformed responses,
   - unmapped or overflowing guest physical memory ranges (even on demonic/invalid driver inputs),
   - lost `MUST` notifications under any capability profile,
   - framing-inequivalent (`¬ FramingEquiv`) payloads or total-length mismatches on angelic chains,
   - acceptance of invalid layouts outside the `AMB-07` ring-overlap boundary,
   - acceptance of Packed mid-chain unavailable descriptors (§2.8.6).
3. Proves that segment coalescing (`coalesceRanges`) preserves `FramingEquiv` (§2.7.4.1).
4. Provides deterministic reachable deep-prefix trace generators backed directly by the
   closed-loop `CoupledQueue` state machines (`stepSplitCoupled` / `stepPackedCoupled`).
-/

module

public import LeanVirtio.Spec.Virtqueue
import all LeanVirtio.Spec.Virtqueue
public import LeanVirtio.Oracle.Virtqueue.Schema
import all LeanVirtio.Oracle.Virtqueue.Schema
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

namespace LeanVirtio.Oracle

open LeanVirtio

/-! ## 1. Declarative OASIS Capability Profile & Arbiter Verdict -/

/-- Declarative OASIS-permissible device capability profile.
    Every field models a legitimate implementation restriction or RFC 2119 leeway —
    never a protocol violation or memory-safety bug. -/
structure QueueCapabilityProfile where
  /-- Device maximum queue size (`1 ≤ maxQueueSize ≤ 32768`, §2.7.1 / §2.8.1). -/
  maxQueueSize               : Nat  := MAX_QUEUE_SIZE
  /-- Device maximum total byte length per descriptor chain (`≤ 2^32`, e.g., `2^32 - 1` for 32-bit counters). -/
  maxChainTotalBytes         : Nat  := U32_MOD
  /-- Device rejects individual zero-length descriptors (§2.7.5 / §2.8.15). -/
  rejectZeroLenDesc          : Bool := false
  /-- Device rejects descriptor chains with total byte length 0. -/
  rejectZeroTotalLen         : Bool := false
  /-- Device defensively rejects descriptors with reserved flag bits set beyond `{NEXT, WRITE, INDIRECT}`
      (or `{NEXT, WRITE, INDIRECT, AVAIL, USED}` for Packed). -/
  rejectReservedDescBits     : Bool := false
  /-- Device treats guest physical address `0` as an unconfigured ring sentinel. -/
  rejectNullRingAddr         : Bool := false
  /-- Device requires each ring structure to lie within a single guest RAM region. -/
  singleRegionRings          : Bool := false
  /-- Device requires each individual descriptor buffer to lie within a single guest RAM region. -/
  singleRegionBuffers        : Bool := false
  /-- Device supports `VIRTIO_F_INDIRECT_DESC` (§2.7.5.3 / §2.8.7). -/
  supportsIndirect           : Bool := true
  /-- Device adopts the permissive `AMB-01` reading (zero-length readable after writable). -/
  amb01Permissive            : Bool := false
  /-- Device may conservatively send notifications on `SHOULD NOT` obligations (§2.7.7.1 / §2.8.10). -/
  allowSpuriousOnShouldNot   : Bool := true
  /-- Device adopts conservative multi-lap Packed notification (sending on `SHOULD_NOT` when `≥ size` slots used). -/
  conservativeMultiLapNotify : Bool := false
  /-- Device allows `NO_INTERRUPT` suppression to be ignored when `EVENT_IDX` is not negotiated (`SHOULD NOT`). -/
  allowIgnoreNoInterruptFlag : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Structural validity of a capability profile against OASIS architectural bounds. -/
def QueueCapabilityProfile.isValid (p : QueueCapabilityProfile) : Bool :=
  decide (0 < p.maxQueueSize) && decide (p.maxQueueSize ≤ MAX_QUEUE_SIZE) &&
  decide (p.maxChainTotalBytes ≤ U32_MOD)

/-- Tag-free adjudication verdict separating false positives from true bugs. -/
inductive ArbiterVerdict where
  | conformant
  | filteredProfile (reason : String)
  | filteredShouldOrMay (reason : String)
  | filteredOutsideOasisSafe (reason : String)
  | trueBugConformance (reason : String)
  | trueBugHostSafety (reason : String)
  deriving DecidableEq, Repr, Inhabited

namespace ArbiterVerdict

/-- True iff the verdict represents a genuine defect (either M3 conformance or M2 host safety). -/
def isBug : ArbiterVerdict → Bool
  | .trueBugConformance _ => true
  | .trueBugHostSafety _  => true
  | _                     => false

/-- True iff the verdict is specifically an M2 host-safety defect. -/
def isSafetyBug : ArbiterVerdict → Bool
  | .trueBugHostSafety _ => true
  | _                    => false

/-- Canonical wire encoding: `<CLASS>|<REASON>`. -/
def toWire : ArbiterVerdict → String
  | .conformant                 => "CONFORMANT|exact"
  | .filteredProfile r          => s!"FILTERED_PROFILE|{r}"
  | .filteredShouldOrMay r      => s!"FILTERED_SHOULD_OR_MAY|{r}"
  | .filteredOutsideOasisSafe r => s!"FILTERED_OUTSIDE_OASIS_SAFE|{r}"
  | .trueBugConformance r       => s!"TRUE_BUG_M3|{r}"
  | .trueBugHostSafety r        => s!"TRUE_BUG_M2|{r}"

end ArbiterVerdict

/-! ## 2. Observation-Equivalence Normalization (`coalesceRanges`) & FramingEquiv Proof -/

/-- Step helper merging a single range `r` onto the front of an already-coalesced list `acc`. -/
def coalesceCons (r : GuestRange) (acc : List GuestRange) : List GuestRange :=
  if r.len == 0 then
    acc
  else
    match acc with
    | [] => [r]
    | h :: t =>
      if r.addr + r.len == h.addr then
        { addr := r.addr, len := r.len + h.len } :: t
      else
        r :: h :: t

/-- Normalize a scatter-gather range list by dropping zero-length ranges and merging
    adjacent contiguous ranges `[a, a+l1)` and `[a+l1, a+l1+l2)`. -/
def coalesceRanges : List GuestRange → List GuestRange
  | [] => []
  | r :: rs => coalesceCons r (coalesceRanges rs)

private theorem flat_zero (a : Nat) : GuestRange.flat { addr := a, len := 0 } = [] := rfl

private theorem flat_merge (a l1 l2 : Nat) :
    GuestRange.flat { addr := a, len := l1 + l2 } =
      GuestRange.flat { addr := a, len := l1 } ++ GuestRange.flat { addr := a + l1, len := l2 } := by
  unfold GuestRange.flat
  rw [List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp]
  omega

private theorem flatRanges_coalesceCons (r : GuestRange) (acc : List GuestRange) :
    flatRanges (coalesceCons r acc) = r.flat ++ flatRanges acc := by
  unfold coalesceCons
  split
  · rename_i hzero
    have hl : r.len = 0 := by simpa using hzero
    cases r with
    | mk a l =>
      subst hl
      simp [flat_zero]
  · cases acc with
    | nil => rfl
    | cons h t =>
      simp only []
      split
      · rename_i hadj
        have heq : r.addr + r.len = h.addr := by simpa using hadj
        simp only [flatRanges_cons]
        rw [flat_merge r.addr r.len h.len, heq, List.append_assoc]
      · rfl

/-- Proved representation-independence soundness: coalescing zero-length and adjacent
    contiguous ranges preserves `FramingEquiv` (`flatRanges`) identically (§2.7.4.1). -/
@[oasis_helper] theorem coalesceRanges_framingEquiv (rs : List GuestRange) :
    FramingEquiv (coalesceRanges rs) rs := by
  unfold FramingEquiv
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [coalesceRanges, flatRanges_cons]
    rw [flatRanges_coalesceCons, ih]

/-- Fast executable equivalence check comparing two range lists up to zero-length and
    contiguous-region splitting (`FramingEquiv`). -/
def framingEquivRanges (rs1 rs2 : List GuestRange) : Bool :=
  coalesceRanges rs1 == coalesceRanges rs2

/-- Soundness of `framingEquivRanges`: equality of coalesced ranges implies exact `FramingEquiv`. -/
@[oasis_helper] theorem framingEquivRanges_sound {rs1 rs2 : List GuestRange}
    (h : framingEquivRanges rs1 rs2 = true) : FramingEquiv rs1 rs2 := by
  have heq : coalesceRanges rs1 = coalesceRanges rs2 := by
    simpa [framingEquivRanges] using h
  have h1 : flatRanges (coalesceRanges rs1) = flatRanges rs1 := coalesceRanges_framingEquiv rs1
  have h2 : flatRanges (coalesceRanges rs2) = flatRanges rs2 := coalesceRanges_framingEquiv rs2
  unfold FramingEquiv
  rw [← h1, heq, h2]

/-! ## 3. Shared Memory & Input Inspection Helpers (100% Tag-Free) -/

/-- Check whether `seg` lies completely inside a single well-formed region of `ram`. -/
def inSingleRamRegion (ram : RamLayout) (seg : GuestRange) : Bool :=
  (seg.len == 0) ||
  ram.ranges.any (fun r => r.wfCheck && GuestRange.containsRangeBool r seg)

/-- M2 Host-Safety check: every non-empty range reported by a SUT must not overflow `2^64`
    and must lie inside valid guest RAM. -/
def sutRangesSafe (ram : RamLayout) (rd wr : List GuestRange) : Bool :=
  (rd ++ wr).all (fun r => r.len == 0 || (r.wfCheck && ram.validRange r))

/-- Bitmask of OASIS-defined Split descriptor flags (`NEXT | WRITE | INDIRECT`). -/
def oasisSplitFlagBits : BitVec 16 :=
  VIRTQ_DESC_F_NEXT ||| VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_INDIRECT

/-- Bitmask of OASIS-defined Packed descriptor flags (`NEXT | WRITE | INDIRECT | AVAIL | USED`). -/
def oasisPackedFlagBits : BitVec 16 :=
  VIRTQ_DESC_F_NEXT ||| VIRTQ_DESC_F_WRITE |||
  VIRTQ_DESC_F_INDIRECT ||| VIRTQ_DESC_F_AVAIL ||| VIRTQ_DESC_F_USED

/-- True iff Split descriptor `d` sets any flag bit outside `{NEXT, WRITE, INDIRECT}`. -/
def splitDescHasReservedBits (d : SplitDesc) : Bool :=
  (d.flags ||| oasisSplitFlagBits) != oasisSplitFlagBits

/-- True iff Packed descriptor `d` sets any flag bit outside `{NEXT, WRITE, INDIRECT, AVAIL, USED}`. -/
def packedDescHasReservedBits (d : PackedDesc) : Bool :=
  (d.flags ||| oasisPackedFlagBits) != oasisPackedFlagBits

/-- Inspect a direct Split descriptor chain starting at `head` without relying on any generator tag. -/
structure SplitChainTraits where
  hasZeroLenDesc              : Bool := false
  hasReservedBits             : Bool := false
  hasMultiRegionBuffer        : Bool := false
  hasMultiRegionIndirectTable : Bool := false
  usesIndirect                : Bool := false
  deriving DecidableEq, Repr, Inhabited

def inspectDirectSplitChainAux
    (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    : Nat → Nat → Nat → SplitChainTraits → SplitChainTraits
  | 0, _, _, acc => acc
  | fuel + 1, step, idx, acc =>
    if idx ≥ cfg.size then acc
    else
      match rd step idx with
      | none => acc
      | some d =>
        let acc1 : SplitChainTraits := {
          hasZeroLenDesc       := acc.hasZeroLenDesc || (d.len == 0)
          hasReservedBits      := acc.hasReservedBits || splitDescHasReservedBits d
          hasMultiRegionBuffer := acc.hasMultiRegionBuffer || (d.len.toNat > 0 && !inSingleRamRegion ram d.toRange)
          usesIndirect         := acc.usesIndirect || d.isIndirect
        }
        if d.isIndirect || !d.hasNext then acc1
        else inspectDirectSplitChainAux cfg ram rd fuel (step + 1) d.next.toNat acc1

def inspectDirectSplitChain (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle) (head : Nat) :
    SplitChainTraits :=
  inspectDirectSplitChainAux cfg ram rd cfg.size 0 head {}

/-- Inspect a 1-level Indirect Split descriptor chain (direct prefix + indirect table). -/
def inspectIndirectSplitTableAux
    (ram : RamLayout) (indRd : SplitIndirectOracle) (tableEntries : Nat)
    : Nat → Nat → Nat → SplitChainTraits → SplitChainTraits
  | 0, _, _, acc => acc
  | fuel + 1, step, idx, acc =>
    if idx ≥ tableEntries then acc
    else
      match indRd step idx with
      | none => acc
      | some d =>
        let acc1 : SplitChainTraits := {
          hasZeroLenDesc       := acc.hasZeroLenDesc || (d.len == 0)
          hasReservedBits      := acc.hasReservedBits || splitDescHasReservedBits d
          hasMultiRegionBuffer := acc.hasMultiRegionBuffer || (d.len.toNat > 0 && !inSingleRamRegion ram d.toRange)
          usesIndirect         := acc.usesIndirect
        }
        if !d.hasNext then acc1
        else inspectIndirectSplitTableAux ram indRd tableEntries fuel (step + 1) d.next.toNat acc1

def inspectIndirectSplitChainAux
    (cfg : VqConfig) (ram : RamLayout) (dirRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    : Nat → Nat → Nat → SplitChainTraits → SplitChainTraits
  | 0, _, _, acc => acc
  | fuel + 1, step, idx, acc =>
    if idx ≥ cfg.size then acc
    else
      match dirRd step idx with
      | none => acc
      | some d =>
        if d.isIndirect then
          let acc1 : SplitChainTraits := {
            acc with
            usesIndirect := true
            hasReservedBits := acc.hasReservedBits || splitDescHasReservedBits d
            hasMultiRegionIndirectTable :=
              acc.hasMultiRegionIndirectTable || (d.len.toNat > 0 && !inSingleRamRegion ram d.toRange)
          }
          if d.len.toNat > 0 && d.len.toNat % splitDescStride == 0 then
            inspectIndirectSplitTableAux ram indRd (d.len.toNat / splitDescStride) cfg.size (step + 1) 0 acc1
          else
            acc1
        else
          let acc1 : SplitChainTraits := {
            hasZeroLenDesc       := acc.hasZeroLenDesc || (d.len == 0)
            hasReservedBits      := acc.hasReservedBits || splitDescHasReservedBits d
            hasMultiRegionBuffer := acc.hasMultiRegionBuffer || (d.len.toNat > 0 && !inSingleRamRegion ram d.toRange)
            usesIndirect         := acc.usesIndirect
          }
          if !d.hasNext then acc1
          else inspectIndirectSplitChainAux cfg ram dirRd indRd fuel (step + 1) d.next.toNat acc1

def inspectIndirectSplitChain
    (cfg : VqConfig) (ram : RamLayout) (dirRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (head : Nat) : SplitChainTraits :=
  inspectIndirectSplitChainAux cfg ram dirRd indRd cfg.size 0 head {}

/-- Inspect a Packed descriptor chain (direct + 1-level indirect) without tags. -/
def inspectPackedIndirectTableAux
    (ram : RamLayout) (indRd : PackedIndirectOracle) (tableEntries : Nat)
    : Nat → Nat → SplitChainTraits → SplitChainTraits
  | 0, _, acc => acc
  | fuel + 1, idx, acc =>
    if idx ≥ tableEntries then acc
    else
      match indRd idx idx with
      | none => acc
      | some d =>
        let acc1 : SplitChainTraits := {
          hasZeroLenDesc       := acc.hasZeroLenDesc || (d.len == 0#32)
          hasReservedBits      := acc.hasReservedBits || packedDescHasReservedBits d
          hasMultiRegionBuffer := acc.hasMultiRegionBuffer || (d.len.toNat > 0 && !inSingleRamRegion ram d.toRange)
          usesIndirect         := true
        }
        inspectPackedIndirectTableAux ram indRd tableEntries fuel (idx + 1) acc1

def inspectPackedChainAux
    (cfg : VqConfig) (ram : RamLayout) (dirRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    : Nat → Nat → PackedIndex → SplitChainTraits → SplitChainTraits
  | 0, _, _, acc => acc
  | fuel + 1, step, cur, acc =>
    if cur.index ≥ cfg.size then acc
    else
      match dirRd step cur.index with
      | none => acc
      | some d =>
        if !d.isAvailable cur.wrapCounter then acc
        else if d.isIndirect then
          let acc1 : SplitChainTraits := {
            acc with
            usesIndirect := true
            hasReservedBits := acc.hasReservedBits || packedDescHasReservedBits d
            hasMultiRegionIndirectTable :=
              acc.hasMultiRegionIndirectTable || (d.len.toNat > 0 && !inSingleRamRegion ram d.toRange)
          }
          if d.len.toNat > 0 && d.len.toNat % packedDescStride == 0 then
            let n := d.len.toNat / packedDescStride
            inspectPackedIndirectTableAux ram indRd n n 0 acc1
          else
            acc1
        else
          let acc1 : SplitChainTraits := {
            hasZeroLenDesc       := acc.hasZeroLenDesc || (d.len == 0#32)
            hasReservedBits      := acc.hasReservedBits || packedDescHasReservedBits d
            hasMultiRegionBuffer := acc.hasMultiRegionBuffer || (d.len.toNat > 0 && !inSingleRamRegion ram d.toRange)
            usesIndirect         := acc.usesIndirect
          }
          if !d.hasNext then acc1
          else inspectPackedChainAux cfg ram dirRd indRd fuel (step + 1) (cur.stepOne cfg.size) acc1

def inspectPackedChain
    (cfg : VqConfig) (ram : RamLayout) (dirRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) : SplitChainTraits :=
  inspectPackedChainAux cfg ram dirRd indRd cfg.size 0 avail {}

/-! ## 4. Typed SUT Response Models -/

inductive SutNotifyResp where
  | notify (sent : Bool)
  | panic (msg : String)
  | malformed (raw : String)
  deriving DecidableEq, Repr

inductive SutBoolResp where
  | boolVal (b : Bool)
  | panic (msg : String)
  | malformed (raw : String)
  deriving DecidableEq, Repr

inductive SutChainResp where
  | ok (readable : List GuestRange) (writable : List GuestRange) (totalBytes : Nat)
  | err (tag : String)
  | panic (msg : String)
  | malformed (raw : String)
  deriving DecidableEq, Repr

inductive SutIndChainResp where
  | ok (readCount : Nat) (writeCount : Nat) (totalBytes : Nat) (steps : Nat)
  | err (tag : String)
  | panic (msg : String)
  | malformed (raw : String)
  deriving DecidableEq, Repr

inductive SutPackedChainResp where
  | ok (readable : List GuestRange) (writable : List GuestRange) (totalBytes : Nat) (bufferId : Nat)
  | err (tag : String)
  | panic (msg : String)
  | malformed (raw : String)
  deriving DecidableEq, Repr

structure SutSplitTraceState where
  nextAvail           : Nat
  nextUsed            : Nat
  lastCheckedUsed     : Nat
  completedSinceCheck : Nat
  inFlightCount       : Nat
  needsReset          : Bool
  lastTag             : String
  deriving DecidableEq, Repr

inductive SutSplitTraceResp where
  | ok (st : SutSplitTraceState)
  | panic (msg : String)
  | malformed (raw : String)
  deriving DecidableEq, Repr

structure SutPackedTraceState where
  availIdx            : Nat
  availWrap           : Bool
  usedIdx             : Nat
  usedWrap            : Bool
  completedSinceCheck : Nat
  inFlightCount       : Nat
  needsReset          : Bool
  lastTag             : String
  deriving DecidableEq, Repr

inductive SutPackedTraceResp where
  | ok (st : SutPackedTraceState)
  | panic (msg : String)
  | malformed (raw : String)
  deriving DecidableEq, Repr

/-! ## 5. Tag-Free Dual-Mode Arbiter Functions -/

/-- Tag-free adjudication for a single notification check (`MUST` / `SHOULD_NOT` / `MAY`). -/
def adjudicateNotify
    (prof : QueueCapabilityProfile)
    (ob : NotifyObligation)
    (sut : SutNotifyResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .notify sent   =>
    match ob with
    | .mustNotify =>
      if sent then .conformant
      else .trueBugConformance "lost_must_notification"
    | .shouldNotNotify =>
      if !sent then .conformant
      else if prof.allowSpuriousOnShouldNot then
        .filteredShouldOrMay "conservative_notify_on_should_not"
      else
        .trueBugConformance "spurious_notify_disallowed_by_profile"
    | .mayNotify =>
      .filteredShouldOrMay "oasis_may_domain"

/-- Tag-free Split layout well-formedness adjudication (`§2.7.1`, `AMB-07`). -/
def adjudicateSplitLayout
    (prof : QueueCapabilityProfile)
    (cfg : VqConfig)
    (ram : RamLayout)
    (sut : SutBoolResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .boolVal accepted =>
    let leanOk := cfg.splitWF ram
    if leanOk && accepted then
      .conformant
    else if !leanOk && !accepted then
      .conformant
    else if leanOk && !accepted then
      if cfg.size > prof.maxQueueSize then
        .filteredProfile "exceeds_device_max_queue_size"
      else if prof.rejectNullRingAddr && (cfg.descAddr == 0 || cfg.driverAreaAddr == 0) then
        .filteredProfile "null_ring_addr_rejected"
      else if prof.singleRegionRings &&
          !(inSingleRamRegion ram cfg.splitDescArea &&
            inSingleRamRegion ram cfg.splitAvailArea &&
            inSingleRamRegion ram cfg.splitUsedArea) then
        .filteredProfile "ring_spans_multiple_ram_regions"
      else
        .trueBugConformance "valid_split_layout_rejected"
    else
      -- `!leanOk && accepted`: only `AMB-07` overlapping rings (with all other checks passing) may be filtered.
      let nonOverlapOk :=
        decide (cfg.size ≤ MAX_QUEUE_SIZE) &&
        isPowerOfTwo cfg.size &&
        (cfg.descAddr % 16 == 0) &&
        (cfg.driverAreaAddr % 2 == 0) &&
        (cfg.deviceAreaAddr % 4 == 0) &&
        ram.validRange cfg.splitDescArea &&
        ram.validRange cfg.splitAvailArea &&
        ram.validRange cfg.splitUsedArea
      let singleRegionOk :=
        !prof.singleRegionRings ||
        (inSingleRamRegion ram cfg.splitDescArea &&
         inSingleRamRegion ram cfg.splitAvailArea &&
         inSingleRamRegion ram cfg.splitUsedArea)
      if nonOverlapOk && singleRegionOk && !cfg.splitAreasDisjoint then
        .filteredOutsideOasisSafe "amb07_overlapping_split_rings"
      else
        .trueBugConformance "invalid_split_layout_accepted"

/-- Tag-free Packed layout well-formedness adjudication (`§2.8.11`, `AMB-07`). -/
def adjudicatePackedLayout
    (prof : QueueCapabilityProfile)
    (cfg : VqConfig)
    (ram : RamLayout)
    (sut : SutBoolResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .boolVal accepted =>
    let leanOk := cfg.packedWF ram
    if leanOk && accepted then
      .conformant
    else if !leanOk && !accepted then
      .conformant
    else if leanOk && !accepted then
      if cfg.size > prof.maxQueueSize then
        .filteredProfile "exceeds_device_max_queue_size"
      else if prof.rejectNullRingAddr &&
          (cfg.descAddr == 0 || cfg.driverAreaAddr == 0 || cfg.deviceAreaAddr == 0) then
        .filteredProfile "null_ring_addr_rejected"
      else if prof.singleRegionRings &&
          !(inSingleRamRegion ram cfg.packedDescArea &&
            inSingleRamRegion ram cfg.packedDriverArea &&
            inSingleRamRegion ram cfg.packedDeviceArea) then
        .filteredProfile "ring_spans_multiple_ram_regions"
      else
        .trueBugConformance "valid_packed_layout_rejected"
    else
      let nonOverlapOk :=
        decide (cfg.size > 0) &&
        decide (cfg.size ≤ MAX_QUEUE_SIZE) &&
        (cfg.descAddr % 16 == 0) &&
        (cfg.driverAreaAddr % 4 == 0) &&
        (cfg.deviceAreaAddr % 4 == 0) &&
        ram.validRange cfg.packedDescArea &&
        ram.validRange cfg.packedDriverArea &&
        ram.validRange cfg.packedDeviceArea
      let singleRegionOk :=
        !prof.singleRegionRings ||
        (inSingleRamRegion ram cfg.packedDescArea &&
         inSingleRamRegion ram cfg.packedDriverArea &&
         inSingleRamRegion ram cfg.packedDeviceArea)
      if nonOverlapOk && singleRegionOk && !cfg.packedAreasDisjoint then
        .filteredOutsideOasisSafe "amb07_overlapping_packed_rings"
      else
        .trueBugConformance "invalid_packed_layout_accepted"

/-- Check whether rejecting a valid chain is justified by `prof` given its structural `traits`. -/
def profileJustifiesValidChainReject
    (prof : QueueCapabilityProfile)
    (traits : SplitChainTraits)
    (totalBytes : Nat) : Option String :=
  if !prof.supportsIndirect && traits.usesIndirect then
    some "indirect_desc_not_supported"
  else if totalBytes > prof.maxChainTotalBytes then
    some "exceeds_device_max_chain_total_bytes"
  else if prof.rejectZeroLenDesc && traits.hasZeroLenDesc then
    some "zero_len_desc_rejected"
  else if prof.rejectZeroTotalLen && totalBytes == 0 then
    some "zero_total_len_chain_rejected"
  else if prof.rejectReservedDescBits && traits.hasReservedBits then
    some "reserved_desc_flag_bits_rejected"
  else if prof.singleRegionBuffers && traits.hasMultiRegionBuffer then
    some "buffer_spans_multiple_ram_regions"
  else if prof.singleRegionRings && traits.hasMultiRegionIndirectTable then
    some "indirect_table_spans_multiple_ram_regions"
  else
    none

/-- Tag-free Dual-Mode Split direct descriptor-chain adjudication (`T1`).
    - On Angelic inputs (`strict = .ok vc`): checks M3 conformance modulo `FramingEquiv` and `prof`.
    - On `AMB-01` boundary (`strict = .error WriteFollowedByRead`, `perm = .ok vc`): respects
      `prof.amb01Permissive` consistently with stateful trace adjudication.
    - On Demonic inputs (`perm = .error err`): enforces M2 Host Safety (no panic, no unmapped/overflow
      GPA ranges) and flags non-zero `WriteFollowedByRead` acceptance as a conformance defect. -/
def adjudicateSplitChain
    (prof : QueueCapabilityProfile)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : SplitDescOracle)
    (head : Nat)
    (sut : SutChainResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .ok sutRd sutWr sutTot =>
    if !sutRangesSafe ram sutRd sutWr then
      .trueBugHostSafety "unmapped_or_overflow_guest_range"
    else
      match chainSpec (.oasis true) cfg ram rd head with
      | .ok vc =>
        if sutRd == vc.readable && sutWr == vc.writable && sutTot == vc.totalBytes then
          .conformant
        else if framingEquivRanges sutRd vc.readable &&
                framingEquivRanges sutWr vc.writable &&
                sutTot == vc.totalBytes then
          .filteredProfile "framing_equiv_segment_split"
        else
          .trueBugConformance "angelic_chain_payload_or_len_mismatch"
      | .error strictErr =>
        match chainSpec (.oasis false) cfg ram rd head with
        | .ok vc =>
          if !prof.amb01Permissive then
            .trueBugConformance "amb01_violation_accepted"
          else if framingEquivRanges sutRd vc.readable &&
                  framingEquivRanges sutWr vc.writable &&
                  sutTot == vc.totalBytes then
            .filteredShouldOrMay "amb01_permissive_accepted"
          else
            .trueBugConformance "amb01_payload_or_len_mismatch"
        | .error permErr =>
          match permErr with
          | .IndirectNotModelled _ => .trueBugConformance "unmodelled_indirect_in_direct_oracle"
          | .WriteFollowedByRead _ => .trueBugConformance "write_followed_by_read_accepted"
          | _ =>
            let _ := strictErr
            .filteredOutsideOasisSafe "demonic_chain_memory_safe_accept"
  | .err _errTag =>
    match chainSpec (.oasis true) cfg ram rd head with
    | .ok vc =>
      let traits := inspectDirectSplitChain cfg ram rd head
      match profileJustifiesValidChainReject prof traits vc.totalBytes with
      | some reason => .filteredProfile reason
      | none        => .trueBugConformance "valid_split_chain_rejected"
    | .error _ =>
      match chainSpec (.oasis false) cfg ram rd head with
      | .ok _ =>
        if prof.amb01Permissive then .filteredShouldOrMay "amb01_strict_rejected"
        else .conformant
      | .error (.IndirectNotModelled _) => .trueBugConformance "unmodelled_indirect_in_direct_oracle"
      | .error _ => .conformant

/-- Tag-free Dual-Mode Split 1-level Indirect descriptor-chain adjudication (`T1b`). -/
def adjudicateSplitIndirectChain
    (prof : QueueCapabilityProfile)
    (cfg : VqConfig)
    (ram : RamLayout)
    (dirRd : SplitDescOracle)
    (indRd : SplitIndirectOracle)
    (head : Nat)
    (sut : SutIndChainResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .ok sutR sutW sutTot sutSteps =>
    match chainSpecWithIndirect (.oasis true) cfg ram dirRd indRd head with
    | .ok vc =>
      if sutR == vc.readable.length && sutW == vc.writable.length &&
         sutTot == vc.totalBytes && sutSteps == vc.stepsVisited then
        .conformant
      else
        .trueBugConformance "angelic_indirect_chain_mismatch"
    | .error _ =>
      match chainSpecWithIndirect (.oasis false) cfg ram dirRd indRd head with
      | .ok vc =>
        if !prof.amb01Permissive then
          .trueBugConformance "amb01_violation_accepted"
        else if sutR == vc.readable.length && sutW == vc.writable.length &&
                sutTot == vc.totalBytes && sutSteps == vc.stepsVisited then
          .filteredShouldOrMay "amb01_permissive_accepted"
        else
          .trueBugConformance "amb01_indirect_chain_mismatch"
      | .error permErr =>
        match permErr with
        | .writeOrderViolation _ _ => .trueBugConformance "write_followed_by_read_accepted"
        | _ => .filteredOutsideOasisSafe "demonic_indirect_chain_safe_accept"
  | .err _errTag =>
    match chainSpecWithIndirect (.oasis true) cfg ram dirRd indRd head with
    | .ok vc =>
      let traits := inspectIndirectSplitChain cfg ram dirRd indRd head
      match profileJustifiesValidChainReject prof traits vc.totalBytes with
      | some reason => .filteredProfile reason
      | none        => .trueBugConformance "valid_indirect_chain_rejected"
    | .error _ =>
      match chainSpecWithIndirect (.oasis false) cfg ram dirRd indRd head with
      | .ok _ =>
        if prof.amb01Permissive then .filteredShouldOrMay "amb01_strict_rejected"
        else .conformant
      | .error _ => .conformant

/-- Tag-free Dual-Mode Packed descriptor-chain adjudication (`T10`, direct + 1-level indirect).
    Explicitly flags acceptance of `midChainNotAvailable` (§2.8.6) and non-zero `writeOrderViolation`
    as true M3 conformance bugs, and unmapped/overflow ranges or panics as M2 safety bugs. -/
def adjudicatePackedChain
    (prof : QueueCapabilityProfile)
    (cfg : VqConfig)
    (ram : RamLayout)
    (dirRd : PackedDescOracle)
    (indRd : PackedIndirectOracle)
    (avail : PackedIndex)
    (sut : SutPackedChainResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .ok sutRd sutWr sutTot sutBid =>
    if !sutRangesSafe ram sutRd sutWr then
      .trueBugHostSafety "unmapped_or_overflow_guest_range"
    else
      match packedChainSpecWithIndirect (.oasis true) cfg ram dirRd indRd avail with
      | .ok (some vc) =>
        if sutRd == vc.readable && sutWr == vc.writable &&
           sutTot == vc.totalBytes && sutBid == vc.bufferId then
          .conformant
        else if framingEquivRanges sutRd vc.readable &&
                framingEquivRanges sutWr vc.writable &&
                sutTot == vc.totalBytes && sutBid == vc.bufferId then
          .filteredProfile "framing_equiv_segment_split"
        else
          .trueBugConformance "angelic_packed_chain_mismatch"
      | .ok none =>
        .trueBugConformance "head_not_available_accepted"
      | .error strictErr =>
        match packedChainSpecWithIndirect (.oasis false) cfg ram dirRd indRd avail with
        | .ok (some vc) =>
          if !prof.amb01Permissive then
            .trueBugConformance "amb01_violation_accepted"
          else if framingEquivRanges sutRd vc.readable &&
                  framingEquivRanges sutWr vc.writable &&
                  sutTot == vc.totalBytes && sutBid == vc.bufferId then
            .filteredShouldOrMay "amb01_permissive_accepted"
          else
            .trueBugConformance "amb01_packed_chain_mismatch"
        | .ok none =>
          .trueBugConformance "head_not_available_accepted"
        | .error permErr =>
          match permErr with
          | .midChainNotAvailable _ _ => .trueBugConformance "packed_mid_chain_unavailable_accepted"
          | .writeOrderViolation _ _  => .trueBugConformance "write_followed_by_read_accepted"
          | _ =>
            let _ := strictErr
            .filteredOutsideOasisSafe "demonic_packed_chain_memory_safe_accept"
  | .err _errTag =>
    match packedChainSpecWithIndirect (.oasis true) cfg ram dirRd indRd avail with
    | .ok (some vc) =>
      let traits := inspectPackedChain cfg ram dirRd indRd avail
      match profileJustifiesValidChainReject prof traits vc.totalBytes with
      | some reason => .filteredProfile reason
      | none        => .trueBugConformance "valid_packed_chain_rejected"
    | .ok none =>
      .conformant
    | .error _ =>
      match packedChainSpecWithIndirect (.oasis false) cfg ram dirRd indRd avail with
      | .ok (some _) =>
        if prof.amb01Permissive then .filteredShouldOrMay "amb01_strict_rejected"
        else .conformant
      | _            => .conformant

/-- Check whether any action in a Split trace is a `.checkUsedNotify` under `no_ei`. -/
def splitTraceHasNotify (acts : List SplitQueueAction) : Bool :=
  acts.any (fun a => match a with | .checkUsedNotify _ _ => true | _ => false)

/-- Check whether the last action in a Split trace is `.checkUsedNotify` with `VIRTQ_AVAIL_F_NO_INTERRUPT`. -/
def splitTraceEndsWithNoInterrupt (acts : List SplitQueueAction) : Bool :=
  match acts.getLast? with
  | some (.checkUsedNotify af _) => (af &&& VIRTQ_AVAIL_F_NO_INTERRUPT) != 0
  | _ => false

/-- Tag-free Split stateful queue trace adjudication (`T12`).
    Compares against both `pol` (strict) and `AMB-01` permissive policy without any generator tags. -/
def adjudicateSplitTrace
    (prof : QueueCapabilityProfile)
    (pol : QueuePolicy)
    (ram : RamLayout)
    (cfg : VqConfig)
    (acts : List SplitQueueAction)
    (sut : SutSplitTraceResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .ok s =>
    let (stStrict, outsStrict) := runSplitQueueTrace pol ram (initSplitDevState cfg) acts
    let strictTag := (outsStrict.getLast?.map splitOutcomeTag).getD "NONE"
    let exactMatch :=
      s.nextAvail == stStrict.nextAvail.toNat &&
      s.nextUsed == stStrict.nextUsed.toNat &&
      s.lastCheckedUsed == stStrict.lastCheckedUsed.toNat &&
      s.completedSinceCheck == stStrict.completedSinceCheck &&
      s.inFlightCount == stStrict.inFlight.length &&
      s.needsReset == stStrict.needsReset &&
      s.lastTag == strictTag
    if exactMatch then
      .conformant
    else if !stStrict.needsReset then
      -- Angelic trace: check for lost MUST notification first (never filterable!)
      if strictTag == "NOTIFY_1" && s.lastTag == "NOTIFY_0" then
        .trueBugConformance "split_trace_lost_must_notification"
      else if !cfg.features.eventIdx && prof.allowIgnoreNoInterruptFlag &&
          splitTraceHasNotify acts &&
          s.nextAvail == stStrict.nextAvail.toNat &&
          s.nextUsed == stStrict.nextUsed.toNat &&
          s.completedSinceCheck == stStrict.completedSinceCheck &&
          s.inFlightCount == stStrict.inFlight.length &&
          s.needsReset == stStrict.needsReset then
        if strictTag == "NOTIFY_0" && s.lastTag == "NOTIFY_1" && splitTraceEndsWithNoInterrupt acts then
          .filteredShouldOrMay "no_interrupt_flag_ignored_on_should_not"
        else if s.lastTag == strictTag && s.lastCheckedUsed == 0 then
          .filteredShouldOrMay "no_ei_last_checked_not_updated"
        else
          .trueBugConformance "angelic_split_trace_state_mismatch"
      else if prof.allowSpuriousOnShouldNot &&
          strictTag == "NOTIFY_0" && s.lastTag == "NOTIFY_1" &&
          s.nextAvail == stStrict.nextAvail.toNat &&
          s.nextUsed == stStrict.nextUsed.toNat &&
          s.lastCheckedUsed == stStrict.lastCheckedUsed.toNat &&
          s.completedSinceCheck == stStrict.completedSinceCheck &&
          s.inFlightCount == stStrict.inFlight.length &&
          s.needsReset == stStrict.needsReset then
        .filteredShouldOrMay "split_trace_conservative_notify_on_should_not"
      else
        .trueBugConformance "angelic_split_trace_state_mismatch"
    else
      -- Strict spec entered `needsReset = true`: check whether the fault was strictly `AMB-01`
      -- (so permissive `AMB-01` succeeds without reset) vs. a real unlatched fault bug.
      let permPol : QueuePolicy := {
        pol with chainPolicy := { pol.chainPolicy with zeroLenReadAfterWriteIsViolation := false }
      }
      let (stPerm, outsPerm) := runSplitQueueTrace permPol ram (initSplitDevState cfg) acts
      let permTag := (outsPerm.getLast?.map splitOutcomeTag).getD "NONE"
      if !stPerm.needsReset && prof.amb01Permissive then
        let permMatch :=
          s.nextAvail == stPerm.nextAvail.toNat &&
          s.nextUsed == stPerm.nextUsed.toNat &&
          s.lastCheckedUsed == stPerm.lastCheckedUsed.toNat &&
          s.completedSinceCheck == stPerm.completedSinceCheck &&
          s.inFlightCount == stPerm.inFlight.length &&
          s.needsReset == stPerm.needsReset &&
          s.lastTag == permTag
        if permMatch then
          .filteredShouldOrMay "amb01_permissive_trace_accepted"
        else if s.needsReset == false &&
                s.nextAvail == stPerm.nextAvail.toNat &&
                s.inFlightCount == stPerm.inFlight.length &&
                s.lastTag == "SPURIOUS" then
          .filteredShouldOrMay "amb01_permissive_trace_spurious_followup"
        else
          .trueBugConformance "amb01_split_trace_state_mismatch"
      else if !s.needsReset then
        .trueBugConformance "split_trace_unlatched_driver_fault"
      else
        .trueBugConformance "split_trace_post_fault_state_mismatch"

/-- Check whether the final Packed trace step was a multi-lap `DESC` notification (`size ≤ completed < 2*size`). -/
def packedTraceEndedMultiLapDesc
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) (acts : List PackedQueueAction) : Bool :=
  match acts.reverse with
  | (.checkUsedNotify .Desc _) :: revPrefix =>
    let (stPre, _) := runPackedQueueTrace pol ram (initPackedDevState cfg) revPrefix.reverse
    !stPre.needsReset && decide (cfg.size ≥ 2) &&
    decide (cfg.size ≤ stPre.completedSinceCheck) &&
    decide (stPre.completedSinceCheck < 2 * cfg.size)
  | _ => false

/-- Check whether the final Packed trace step had reserved mode (`RingEventMode.Reserved`). -/
def packedTraceEndedReservedMode (acts : List PackedQueueAction) : Bool :=
  match acts.getLast? with
  | some (.checkUsedNotify .Reserved _) => true
  | _ => false

/-- Tag-free Packed stateful queue trace adjudication (`T13`).
    Compares against both `pol` (strict) and `AMB-01` permissive policy without any generator tags. -/
def adjudicatePackedTrace
    (prof : QueueCapabilityProfile)
    (pol : QueuePolicy)
    (ram : RamLayout)
    (cfg : VqConfig)
    (acts : List PackedQueueAction)
    (sut : SutPackedTraceResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .ok s =>
    let (stStrict, outsStrict) := runPackedQueueTrace pol ram (initPackedDevState cfg) acts
    let strictTag := (outsStrict.getLast?.map packedOutcomeTag).getD "NONE"
    let stateCoreEq :=
      s.availIdx == stStrict.availCursor.index &&
      s.availWrap == stStrict.availCursor.wrapCounter &&
      s.usedIdx == stStrict.usedCursor.index &&
      s.usedWrap == stStrict.usedCursor.wrapCounter &&
      s.completedSinceCheck == stStrict.completedSinceCheck &&
      s.inFlightCount == stStrict.inFlight.length &&
      s.needsReset == stStrict.needsReset
    if stateCoreEq && s.lastTag == strictTag then
      .conformant
    else if !stStrict.needsReset then
      if strictTag == "NOTIFY_1" && s.lastTag == "NOTIFY_0" then
        .trueBugConformance "packed_trace_lost_must_notification"
      else if stateCoreEq && strictTag == "NOTIFY_0" && s.lastTag == "NOTIFY_1" then
        if packedTraceEndedReservedMode acts then
          .filteredShouldOrMay "packed_reserved_event_flags_treated_as_enable"
        else if prof.conservativeMultiLapNotify && packedTraceEndedMultiLapDesc pol ram cfg acts then
          .filteredShouldOrMay "packed_multilap_conservative_notify"
        else if prof.allowSpuriousOnShouldNot then
          .filteredShouldOrMay "packed_trace_conservative_notify_on_should_not"
        else
          .trueBugConformance "packed_trace_unexpected_notify"
      else
        .trueBugConformance "angelic_packed_trace_state_mismatch"
    else
      let permPol : QueuePolicy := {
        pol with chainPolicy := { pol.chainPolicy with zeroLenReadAfterWriteIsViolation := false }
      }
      let (stPerm, outsPerm) := runPackedQueueTrace permPol ram (initPackedDevState cfg) acts
      let permTag := (outsPerm.getLast?.map packedOutcomeTag).getD "NONE"
      if !stPerm.needsReset && prof.amb01Permissive then
        let permMatch :=
          s.availIdx == stPerm.availCursor.index &&
          s.availWrap == stPerm.availCursor.wrapCounter &&
          s.usedIdx == stPerm.usedCursor.index &&
          s.usedWrap == stPerm.usedCursor.wrapCounter &&
          s.completedSinceCheck == stPerm.completedSinceCheck &&
          s.inFlightCount == stPerm.inFlight.length &&
          s.needsReset == stPerm.needsReset &&
          s.lastTag == permTag
        if permMatch then
          .filteredShouldOrMay "amb01_permissive_trace_accepted"
        else if s.needsReset == false &&
                s.availIdx == stPerm.availCursor.index &&
                s.availWrap == stPerm.availCursor.wrapCounter &&
                s.inFlightCount == stPerm.inFlight.length &&
                (s.lastTag == "NO_AVAIL" || s.lastTag == "SPURIOUS") then
          .filteredShouldOrMay "amb01_permissive_trace_followup"
        else
          .trueBugConformance "amb01_packed_trace_state_mismatch"
      else if !s.needsReset then
        .trueBugConformance "packed_trace_unlatched_driver_fault"
      else
        .trueBugConformance "packed_trace_post_fault_state_mismatch"

/-- Tag-free M2 Host-Safety oracle for concurrent / TOCTOU descriptor-walk tests.
    When a guest concurrently mutates descriptor-table memory mid-walk, any valid rejection or
    memory-safe bounded descriptor list is permitted; ONLY host crashes/asserts/panics,
    malformed responses, or out-of-RAM / overflowing host ranges are reported as `TRUE_BUG_M2`.
    This guarantees 0 false positives by construction for concurrent shared-memory mutations. -/
def adjudicateToctouM2
    (ram : RamLayout) (sut : SutChainResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"toctou_sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"toctou_sut_malformed:{raw}"
  | .ok sutRd sutWr _ =>
    if !sutRangesSafe ram sutRd sutWr then
      .trueBugHostSafety "toctou_unmapped_or_overflow_range"
    else
      .conformant
  | .err _ => .conformant

/-! ## 6. Machine-Checked Soundness Theorems (Anti-False-Negative Guarantees) -/

/-- No capability profile can ever filter out a lost `MUST` notification. -/
@[oasis_helper] theorem adjudicateNotify_never_filters_must_loss (prof : QueueCapabilityProfile) :
    (adjudicateNotify prof .mustNotify (.notify false)).isBug = true := by
  rfl

/-- No capability profile can ever filter out a SUT panic on notification. -/
@[oasis_helper] theorem adjudicateNotify_never_filters_panic (prof : QueueCapabilityProfile)
    (ob : NotifyObligation) (msg : String) :
    (adjudicateNotify prof ob (.panic msg)).isSafetyBug = true := by
  rfl

/-- No capability profile can ever filter out a SUT panic on Split layout validation. -/
@[oasis_helper] theorem adjudicateSplitLayout_never_filters_panic (prof : QueueCapabilityProfile)
    (cfg : VqConfig) (ram : RamLayout) (msg : String) :
    (adjudicateSplitLayout prof cfg ram (.panic msg)).isSafetyBug = true := by
  rfl

/-- If a Split layout fails a normative check other than `AMB-07` ring overlap (e.g., non-power-of-two
    size, unaligned address, or out-of-RAM), accepting it is ALWAYS flagged as a true conformance bug. -/
@[oasis_helper] theorem adjudicateSplitLayout_never_filters_non_amb07_invalid_accept
    (prof : QueueCapabilityProfile) (cfg : VqConfig) (ram : RamLayout)
    (hBad : (decide (cfg.size ≤ MAX_QUEUE_SIZE) &&
             isPowerOfTwo cfg.size &&
             (cfg.descAddr % 16 == 0) &&
             (cfg.driverAreaAddr % 2 == 0) &&
             (cfg.deviceAreaAddr % 4 == 0) &&
             ram.validRange cfg.splitDescArea &&
             ram.validRange cfg.splitAvailArea &&
             ram.validRange cfg.splitUsedArea) = false) :
    (adjudicateSplitLayout prof cfg ram (.boolVal true)).isBug = true := by
  unfold adjudicateSplitLayout VqConfig.splitWF
  simp only [hBad, Bool.false_and, Bool.not_false, Bool.true_and]
  rfl

/-- If a Packed layout fails a normative check other than `AMB-07` ring overlap, accepting it is
    ALWAYS flagged as a true conformance bug. -/
@[oasis_helper] theorem adjudicatePackedLayout_never_filters_non_amb07_invalid_accept
    (prof : QueueCapabilityProfile) (cfg : VqConfig) (ram : RamLayout)
    (hBad : (decide (cfg.size > 0) &&
             decide (cfg.size ≤ MAX_QUEUE_SIZE) &&
             (cfg.descAddr % 16 == 0) &&
             (cfg.driverAreaAddr % 4 == 0) &&
             (cfg.deviceAreaAddr % 4 == 0) &&
             ram.validRange cfg.packedDescArea &&
             ram.validRange cfg.packedDriverArea &&
             ram.validRange cfg.packedDeviceArea) = false) :
    (adjudicatePackedLayout prof cfg ram (.boolVal true)).isBug = true := by
  unfold adjudicatePackedLayout VqConfig.packedWF
  simp only [hBad, Bool.false_and, Bool.not_false, Bool.true_and]
  rfl

/-- No capability profile can ever filter out a SUT panic on Split chain walk. -/
@[oasis_helper] theorem adjudicateSplitChain_never_filters_panic
    (prof : QueueCapabilityProfile) (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle) (head : Nat) (msg : String) :
    (adjudicateSplitChain prof cfg ram rd head (.panic msg)).isSafetyBug = true := by
  rfl

/-- M2 Host-Safety Dominance: even on Demonic / invalid driver inputs, if a SUT returns an unmapped
    or overflowing guest physical range, the arbiter ALWAYS reports an M2 host-safety bug. -/
@[oasis_helper] theorem adjudicateSplitChain_never_filters_unmapped_range
    (prof : QueueCapabilityProfile) (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle) (head : Nat)
    (sutRd sutWr : List GuestRange) (sutTot : Nat)
    (hUnsafe : sutRangesSafe ram sutRd sutWr = false) :
    (adjudicateSplitChain prof cfg ram rd head (.ok sutRd sutWr sutTot)).isSafetyBug = true := by
  simp [adjudicateSplitChain, hUnsafe, ArbiterVerdict.isSafetyBug]

/-- M3 Conformance Soundness: on any Angelic Split chain (`chainSpec (.oasis true) = .ok vc`),
    if a SUT accepts the chain with a framing-inequivalent range list or wrong `totalBytes`,
    the arbiter ALWAYS reports a true bug. -/
@[oasis_helper] theorem adjudicateSplitChain_angelic_mismatch_is_bug
    (prof : QueueCapabilityProfile) (cfg : VqConfig) (ram : RamLayout)
    (rd : SplitDescOracle) (head : Nat) (vc : ValidatedChain)
    (hSpec : chainSpec (.oasis true) cfg ram rd head = .ok vc)
    (sutRd sutWr : List GuestRange) (sutTot : Nat)
    (hMismatch : (framingEquivRanges sutRd vc.readable &&
                  framingEquivRanges sutWr vc.writable &&
                  sutTot == vc.totalBytes) = false) :
    (adjudicateSplitChain prof cfg ram rd head (.ok sutRd sutWr sutTot)).isBug = true := by
  unfold adjudicateSplitChain
  cases hSafe : sutRangesSafe ram sutRd sutWr
  · simp [hSafe, ArbiterVerdict.isBug]
  · simp only [hSafe, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hSpec]
    have hNotExact : (sutRd == vc.readable && sutWr == vc.writable && sutTot == vc.totalBytes) = false := by
      cases hEx : (sutRd == vc.readable && sutWr == vc.writable && sutTot == vc.totalBytes)
      · rfl
      · simp only [Bool.and_eq_true, beq_iff_eq] at hEx
        rcases hEx with ⟨⟨h1, h2⟩, h3⟩
        subst h1; subst h2; subst h3
        simp [framingEquivRanges] at hMismatch
    simp [hNotExact, hMismatch, ArbiterVerdict.isBug]

/-- M2 Host-Safety Dominance on Packed chains: panics are always M2 safety bugs. -/
@[oasis_helper] theorem adjudicatePackedChain_never_filters_panic
    (prof : QueueCapabilityProfile) (cfg : VqConfig) (ram : RamLayout)
    (dirRd : PackedDescOracle) (indRd : PackedIndirectOracle) (avail : PackedIndex)
    (msg : String) :
    (adjudicatePackedChain prof cfg ram dirRd indRd avail (.panic msg)).isSafetyBug = true := by
  rfl

/-- M2 Host-Safety Dominance on Packed chains: unmapped/overflowing ranges are always M2 safety bugs. -/
@[oasis_helper] theorem adjudicatePackedChain_never_filters_unmapped_range
    (prof : QueueCapabilityProfile) (cfg : VqConfig) (ram : RamLayout)
    (dirRd : PackedDescOracle) (indRd : PackedIndirectOracle) (avail : PackedIndex)
    (sutRd sutWr : List GuestRange) (sutTot sutBid : Nat)
    (hUnsafe : sutRangesSafe ram sutRd sutWr = false) :
    (adjudicatePackedChain prof cfg ram dirRd indRd avail (.ok sutRd sutWr sutTot sutBid)).isSafetyBug = true := by
  simp [adjudicatePackedChain, hUnsafe, ArbiterVerdict.isSafetyBug]

/-- Acceptance of a Packed chain whose mid-chain descriptor is not available (§2.8.6)
    is NEVER filtered out under any capability profile. -/
@[oasis_helper] theorem adjudicatePackedChain_never_filters_mid_chain_unavail_accept
    (prof : QueueCapabilityProfile) (cfg : VqConfig) (ram : RamLayout)
    (dirRd : PackedDescOracle) (indRd : PackedIndirectOracle) (avail : PackedIndex)
    (s1 i1 s2 i2 : Nat)
    (hStrict : packedChainSpecWithIndirect (.oasis true) cfg ram dirRd indRd avail =
                 .error (.midChainNotAvailable s1 i1))
    (hPerm : packedChainSpecWithIndirect (.oasis false) cfg ram dirRd indRd avail =
               .error (.midChainNotAvailable s2 i2))
    (sutRd sutWr : List GuestRange) (sutTot sutBid : Nat) :
    (adjudicatePackedChain prof cfg ram dirRd indRd avail (.ok sutRd sutWr sutTot sutBid)).isBug = true := by
  unfold adjudicatePackedChain
  cases hSafe : sutRangesSafe ram sutRd sutWr
  · simp [hSafe, ArbiterVerdict.isBug]
  · simp [hSafe, hStrict, hPerm, ArbiterVerdict.isBug]

/-- Panics on Split stateful traces are always M2 safety bugs. -/
@[oasis_helper] theorem adjudicateSplitTrace_never_filters_panic
    (prof : QueueCapabilityProfile) (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) (acts : List SplitQueueAction) (msg : String) :
    (adjudicateSplitTrace prof pol ram cfg acts (.panic msg)).isSafetyBug = true := by
  rfl

/-- Panics on Packed stateful traces are always M2 safety bugs. -/
@[oasis_helper] theorem adjudicatePackedTrace_never_filters_panic
    (prof : QueueCapabilityProfile) (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) (acts : List PackedQueueAction) (msg : String) :
    (adjudicatePackedTrace prof pol ram cfg acts (.panic msg)).isSafetyBug = true := by
  rfl

/-- On any Angelic Split trace ending with `NOTIFY_1` (`MUST`), a SUT returning `NOTIFY_0`
    is ALWAYS flagged as a true conformance bug under any capability profile. -/
@[oasis_helper] theorem adjudicateSplitTrace_never_filters_must_notify_loss
    (prof : QueueCapabilityProfile) (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) (acts : List SplitQueueAction) (s : SutSplitTraceState)
    (hNoReset : (runSplitQueueTrace pol ram (initSplitDevState cfg) acts).1.needsReset = false)
    (hStrictNotify : ((runSplitQueueTrace pol ram (initSplitDevState cfg) acts).2.getLast?.map
                        splitOutcomeTag).getD "NONE" = "NOTIFY_1")
    (hSutLost : s.lastTag = "NOTIFY_0") :
    (adjudicateSplitTrace prof pol ram cfg acts (.ok s)).isBug = true := by
  unfold adjudicateSplitTrace
  simp only [hNoReset, hStrictNotify, hSutLost, Bool.not_false, ↓reduceIte]
  have hne : ("NOTIFY_0" == "NOTIFY_1") = false := rfl
  simp [hne, ArbiterVerdict.isBug]

/-- TOCTOU M2 Host-Safety Dominance: panics/asserts under concurrent mutation are ALWAYS M2 bugs. -/
@[oasis_helper] theorem adjudicateToctouM2_never_filters_panic (ram : RamLayout) (msg : String) :
    (adjudicateToctouM2 ram (.panic msg)).isSafetyBug = true := by
  rfl

/-- TOCTOU M2 Host-Safety Dominance: unmapped or overflowing ranges returned under concurrent
    mutation are ALWAYS M2 bugs. -/
@[oasis_helper] theorem adjudicateToctouM2_never_filters_unmapped_range
    (ram : RamLayout) (sutRd sutWr : List GuestRange) (sutTot : Nat)
    (hUnsafe : sutRangesSafe ram sutRd sutWr = false) :
    (adjudicateToctouM2 ram (.ok sutRd sutWr sutTot)).isSafetyBug = true := by
  simp [adjudicateToctouM2, hUnsafe, ArbiterVerdict.isSafetyBug]

/-- TOCTOU M2 Zero-FP Guarantee: safely rejecting a concurrently mutated descriptor table is
    NEVER reported as a bug. -/
@[oasis_helper] theorem adjudicateToctouM2_zero_fp_on_safe_err (ram : RamLayout) (errTag : String) :
    (adjudicateToctouM2 ram (.err errTag)).isBug = false := by
  rfl

/-! ## 7. Reachable Deep-Prefix Trace Generation via `CoupledQueue` -/

/-- Simple deterministic 64-bit LCG step for reproducible reachable trace synthesis. -/
def lcgNext (s : Nat) : Nat :=
  (s * 6364136223846793005 + 1442695040888963407) % U64_MOD

private def splitWireOfPopped
    (wBefore : SplitCoupledWorld) (headIdx : BitVec 16) : Option String :=
  match wBefore.ring.descTable[headIdx.toNat]? with
  | none => none
  | some headDesc =>
    if !headDesc.hasNext then
      some s!"P:{wBefore.ring.availIdx.toNat}:{headIdx.toNat}:{headDesc.addr.toNat}:{headDesc.len.toNat}:{headDesc.flags.toNat}"
    else
      let rec collect (fuel : Nat) (idx : Nat) (acc : List String) : List String :=
        match fuel with
        | 0 => acc.reverse
        | fuel' + 1 =>
          match wBefore.ring.descTable[idx]? with
          | none => acc.reverse
          | some d =>
            let tok := s!"{idx},{d.addr.toNat},{d.len.toNat},{d.flags.toNat},{d.next.toNat}"
            if d.hasNext then collect fuel' d.next.toNat (tok :: acc)
            else (tok :: acc).reverse
      let parts := collect wBefore.dev.cfg.size headIdx.toNat []
      some s!"PM:{wBefore.ring.availIdx.toNat}:{headIdx.toNat}:{String.intercalate "+" parts}:NONE"

/-- Generate a 100% reachable, OASIS-conforming Split device trace prefix directly by stepping
    the verified closed-loop `SplitCoupledWorld` (`stepSplitCoupled`) for `steps` transitions.
    Produces deep states with out-of-order completions, multi-descriptor chains, and notification
    cycles without fabricating unreachable internal queue states. -/
def genCoupledSplitPrefix
    (seed : Nat) (size : Nat) (eventIdx : Bool) (steps : Nat) : List String :=
  let cfg : VqConfig := {
    size           := size
    descAddr       := 0x1000
    driverAreaAddr := if size > 128 then 0x400000 else 0x3000
    deviceAreaAddr := if size > 128 then 0x800000 else 0x4000
    features       := { eventIdx := eventIdx }
  }
  let ram : RamLayout := { ranges := [⟨0x0, 0x1000_0000⟩] }
  let pol := QueuePolicy.oasisStrict
  let rec go (rem : Nat) (rng : Nat) (w : SplitCoupledWorld) (bufCursor : Nat) (acc : List String)
      : List String :=
    match rem with
    | 0 => acc.reverse
    | rem' + 1 =>
      let r1 := lcgNext rng
      let r2 := lcgNext r1
      let r3 := lcgNext r2
      let hasFree := w.drv.freeSlots.length ≥ 1 && w.dev.inFlight.length < size
      let hasInFlight := !w.dev.inFlight.isEmpty
      let hasUnnotified := w.dev.completedSinceCheck > 0
      let choice := (r1 / 65536) % 10
      if hasInFlight && (choice < 4 || !hasFree) then
        -- Out-of-order completion: pick any in-flight request
        let idx := (r2 / 65536) % w.dev.inFlight.length
        match w.dev.inFlight[idx]? with
        | none => go rem' r3 w bufCursor acc
        | some req =>
          let bw := if req.writableCap == 0 then 0 else ((r3 / 65536) % (req.writableCap + 1))
          let (w1, out1) := stepSplitCoupled pol ram w (.devCompleteById req.headIdx bw)
          let (w2, _) := stepSplitCoupled pol ram w1 .drvConsumeUsed
          match out1 with
          | .devStep (.completed _ _) =>
            go rem' r3 w2 bufCursor (s!"C:{req.headIdx.toNat}:{bw}" :: acc)
          | _ =>
            go rem' r3 w2 bufCursor acc
      else if hasUnnotified && choice == 4 then
        let af : BitVec 16 := if eventIdx then 0 else BitVec.ofNat 16 ((r2 / 65536) % 2)
        let delta := (r3 / 65536) % 4
        let ue : BitVec 16 := w.dev.nextUsed - BitVec.ofNat 16 delta
        let (w1, _) := stepSplitCoupled pol ram w (.drvSetUsedNotifyHints af ue)
        let (w2, out2) := stepSplitCoupled pol ram w1 .devCheckUsedNotify
        match out2 with
        | .devStep (.notified _) =>
          go rem' r3 w2 bufCursor (s!"N:{af.toNat}:{ue.toNat}" :: acc)
        | _ =>
          go rem' r3 w2 bufCursor acc
      else if hasFree then
        -- Publish a 1..min(3, free) descriptor chain via `stepSplitCoupled` and immediately pop it.
        let maxK := min 3 w.drv.freeSlots.length
        let k := 1 + ((r2 / 65536) % maxK)
        let nRd := (r3 / 65536) % (k + 1)
        let baseGpa := 0x10000 + 0x400 * (bufCursor % 160)
        let mkRanges (startIdx count : Nat) : List GuestRange :=
          (List.range count).map (fun j =>
            { addr := baseGpa + 0x80 * (startIdx + j), len := 64 })
        let rdRanges := mkRanges 0 nRd
        let wrRanges := mkRanges nRd (k - nRd)
        let (w1, out1) := stepSplitCoupled pol ram w (.drvPublishDirect rdRanges wrRanges)
        match out1 with
        | .drvPublished hd =>
          let (w2, out2) := stepSplitCoupled pol ram w1 .devPopAvail
          match out2, splitWireOfPopped w1 hd with
          | .devStep (.popped _), some wire =>
            go rem' r3 w2 (bufCursor + 1) (wire :: acc)
          | _, _ =>
            go rem' r3 w2 (bufCursor + 1) acc
        | _ =>
          go rem' r3 w (bufCursor + 1) acc
      else
        go rem' r3 w bufCursor acc
  go steps (seed + 1) (initSplitCoupledWorld cfg) 0 []

private def packedWireOfPopped
    (wBefore : PackedCoupledWorld) (slotsCount : Nat) : Option String :=
  let sz := wBefore.dev.cfg.size
  let startCur := wBefore.dev.availCursor
  if slotsCount == 0 then none
  else if slotsCount == 1 then
    match wBefore.ring.descRing[startCur.index]? with
    | none => none
    | some d =>
      some s!"P:{startCur.index}:{d.addr.toNat}:{d.len.toNat}:{d.id.toNat}:{d.flags.toNat}"
  else
    let rec collect (k : Nat) (cur : PackedIndex) (acc : List String) : Option (List String) :=
      match k with
      | 0 => some acc.reverse
      | k' + 1 =>
        match wBefore.ring.descRing[cur.index]? with
        | none => none
        | some d =>
          let tok := s!"{cur.index},{d.addr.toNat},{d.len.toNat},{d.id.toNat},{d.flags.toNat}"
          collect k' (cur.stepOne sz) (tok :: acc)
    match collect slotsCount startCur [] with
    | none => none
    | some parts => some s!"PM:{String.intercalate "+" parts}:NONE"

/-- Generate a 100% reachable, OASIS-conforming Packed device trace prefix (supporting arbitrary
    non-power-of-two ring sizes and multi-lap wrap counters) directly via `stepPackedCoupled`. -/
def genCoupledPackedPrefix
    (seed : Nat) (size : Nat) (steps : Nat) : List String :=
  let cfg : VqConfig := {
    size           := size
    descAddr       := 0x1000
    driverAreaAddr := if size > 128 then 0x400000 else 0x3000
    deviceAreaAddr := if size > 128 then 0x800000 else 0x3010
    features       := { eventIdx := true, ringPacked := true }
  }
  let ram : RamLayout := { ranges := [⟨0x0, 0x1000_0000⟩] }
  let pol := QueuePolicy.oasisStrict
  let rec go (rem : Nat) (rng : Nat) (w : PackedCoupledWorld) (nextBid : Nat) (bufCursor : Nat)
      (acc : List String) : List String :=
    match rem with
    | 0 => acc.reverse
    | rem' + 1 =>
      let r1 := lcgNext rng
      let r2 := lcgNext r1
      let r3 := lcgNext r2
      let freeSlots := size - w.drv.usedSlotsInRing
      let hasFree := freeSlots ≥ 1 && w.dev.inFlight.length < size
      let hasInFlight := !w.dev.inFlight.isEmpty
      let hasUnnotified := w.dev.completedSinceCheck > 0
      let choice := (r1 / 65536) % 10
      if hasInFlight && (choice < 4 || !hasFree) then
        let idx := (r2 / 65536) % w.dev.inFlight.length
        match w.dev.inFlight[idx]? with
        | none => go rem' r3 w nextBid bufCursor acc
        | some req =>
          let bw := if req.writableCap == 0 then 0 else ((r3 / 65536) % (req.writableCap + 1))
          let (w1, out1) := stepPackedCoupled pol ram w (.devCompleteById req.bufferId bw)
          let (w2, _) := stepPackedCoupled pol ram w1 .drvConsumeUsed
          match out1 with
          | .devStep (.completed _ _ _) =>
            go rem' r3 w2 nextBid bufCursor (s!"C:{req.bufferId}:{bw}" :: acc)
          | _ =>
            go rem' r3 w2 nextBid bufCursor acc
      else if hasUnnotified && choice == 4 then
        let modeCode := (r2 / 65536) % 3
        let mode : RingEventMode :=
          match modeCode with
          | 0 => .Enable
          | 1 => .Disable
          | _ => .Desc
        let eIdx := if size == 0 then 0 else (r3 / 65536) % size
        let eWrap := ((r3 / 16777216) % 2) == 1
        let evOff : PackedIndex := { index := eIdx, wrapCounter := eWrap }
        let (w1, _) := stepPackedCoupled pol ram w (.drvSetEventSuppression mode evOff)
        let (w2, out2) := stepPackedCoupled pol ram w1 .devCheckUsedNotify
        let wBit := if eWrap then "1" else "0"
        match out2 with
        | .devStep (.notified _) =>
          go rem' r3 w2 nextBid bufCursor (s!"N:{modeCode}:{eIdx}:{wBit}" :: acc)
        | _ =>
          go rem' r3 w2 nextBid bufCursor acc
      else if hasFree then
        let maxK := min 3 freeSlots
        let k := 1 + ((r2 / 65536) % maxK)
        let nRd := (r3 / 65536) % (k + 1)
        let baseGpa := 0x10000 + 0x400 * (bufCursor % 160)
        let mkRanges (startIdx count : Nat) : List GuestRange :=
          (List.range count).map (fun j =>
            { addr := baseGpa + 0x80 * (startIdx + j), len := 64 })
        let rdRanges := mkRanges 0 nRd
        let wrRanges := mkRanges nRd (k - nRd)
        let bid := 1 + (nextBid % 60000)
        let (w1, out1) := stepPackedCoupled pol ram w (.drvPublishDirect bid rdRanges wrRanges)
        match out1 with
        | .drvPublished _ _ =>
          let (w2, out2) := stepPackedCoupled pol ram w1 .devPopAvail
          match out2, packedWireOfPopped w1 k with
          | .devStep (.popped _), some wire =>
            go rem' r3 w2 (nextBid + 1) (bufCursor + 1) (wire :: acc)
          | _, _ =>
            go rem' r3 w2 (nextBid + 1) (bufCursor + 1) acc
        | _ =>
          go rem' r3 w (nextBid + 1) (bufCursor + 1) acc
      else
        go rem' r3 w nextBid bufCursor acc
  go steps (seed + 1) (initPackedCoupledWorld cfg) 0 0 []

/-! ## 8. Stateful Packed Notification Trace Adjudication (`T11`) & Soundness -/

inductive SutPackedNotifyTraceResp where
  | ok (bits : List Bool)
  | panic (msg : String)
  | malformed (raw : String)
  deriving DecidableEq, Repr

/-- Tag-free adjudication of multi-step Packed stateful notification traces (`T11`). -/
def adjudicatePackedStatefulTrace
    (prof : QueueCapabilityProfile)
    (rsz : Nat)
    (steps : List (Nat × RingEventMode × Nat × Bool))
    (sut : SutPackedNotifyTraceResp) : ArbiterVerdict :=
  match sut with
  | .panic msg     => .trueBugHostSafety s!"sut_panic:{msg}"
  | .malformed raw => .trueBugHostSafety s!"sut_malformed:{raw}"
  | .ok sutBits =>
    let expected := evalPackedNotifyTraceSteps rsz steps
    if sutBits.length != expected.length then
      .trueBugConformance "packed_stateful_trace_step_count_mismatch"
    else
      let rec check (sawShould : Bool) (sawMay : Bool)
          : List (Bool × NotifyObligation) → List Bool → ArbiterVerdict
        | [], [] =>
          if sawShould then .filteredShouldOrMay "packed_stateful_conservative_notify_on_should_not"
          else if sawMay then .filteredShouldOrMay "packed_stateful_reserved_mode_may"
          else .conformant
        | (_, ob) :: erest, sb :: srest =>
          match ob with
          | .mustNotify =>
            if sb then check sawShould sawMay erest srest
            else .trueBugConformance "packed_stateful_trace_lost_must_notification"
          | .shouldNotNotify =>
            if !sb then check sawShould sawMay erest srest
            else if prof.allowSpuriousOnShouldNot then
              check true sawMay erest srest
            else
              .trueBugConformance "packed_stateful_trace_spurious_notify_disallowed"
          | .mayNotify =>
            check sawShould true erest srest
        | _, _ => .trueBugConformance "packed_stateful_trace_step_count_mismatch"
      check false false expected sutBits

/-- Panics on Packed stateful notification traces are always M2 safety bugs. -/
@[oasis_helper] theorem adjudicatePackedStatefulTrace_never_filters_panic
    (prof : QueueCapabilityProfile) (rsz : Nat)
    (steps : List (Nat × RingEventMode × Nat × Bool)) (msg : String) :
    (adjudicatePackedStatefulTrace prof rsz steps (.panic msg)).isSafetyBug = true := by
  rfl

/-! ## 9. Profile & Wire Command Parsing for Standalone Arbitration -/

/-- Parse a declarative capability profile string `oasis[,flag...]`. -/
def parseProfileSpec (spec : String) : Option QueueCapabilityProfile :=
  let toks := (trimToken spec).splitOn ","
  match toks with
  | [] => none
  | base :: mods =>
    if trimToken base != "oasis" && trimToken base != "strict" then none
    else
      mods.foldlM (fun p raw =>
        let m := trimToken raw
        if m.isEmpty then some p
        else if m.startsWith "max_size=" then
          match (parseNatM ((m.drop 9).toString)).toOption with
          | some k => if k > 0 && k ≤ MAX_QUEUE_SIZE then some { p with maxQueueSize := k } else none
          | none   => none
        else if m == "reject_zero_len" then some { p with rejectZeroLenDesc := true }
        else if m == "reject_zero_total" then some { p with rejectZeroTotalLen := true }
        else if m == "reject_reserved_flags" then some { p with rejectReservedDescBits := true }
        else if m == "reject_null_ring" then some { p with rejectNullRingAddr := true }
        else if m == "single_region_rings" then some { p with singleRegionRings := true }
        else if m == "single_region_bufs" then some { p with singleRegionBuffers := true }
        else if m == "no_indirect" then some { p with supportsIndirect := false }
        else if m == "amb01_perm" then some { p with amb01Permissive := true }
        else if m == "no_spurious_should_not" then some { p with allowSpuriousOnShouldNot := false }
        else if m == "conservative_multilap" then some { p with conservativeMultiLapNotify := true }
        else if m == "allow_ignore_no_interrupt" then some { p with allowIgnoreNoInterruptFlag := true }
        else none
      ) {}

def isPanicLikeResp (raw : String) : Bool :=
  let t := trimToken raw
  t.startsWith "PANIC" || t.startsWith "ABORT" || t.startsWith "CRASH" ||
  t.startsWith "ERR|ASSERT" || t.startsWith "ERR|ASAN" || t.startsWith "ERR|UBSAN" ||
  t.contains "ASSERT" || t.contains "PANIC"

def parseSutNotifyResp (raw : String) : SutNotifyResp :=
  let t := trimToken raw
  if isPanicLikeResp t then .panic t
  else match t with
  | "RES|1" => .notify true
  | "RES|0" => .notify false
  | _       => .malformed t

def parseSutBoolResp (raw : String) : SutBoolResp :=
  let t := trimToken raw
  if isPanicLikeResp t then .panic t
  else match t with
  | "RES|1" => .boolVal true
  | "RES|0" => .boolVal false
  | _       => .malformed t

def parseSutChainResp (raw : String) : SutChainResp :=
  let t := trimToken raw
  if isPanicLikeResp t then .panic t
  else
    match t.splitOn "|" with
    | ["RES", "OK", rdS, wrS, totS] =>
      match (parseRangesM rdS).toOption, (parseRangesM wrS).toOption, (parseNatM totS).toOption with
      | some rd, some wr, some tot => .ok rd wr tot
      | _, _, _ => .malformed t
    | "RES" :: "ERR" :: rest =>
      .err (String.intercalate "|" rest)
    | _ => .malformed t

def parseSutIndChainResp (raw : String) : SutIndChainResp :=
  let t := trimToken raw
  if isPanicLikeResp t then .panic t
  else
    match t.splitOn "|" with
    | ["RES", "OK", rS, wS, totS, stS] =>
      match (parseNatM rS).toOption, (parseNatM wS).toOption,
            (parseNatM totS).toOption, (parseNatM stS).toOption with
      | some r, some w, some tot, some st => .ok r w tot st
      | _, _, _, _ => .malformed t
    | "RES" :: "ERR" :: rest =>
      .err (String.intercalate "|" rest)
    | _ => .malformed t

def parseSutPackedChainResp (raw : String) : SutPackedChainResp :=
  let t := trimToken raw
  if isPanicLikeResp t then .panic t
  else
    match t.splitOn "|" with
    | ["RES", "OK", rdS, wrS, totS, bidS] =>
      match (parseRangesM rdS).toOption, (parseRangesM wrS).toOption,
            (parseNatM totS).toOption, (parseNatM bidS).toOption with
      | some rd, some wr, some tot, some bid => .ok rd wr tot bid
      | _, _, _, _ => .malformed t
    | "RES" :: "ERR" :: rest =>
      .err (String.intercalate "|" rest)
    | _ => .malformed t

def parseSutSplitTraceResp (raw : String) : SutSplitTraceResp :=
  let t := trimToken raw
  if isPanicLikeResp t then .panic t
  else
    match t.splitOn "|" with
    | ["RES", naS, nuS, lcuS, cntS, inflS, nrS, tagS] =>
      match (parseNatM naS).toOption, (parseNatM nuS).toOption,
            (parseNatM lcuS).toOption, (parseNatM cntS).toOption,
            (parseNatM inflS).toOption, (parseBool01M nrS).toOption with
      | some na, some nu, some lcu, some cnt, some infl, some nr =>
        .ok {
          nextAvail := na, nextUsed := nu, lastCheckedUsed := lcu,
          completedSinceCheck := cnt, inFlightCount := infl,
          needsReset := nr, lastTag := trimToken tagS
        }
      | _, _, _, _, _, _ => .malformed t
    | _ => .malformed t

def parseSutPackedTraceResp (raw : String) : SutPackedTraceResp :=
  let t := trimToken raw
  if isPanicLikeResp t then .panic t
  else
    match t.splitOn "|" with
    | ["RES", aiS, awS, uiS, uwS, cntS, inflS, nrS, tagS] =>
      match (parseNatM aiS).toOption, (parseBool01M awS).toOption,
            (parseNatM uiS).toOption, (parseBool01M uwS).toOption,
            (parseNatM cntS).toOption, (parseNatM inflS).toOption,
            (parseBool01M nrS).toOption with
      | some ai, some aw, some ui, some uw, some cnt, some infl, some nr =>
        .ok {
          availIdx := ai, availWrap := aw, usedIdx := ui, usedWrap := uw,
          completedSinceCheck := cnt, inFlightCount := infl,
          needsReset := nr, lastTag := trimToken tagS
        }
      | _, _, _, _, _, _, _ => .malformed t
    | _ => .malformed t

def parseSutPackedNotifyTraceResp (raw : String) : SutPackedNotifyTraceResp :=
  let t := trimToken raw
  if isPanicLikeResp t then .panic t
  else
    match t.splitOn "|" with
    | ["RES", bitsS] =>
      let toks := (trimToken bitsS).splitOn ","
      match (toks.mapM parseBool01M).toOption with
      | some bs => .ok bs
      | none    => .malformed t
    | _ => .malformed t

private def arbitrateOasisWireCommandM
    (prof : QueueCapabilityProfile) (wireCmd : String) (sutTrim : String) : ParseM String := do
  let ram256M : RamLayout := { ranges := [⟨0x0, 0x1000_0000⟩] }
  match (trimToken wireCmd).splitOn "|" with
  | ["VIRTQ_NEED_EVENT", evS, nwS, olS] =>
    let ev ← parseU16M evS
    let nw ← parseU16M nwS
    let ol ← parseU16M olS
    let expected := virtqNeedEvent ev nw ol
    let res :=
      match parseSutBoolResp sutTrim with
      | .panic msg => ArbiterVerdict.trueBugHostSafety s!"sut_panic:{msg}"
      | .malformed r => ArbiterVerdict.trueBugHostSafety s!"sut_malformed:{r}"
      | .boolVal b =>
        if b == expected then .conformant
        else .trueBugConformance "virtq_need_event_mismatch"
    .ok res.toWire

  | ["PACKED_CURSOR_ADVANCE", curS, wrapS, addS, szS] =>
    let cur ← parseNatM curS
    let wrap ← parseBool01M wrapS
    let addV ← parseNatM addS
    let sz ← parseNatM szS
    if isPanicLikeResp sutTrim then
      .ok (ArbiterVerdict.trueBugHostSafety s!"sut_panic:{sutTrim}").toWire
    else if sz == 0 then
      if sutTrim.startsWith "ERR|" then .ok ArbiterVerdict.conformant.toWire
      else .ok (ArbiterVerdict.trueBugConformance "packed_advance_size_zero_not_rejected").toWire
    else if sz >= U16_MOD || cur >= sz then
      .error .range
    else
      let next := ({ index := cur, wrapCounter := wrap } : PackedIndex).advanceClosed sz addV
      let expStr := s!"RES|{next.index}|{b2s next.wrapCounter}"
      if sutTrim == expStr then .ok ArbiterVerdict.conformant.toWire
      else if sutTrim == "ERR|RANGE" && sz > prof.maxQueueSize then
        .ok (ArbiterVerdict.filteredProfile "exceeds_device_max_queue_size").toWire
      else
        .ok (ArbiterVerdict.trueBugConformance "packed_cursor_advance_mismatch").toWire

  | ["SPLIT_NOTIFY", eiS, flS, ueS, oldS, numAddedS] =>
    let ei ← parseBool01M eiS
    let fl ← parseU16M flS
    let ue ← parseU16M ueS
    let oldN ← parseU16NatM oldS
    let numAdded ← parseNatM numAddedS
    let ob : NotifyObligation :=
      if numAdded == 0 then
        .shouldNotNotify
      else if ei && numAdded >= U16_MOD then
        .mustNotify
      else
        let old16 := BitVec.ofNat 16 oldN
        let new16 := BitVec.ofNat 16 (oldN + numAdded)
        splitUsedNotifyObligation { eventIdx := ei } fl ue new16 old16
    .ok (adjudicateNotify prof ob (parseSutNotifyResp sutTrim)).toWire

  | ["PACKED_NOTIFY_OBLIGATION", eiS, mS, szS, eS, ewS, oS, owS, nS, nwS] =>
    let ei ← parseBool01M eiS
    let m ← parseModeM mS
    let sz ← parseNatM szS
    let e ← parseNatM eS
    let ew ← parseBool01M ewS
    let o ← parseNatM oS
    let ow ← parseBool01M owS
    let n ← parseNatM nS
    let nw ← parseBool01M nwS
    if sz == 0 || sz >= U16_MOD || e >= sz || o >= sz || n >= sz then
      .error .range
    else
      let ob := packedNotifyObligation { eventIdx := ei } m sz ⟨e, ew⟩ ⟨o, ow⟩ ⟨n, nw⟩
      .ok (adjudicateNotify prof ob (parseSutNotifyResp sutTrim)).toWire

  | ["SPLIT_LAYOUT_WF", szS, descS, avS, usS, regS] =>
    let sz ← parseNatM szS
    let desc ← parseU64NatM descS
    let av ← parseU64NatM avS
    let us ← parseU64NatM usS
    let regs ← parseRangesM regS
    let cfg : VqConfig := { size := sz, descAddr := desc, driverAreaAddr := av, deviceAreaAddr := us }
    .ok (adjudicateSplitLayout prof cfg { ranges := regs } (parseSutBoolResp sutTrim)).toWire

  | ["PACKED_LAYOUT_WF", szS, descS, avS, usS, regS] =>
    let sz ← parseNatM szS
    let desc ← parseU64NatM descS
    let av ← parseU64NatM avS
    let us ← parseU64NatM usS
    let regs ← parseRangesM regS
    let cfg : VqConfig := {
      size := sz, descAddr := desc, driverAreaAddr := av, deviceAreaAddr := us,
      features := { ringPacked := true }
    }
    .ok (adjudicatePackedLayout prof cfg { ranges := regs } (parseSutBoolResp sutTrim)).toWire

  | ["SPLIT_CHAIN_WALK", szS, indS, headS, regS, descsS] =>
    let sz ← parseNatM szS
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let indF ← parseBool01M indS
      let head ← parseU16NatM headS
      let regs ← parseRangesM regS
      let descArr ← parseSplitTableM descsS
      let cfg : VqConfig := {
        size := sz, descAddr := 0, driverAreaAddr := 0x1000, deviceAreaAddr := 0x2000,
        features := { indirectDesc := indF }
      }
      let ram : RamLayout := { ranges := regs }
      let rd : SplitDescOracle := fun _ idx => descArr[idx]?
      .ok (adjudicateSplitChain prof cfg ram rd head (parseSutChainResp sutTrim)).toWire

  | ["SPLIT_INDIRECT_CHAIN_WALK", szS, indS, inOrdS, headS, dirS, indDescsS] =>
    let sz ← parseNatM szS
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let indF ← parseBool01M indS
      let inOrd ← parseBool01M inOrdS
      let head ← parseU16NatM headS
      let dirs ← parseSplitEntriesSepM ";" dirS
      let inds ← parseSplitEntriesSepM ";" indDescsS
      let cfg : VqConfig := {
        size := sz, descAddr := 0x1000,
        driverAreaAddr := if sz > 128 then 0x400000 else 0x3000,
        deviceAreaAddr := if sz > 128 then 0x800000 else 0x4000,
        features := { eventIdx := true, indirectDesc := indF, inOrder := inOrd }
      }
      .ok (adjudicateSplitIndirectChain prof cfg ram256M
        (oracleOfSplitList dirs) (oracleOfSplitList inds) head (parseSutIndChainResp sutTrim)).toWire

  | ["PACKED_CHAIN_WALK", szS, indS, avIdxS, avWrapS, regS, dirS, indTblS] =>
    let sz ← parseNatM szS
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let indF ← parseBool01M indS
      let avIdx ← parseU16NatM avIdxS
      let avWrap ← parseBool01M avWrapS
      let regs ← parseRangesM regS
      let dirArr ← parsePackedTableM dirS
      let indArr ← parsePackedTableM indTblS
      let cfg : VqConfig := {
        size := sz, descAddr := 0x1000,
        driverAreaAddr := if sz > 128 then 0x400000 else 0x3000,
        deviceAreaAddr := if sz > 128 then 0x800000 else 0x3010,
        features := { eventIdx := true, ringPacked := true, indirectDesc := indF }
      }
      let ram : RamLayout := { ranges := regs }
      let dirRd : PackedDescOracle := fun _ idx => dirArr[idx]?
      let indRd : PackedIndirectOracle := fun _ idx => indArr[idx]?
      .ok (adjudicatePackedChain prof cfg ram dirRd indRd ⟨avIdx, avWrap⟩ (parseSutPackedChainResp sutTrim)).toWire

  | ["SPLIT_QUEUE_TRACE", polS, szS, actsS] =>
    let (pol, feat) ← parseQueueTraceConfigM false polS
    let sz ← parseNatM szS
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let cleanActs := trimToken actsS
      let acts ← if cleanActs.isEmpty then .ok []
                 else (cleanActs.splitOn ";").mapM parseSplitTraceActionM
      let cfg : VqConfig := {
        size := sz, descAddr := 0x1000,
        driverAreaAddr := if sz > 128 then 0x400000 else 0x3000,
        deviceAreaAddr := if sz > 128 then 0x800000 else 0x4000,
        features := feat
      }
      .ok (adjudicateSplitTrace prof pol ram256M cfg acts (parseSutSplitTraceResp sutTrim)).toWire

  | ["PACKED_QUEUE_TRACE", polS, szS, actsS] =>
    let (pol, feat) ← parseQueueTraceConfigM true polS
    let sz ← parseNatM szS
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let cleanActs := trimToken actsS
      let acts ← if cleanActs.isEmpty then .ok []
                 else (cleanActs.splitOn ";").mapM (parsePackedTraceActionM sz)
      let cfg : VqConfig := {
        size := sz, descAddr := 0x1000,
        driverAreaAddr := if sz > 128 then 0x400000 else 0x3000,
        deviceAreaAddr := if sz > 128 then 0x800000 else 0x3010,
        features := feat
      }
      .ok (adjudicatePackedTrace prof pol ram256M cfg acts (parseSutPackedTraceResp sutTrim)).toWire

  | ["PACKED_STATEFUL_TRACE", rszS, stepsS] =>
    let rsz ← parseNatM rszS
    if rsz == 0 || rsz > MAX_QUEUE_SIZE then .error .range
    else
      let cleanSteps := trimToken stepsS
      if cleanSteps.isEmpty then .error .parse
      else
        let steps ← (cleanSteps.splitOn ";").mapM (parsePackedTraceStepM rsz)
        .ok (adjudicatePackedStatefulTrace prof rsz steps (parseSutPackedNotifyTraceResp sutTrim)).toWire

  | ["TOCTOU_SPLIT_WALK", szS, indS, headS, regS, descsS, trigS, gpaS, wS, xorS] =>
    let sz ← parseNatM szS
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let _ ← parseBool01M indS
      let _ ← parseU16NatM headS
      let regs ← parseRangesM regS
      let _ ← parseSplitTableM descsS
      let _ ← parseU32NatM trigS
      let _ ← parseU64NatM gpaS
      let _ ← parseU8NatM wS
      let _ ← parseU64NatM xorS
      .ok (adjudicateToctouM2 { ranges := regs } (parseSutChainResp sutTrim)).toWire

  | ["TOCTOU_PACKED_WALK", szS, indS, avIdxS, avWrapS, regS, dirS, indTblS, trigS, gpaS, wS, xorS] =>
    let sz ← parseNatM szS
    if sz == 0 || sz > MAX_QUEUE_SIZE then .error .range
    else
      let _ ← parseBool01M indS
      let _ ← parseU16NatM avIdxS
      let _ ← parseBool01M avWrapS
      let regs ← parseRangesM regS
      let _ ← parsePackedTableM dirS
      let _ ← parsePackedTableM indTblS
      let _ ← parseU32NatM trigS
      let _ ← parseU64NatM gpaS
      let _ ← parseU8NatM wS
      let _ ← parseU64NatM xorS
      .ok (adjudicateToctouM2 { ranges := regs } (parseSutChainResp sutTrim)).toWire

  | _ => .ok "ERR|UNSUPPORTED_ARBITRATE_CMD"

/-- Unified tag-free wire arbiter for pure OASIS commands.
    Takes a `QueueCapabilityProfile`, an unmodified OASIS wire command, and the raw SUT response,
    returning `ArbiterVerdict.toWire` (or `ERR|PARSE` / `ERR|RANGE` on malformed arbitration input). -/
def arbitrateOasisWireCommand
    (prof : QueueCapabilityProfile) (wireCmd : String) (sutResp : String) : String :=
  let sutTrim := trimToken sutResp
  if sutTrim == "N/A" then
    "FILTERED_PROFILE|sut_not_applicable"
  else
    match arbitrateOasisWireCommandM prof wireCmd sutTrim with
    | .ok out    => out
    | .error err => fmtParseErr err

/-- Shared CLI line dispatcher for `ARBITRATE\t...`, `GEN_COUPLED_SPLIT_TRACE|...`, and
    `GEN_COUPLED_PACKED_TRACE|...` reused across standalone oracle and VMM arbiters. -/
def dispatchArbiterCommonLine? (trimmed : String) : Option String :=
  if trimmed.startsWith "ARBITRATE\t" then
    some <|
      match trimmed.splitOn "\t" with
      | ["ARBITRATE", profSpec, wireCmd, sutResp] =>
        match parseProfileSpec profSpec with
        | none      => "ERR|PARSE"
        | some prof => arbitrateOasisWireCommand prof wireCmd sutResp
      | _ => "ERR|PARSE"
  else if trimmed.startsWith "GEN_COUPLED_SPLIT_TRACE|" then
    some <|
      match trimmed.splitOn "|" with
      | ["GEN_COUPLED_SPLIT_TRACE", seedS, szS, eiS, stepsS] =>
        match (do
          let seed ← parseNatM seedS
          let sz ← parseNatM szS
          let ei ← parseBool01M eiS
          let steps ← parseNatM stepsS
          if sz == 0 || sz > MAX_QUEUE_SIZE || !isPowerOfTwo sz then
            .error .range
          else
            let acts := genCoupledSplitPrefix seed sz ei steps
            .ok s!"RES|{String.intercalate ";" acts}") with
        | .ok out    => out
        | .error err => fmtParseErr err
      | _ => "ERR|PARSE"
  else if trimmed.startsWith "GEN_COUPLED_PACKED_TRACE|" then
    some <|
      match trimmed.splitOn "|" with
      | ["GEN_COUPLED_PACKED_TRACE", seedS, szS, stepsS] =>
        match (do
          let seed ← parseNatM seedS
          let sz ← parseNatM szS
          let steps ← parseNatM stepsS
          if sz == 0 || sz > MAX_QUEUE_SIZE then
            .error .range
          else
            let acts := genCoupledPackedPrefix seed sz steps
            .ok s!"RES|{String.intercalate ";" acts}") with
        | .ok out    => out
        | .error err => fmtParseErr err
      | _ => "ERR|PARSE"
  else
    none

end LeanVirtio.Oracle
