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
# Split Virtqueue Weak-Memory Ordering Contract (§2.7)

Formalizes:
- Driver barrier obligations (`SplitDriverOrderingSpec`):
  - `SplitDriverPublishOrdered` (§2.7.13.3.1): release barrier before `avail.idx` write
  - `SplitDriverKickCheckOrdered` (§2.7.13.4.1): full SC barrier between `avail.idx` write and
    `used.flags` / `used.avail_event` read
  - `SplitDriverUsedReadOrdered` (§2.7.8.3 / §2.7.14): read/acquire barrier after `used.idx` read
    before reading `used.ring` or device-writable buffers
  - `SplitDriverIrqEnableOrdered` (§2.7.14): full SC barrier between re-enabling used-buffer
    notifications (`avail.flags` / `avail.used_event`) and re-reading `used.idx`
- Reference device barrier discipline (`SplitDeviceOrderingSpec`, paired with driver rules above):
  - `SplitDeviceAvailReadOrdered` (§2.7.5.1): acquire barrier after reading `avail.idx` before
    reading `avail.ring`, descriptor entries, or device-readable buffers
  - `SplitDeviceUsedPublishOrdered` (§2.7.8.2): release barrier before updating `used.idx`
  - `SplitDeviceIrqCheckOrdered` (§2.7.7.2): full SC barrier between `used.idx` write and reading
    `avail.flags` / `avail.used_event`
  - `SplitDeviceKickCheckOrdered` (§2.7.10.2): full SC barrier between updating `used.flags` /
    `used.avail_event` and re-reading `avail.idx`
- Bad outcomes (`SplitLostKick`, `SplitLostInterrupt`, `SplitStaleRing`).
-/

module

public import LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio

open LeanVirtio.Memory.RC11

/-! ## Split Virtqueue Shared-Memory Locations -/

/-- Memory locations participating in Split Virtqueue synchronization (§2.7). -/
structure SplitLocs where
  descPayload : Nat
  availRing   : Nat
  availIdx    : Nat
  usedFlags   : Nat
  availEvent  : Nat
  usedPayload : Nat
  usedIdx     : Nat
  availFlags  : Nat
  usedEvent   : Nat
  deriving DecidableEq, Repr, Inhabited

namespace SplitLocs

/-- Address list of all fields tracked by `SplitLocs`. -/
def allLocs (L : SplitLocs) : List Nat :=
  [L.descPayload, L.availRing, L.availIdx, L.usedFlags, L.availEvent,
   L.usedPayload, L.usedIdx, L.availFlags, L.usedEvent]

/-- Pairwise distinctness predicate for `SplitLocs`. -/
def wf (L : SplitLocs) : Prop :=
  L.allLocs.Nodup

/-- Available descriptor table entry, available ring slot, or device-readable payload location. -/
def isAvailDataLoc (L : SplitLocs) (loc : Nat) : Bool :=
  loc == L.descPayload || loc == L.availRing

/-- Device-controlled available-buffer notification suppression fields (`used.flags`, `avail_event`). -/
def isDevSupprLoc (L : SplitLocs) (loc : Nat) : Bool :=
  loc == L.usedFlags || loc == L.availEvent

/-- Driver-controlled used-buffer notification suppression fields (`avail.flags`, `used_event`). -/
def isDrvSupprLoc (L : SplitLocs) (loc : Nat) : Bool :=
  loc == L.availFlags || loc == L.usedEvent

/-- Control index and notification suppression locations requiring atomic accesses (`rlx`/`sc`). -/
def isControlLoc (L : SplitLocs) (loc : Nat) : Bool :=
  loc == L.availIdx || loc == L.usedIdx || L.isDevSupprLoc loc || L.isDrvSupprLoc loc

end SplitLocs

/-! ## Split Driver Ordering Obligations (§2.7.13.3.1, §2.7.13.4.1, §2.7.8.3, §2.7.14) -/

/-- OASIS §2.7.13.3.1: a release-capable memory barrier separates writes to descriptor/available
    ring/readable payload locations from the subsequent `avail.idx` store. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDriverPublishOrdered (L : SplitLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteIn L.isAvailDataLoc) (isWriteAt L.availIdx) Mode.isRel tr

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDriverPublishOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- OASIS §2.7.13.4.1: a full SC memory barrier separates the driver's `avail.idx` store from
    its subsequent read of `used.flags` or `used.avail_event`. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDriverKickCheckOrdered (L : SplitLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.availIdx) (isReadIn L.isDevSupprLoc) Mode.isSc tr

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDriverKickCheckOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- OASIS §2.7.8.3 / §2.7.14: an acquire-capable read barrier separates a `used.idx` load from
    subsequent reads of `used.ring` entries or device-writable payload buffers. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDriverUsedReadOrdered (L : SplitLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isReadAt L.usedIdx) (isReadAt L.usedPayload) Mode.isAcq tr

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDriverUsedReadOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- OASIS §2.7.14: a full SC memory barrier separates writing `avail.flags` / `avail.used_event`
    to enable used-buffer interrupts from re-reading `used.idx`. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDriverIrqEnableOrdered (L : SplitLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteIn L.isDrvSupprLoc) (isReadAt L.usedIdx) Mode.isSc tr

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDriverIrqEnableOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Complete Split Virtqueue driver weak-memory ordering specification. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDriverOrderingSpec (L : SplitLocs) (tr : List Label) : Prop :=
  ControlAccessesAtomic L.isControlLoc tr ∧
  SplitDriverPublishOrdered L tr ∧
  SplitDriverKickCheckOrdered L tr ∧
  SplitDriverUsedReadOrdered L tr ∧
  SplitDriverIrqEnableOrdered L tr

/-- Executable decision procedure for `SplitDriverOrderingSpec`. -/
@[oasis "split.ordering.memory_barriers" decision]
def splitDriverOrderingCheck (L : SplitLocs) (tr : List Label) : Bool :=
  controlAccessesAtomicBool L.isControlLoc tr &&
  pairsSeparatedByFenceBool (isWriteIn L.isAvailDataLoc) (isWriteAt L.availIdx) Mode.isRel tr &&
  pairsSeparatedByFenceBool (isWriteAt L.availIdx) (isReadIn L.isDevSupprLoc) Mode.isSc tr &&
  pairsSeparatedByFenceBool (isReadAt L.usedIdx) (isReadAt L.usedPayload) Mode.isAcq tr &&
  pairsSeparatedByFenceBool (isWriteIn L.isDrvSupprLoc) (isReadAt L.usedIdx) Mode.isSc tr

/-- Refinement equivalence bridging `splitDriverOrderingCheck` and `SplitDriverOrderingSpec`. -/
@[model_check "split.ordering.memory_barriers", oasis_helper]
theorem splitDriverOrderingCheck_iff (L : SplitLocs) (tr : List Label) :
    splitDriverOrderingCheck L tr = true ↔ SplitDriverOrderingSpec L tr := by
  unfold splitDriverOrderingCheck SplitDriverOrderingSpec
    SplitDriverPublishOrdered SplitDriverKickCheckOrdered
    SplitDriverUsedReadOrdered SplitDriverIrqEnableOrdered
  simp only [Bool.and_eq_true, controlAccessesAtomicBool_iff, pairsSeparatedByFenceBool_iff,
    and_assoc]

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDriverOrderingSpec L tr) :=
  decidable_of_iff (splitDriverOrderingCheck L tr = true)
    (by exact splitDriverOrderingCheck_iff L tr)

/-! ## Split Reference Device Discipline (§2.7.5.1, §2.7.7.2, §2.7.8.2, §2.7.10.2) -/

/-- Reference device §2.7.5.1 rule: an acquire-capable read barrier separates reading `avail.idx`
    from reading `avail.ring`, descriptor entries, or device-readable payload buffers. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDeviceAvailReadOrdered (L : SplitLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isReadAt L.availIdx) (isReadIn L.isAvailDataLoc) Mode.isAcq tr

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDeviceAvailReadOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Reference device §2.7.8.2 rule: a release-capable write barrier separates writing
    device-writable payload / `used.ring` entries from updating `used.idx`. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDeviceUsedPublishOrdered (L : SplitLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.usedPayload) (isWriteAt L.usedIdx) Mode.isRel tr

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDeviceUsedPublishOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Reference device §2.7.7.2 rule: a full SC memory barrier separates updating `used.idx` from
    reading `avail.flags` or `avail.used_event`. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDeviceIrqCheckOrdered (L : SplitLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.usedIdx) (isReadIn L.isDrvSupprLoc) Mode.isSc tr

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDeviceIrqCheckOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Reference device §2.7.10.2 rule: a full SC memory barrier separates writing `used.flags` /
    `used.avail_event` from re-reading `avail.idx`. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDeviceKickCheckOrdered (L : SplitLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteIn L.isDevSupprLoc) (isReadAt L.availIdx) Mode.isSc tr

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDeviceKickCheckOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Complete Split Virtqueue reference device discipline. -/
@[oasis "split.ordering.memory_barriers" definition]
def SplitDeviceOrderingSpec (L : SplitLocs) (tr : List Label) : Prop :=
  ControlAccessesAtomic L.isControlLoc tr ∧
  SplitDeviceAvailReadOrdered L tr ∧
  SplitDeviceUsedPublishOrdered L tr ∧
  SplitDeviceIrqCheckOrdered L tr ∧
  SplitDeviceKickCheckOrdered L tr

/-- Executable decision procedure for `SplitDeviceOrderingSpec`. -/
@[oasis "split.ordering.memory_barriers" decision]
def splitDeviceOrderingCheck (L : SplitLocs) (tr : List Label) : Bool :=
  controlAccessesAtomicBool L.isControlLoc tr &&
  pairsSeparatedByFenceBool (isReadAt L.availIdx) (isReadIn L.isAvailDataLoc) Mode.isAcq tr &&
  pairsSeparatedByFenceBool (isWriteAt L.usedPayload) (isWriteAt L.usedIdx) Mode.isRel tr &&
  pairsSeparatedByFenceBool (isWriteAt L.usedIdx) (isReadIn L.isDrvSupprLoc) Mode.isSc tr &&
  pairsSeparatedByFenceBool (isWriteIn L.isDevSupprLoc) (isReadAt L.availIdx) Mode.isSc tr

/-- Refinement equivalence bridging `splitDeviceOrderingCheck` and `SplitDeviceOrderingSpec`. -/
@[model_check "split.ordering.memory_barriers", oasis_helper]
theorem splitDeviceOrderingCheck_iff (L : SplitLocs) (tr : List Label) :
    splitDeviceOrderingCheck L tr = true ↔ SplitDeviceOrderingSpec L tr := by
  unfold splitDeviceOrderingCheck SplitDeviceOrderingSpec
    SplitDeviceAvailReadOrdered SplitDeviceUsedPublishOrdered
    SplitDeviceIrqCheckOrdered SplitDeviceKickCheckOrdered
  simp only [Bool.and_eq_true, controlAccessesAtomicBool_iff, pairsSeparatedByFenceBool_iff,
    and_assoc]

instance (L : SplitLocs) (tr : List Label) : Decidable (SplitDeviceOrderingSpec L tr) :=
  decidable_of_iff (splitDeviceOrderingCheck L tr = true)
    (by exact splitDeviceOrderingCheck_iff L tr)

/-! ## Split Virtqueue Bad Outcomes (`LostKick`, `LostInterrupt`, `StaleRing`) -/

/-- Lost available-buffer kick (SB failure): driver updates `avail.idx` and reads stale
    device suppression (`used.flags`/`avail_event`) while device updates suppression and reads
    stale `avail.idx`. -/
def SplitLostKick (L : SplitLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  StaleSBOutcome G drvTid devTid
    (isWriteAt L.availIdx) (isReadAt L.availIdx)
    (isWriteIn L.isDevSupprLoc) (isReadIn L.isDevSupprLoc)

instance (L : SplitLocs) (drvTid devTid : Nat)
    (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (SplitLostKick L drvTid devTid (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  inferInstanceAs (Decidable (StaleSBOutcome (Graph.ofLists events rfEdges moEdges rmwEdges) _ _ _ _ _ _))

/-- Lost used-buffer interrupt (SB failure): device updates `used.idx` and reads stale driver
    suppression (`avail.flags`/`used_event`) while driver updates suppression and reads stale
    `used.idx`. -/
def SplitLostInterrupt (L : SplitLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  StaleSBOutcome G devTid drvTid
    (isWriteAt L.usedIdx) (isReadAt L.usedIdx)
    (isWriteIn L.isDrvSupprLoc) (isReadIn L.isDrvSupprLoc)

instance (L : SplitLocs) (drvTid devTid : Nat)
    (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (SplitLostInterrupt L drvTid devTid (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  inferInstanceAs (Decidable (StaleSBOutcome (Graph.ofLists events rfEdges moEdges rmwEdges) _ _ _ _ _ _))

/-- Stale available ring / descriptor / readable-buffer observation (MP failure): device reads
    newly published `avail.idx` (`rf wAvail rAvail`) yet reads stale descriptor/ring/payload. -/
def SplitStaleAvailRing (L : SplitLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  StaleMPOutcome G drvTid devTid
    (isWriteIn L.isAvailDataLoc) (isWriteAt L.availIdx)
    (isReadAt L.availIdx) (isReadIn L.isAvailDataLoc)

instance (L : SplitLocs) (drvTid devTid : Nat)
    (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (SplitStaleAvailRing L drvTid devTid (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  inferInstanceAs (Decidable (StaleMPOutcome (Graph.ofLists events rfEdges moEdges rmwEdges) _ _ _ _ _ _))

/-- Stale used ring / writable-buffer observation (MP failure): driver reads newly published
    `used.idx` (`rf wUsed rUsed`) yet reads stale `used.ring` entry or writable payload. -/
def SplitStaleUsedRing (L : SplitLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  StaleMPOutcome G devTid drvTid
    (isWriteAt L.usedPayload) (isWriteAt L.usedIdx)
    (isReadAt L.usedIdx) (isReadAt L.usedPayload)

instance (L : SplitLocs) (drvTid devTid : Nat)
    (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (SplitStaleUsedRing L drvTid devTid (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  inferInstanceAs (Decidable (StaleMPOutcome (Graph.ofLists events rfEdges moEdges rmwEdges) _ _ _ _ _ _))

/-- Combined Split stale-ring outcome (available-side or used-side MP staleness). -/
def SplitStaleRing (L : SplitLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  SplitStaleAvailRing L drvTid devTid G ∨ SplitStaleUsedRing L drvTid devTid G

/-- Union of all Split Virtqueue ordering failure outcomes. -/
def SplitBadOutcome (L : SplitLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  SplitLostKick L drvTid devTid G ∨
  SplitLostInterrupt L drvTid devTid G ∨
  SplitStaleRing L drvTid devTid G

end LeanVirtio
