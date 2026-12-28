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
# Packed Virtqueue Weak-Memory Ordering Contract (§2.8)

Formalizes:
- Driver barrier obligations (`PackedDriverOrderingSpec`):
  - `PackedDriverPublishOrdered` (§2.8.21.1.1): release barrier before flipping `AVAIL` in `d.flags`
  - `PackedDriverKickCheckOrdered` (§2.8.21.3.1): full SC barrier between `d.flags` write and
    reading Device Event Suppression (`pvirtq_event_suppress`)
  - `PackedDriverUsedReadOrdered` (§2.8.22): read/acquire barrier after reading `d.flags` before
    reading `d.id`/`d.len` or device-writable buffers
  - `PackedDriverIrqEnableOrdered` (§2.8.22): full SC barrier between enabling Driver Event
    Suppression (`pvirtq_event_suppress`) and re-reading `d.flags`
- Reference device barrier discipline (`PackedDeviceOrderingSpec`):
  - `PackedDeviceAvailReadOrdered` (§2.8.15): acquire barrier after observing available `d.flags`
    before reading `addr`/`len`/`id` or device-readable buffers
  - `PackedDeviceUsedPublishOrdered` (§2.8.15): release barrier before flipping `USED` in `d.flags`
  - `PackedDeviceIrqCheckOrdered` (§2.8.15): full SC barrier after updating `d.flags` before
    reading Driver Event Suppression
  - `PackedDeviceKickCheckOrdered` (§2.8.14 / §2.8.15): full SC barrier after updating Device
    Event Suppression and before re-reading `d.flags`
- Bad outcomes (`PackedLostKick`, `PackedLostInterrupt`, `PackedStaleRing`).
-/

module

public import LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio

open LeanVirtio.Memory.RC11

/-! ## Packed Virtqueue Shared-Memory Locations -/

/-- Memory locations participating in Packed Virtqueue synchronization (§2.8). -/
structure PackedLocs where
  descPayload : Nat
  descFlags   : Nat
  devSuppr    : Nat
  usedPayload : Nat
  drvSuppr    : Nat
  deriving DecidableEq, Repr, Inhabited

namespace PackedLocs

/-- Address list of all fields tracked by `PackedLocs`. -/
def allLocs (L : PackedLocs) : List Nat :=
  [L.descPayload, L.descFlags, L.devSuppr, L.usedPayload, L.drvSuppr]

/-- Pairwise distinctness predicate for `PackedLocs`. -/
def wf (L : PackedLocs) : Prop :=
  L.allLocs.Nodup

/-- Control descriptor `flags` and event-suppression locations requiring atomic accesses. -/
def isControlLoc (L : PackedLocs) (loc : Nat) : Bool :=
  loc == L.descFlags || loc == L.devSuppr || loc == L.drvSuppr

end PackedLocs

/-! ## Packed Driver Ordering Obligations (§2.8.21.1.1, §2.8.21.3.1, §2.8.22) -/

/-- OASIS §2.8.21.1.1: a release-capable memory barrier separates writes to descriptor
    fields (`addr`, `len`, `id`, indirect tables) / device-readable payload from updating
    descriptor `flags`. -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDriverPublishOrdered (L : PackedLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.descPayload) (isWriteAt L.descFlags) Mode.isRel tr

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDriverPublishOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- OASIS §2.8.21.3.1: a full SC memory barrier separates updating descriptor `flags` from
    reading the Device Event Suppression structure (`pvirtq_event_suppress`). -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDriverKickCheckOrdered (L : PackedLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.descFlags) (isReadAt L.devSuppr) Mode.isSc tr

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDriverKickCheckOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- OASIS §2.8.22: an acquire-capable read barrier separates reading descriptor `flags` (`USED`)
    from reading completed descriptor fields (`id`, `len`) or device-writable buffers. -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDriverUsedReadOrdered (L : PackedLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isReadAt L.descFlags) (isReadAt L.usedPayload) Mode.isAcq tr

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDriverUsedReadOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- OASIS §2.8.22: a full SC memory barrier separates writing the Driver Event Suppression
    structure (`pvirtq_event_suppress`) from re-reading descriptor `flags`. -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDriverIrqEnableOrdered (L : PackedLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.drvSuppr) (isReadAt L.descFlags) Mode.isSc tr

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDriverIrqEnableOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Complete Packed Virtqueue driver weak-memory ordering specification. -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDriverOrderingSpec (L : PackedLocs) (tr : List Label) : Prop :=
  ControlAccessesAtomic L.isControlLoc tr ∧
  PackedDriverPublishOrdered L tr ∧
  PackedDriverKickCheckOrdered L tr ∧
  PackedDriverUsedReadOrdered L tr ∧
  PackedDriverIrqEnableOrdered L tr

/-- Executable decision procedure for `PackedDriverOrderingSpec`. -/
@[oasis "packed.ordering.memory_barriers" decision]
def packedDriverOrderingCheck (L : PackedLocs) (tr : List Label) : Bool :=
  controlAccessesAtomicBool L.isControlLoc tr &&
  pairsSeparatedByFenceBool (isWriteAt L.descPayload) (isWriteAt L.descFlags) Mode.isRel tr &&
  pairsSeparatedByFenceBool (isWriteAt L.descFlags) (isReadAt L.devSuppr) Mode.isSc tr &&
  pairsSeparatedByFenceBool (isReadAt L.descFlags) (isReadAt L.usedPayload) Mode.isAcq tr &&
  pairsSeparatedByFenceBool (isWriteAt L.drvSuppr) (isReadAt L.descFlags) Mode.isSc tr

/-- Refinement equivalence bridging `packedDriverOrderingCheck` and `PackedDriverOrderingSpec`. -/
@[model_check "packed.ordering.memory_barriers", oasis_helper]
theorem packedDriverOrderingCheck_iff (L : PackedLocs) (tr : List Label) :
    packedDriverOrderingCheck L tr = true ↔ PackedDriverOrderingSpec L tr := by
  unfold packedDriverOrderingCheck PackedDriverOrderingSpec
    PackedDriverPublishOrdered PackedDriverKickCheckOrdered
    PackedDriverUsedReadOrdered PackedDriverIrqEnableOrdered
  simp only [Bool.and_eq_true, controlAccessesAtomicBool_iff, pairsSeparatedByFenceBool_iff,
    and_assoc]

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDriverOrderingSpec L tr) :=
  decidable_of_iff (packedDriverOrderingCheck L tr = true)
    (by exact packedDriverOrderingCheck_iff L tr)

/-! ## Packed Reference Device Discipline (§2.8.14, §2.8.15) -/

/-- Reference device §2.8.15 rule: an acquire-capable read barrier separates observing available
    descriptor `flags` from reading `addr`/`len`/`id` or device-readable buffers. -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDeviceAvailReadOrdered (L : PackedLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isReadAt L.descFlags) (isReadAt L.descPayload) Mode.isAcq tr

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDeviceAvailReadOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Reference device §2.8.15 rule: a release-capable write barrier separates writing
    device-writable payload / `id` / `len` from flipping `USED` in descriptor `flags`. -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDeviceUsedPublishOrdered (L : PackedLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.usedPayload) (isWriteAt L.descFlags) Mode.isRel tr

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDeviceUsedPublishOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Reference device §2.8.15 rule: a full SC memory barrier separates updating descriptor `flags`
    from reading Driver Event Suppression (`pvirtq_event_suppress`). -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDeviceIrqCheckOrdered (L : PackedLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.descFlags) (isReadAt L.drvSuppr) Mode.isSc tr

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDeviceIrqCheckOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Reference device §2.8.14 / §2.8.15 rule: a full SC memory barrier separates updating Device
    Event Suppression (`pvirtq_event_suppress`) from re-reading descriptor `flags`. -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDeviceKickCheckOrdered (L : PackedLocs) (tr : List Label) : Prop :=
  PairsSeparatedByFence (isWriteAt L.devSuppr) (isReadAt L.descFlags) Mode.isSc tr

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDeviceKickCheckOrdered L tr) :=
  inferInstanceAs (Decidable (PairsSeparatedByFence _ _ _ _))

/-- Complete Packed Virtqueue reference device discipline. -/
@[oasis "packed.ordering.memory_barriers" definition]
def PackedDeviceOrderingSpec (L : PackedLocs) (tr : List Label) : Prop :=
  ControlAccessesAtomic L.isControlLoc tr ∧
  PackedDeviceAvailReadOrdered L tr ∧
  PackedDeviceUsedPublishOrdered L tr ∧
  PackedDeviceIrqCheckOrdered L tr ∧
  PackedDeviceKickCheckOrdered L tr

/-- Executable decision procedure for `PackedDeviceOrderingSpec`. -/
@[oasis "packed.ordering.memory_barriers" decision]
def packedDeviceOrderingCheck (L : PackedLocs) (tr : List Label) : Bool :=
  controlAccessesAtomicBool L.isControlLoc tr &&
  pairsSeparatedByFenceBool (isReadAt L.descFlags) (isReadAt L.descPayload) Mode.isAcq tr &&
  pairsSeparatedByFenceBool (isWriteAt L.usedPayload) (isWriteAt L.descFlags) Mode.isRel tr &&
  pairsSeparatedByFenceBool (isWriteAt L.descFlags) (isReadAt L.drvSuppr) Mode.isSc tr &&
  pairsSeparatedByFenceBool (isWriteAt L.devSuppr) (isReadAt L.descFlags) Mode.isSc tr

/-- Refinement equivalence bridging `packedDeviceOrderingCheck` and `PackedDeviceOrderingSpec`. -/
@[model_check "packed.ordering.memory_barriers", oasis_helper]
theorem packedDeviceOrderingCheck_iff (L : PackedLocs) (tr : List Label) :
    packedDeviceOrderingCheck L tr = true ↔ PackedDeviceOrderingSpec L tr := by
  unfold packedDeviceOrderingCheck PackedDeviceOrderingSpec
    PackedDeviceAvailReadOrdered PackedDeviceUsedPublishOrdered
    PackedDeviceIrqCheckOrdered PackedDeviceKickCheckOrdered
  simp only [Bool.and_eq_true, controlAccessesAtomicBool_iff, pairsSeparatedByFenceBool_iff,
    and_assoc]

instance (L : PackedLocs) (tr : List Label) : Decidable (PackedDeviceOrderingSpec L tr) :=
  decidable_of_iff (packedDeviceOrderingCheck L tr = true)
    (by exact packedDeviceOrderingCheck_iff L tr)

/-! ## Packed Virtqueue Bad Outcomes (`LostKick`, `LostInterrupt`, `StaleRing`) -/

/-- Lost available-buffer kick (SB failure): driver publishes `d.flags` and reads stale Device
    Event Suppression while device updates Device Event Suppression and reads stale `d.flags`. -/
def PackedLostKick (L : PackedLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  StaleSBOutcome G drvTid devTid
    (isWriteAt L.descFlags) (isReadAt L.descFlags)
    (isWriteAt L.devSuppr) (isReadAt L.devSuppr)

instance (L : PackedLocs) (drvTid devTid : Nat)
    (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (PackedLostKick L drvTid devTid (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  inferInstanceAs (Decidable (StaleSBOutcome (Graph.ofLists events rfEdges moEdges rmwEdges) _ _ _ _ _ _))

/-- Lost used-buffer interrupt (SB failure): device updates `d.flags` (`USED`) and reads stale
    Driver Event Suppression while driver enables Driver Event Suppression and reads stale
    `d.flags`. -/
def PackedLostInterrupt (L : PackedLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  StaleSBOutcome G devTid drvTid
    (isWriteAt L.descFlags) (isReadAt L.descFlags)
    (isWriteAt L.drvSuppr) (isReadAt L.drvSuppr)

instance (L : PackedLocs) (drvTid devTid : Nat)
    (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (PackedLostInterrupt L drvTid devTid (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  inferInstanceAs (Decidable (StaleSBOutcome (Graph.ofLists events rfEdges moEdges rmwEdges) _ _ _ _ _ _))

/-- Stale descriptor / readable-buffer observation (MP failure): device reads newly published
    `d.flags` (`rf wAvail rAvail`) yet observes stale descriptor/payload data. -/
def PackedStaleAvailRing (L : PackedLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  StaleMPOutcome G drvTid devTid
    (isWriteAt L.descPayload) (isWriteAt L.descFlags)
    (isReadAt L.descFlags) (isReadAt L.descPayload)

instance (L : PackedLocs) (drvTid devTid : Nat)
    (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (PackedStaleAvailRing L drvTid devTid (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  inferInstanceAs (Decidable (StaleMPOutcome (Graph.ofLists events rfEdges moEdges rmwEdges) _ _ _ _ _ _))

/-- Stale completed descriptor / writable-buffer observation (MP failure): driver reads newly
    published `d.flags` (`rf wUsed rUsed`) yet observes stale `id`/`len`/writable payload. -/
def PackedStaleUsedRing (L : PackedLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  StaleMPOutcome G devTid drvTid
    (isWriteAt L.usedPayload) (isWriteAt L.descFlags)
    (isReadAt L.descFlags) (isReadAt L.usedPayload)

instance (L : PackedLocs) (drvTid devTid : Nat)
    (events : List Event) (rfEdges moEdges rmwEdges : List (Event × Event)) :
    Decidable (PackedStaleUsedRing L drvTid devTid (Graph.ofLists events rfEdges moEdges rmwEdges)) :=
  inferInstanceAs (Decidable (StaleMPOutcome (Graph.ofLists events rfEdges moEdges rmwEdges) _ _ _ _ _ _))

/-- Combined Packed stale-ring outcome (available-side or used-side MP staleness). -/
def PackedStaleRing (L : PackedLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  PackedStaleAvailRing L drvTid devTid G ∨ PackedStaleUsedRing L drvTid devTid G

/-- Union of all Packed Virtqueue ordering failure outcomes. -/
def PackedBadOutcome (L : PackedLocs) (drvTid devTid : Nat) (G : Graph) : Prop :=
  PackedLostKick L drvTid devTid G ∨
  PackedLostInterrupt L drvTid devTid G ∨
  PackedStaleRing L drvTid devTid G

end LeanVirtio
