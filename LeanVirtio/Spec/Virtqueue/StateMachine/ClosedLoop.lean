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
Coupled Closed-Loop Driver ↔ Device Virtqueue Execution (§2.7 Split & §2.8 Packed):
Interleaves the independent `Driver` (`LeanVirtio.Spec.Driver`) and `Device`
(`LeanVirtio.Spec.Device`) state machines across `SplitSharedRing` and `PackedSharedRing`
(`SplitCoupledWorld`, `stepSplitCoupled`, `runSplitCoupledTrace`, `PackedCoupledWorld`,
`stepPackedCoupled`, `runPackedCoupledTrace`).
-/

module

public import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
public import LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue

@[expose] public section

namespace LeanVirtio

/-! ## 1. Split Virtqueue Coupled Driver ↔ Device Execution (§2.7) -/

/-- Closed-loop Split Virtqueue world coupling the Driver (`drv`), Device (`dev`), Shared Virtqueue Ring (`ring`), and monotonic protocol counters. -/
structure SplitCoupledWorld where
  ring           : SplitSharedRing
  drv            : SplitDriverState
  dev            : SplitDevState
  totalPublished : Nat
  totalPopped    : Nat
  totalCompleted : Nat
  totalConsumed  : Nat
  deriving DecidableEq, Repr

/-- Initial closed-loop Split Virtqueue world for `cfg` (§2.7). -/
def initSplitCoupledWorld (cfg : VqConfig) : SplitCoupledWorld :=
  { ring           := initSplitSharedRing cfg
    drv            := initSplitDriverState cfg
    dev            := initSplitDevState cfg
    totalPublished := 0
    totalPopped    := 0
    totalCompleted := 0
    totalConsumed  := 0 }

/-- Actions in an arbitrary interleaved Split Driver ↔ Device closed-loop execution. -/
inductive SplitCoupledAction where
  | drvPublishDirect (readable writable : List GuestRange)
  | drvPublishIndirect (indTableAddr : Addr) (readable writable : List GuestRange)
  | drvCheckAndKick (forceSpuriousKick : Bool)
  /-- Delivery is independent of the device's suppression decision (§2.7.7.1). -/
  | drvReceiveUsedNotify
  | drvConsumeUsed
  | drvSetUsedNotifyHints (availFlags usedEvent : BitVec 16)
  | devPopAvail
  | devCompleteHead (bytesWritten : Nat)
  | devCompleteById (headIdx : BitVec 16) (bytesWritten : Nat)
  | devCheckUsedNotify
  | devUpdateAvailEvent (usedFlags availEvent : BitVec 16)
  | resetAll
  deriving DecidableEq, Repr

/-- Observable outcome of a single Split closed-loop step. -/
inductive SplitCoupledOutcome where
  | drvPublished (headIdx : BitVec 16)
  | drvPublishRejected
  | drvKickChecked (sent : Bool) (devOut : Option SplitStepOutcome)
  | drvUsedNotify (pending : Bool)
  | drvConsumed (elem : Option UsedElem)
  | drvHintsUpdated (accepted : Bool)
  | devStep (out : SplitStepOutcome)
  | devIdle
  | resetDone
  deriving DecidableEq, Repr

/-- §2.7.7.1: a spurious notification reports no work and does not consume a buffer or
    release its descriptors. This does not constrain notification hints or other bookkeeping. -/
@[oasis "split.notify.drv_handle_spurious" definition]
def SplitDrvSpuriousNotifyHandled (w : SplitCoupledWorld)
    (result : SplitCoupledWorld × SplitCoupledOutcome) : Prop :=
  let (w', out) := result
  out = .drvUsedNotify false ∧ w'.totalConsumed = w.totalConsumed ∧
    w'.drv.lastSeenUsed = w.drv.lastSeenUsed ∧
    w'.drv.activeReqs.Perm w.drv.activeReqs ∧ w'.drv.freeSlots.Perm w.drv.freeSlots

/-- Execute one step of the coupled Split Driver ↔ Device state machine.
    Driver branches read/write only `(w.ring, w.drv)`; Device branches read/write only
    `(w.ring, w.dev)` via `stepSplitDevice` (`stepSplitQueue`). -/
@[oasis "split.avail.monotonic_idx" decision, oasis "split.notify.drv_handle_spurious" decision]
def stepSplitCoupled
    (pol : QueuePolicy)
    (ram : RamLayout)
    (w : SplitCoupledWorld)
    (act : SplitCoupledAction) : SplitCoupledWorld × SplitCoupledOutcome :=
  match act with
  | .drvPublishDirect readable writable =>
    match splitDrvPublishDirectBuffer pol ram w.ring w.drv readable writable with
    | none => (w, .drvPublishRejected)
    | some (ring', drv', req) =>
      ({ w with ring := ring', drv := drv', totalPublished := w.totalPublished + 1 },
       .drvPublished req.headIdx)
  | .drvPublishIndirect indTableAddr readable writable =>
    match splitDrvPublishIndirect pol ram w.ring w.drv indTableAddr readable writable with
    | none => (w, .drvPublishRejected)
    | some (ring', drv', req) =>
      ({ w with ring := ring', drv := drv', totalPublished := w.totalPublished + 1 },
       .drvPublished req.headIdx)
  | .drvCheckAndKick forceSpurious =>
    let (drv', shouldKick) := splitDrvCheckAvailNotify w.ring w.drv
    let sendKick := shouldKick || forceSpurious
    if sendKick then
      let (ring', dev', devOut) := stepSplitDevice pol ram w.ring w.dev .kick
      ({ w with ring := ring', drv := drv', dev := dev' }, .drvKickChecked true (some devOut))
    else
      ({ w with drv := drv' }, .drvKickChecked false none)
  | .drvReceiveUsedNotify =>
    -- Receipt checks for work; actual consumption remains a separate driver action.
    (w, .drvUsedNotify (w.ring.usedIdx != w.drv.lastSeenUsed))
  | .drvConsumeUsed =>
    match splitDrvConsumeUsed w.ring w.drv with
    | none => (w, .drvConsumed none)
    | some (drv', elem, _) =>
      ({ w with drv := drv', totalConsumed := w.totalConsumed + 1 }, .drvConsumed (some elem))
  | .drvSetUsedNotifyHints availFlags usedEvent =>
    match splitDrvSetUsedNotifyHints w.ring w.drv availFlags usedEvent with
    | none => (w, .drvHintsUpdated false)
    | some ring' => ({ w with ring := ring' }, .drvHintsUpdated true)
  | .devPopAvail =>
    let (ring', dev', out) := stepSplitDevice pol ram w.ring w.dev .popAvail
    let poppedInc := match out with | .popped _ => 1 | _ => 0
    ({ w with ring := ring', dev := dev', totalPopped := w.totalPopped + poppedInc },
     .devStep out)
  | .devCompleteHead bytesWritten =>
    match w.dev.inFlight with
    | [] => (w, .devIdle)
    | req :: _ =>
      let capped := min bytesWritten req.writableCap
      let (ring', dev', out) :=
        stepSplitDevice pol ram w.ring w.dev (.completeUsed req.headIdx capped)
      let compInc := match out with | .completed _ _ => 1 | _ => 0
      ({ w with ring := ring', dev := dev', totalCompleted := w.totalCompleted + compInc },
       .devStep out)
  | .devCompleteById headIdx bytesWritten =>
    if w.dev.cfg.features.inOrder then
      match w.dev.inFlight with
      | req :: _ =>
        if req.headIdx == headIdx && bytesWritten ≤ req.writableCap && bytesWritten < U32_MOD then
          let (ring', dev', out) :=
            stepSplitDevice pol ram w.ring w.dev (.completeUsed headIdx bytesWritten)
          let compInc := match out with | .completed _ _ => 1 | _ => 0
          ({ w with ring := ring', dev := dev', totalCompleted := w.totalCompleted + compInc },
           .devStep out)
        else
          (w, .devIdle)
      | [] => (w, .devIdle)
    else
      match w.dev.inFlight.find? (fun r => r.headIdx == headIdx) with
      | none => (w, .devIdle)
      | some req =>
        if bytesWritten ≤ req.writableCap && bytesWritten < U32_MOD then
          let (ring', dev', out) :=
            stepSplitDevice pol ram w.ring w.dev (.completeUsed headIdx bytesWritten)
          let compInc := match out with | .completed _ _ => 1 | _ => 0
          ({ w with ring := ring', dev := dev', totalCompleted := w.totalCompleted + compInc },
           .devStep out)
        else
          (w, .devIdle)
  | .devCheckUsedNotify =>
    let (ring', dev', out) := stepSplitDevice pol ram w.ring w.dev .checkUsedNotify
    ({ w with ring := ring', dev := dev' }, .devStep out)
  | .devUpdateAvailEvent usedFlags availEvent =>
    if !splitDeviceUsedFlagsCheck w.dev.cfg.features usedFlags then
      (w, .devIdle)
    else
      let (ring', dev', out) :=
        stepSplitDevice pol ram w.ring w.dev (.updateAvailEvent usedFlags availEvent)
      ({ w with ring := ring', dev := dev' }, .devStep out)
  | .resetAll =>
    (initSplitCoupledWorld w.dev.cfg, .resetDone)

/-- Execute a multi-step trace of Split Driver ↔ Device actions. -/
def runSplitCoupledTrace
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld) :
    List SplitCoupledAction → SplitCoupledWorld × List SplitCoupledOutcome
  | [] => (w, [])
  | act :: rest =>
    let (w1, out) := stepSplitCoupled pol ram w act
    let (wFinal, outs) := runSplitCoupledTrace pol ram w1 rest
    (wFinal, out :: outs)

/-! ## 2. Packed Virtqueue Coupled Driver ↔ Device Execution (§2.8) -/

/-- Closed-loop Packed Virtqueue world coupling the Driver (`drv`), Device (`dev`), Shared Virtqueue Ring (`ring`), and monotonic slot counters. -/
structure PackedCoupledWorld where
  ring           : PackedSharedRing
  drv            : PackedDriverState
  dev            : PackedDevState
  publishedSlots : Nat
  poppedSlots    : Nat
  completedSlots : Nat
  consumedSlots  : Nat
  deriving DecidableEq, Repr

/-- Initial closed-loop Packed Virtqueue world for `cfg` (§2.8). -/
def initPackedCoupledWorld (cfg : VqConfig) : PackedCoupledWorld :=
  { ring           := initPackedSharedRing cfg
    drv            := initPackedDriverState cfg
    dev            := initPackedDevState cfg
    publishedSlots := 0
    poppedSlots    := 0
    completedSlots := 0
    consumedSlots  := 0 }

/-- Actions in an arbitrary interleaved Packed Driver ↔ Device closed-loop execution. -/
inductive PackedCoupledAction where
  | drvPublishDirect (bufferId : Nat) (readable writable : List GuestRange)
  | drvPublishIndirect (bufferId : Nat) (indTableAddr : Addr) (readable writable : List GuestRange)
  | drvCheckAndKick (forceSpuriousKick : Bool)
  | drvConsumeUsed
  | drvSetEventSuppression (mode : RingEventMode) (eventOff : PackedIndex)
  | devPopAvail
  | devCompleteHead (bytesWritten : Nat)
  | devCompleteById (bufferId : Nat) (bytesWritten : Nat)
  | devCheckUsedNotify
  | devUpdateDeviceEvent (mode : RingEventMode) (eventOff : PackedIndex)
  | resetAll
  deriving DecidableEq, Repr

/-- Observable outcome of a single Packed closed-loop step. -/
inductive PackedCoupledOutcome where
  | drvPublished (bufferId : Nat) (slotCount : Nat)
  | drvPublishRejected
  | drvKickChecked (sent : Bool) (notifOff : Nat) (notifWrap : Bool) (devOut : Option PackedStepOutcome)
  | drvConsumed (res : Option (Nat × Nat))
  | drvEventUpdated (accepted : Bool)
  | devStep (out : PackedStepOutcome)
  | devIdle
  | resetDone
  deriving DecidableEq, Repr

/-- Execute one step of the coupled Packed Driver ↔ Device state machine.
    Driver branches read/write only `(w.ring, w.drv)`; Device branches read/write only
    `(w.ring, w.dev)` via `stepPackedDevice` (`stepPackedQueue`). -/
@[oasis "packed.desc.ownership_transitions" decision]
def stepPackedCoupled
    (pol : QueuePolicy)
    (ram : RamLayout)
    (w : PackedCoupledWorld)
    (act : PackedCoupledAction) : PackedCoupledWorld × PackedCoupledOutcome :=
  match act with
  | .drvPublishDirect bufferId readable writable =>
    match packedDrvPublishDirect pol ram w.ring w.drv bufferId readable writable with
    | none => (w, .drvPublishRejected)
    | some (ring', drv', req) =>
      ({ w with
         ring           := ring'
         drv            := drv'
         publishedSlots := w.publishedSlots + req.slotCount },
       .drvPublished req.bufferId req.slotCount)
  | .drvPublishIndirect bufferId indTableAddr readable writable =>
    match packedDrvPublishIndirect pol ram w.ring w.drv bufferId indTableAddr readable writable with
    | none => (w, .drvPublishRejected)
    | some (ring', drv', req) =>
      ({ w with
         ring           := ring'
         drv            := drv'
         publishedSlots := w.publishedSlots + req.slotCount },
       .drvPublished req.bufferId req.slotCount)
  | .drvCheckAndKick forceSpurious =>
    let (drv', shouldKick, notifOff, notifWrap) := packedDrvCheckAvailNotify w.ring w.drv
    let sendKick := shouldKick || forceSpurious
    if sendKick then
      let (ring', dev', devOut) := stepPackedDevice pol ram w.ring w.dev (.kick notifOff notifWrap)
      ({ w with ring := ring', drv := drv', dev := dev' },
       .drvKickChecked true notifOff notifWrap (some devOut))
    else
      ({ w with drv := drv' }, .drvKickChecked false notifOff notifWrap none)
  | .drvConsumeUsed =>
    match packedDrvConsumeUsed w.ring w.drv with
    | none => (w, .drvConsumed none)
    | some (drv', bid, writtenLen, req) =>
      ({ w with
         drv           := drv'
         consumedSlots := w.consumedSlots + req.slotCount },
       .drvConsumed (some (bid, writtenLen)))
  | .drvSetEventSuppression mode eventOff =>
    match packedDrvSetEventSuppression w.ring w.drv mode eventOff with
    | none => (w, .drvEventUpdated false)
    | some ring' => ({ w with ring := ring' }, .drvEventUpdated true)
  | .devPopAvail =>
    let (ring', dev', out) := stepPackedDevice pol ram w.ring w.dev .popAvail
    let poppedInc := match out with | .popped req => req.slotCount | _ => 0
    ({ w with ring := ring', dev := dev', poppedSlots := w.poppedSlots + poppedInc },
     .devStep out)
  | .devCompleteHead bytesWritten =>
    match w.dev.inFlight with
    | [] => (w, .devIdle)
    | req :: _ =>
      let capped := min bytesWritten req.writableCap
      let (ring', dev', out) :=
        stepPackedDevice pol ram w.ring w.dev (.completeUsed req.bufferId capped)
      let compInc := match out with | .completed _ _ _ => req.slotCount | _ => 0
      ({ w with ring := ring', dev := dev', completedSlots := w.completedSlots + compInc },
       .devStep out)
  | .devCompleteById bufferId bytesWritten =>
    if w.dev.cfg.features.inOrder then
      match w.dev.inFlight with
      | req :: _ =>
        if req.bufferId == bufferId && bytesWritten ≤ req.writableCap && bytesWritten < U32_MOD then
          let (ring', dev', out) :=
            stepPackedDevice pol ram w.ring w.dev (.completeUsed bufferId bytesWritten)
          let compInc := match out with | .completed _ _ _ => req.slotCount | _ => 0
          ({ w with ring := ring', dev := dev', completedSlots := w.completedSlots + compInc },
           .devStep out)
        else
          (w, .devIdle)
      | [] => (w, .devIdle)
    else
      match w.dev.inFlight.find? (fun r => r.bufferId == bufferId) with
      | none => (w, .devIdle)
      | some req =>
        if bytesWritten ≤ req.writableCap && bytesWritten < U32_MOD then
          let (ring', dev', out) :=
            stepPackedDevice pol ram w.ring w.dev (.completeUsed bufferId bytesWritten)
          let compInc := match out with | .completed _ _ _ => req.slotCount | _ => 0
          ({ w with ring := ring', dev := dev', completedSlots := w.completedSlots + compInc },
           .devStep out)
        else
          (w, .devIdle)
  | .devCheckUsedNotify =>
    let (ring', dev', out) := stepPackedDevice pol ram w.ring w.dev .checkUsedNotify
    ({ w with ring := ring', dev := dev' }, .devStep out)
  | .devUpdateDeviceEvent mode eventOff =>
    let (ring', dev', out) := stepPackedDevice pol ram w.ring w.dev (.updateDeviceEvent mode eventOff)
    ({ w with ring := ring', dev := dev' }, .devStep out)
  | .resetAll =>
    (initPackedCoupledWorld w.dev.cfg, .resetDone)

/-- Execute a multi-step trace of Packed Driver ↔ Device actions. -/
def runPackedCoupledTrace
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld) :
    List PackedCoupledAction → PackedCoupledWorld × List PackedCoupledOutcome
  | [] => (w, [])
  | act :: rest =>
    let (w1, out) := stepPackedCoupled pol ram w act
    let (wFinal, outs) := runPackedCoupledTrace pol ram w1 rest
    (wFinal, out :: outs)

namespace PackedOwnership

/-- Ownership of a physical ring slot (§2.8.15–16). Publishing USED does not by itself
    give the driver permission to write. The driver has to observe the completion first. -/
inductive Phase where
  | driver
  | available
  | used
  | skipped
  deriving DecidableEq, Repr

/-- The descriptor fields and the publication flag word are separate stores. -/
inductive Store where
  | fields (addr : BitVec 64) (len : BitVec 32) (id : BitVec 16)
  | flags (value : BitVec 16)
  deriving DecidableEq, Repr

def Store.apply (op : Store) (d : PackedDesc) : PackedDesc :=
  match op with
  | .fields addr len id => { d with addr, len, id }
  | .flags value => { d with flags := value }

inductive Writer where
  | driver
  | device
  deriving DecidableEq, Repr

/-- §2.8.15: after returning a slot the device cannot change it until republication. -/
@[oasis "packed.desc.dev_no_change_after_used" definition]
def DeviceStable (phase : Phase) (before after : PackedDesc) : Prop :=
  phase ≠ .available → after = before

/-- §2.8.16: a driver cannot change a descriptor it has made available. -/
@[oasis "packed.desc.drv_no_change_after_avail" definition]
def DriverStable (phase : Phase) (before after : PackedDesc) : Prop :=
  phase = .available → after = before

/-- §2.8.16: even a visible USED transition is insufficient until the driver's read. -/
@[oasis "packed.desc.drv_observe_used_before_reuse" definition]
def ObserveBeforeReuse (phase : Phase) (before after : PackedDesc) : Prop :=
  (phase = .used ∨ phase = .skipped) → after = before

/-- Execute a single store. A same-value store does not change the descriptor. Only an
    actual AVAIL or USED transition transfers ownership, in either wrap direction. -/
@[oasis "packed.desc.dev_no_change_after_used" decision,
  oasis "packed.desc.drv_no_change_after_avail" decision,
  oasis "packed.desc.drv_observe_used_before_reuse" decision]
def store (writer : Writer) (phase : Phase) (d : PackedDesc) (op : Store) :
    Option (Phase × PackedDesc) := do
  let next := op.apply d
  if next = d then return (phase, d)
  match writer with
  | .driver =>
    guard (phase == .driver)
    return (if next.availBit != d.availBit then .available else phase, next)
  | .device =>
    guard (phase == .available)
    return (if next.usedBit != d.usedBit then .used else phase, next)

/-- A fine-grained execution shares the descriptor memory of the coupled queue. -/
structure State where
  world : PackedCoupledWorld
  phases : List Phase
  deriving DecidableEq, Repr

def init (cfg : VqConfig) : State :=
  ⟨initPackedCoupledWorld cfg, List.replicate cfg.size .driver⟩

/-- Each store sees the previous store's descriptor and ownership, not just the
    final descriptor at the end of the queue operation. -/
def write (s : State) (writer : Writer) (slot : Nat) (op : Store) : Option State := do
  let d ← s.world.ring.descRing[slot]?
  let phase ← s.phases[slot]?
  let (phase', d') ← store writer phase d op
  return { world := { s.world with ring.descRing := s.world.ring.descRing.set slot d' }
           phases := s.phases.set slot phase' }

/-- §2.8.2, §2.8.6, §2.8.8: the driver polls the next used head. Its buffer ID determines
    the span, including skipped slots which have no individual USED transition. -/
def poll (w : PackedCoupledWorld) : Option (PackedDriverState × Nat) := do
  if w.drv.cfg.features.inOrder then
    let (drv, _, _, batch) ← packedDrvConsumeUsedInOrder w.ring w.drv
    return (drv, (batch.map PackedDrvActiveReq.slotCount).sum)
  let (drv, _, _, req) ← packedDrvConsumeUsed w.ring w.drv
  return (drv, req.slotCount)

/-- Observation reads the shared ring, never a caller-supplied flag or span. -/
@[oasis "packed.desc.drv_observe_used_before_reuse" decision]
def observe (s : State) : Option State := do
  let w := s.world
  let head := w.drv.usedCursor.index
  guard (s.phases[head]? == some .used)
  let (drv, count) ← poll w
  let slots := packedChainSlots w.drv.cfg.size head count
  guard (slots.drop 1 |>.all fun i => s.phases[i]? == some .skipped)
  return { world := { w with drv, consumedSlots := w.consumedSlots + count }
           phases := slots.foldl (fun ps i => ps.set i .driver) s.phases }

/-- An observation covers the polled descriptor and any slots skipped by that completion. -/
@[oasis "packed.desc.drv_observe_used_before_reuse" definition]
def Observed (s : State) (i : Nat) : Prop :=
  let w := s.world
  let cur := w.drv.usedCursor
  ∃ d drv count, s.phases[cur.index]? = some .used ∧ w.ring.descRing[cur.index]? = some d ∧
    packedDescIsUsed d cur.wrapCounter = true ∧ poll w = some (drv, count) ∧
    i ∈ packedChainSlots w.drv.cfg.size cur.index count

/-- Refine the descriptor writes of a queue operation into field and flag stores.
    Require a real handoff at every published slot. The resulting ring must agree with
    the queue transition, including untouched slots. The optional check sees the
    shared ring immediately before each flag store. -/
@[oasis "packed.desc.dev_no_change_after_used" decision,
  oasis "packed.desc.drv_no_change_after_avail" decision,
  oasis "packed.desc.drv_observe_used_before_reuse" decision]
def commit (s : State) (writer : Writer) (slots : List Nat) (target : PackedCoupledWorld)
    (beforeFlags : (slot : Nat) → (staged : State) → Bool := fun _ _ => true) :
    Option State := do
  match slots with
  | [] =>
    guard (s.world.ring.descRing == target.ring.descRing)
    return { s with world := target }
  | i :: rest =>
    let d ← target.ring.descRing[i]?
    let staged ← write s writer i (.fields d.addr d.len d.id)
    guard (beforeFlags i staged)
    let published ← write staged writer i (.flags d.flags)
    guard (s.phases[i]? != published.phases[i]?)
    commit published writer rest target beforeFlags

/-- Mark skipped slots as returned without inventing a flag store. For a multi-buffer
    request, each written head has its own USED transition (§2.8.9). -/
def finish (s : State) (heads : List Nat) (target : PackedCoupledWorld) : Option State := do
  let w := s.world
  let span := target.completedSlots - w.completedSlots
  let slots := packedChainSlots w.dev.cfg.size w.dev.usedCursor.index span
  let skipped := slots.filter fun i => !heads.contains i
  let published ← commit s .device heads target
  guard (skipped.all fun i => published.phases[i]? == some .available)
  return { published with phases := skipped.foldl (fun ps i => ps.set i .skipped) published.phases }

/-- §2.8.17: at the head flag store, every continuation must already be available
    for its own lap of the ring. The order among continuations is unrestricted. -/
@[oasis "packed.sg.drv_head_avail_last" definition]
def TailsAvailable (drv : PackedDriverState) (count : Nat) (staged : State) : Prop :=
  ∀ offset, 0 < offset → offset < count →
    let pos := drv.availCursor.advance drv.cfg.size offset
    ∃ d, staged.world.ring.descRing[pos.index]? = some d ∧ d.isAvailable pos.wrapCounter = true

/-- Check the continuation flags for the entire direct chain. -/
@[oasis "packed.sg.drv_head_avail_last" decision]
def tailsAvailable (drv : PackedDriverState) (count : Nat) (staged : State) : Bool :=
  (List.range count).all fun offset =>
    let pos := drv.availCursor.advance drv.cfg.size offset
    offset == 0 || (staged.world.ring.descRing[pos.index]?).any (·.isAvailable pos.wrapCounter)

/-- Check the continuation flags only when the driver is about to publish the head. -/
def atHead (head : Nat) (check : (staged : State) → Bool) (slot : Nat) (staged : State) : Bool :=
  slot != head || check staged

/-- Execute the coupled queue at descriptor-store granularity. Only a successful poll
    can return slots to the driver. A failed poll leaves the state unchanged. -/
@[oasis "packed.desc.dev_no_change_after_used" decision,
  oasis "packed.desc.drv_no_change_after_avail" decision,
  oasis "packed.desc.drv_observe_used_before_reuse" decision,
  oasis "packed.sg.drv_head_avail_last" decision]
def step (pol : QueuePolicy) (ram : RamLayout) (s : State) (act : PackedCoupledAction)
    (beforeHeadPublish : (count : Nat) → (staged : State) → Bool := fun _ _ => true) :
    Option State := do
  let w := s.world
  match act with
  | .resetAll => return init w.dev.cfg
  | .drvConsumeUsed => return (observe s).getD s
  | _ =>
    let (target, out) := stepPackedCoupled pol ram w act
    match out with
    | .drvPublished _ count =>
      let slots := packedChainSlots w.drv.cfg.size w.drv.availCursor.index count
      commit s .driver (slots.rotateLeft 1) target
        (atHead w.drv.availCursor.index (beforeHeadPublish count))
    | .devStep (.completed _ _ usedAt) => finish s [usedAt.index] target
    | _ =>
      guard (w.ring.descRing == target.ring.descRing)
      return { s with world := target }

/-- A running-queue trace records each action with the state in which it occurs. -/
inductive RunningTrace (pol : QueuePolicy) (ram : RamLayout) :
    (start : State) → (events : List (State × PackedCoupledAction)) → (last : State) → Prop where
  | nil (s : State) : RunningTrace pol ram s [] s
  | cons {s t last : State} {act : PackedCoupledAction}
      {events : List (State × PackedCoupledAction)}
      (notReset : act ≠ .resetAll) (next : step pol ram s act = some t)
      (rest : RunningTrace pol ram t events last) :
      RunningTrace pol ram s ((s, act) :: events) last

/-- Compressed IN_ORDER completion writes only the head of the batch (§2.8.8). -/
def completeBatch (s : State) (count written : Nat) : Option State := do
  let w := s.world
  let (ring, dev, _, pos) ← stepPackedDeviceCompleteInOrderBatch w.ring w.dev count written
  let span := ((w.dev.inFlight.take count).map PackedInFlightReq.slotCount).sum
  finish s [pos.index] { w with ring, dev, completedSlots := w.completedSlots + span }

/-- §2.8.9: complete the tail buffers before publishing the first used descriptor. -/
def completeMulti (s : State) (written : List Nat) : Option State := do
  let w := s.world
  let (head, tail, dev) ← packedMultiBufferWrites w.dev written
  let writes := tail ++ [head]
  let span := ((w.dev.inFlight.take written.length).map PackedInFlightReq.slotCount).sum
  let ring := { w.ring with descRing := writeIndexedEntries w.ring.descRing writes }
  finish s (writes.map Prod.fst) { w with ring, dev, completedSlots := w.completedSlots + span }

namespace Completion

/-- §2.8.12: a device finishes processing a buffer, starts its used descriptor
    with a field store, then publishes USED. All three actions name the buffer ID. -/
inductive Action where
  | complete (id written : Nat)
  | start (id : Nat)
  | publish (id : Nat)
  deriving DecidableEq, Repr

/-- A used head reserved at the device's used cursor, not the request's original slot. -/
structure Head where
  slot : Nat
  desc : PackedDesc
  deriving DecidableEq, Repr

def Head.id (head : Head) : Nat := head.desc.id.toNat

/-- Individual completions between coupled queue actions. Driver access resumes
    after the burst drains. In a well-formed run from an empty burst,
    `awaitingFirstStore` and `awaitingUsedPublish` are disjoint: the first store
    moves a completion from one list to the other. -/
structure Burst where
  /-- Queue state updated by the individual descriptor stores. -/
  storeState : State
  /-- Queue state as if all accepted completions had already been published. -/
  completionState : State
  /-- Completed requests waiting for their first descriptor store, in completion order. -/
  awaitingFirstStore : List Head := []
  /-- Descriptors whose fields have been written but whose USED flag has not been published. -/
  awaitingUsedPublish : List Head := []
  deriving DecidableEq, Repr

/-- Use the queue's in-flight lookup, IN_ORDER check, length check and cursor advance.
    A rejected completion leaves the coupled queue idle and reserves no descriptor. -/
def reserve (pol : QueuePolicy) (ram : RamLayout) (s : State) (id written : Nat) :
    Option (State × Head) := do
  let t ← PackedOwnership.step pol ram s (.devCompleteById id written)
  guard (s.world.completedSlots < t.world.completedSlots)
  let slot := s.world.dev.usedCursor.index
  let desc ← t.world.ring.descRing[slot]?
  return (t, ⟨slot, desc⟩)

/-- Start only the oldest completed write. After the first store, any descriptor whose
    write has started can publish its flags, independently of the other writes. -/
def step (pol : QueuePolicy) (ram : RamLayout) (b : Burst) (act : Action) : Option Burst := do
  match act with
  | .complete id written =>
    let (completionState, head) ← reserve pol ram b.completionState id written
    guard (head.id = id)
    return { b with completionState, awaitingFirstStore := b.awaitingFirstStore ++ [head] }
  | .start id =>
    let head :: rest := b.awaitingFirstStore | none
    guard (head.id = id)
    let d := head.desc
    let storeState ← write b.storeState .device head.slot (.fields d.addr d.len d.id)
    return { b with
      storeState
      awaitingFirstStore := rest
      awaitingUsedPublish := head :: b.awaitingUsedPublish }
  | .publish id =>
    let head ← b.awaitingUsedPublish.find? (fun h => h.id == id)
    let storeState ← write b.storeState .device head.slot (.flags head.desc.flags)
    return { b with storeState, awaitingUsedPublish := b.awaitingUsedPublish.erase head }

@[oasis "packed.ring.write_start_in_completion_order" decision]
def run (pol : QueuePolicy) (ram : RamLayout) (b : Burst) (actions : List Action) : Option Burst :=
  actions.foldlM (step pol ram) b

/-- Resume with the reference queue's cursor and skipped-slot accounting only when
    all stores have finished and the ring in `storeState` matches `completionState`'s ring. -/
def drain (b : Burst) : Option State := do
  guard (b.awaitingFirstStore.isEmpty && b.awaitingUsedPublish.isEmpty)
  guard (b.storeState.world.ring.descRing == b.completionState.world.ring.descRing)
  return b.completionState

def completions (actions : List Action) : List Nat :=
  actions.filterMap fun | .complete id _ => some id | _ => none

def starts (actions : List Action) : List Nat :=
  actions.filterMap fun | .start id => some id | _ => none

/-- §2.8.12: any finite execution can end with completions awaiting their first
    store. Neither submission order nor the order of subsequent stores is constrained. -/
@[oasis "packed.ring.write_start_in_completion_order" definition]
def StartsInCompletionOrder (actions : List Action) : Prop :=
  starts actions <+: completions actions

end Completion

end PackedOwnership

end LeanVirtio
