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
  | drvConsumed (elem : Option UsedElem)
  | drvHintsUpdated (accepted : Bool)
  | devStep (out : SplitStepOutcome)
  | devIdle
  | resetDone
  deriving DecidableEq, Repr

/-- Execute one step of the coupled Split Driver ↔ Device state machine.
    Driver branches read/write only `(w.ring, w.drv)`; Device branches read/write only
    `(w.ring, w.dev)` via `stepSplitDevice` (`stepSplitQueue`). -/
@[oasis "split.avail.monotonic_idx" decision]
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

end LeanVirtio
