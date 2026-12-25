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
# Scoped Machine-Level Conformance for Split Virtqueue Notifications (§2.7.7.2, §2.7.10.1)

Defines `MustConformance`, `ShouldConformance`, and `StrictConformance` scoped
strictly to Split Virtqueue notification decisions (not general queue conformance):
1. `SplitUsedNotify`: device used-buffer notifications over `SplitDevState`,
   `SplitQueueAction`, and `SplitStepOutcome` (§2.7.7.2).
2. `SplitAvailNotify`: driver available-buffer notifications over `SplitCoupledWorld`,
   `SplitCoupledAction`, and `SplitCoupledOutcome` (§2.7.10.1).

Obligations are derived from an observer cursor tracking actual emitted completions
or publications and actual notification checks, never from mutable fields inside the
candidate machine's state. When no new entries were produced since the previous check,
no obligation (`none`) is emitted so idle checks are not conflated with `SHOULD NOT`.
In `SplitUsedNotify`, `halted` clears upon `.completed` and never exempts a `.notified`
outcome from checking `obligation`; fault admissibility itself (a candidate that
permanently emits `.faultTriggered` and `.haltedNeedsReset`) is outside this
notification-only predicate.
-/
module

public import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device

@[expose] public section

namespace LeanVirtio

/-! ## Shared Cursor Obligation & Finite-Trace Runner -/

/-- Shared modular cursor/interval obligation across both Split notification senders:
    returns `none` when `sinceCheck == 0`, and `some .mustNotify` after a full `2^16` lap
    under `VIRTIO_F_EVENT_IDX`. -/
def notifyCursorObligation (features : VqFeatures)
    (next lastChecked : BitVec 16) (sinceCheck : Nat)
    (base : (next : BitVec 16) → (previous : BitVec 16) → NotifyObligation) : Option NotifyObligation :=
  if sinceCheck == 0 then
    none
  else if features.eventIdx && decide (sinceCheck >= U16_MOD) then
    some .mustNotify
  else
    some (base next lastChecked)

/-- Observer-carrying finite-trace check shared by both Split notification senders. -/
def runNotifyChecks {S A O Obs : Type}
    (step : (state : S) → (act : A) → S × O)
    (adv : (obs : Obs) → (act : A) → (out : O) → Obs)
    (chk : (obs : Obs) → (act : A) → (out : O) → Prop) :
    S → Obs → List A → Prop
  | _, _, [] => True
  | st, obs, act :: rest =>
    let res := step st act
    chk obs act res.2 ∧ runNotifyChecks step adv chk res.1 (adv obs act res.2) rest

/-! ## 1. Split Device Used-Buffer Notifications (§2.7.7.2) -/

namespace SplitUsedNotify

/-- Candidate Split device step function judged strictly on used-buffer notification decisions. -/
abbrev Step := (state : SplitDevState) → (act : SplitQueueAction) → SplitDevState × SplitStepOutcome

/-- Independent observer state tracking emitted completions, checks, and reset/halt status. -/
structure Obs where
  nextUsed            : BitVec 16 := 0
  lastCheckedUsed     : BitVec 16 := 0
  completedSinceCheck : Nat := 0
  halted              : Bool := false
  deriving DecidableEq, Repr, Inhabited

/-- Advance the observer cursor from an observed `(action, outcome)` pair. -/
def advanceObs (obs : Obs) (act : SplitQueueAction) (out : SplitStepOutcome) : Obs :=
  match act, out with
  | .resetQueue, .resetDone => {}
  | _, .faultTriggered _ => { obs with halted := true }
  | .completeUsed _ _, .completed _ _ =>
    { obs with
      nextUsed            := obs.nextUsed + 1
      completedSinceCheck := obs.completedSinceCheck + 1
      halted              := false }
  | .checkUsedNotify _ _, .notified _ =>
    { obs with
      lastCheckedUsed     := obs.nextUsed
      completedSinceCheck := 0 }
  | _, _ => obs

/-- Used-buffer notification obligation derived from observed completions since the last check.
    Returns `none` when `completedSinceCheck == 0`, and `some .mustNotify` after a full `2^16`
    lap under `VIRTIO_F_EVENT_IDX`. -/
def obligation (features : VqFeatures) (obs : Obs)
    (availFlags usedEvent : BitVec 16) : Option NotifyObligation :=
  notifyCursorObligation features obs.nextUsed obs.lastCheckedUsed obs.completedSinceCheck
    (splitUsedNotifyObligation features availFlags usedEvent)

/-- Executable mandatory single-step check on device used-buffer notification decisions.
    An admissible `.checkUsedNotify` must emit `.notified sent` satisfying
    `NotifyObligation.mustCheck` (even if `obs.halted = true`), or `.haltedNeedsReset`
    when `obs.halted = true`. -/
def stepMustCheck (features : VqFeatures) (obs : Obs)
    (act : SplitQueueAction) (out : SplitStepOutcome) : Bool :=
  match act, out with
  | .checkUsedNotify availFlags usedEvent, .notified sent =>
    (obligation features obs availFlags usedEvent).all (·.mustCheck sent)
  | .checkUsedNotify _ _, .haltedNeedsReset => obs.halted
  | .checkUsedNotify _ _, _ => false
  | _, _ => true

/-- Mandatory single-step check on device used-buffer notification decisions. -/
def stepMustOk (features : VqFeatures) (obs : Obs)
    (act : SplitQueueAction) (out : SplitStepOutcome) : Prop :=
  stepMustCheck features obs act out = true

/-- Recommended single-step check on device used-buffer notification decisions.
    Checks `NotifyObligation.shouldHold` on every emitted `.notified` outcome
    (even if `obs.halted = true`) without imposing any mandatory outcome-shape guard. -/
def stepShouldOk (features : VqFeatures) (obs : Obs)
    (act : SplitQueueAction) (out : SplitStepOutcome) : Prop :=
  match act, out with
  | .checkUsedNotify availFlags usedEvent, .notified sent =>
    match obligation features obs availFlags usedEvent with
    | some o => o.shouldHold sent
    | none => True
  | _, _ => True

/-- Driver-input admissibility for used-buffer notification checks: restricts `avail.flags` to
    `{0, 1}` while permitting `avail.flags = 1` under `VIRTIO_F_EVENT_IDX` (to test bit-0
    ignoring) and arbitrary `used_event` without `VIRTIO_F_EVENT_IDX`. -/
def AdmissibleDriverRun : List SplitQueueAction → Prop
  | [] => True
  | .checkUsedNotify availFlags _ :: rest =>
    splitDevCheckAvailFlagsOk availFlags = true ∧ AdmissibleDriverRun rest
  | _ :: rest => AdmissibleDriverRun rest

/-- Check mandatory used-buffer notification obligations along a finite action list. -/
abbrev runMust (features : VqFeatures) (step : Step)
    (st : SplitDevState) (obs : Obs) (acts : List SplitQueueAction) : Prop :=
  runNotifyChecks step advanceObs (stepMustOk features) st obs acts

/-- Check recommended used-buffer notification behavior along a finite action list. -/
abbrev runShould (features : VqFeatures) (step : Step)
    (st : SplitDevState) (obs : Obs) (acts : List SplitQueueAction) : Prop :=
  runNotifyChecks step advanceObs (stepShouldOk features) st obs acts

/-- Scoped mandatory conformance for Split device used-buffer notifications (§2.7.7.2),
    started from the reset state `initSplitDevState cfg` with matching empty observer `{}`. -/
@[oasis "split.notify.dev_used_no_event_idx" definition,
  oasis "split.notify.dev_used_event_idx" definition]
def MustConformance (cfg : VqConfig) (step : Step) : Prop :=
  ∀ acts, AdmissibleDriverRun acts → runMust cfg.features step (initSplitDevState cfg) {} acts

/-- Scoped recommended behavior for Split device used-buffer notifications (§2.7.7.2),
    started from the reset state `initSplitDevState cfg` with matching empty observer `{}`. -/
@[oasis "split.notify.dev_used_no_event_idx.should_not" definition,
  oasis "split.notify.dev_used_event_idx.should_not" definition]
def ShouldConformance (cfg : VqConfig) (step : Step) : Prop :=
  ∀ acts, AdmissibleDriverRun acts → runShould cfg.features step (initSplitDevState cfg) {} acts

/-- Scoped strict conformance (mandatory ∧ recommended) for Split device used-buffer
    notifications (§2.7.7.2). -/
def StrictConformance (cfg : VqConfig) (step : Step) : Prop :=
  MustConformance cfg step ∧ ShouldConformance cfg step

end SplitUsedNotify

/-! ## 2. Split Driver Available-Buffer Notifications (§2.7.10.1) -/

namespace SplitAvailNotify

/-- Candidate Split closed-loop step function judged strictly on driver available-buffer
    notification decisions. -/
abbrev Step := (world : SplitCoupledWorld) → (act : SplitCoupledAction) →
  SplitCoupledWorld × SplitCoupledOutcome

/-- Independent observer state tracking emitted publications, checks, and committed device
    notification-suppression parameters. -/
structure Obs where
  nextAvail            : BitVec 16 := 0
  lastCheckedAvail     : BitVec 16 := 0
  publishedSinceNotify : Nat := 0
  usedFlags            : BitVec 16 := 0
  availEvent           : BitVec 16 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Advance the observer cursor from an observed `(action, outcome)` pair. -/
def advanceObs (obs : Obs) (act : SplitCoupledAction) (out : SplitCoupledOutcome) : Obs :=
  match act, out with
  | .resetAll, .resetDone => {}
  | .drvPublishDirect _ _, .drvPublished _ =>
    { obs with
      nextAvail            := obs.nextAvail + 1
      publishedSinceNotify := obs.publishedSinceNotify + 1 }
  | .drvPublishIndirect _ _ _, .drvPublished _ =>
    { obs with
      nextAvail            := obs.nextAvail + 1
      publishedSinceNotify := obs.publishedSinceNotify + 1 }
  | .drvCheckAndKick _, .drvKickChecked _ _ =>
    { obs with
      lastCheckedAvail     := obs.nextAvail
      publishedSinceNotify := 0 }
  | .devUpdateAvailEvent newUsedFlags newAvailEvent, .devStep .eventIdxUpdated =>
    { obs with
      usedFlags  := newUsedFlags
      availEvent := newAvailEvent }
  | _, _ => obs

/-- Available-buffer notification obligation derived from observed publications since the last
    check. Returns `none` when `publishedSinceNotify == 0`, and `some .mustNotify` after a full
    `2^16` lap under `VIRTIO_F_EVENT_IDX`. -/
def obligation (features : VqFeatures) (obs : Obs) : Option NotifyObligation :=
  notifyCursorObligation features obs.nextAvail obs.lastCheckedAvail obs.publishedSinceNotify
    (splitAvailNotifyObligation features obs.usedFlags obs.availEvent)

/-- Mandatory single-step check on driver available-buffer notification decisions. -/
def stepMustOk (features : VqFeatures) (obs : Obs)
    (act : SplitCoupledAction) (out : SplitCoupledOutcome) : Prop :=
  match act, out with
  | .drvCheckAndKick _, .drvKickChecked sent _ =>
    match obligation features obs with
    | some o => o.mustHold sent
    | none => True
  | .drvCheckAndKick _, _ => False
  | _, _ => True

/-- Recommended single-step check on driver available-buffer notification decisions. -/
def stepShouldOk (features : VqFeatures) (obs : Obs)
    (act : SplitCoupledAction) (out : SplitCoupledOutcome) : Prop :=
  match act, out with
  | .drvCheckAndKick _, .drvKickChecked sent _ =>
    match obligation features obs with
    | some o => o.shouldHold sent
    | none => True
  | _, _ => True

/-- Check mandatory available-buffer notification obligations along a finite action list. -/
abbrev runMust (features : VqFeatures) (step : Step)
    (w : SplitCoupledWorld) (obs : Obs) (acts : List SplitCoupledAction) : Prop :=
  runNotifyChecks step advanceObs (stepMustOk features) w obs acts

/-- Check recommended available-buffer notification behavior along a finite action list. -/
abbrev runShould (features : VqFeatures) (step : Step)
    (w : SplitCoupledWorld) (obs : Obs) (acts : List SplitCoupledAction) : Prop :=
  runNotifyChecks step advanceObs (stepShouldOk features) w obs acts

/-- Scoped mandatory conformance for Split driver available-buffer notifications (§2.7.10.1),
    started from the reset state `initSplitCoupledWorld cfg` with matching empty observer `{}`. -/
@[oasis "split.notify.drv_avail_no_event_idx" definition,
  oasis "split.notify.drv_avail_event_idx" definition]
def MustConformance (cfg : VqConfig) (step : Step) : Prop :=
  ∀ acts, runMust cfg.features step (initSplitCoupledWorld cfg) {} acts

/-- Scoped recommended behavior for Split driver available-buffer notifications (§2.7.10.1),
    started from the reset state `initSplitCoupledWorld cfg` with matching empty observer `{}`. -/
@[oasis "split.notify.drv_avail_no_event_idx.should_not" definition,
  oasis "split.notify.drv_avail_event_idx.should_not" definition]
def ShouldConformance (cfg : VqConfig) (step : Step) : Prop :=
  ∀ acts, runShould cfg.features step (initSplitCoupledWorld cfg) {} acts

/-- Scoped strict conformance (mandatory ∧ recommended) for Split driver available-buffer
    notifications (§2.7.10.1). -/
def StrictConformance (cfg : VqConfig) (step : Step) : Prop :=
  MustConformance cfg step ∧ ShouldConformance cfg step

end SplitAvailNotify

end LeanVirtio
