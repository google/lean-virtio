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
# Scoped Machine-Level Proofs & Separating Witnesses for Split Notifications (§2.7.7, §2.7.10.1)

Proves:
1. Reference strict conformance (`MustConformance ∧ ShouldConformance`) for
   `stepSplitQueue` (`SplitUsedNotify`) and `stepSplitCoupledNoSpurious` (`SplitAvailNotify`),
   plus mandatory conformance of unmodified `stepSplitCoupled` even when `forceSpurious = true`.
2. Mandatory-only and failing (mandatory-violating) candidate machines differing only in their
   observed notification bit, with same-pre-state/same-action/same-successor-state comparisons.
3. Reachable positive, mandatory-only, and failing witnesses covering both `VIRTIO_F_EVENT_IDX`
   modes, full `2^16` modular wraparound laps (by induction), and repeated idle checks (`none`).
-/
module

public import LeanVirtio.Spec.Virtqueue.StateMachine.SplitNotify
import all LeanVirtio.Spec.Virtqueue.StateMachine.SplitNotify
public import LeanVirtio.Proofs.Virtqueue.Split.Notification
import all LeanVirtio.Proofs.Virtqueue.Split.Notification
public import LeanVirtio.Proofs.Witnesses.Virtqueue
import all LeanVirtio.Proofs.Witnesses.Virtqueue
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import LeanVirtio.Spec.Basic
import LeanVirtio.Spec.Features
import LeanVirtio.Spec.Virtqueue.Common
import LeanVirtio.Spec.Virtqueue.Split
import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import LeanVirtio.Spec.Virtqueue.StateMachine.Device
import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
meta import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
meta import LeanVirtio.Proofs.Witnesses.Virtqueue

public section

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## Shared Helpers & Fixture Configurations -/

def runWithObs {S A O Obs : Type}
    (step : S → A → S × O) (adv : Obs → A → O → Obs)
    (st : S) (obs : Obs) (acts : List A) : S × Obs :=
  acts.foldl (fun p a => let r := step p.1 a; (r.1, adv p.2 a r.2)) (st, obs)

private theorem runNotifyChecks_append {S A O Obs : Type}
    (step : S → A → S × O) (adv : Obs → A → O → Obs) (chk : Obs → A → O → Prop)
    (xs ys : List A) (st : S) (obs : Obs)
    (h : runNotifyChecks step adv chk st obs (xs ++ ys)) :
    let r := runWithObs step adv st obs xs
    runNotifyChecks step adv chk r.1 r.2 ys := by
  induction xs generalizing st obs with
  | nil => exact h
  | cons _ rest ih => exact ih _ _ h.2

private theorem runNotifyChecks_of_inv {S A O Obs : Type}
    (step : S → A → S × O) (adv : Obs → A → O → Obs)
    (chk : Obs → A → O → Prop) (adm : List A → Prop) (inv : S → Obs → Prop)
    (hstep : ∀ st obs act rest, inv st obs → adm (act :: rest) →
      let r := step st act
      chk obs act r.2 ∧ inv r.1 (adv obs act r.2) ∧ adm rest) :
    ∀ acts st obs, inv st obs → adm acts → runNotifyChecks step adv chk st obs acts
  | [], _, _, _, _ => trivial
  | act :: rest, st, obs, hinv, hadm =>
    let ⟨hc, hinv', hadm'⟩ := hstep st obs act rest hinv hadm
    ⟨hc, runNotifyChecks_of_inv step adv chk adm inv hstep rest _ _ hinv' hadm'⟩

private theorem runNotifyChecks_refutes_last {S A O Obs : Type}
    (step : S → A → S × O) (adv : Obs → A → O → Obs) (chk : Obs → A → O → Prop)
    (pre : List A) (last : A) (st : S) (obs0 obs : Obs) (out : O)
    (hobs : (runWithObs step adv st obs0 pre).2 = obs)
    (hout : (step (runWithObs step adv st obs0 pre).1 last).2 = out)
    (hbad : ¬ chk obs last out) :
    ¬ runNotifyChecks step adv chk st obs0 (pre ++ [last]) := by
  intro hrun
  have hchk := (runNotifyChecks_append step adv chk pre [last] st obs0 hrun).1
  rw [hobs, hout] at hchk
  exact hbad hchk

def sampleSplitCfgNoEi1 : VqConfig :=
  { sampleSplitCfg with size := 1, features := { eventIdx := false } }

def sampleSplitCfgEi1 : VqConfig :=
  { sampleSplitCfg with size := 1, features := { eventIdx := true } }

def sampleWrDesc : SplitDesc :=
  { addr := 0x10000, len := 16, flags := VIRTQ_DESC_F_WRITE, next := 0 }

def sampleWrDesc0 : List (Nat × SplitDesc) :=
  [(0, sampleWrDesc)]

/-! ## Split driver receipt of used-buffer notifications (§2.7.7.1) -/

@[model_check "split.notify.drv_handle_spurious", oasis_helper]
theorem splitDrvSpuriousNotifyHandled_iff (pol : QueuePolicy) (ram : RamLayout)
    (w : SplitCoupledWorld) :
    SplitDrvSpuriousNotifyHandled w (stepSplitCoupled pol ram w .drvReceiveUsedNotify) ↔
      w.ring.usedIdx = w.drv.lastSeenUsed := by
  simp [SplitDrvSpuriousNotifyHandled, stepSplitCoupled]

/-- §2.7.7.1: a device notification with no new used entry cannot cause a completion. -/
@[oasis "split.notify.drv_handle_spurious" obligation]
theorem stepSplitCoupled_handles_spurious_notify (pol : QueuePolicy) (ram : RamLayout)
    (w : SplitCoupledWorld) (h : w.ring.usedIdx = w.drv.lastSeenUsed) :
    SplitDrvSpuriousNotifyHandled w (stepSplitCoupled pol ram w .drvReceiveUsedNotify) :=
  (splitDrvSpuriousNotifyHandled_iff pol ram w).mpr h

/-- Complete a buffer and reuse its descriptor without overwriting the stale used entry. -/
def splitUsedNotifyReuseTrace : List SplitCoupledAction :=
  [.drvPublishDirect [] [⟨0x10000, 16⟩], .devPopAvail, .devCompleteHead 16,
   .devCheckUsedNotify, .drvReceiveUsedNotify, .drvConsumeUsed,
   .drvPublishDirect [] [⟨0x10000, 16⟩]]

/-- A real notification leads to a consumable entry. After the driver reuses the descriptor,
    a duplicate notification must not complete the new request with the stale entry. -/
@[oasis "split.notify.drv_handle_spurious" witness, oasis_helper]
theorem witness_split_drv_used_notify :
    let (w, outs) := runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitCoupledWorld sampleSplitCfgEi1) splitUsedNotifyReuseTrace
    outs.drop 3 = [.devStep (.notified true), .drvUsedNotify true,
      .drvConsumed (some { id := 0, len := 16 }), .drvPublished 0] ∧
    w.ring.usedIdx = w.drv.lastSeenUsed ∧
    stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB w .drvReceiveUsedNotify =
      (w, .drvUsedNotify false) := by
  decide

/-- The stale slot has the active request's ID. Dropping that request violates the
    contract even if the driver correctly reports no pending work. -/
@[oasis_helper] theorem neg_split_drv_stale_used_notify :
    let w := (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitCoupledWorld sampleSplitCfgEi1) splitUsedNotifyReuseTrace).1
    w.ring.usedIdx = w.drv.lastSeenUsed ∧ w.drv.activeReqs.map (·.headIdx) = [0] ∧
    w.ring.usedRing[0]? = some { id := 0, len := 16 } ∧
    SplitDrvSpuriousNotifyHandled w (stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB
      w .drvReceiveUsedNotify) ∧
    ¬ SplitDrvSpuriousNotifyHandled w
      ({ w with drv := { w.drv with activeReqs := [] } }, .drvUsedNotify false) := by
  refine ⟨by decide, by decide, by decide, stepSplitCoupled_handles_spurious_notify _ _ _ (by decide),
    fun h => ?_⟩
  exact absurd h.2.2.2.1.length_eq (by decide)

#guard (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
  (initSplitCoupledWorld sampleSplitCfgNoEi1) [.drvReceiveUsedNotify, .drvReceiveUsedNotify]).2 ==
    [.drvUsedNotify false, .drvUsedNotify false]
#guard (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
  (initSplitCoupledWorld sampleSplitCfgNoEi1) [.drvPublishDirect [] [⟨0x10000, 16⟩],
    .devPopAvail, .devCompleteHead 16, .drvReceiveUsedNotify]).2.getLast? == some (.drvUsedNotify true)

/-! ## 1. Split Device Used-Buffer Notifications (`SplitUsedNotify`, §2.7.7.2) -/

/-- Mandatory-only variant of `stepSplitQueue`: identical state transition, always emits
    `.notified true` on every non-faulting `.checkUsedNotify`. -/
def stepSplitUsedAlwaysNotify (pol : QueuePolicy) (ram : RamLayout) : SplitUsedNotify.Step :=
  fun st act =>
    match stepSplitQueue pol ram st act with
    | (st', .notified _) => (st', .notified true)
    | other => other

/-- Mandatory-violating variant of `stepSplitQueue`: identical state transition, always emits
    `.notified false` on every non-faulting `.checkUsedNotify`. -/
def stepSplitUsedNeverNotify (pol : QueuePolicy) (ram : RamLayout) : SplitUsedNotify.Step :=
  fun st act =>
    match stepSplitQueue pol ram st act with
    | (st', .notified _) => (st', .notified false)
    | other => other

private def SplitUsedObsMatches (cfg : VqConfig) (st : SplitDevState)
    (obs : SplitUsedNotify.Obs) : Prop :=
  st.cfg = cfg ∧
  st.nextUsed = obs.nextUsed ∧
  st.lastCheckedUsed = obs.lastCheckedUsed ∧
  st.completedSinceCheck = obs.completedSinceCheck ∧
  st.needsReset = obs.halted

private theorem splitStatefulShouldNotify_eq_obligation
    (cfg : VqConfig) (st : SplitDevState) (obs : SplitUsedNotify.Obs)
    (availFlags usedEvent : BitVec 16) (h : SplitUsedObsMatches cfg st obs) :
    splitStatefulShouldNotify st availFlags usedEvent =
      ((SplitUsedNotify.obligation cfg.features obs availFlags usedEvent).map
        NotifyObligation.shouldSend).getD false := by
  rcases h with ⟨hcfg, hnext, hlast, hcomp, _⟩
  unfold splitStatefulShouldNotify SplitUsedNotify.obligation notifyCursorObligation
    splitUsedNotifyObligation
  rw [hcfg, hnext, hlast, hcomp]
  by_cases hc : obs.completedSinceCheck = 0
  · simp [hc]
  · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    cases cfg.features.eventIdx with
    | false =>
      simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, Option.map_some, Option.getD_some]
      cases (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0 <;> rfl
    | true =>
      by_cases hlap : obs.completedSinceCheck ≥ U16_MOD
      · simp [hlap, NotifyObligation.shouldSend]
      · simp only [Bool.true_and, decide_eq_false hlap, Bool.false_eq_true, ↓reduceIte,
          Option.map_some, Option.getD_some]
        cases virtqNeedEvent usedEvent obs.nextUsed obs.lastCheckedUsed <;> rfl

private theorem splitUsedObsMatches_step (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) (st : SplitDevState) (obs : SplitUsedNotify.Obs)
    (act : SplitQueueAction) (h : SplitUsedObsMatches cfg st obs) :
    SplitUsedObsMatches cfg
      (stepSplitQueue pol ram st act).1
      (SplitUsedNotify.advanceObs obs act (stepSplitQueue pol ram st act).2) := by
  rcases h with ⟨hcfg, hnext, hlast, hcomp, hhalt⟩
  unfold stepSplitQueue
  by_cases hres : act = .resetQueue
  · subst hres
    simp [SplitUsedNotify.advanceObs, SplitUsedObsMatches, initSplitDevState, hcfg]
  · cases hnr : st.needsReset with
    | true =>
      have hcond : (act != .resetQueue && true) = true := by simp [bne_iff_ne, hres]
      simp only [hcond, ↓reduceIte, SplitUsedNotify.advanceObs, SplitUsedObsMatches]
      exact ⟨hcfg, hnext, hlast, hcomp, hhalt⟩
    | false =>
      have hoh : obs.halted = false := hhalt.symm.trans hnr
      simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      cases act with
      | resetQueue => exact False.elim (hres rfl)
      | kick _ =>
        dsimp only []
        split <;> simp [SplitUsedNotify.advanceObs, applySplitFault,
          SplitUsedObsMatches, hcfg, hnext, hlast, hcomp, hnr, hoh]
      | popAvail _ _ _ _ =>
        dsimp only []
        repeat (first | split | simp [SplitUsedNotify.advanceObs, applySplitFault,
          SplitUsedObsMatches, hcfg, hnext, hlast, hcomp, hnr, hoh])
      | completeUsed _ _ =>
        dsimp only []
        repeat (first | split | simp [SplitUsedNotify.advanceObs, applySplitFault,
          SplitUsedObsMatches, hcfg, hnext, hlast, hcomp])
      | checkUsedNotify _ _ =>
        dsimp only []
        split <;> simp [SplitUsedNotify.advanceObs, applySplitFault,
          SplitUsedObsMatches, hcfg, hnext, hlast, hcomp, hoh]
      | updateAvailEvent _ _ =>
        dsimp only []
        split <;> simp [SplitUsedNotify.advanceObs, applySplitFault,
          SplitUsedObsMatches, hcfg, hnext, hlast, hcomp, hoh]

private theorem splitUsed_variant_preserves_obs (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) (st : SplitDevState) (obs : SplitUsedNotify.Obs)
    (act : SplitQueueAction) (forced : Bool) (h : SplitUsedObsMatches cfg st obs) :
    let fn : SplitUsedNotify.Step := fun s a =>
      match stepSplitQueue pol ram s a with
      | (s', .notified _) => (s', .notified forced)
      | other => other
    SplitUsedObsMatches cfg (fn st act).1
      (SplitUsedNotify.advanceObs obs act (fn st act).2) := by
  dsimp only []
  have hbase := splitUsedObsMatches_step pol ram cfg st obs act h
  cases hsq : stepSplitQueue pol ram st act with
  | mk st' out =>
    rw [hsq] at hbase
    cases out with
    | notified _ => cases act <;> simpa [SplitUsedNotify.advanceObs] using hbase
    | _ => exact hbase

private theorem splitUsed_adm_tail :
    ∀ (act : SplitQueueAction) (rest : List SplitQueueAction),
      SplitUsedNotify.AdmissibleDriverRun (act :: rest) →
      (match act with
       | .checkUsedNotify availFlags _ => splitDevCheckAvailFlagsOk availFlags = true
       | _ => True) ∧ SplitUsedNotify.AdmissibleDriverRun rest
  | .checkUsedNotify _ _, _, h => h
  | .kick _, _, h | .popAvail _ _ _ _, _, h | .completeUsed _ _, _, h
  | .updateAvailEvent _ _, _, h | .resetQueue, _, h => ⟨trivial, h⟩

/-- Reference `stepSplitQueue` satisfies `SplitUsedNotify.MustConformance` across all
    policies, RAM layouts, and configurations (§2.7.7.2). -/
@[model_check "split.notify.dev_used_event_idx",
  model_check "split.notify.dev_used_no_event_idx", oasis_helper]
theorem splitUsedNotify_ref_mandatory (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) :
    SplitUsedNotify.MustConformance cfg (stepSplitQueue pol ram) :=
  fun acts hadm =>
    runNotifyChecks_of_inv (stepSplitQueue pol ram) SplitUsedNotify.advanceObs
      (SplitUsedNotify.stepMustOk cfg.features) SplitUsedNotify.AdmissibleDriverRun
      (SplitUsedObsMatches cfg)
      (fun st obs act rest hmatch h => by
        obtain ⟨hh, hr⟩ := splitUsed_adm_tail act rest h
        refine ⟨?_, splitUsedObsMatches_step pol ram cfg st obs act hmatch, hr⟩
        cases act with
        | checkUsedNotify af ue =>
          dsimp only [SplitUsedNotify.stepMustOk, SplitUsedNotify.stepMustCheck]
          cases hhal : obs.halted with
          | true => simp [stepSplitQueue, hmatch.2.2.2.2.trans hhal]
          | false =>
            have heq := splitStatefulShouldNotify_eq_obligation cfg st obs af ue hmatch
            simp only [stepSplitQueue, hmatch.2.2.2.2.trans hhal, hh, Bool.and_false,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, heq]
            cases SplitUsedNotify.obligation cfg.features obs af ue with
            | none => rfl
            | some o =>
              exact (notifyObligation_mustCheck_iff o o.shouldSend).mpr
                (notifyObligation_shouldSend_strict o).1
        | _ => trivial)
      acts (initSplitDevState cfg) {} ⟨rfl, rfl, rfl, rfl, rfl⟩ hadm

/-- §2.7.7.2: without `VIRTIO_F_EVENT_IDX`, reference `stepSplitQueue` satisfies
    `SplitUsedNotify.MustConformance`. -/
@[oasis "split.notify.dev_used_no_event_idx" obligation]
theorem splitUsedNotify_ref_mandatory_no_eventIdx
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (_hno : cfg.features.eventIdx = false) :
    SplitUsedNotify.MustConformance cfg (stepSplitQueue pol ram) :=
  splitUsedNotify_ref_mandatory pol ram cfg

/-- §2.7.7.2: with `VIRTIO_F_EVENT_IDX`, reference `stepSplitQueue` satisfies
    `SplitUsedNotify.MustConformance`. -/
@[oasis "split.notify.dev_used_event_idx" obligation]
theorem splitUsedNotify_ref_mandatory_eventIdx
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (_hei : cfg.features.eventIdx = true) :
    SplitUsedNotify.MustConformance cfg (stepSplitQueue pol ram) :=
  splitUsedNotify_ref_mandatory pol ram cfg

/-- Reference `stepSplitQueue` satisfies `SplitUsedNotify.ShouldConformance` across all
    policies, RAM layouts, and configurations (§2.7.7.2). -/
@[model_check "split.notify.dev_used_event_idx.should_not",
  model_check "split.notify.dev_used_no_event_idx.should_not", oasis_helper]
theorem splitUsedNotify_ref_recommended (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) :
    SplitUsedNotify.ShouldConformance cfg (stepSplitQueue pol ram) :=
  fun acts hadm =>
    runNotifyChecks_of_inv (stepSplitQueue pol ram) SplitUsedNotify.advanceObs
      (SplitUsedNotify.stepShouldOk cfg.features) SplitUsedNotify.AdmissibleDriverRun
      (SplitUsedObsMatches cfg)
      (fun st obs act rest hmatch h => by
        obtain ⟨hh, hr⟩ := splitUsed_adm_tail act rest h
        refine ⟨?_, splitUsedObsMatches_step pol ram cfg st obs act hmatch, hr⟩
        cases act with
        | checkUsedNotify af ue =>
          dsimp only [SplitUsedNotify.stepShouldOk]
          cases hhal : obs.halted with
          | true => simp [stepSplitQueue, hmatch.2.2.2.2.trans hhal]
          | false =>
            have heq := splitStatefulShouldNotify_eq_obligation cfg st obs af ue hmatch
            simp only [stepSplitQueue, hmatch.2.2.2.2.trans hhal, hh, Bool.and_false,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte, heq]
            cases SplitUsedNotify.obligation cfg.features obs af ue with
            | none => trivial
            | some o => exact (notifyObligation_shouldSend_strict o).2
        | _ => trivial)
      acts (initSplitDevState cfg) {} ⟨rfl, rfl, rfl, rfl, rfl⟩ hadm

/-- §2.7.7.2: without `VIRTIO_F_EVENT_IDX`, reference `stepSplitQueue` satisfies
    `SplitUsedNotify.ShouldConformance`. -/
@[oasis "split.notify.dev_used_no_event_idx.should_not" obligation]
theorem splitUsedNotify_ref_recommended_no_eventIdx
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (_hno : cfg.features.eventIdx = false) :
    SplitUsedNotify.ShouldConformance cfg (stepSplitQueue pol ram) :=
  splitUsedNotify_ref_recommended pol ram cfg

/-- §2.7.7.2: with `VIRTIO_F_EVENT_IDX`, reference `stepSplitQueue` satisfies
    `SplitUsedNotify.ShouldConformance`. -/
@[oasis "split.notify.dev_used_event_idx.should_not" obligation]
theorem splitUsedNotify_ref_recommended_eventIdx
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (_hei : cfg.features.eventIdx = true) :
    SplitUsedNotify.ShouldConformance cfg (stepSplitQueue pol ram) :=
  splitUsedNotify_ref_recommended pol ram cfg

/-- Reference `stepSplitQueue` satisfies `SplitUsedNotify.StrictConformance` across all
    policies, RAM layouts, and configurations (§2.7.7.2). -/
@[oasis_helper] theorem splitUsedNotify_ref_strict (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) :
    SplitUsedNotify.StrictConformance cfg (stepSplitQueue pol ram) :=
  ⟨splitUsedNotify_ref_mandatory pol ram cfg, splitUsedNotify_ref_recommended pol ram cfg⟩

/-- A device that always notifies on non-faulting checks still satisfies
    `SplitUsedNotify.MustConformance` across all policies, RAM layouts, and configs. -/
@[oasis_helper] theorem splitUsedNotify_alwaysNotify_mandatory (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) :
    SplitUsedNotify.MustConformance cfg (stepSplitUsedAlwaysNotify pol ram) :=
  fun acts hadm =>
    runNotifyChecks_of_inv (stepSplitUsedAlwaysNotify pol ram) SplitUsedNotify.advanceObs
      (SplitUsedNotify.stepMustOk cfg.features) SplitUsedNotify.AdmissibleDriverRun
      (SplitUsedObsMatches cfg)
      (fun st obs act rest hmatch h => by
        obtain ⟨hh, hr⟩ := splitUsed_adm_tail act rest h
        refine ⟨?_, splitUsed_variant_preserves_obs pol ram cfg st obs act true hmatch, hr⟩
        cases act with
        | checkUsedNotify af ue =>
          dsimp only [SplitUsedNotify.stepMustOk, SplitUsedNotify.stepMustCheck,
            stepSplitUsedAlwaysNotify]
          cases hhal : obs.halted with
          | true => simp [stepSplitQueue, hmatch.2.2.2.2.trans hhal]
          | false =>
            simp only [stepSplitQueue, hmatch.2.2.2.2.trans hhal, hh, Bool.and_false,
              Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            cases SplitUsedNotify.obligation cfg.features obs af ue with
            | none => rfl
            | some o => cases o <;> rfl
        | _ => trivial)
      acts (initSplitDevState cfg) {} ⟨rfl, rfl, rfl, rfl, rfl⟩ hadm

/-- A device that never notifies satisfies `SplitUsedNotify.ShouldConformance` across all
    policies, RAM layouts, and configs (it never sends a discouraged notification). -/
@[oasis_helper] theorem splitUsedNotify_neverNotify_recommended (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) :
    SplitUsedNotify.ShouldConformance cfg (stepSplitUsedNeverNotify pol ram) :=
  fun acts hadm =>
    runNotifyChecks_of_inv (stepSplitUsedNeverNotify pol ram) SplitUsedNotify.advanceObs
      (SplitUsedNotify.stepShouldOk cfg.features) SplitUsedNotify.AdmissibleDriverRun
      (SplitUsedObsMatches cfg)
      (fun st obs act rest hmatch h => by
        obtain ⟨_, hr⟩ := splitUsed_adm_tail act rest h
        refine ⟨?_, splitUsed_variant_preserves_obs pol ram cfg st obs act false hmatch, hr⟩
        cases act with
        | checkUsedNotify af ue =>
          dsimp only [SplitUsedNotify.stepShouldOk, stepSplitUsedNeverNotify]
          cases stepSplitQueue pol ram st (.checkUsedNotify af ue) with
          | mk _ out =>
            cases out with
            | notified _ =>
              dsimp only
              cases SplitUsedNotify.obligation cfg.features obs af ue with
              | none => trivial
              | some o => simp [NotifyObligation.shouldHold]
            | _ => trivial
        | _ => trivial)
      acts (initSplitDevState cfg) {} ⟨rfl, rfl, rfl, rfl, rfl⟩ hadm

/-! ### 1b. Reachable Distinguishing Witnesses for `SplitUsedNotify` -/

def usedPreActs : List SplitQueueAction :=
  [.popAvail 1 0 sampleWrDesc0 [], .completeUsed 0 0]

private theorem usedPreActs_obs (cfg : VqConfig) (forced : Bool)
    (hcfg : cfg = sampleSplitCfgNoEi1 ∨ cfg = sampleSplitCfgEi1) :
    (runWithObs
      (fun s a => match stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB s a with
        | (s', .notified _) => (s', .notified forced)
        | other => other)
      SplitUsedNotify.advanceObs (initSplitDevState cfg) {} usedPreActs).2 =
      { nextUsed := 1, lastCheckedUsed := 0, completedSinceCheck := 1, halted := false } := by
  rcases hcfg with rfl | rfl <;> cases forced <;> decide

/-- Positive witness (`split.notify.dev_used_no_event_idx.should_not`):
    Without `VIRTIO_F_EVENT_IDX`, `stepSplitQueue` satisfies `ShouldConformance` and skips a
    suppressed used-buffer notification on a reachable state (`avail.flags = 1`). -/
@[oasis "split.notify.dev_used_no_event_idx.should_not" witness, oasis_helper]
theorem pos_split_used_no_event_idx_should_not :
    SplitUsedNotify.ShouldConformance sampleSplitCfgNoEi1
      (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitCfgNoEi1)
      (usedPreActs ++ [.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0])).2.getLast? =
      some (.notified false) :=
  ⟨splitUsedNotify_ref_recommended _ _ _, by decide⟩

/-- Negative / mandatory-only witness (`split.notify.dev_used_no_event_idx.should_not`). -/
@[oasis "split.notify.dev_used_no_event_idx.should_not" witness, oasis_helper]
theorem neg_split_used_no_event_idx_should_not :
    let st := (runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitCfgNoEi1) usedPreActs).1
    let act := SplitQueueAction.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0
    SplitUsedNotify.MustConformance sampleSplitCfgNoEi1
      (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitUsedNotify.ShouldConformance sampleSplitCfgNoEi1
      (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st act).1 =
      (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB st act).1 ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st act).2 = .notified false ∧
    (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB st act).2 =
      .notified true :=
  ⟨splitUsedNotify_alwaysNotify_mandatory _ _ _,
   fun hrec =>
     runNotifyChecks_refutes_last
       (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB)
       SplitUsedNotify.advanceObs (SplitUsedNotify.stepShouldOk sampleSplitCfgNoEi1.features)
       usedPreActs (.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0)
       (initSplitDevState sampleSplitCfgNoEi1) {}
       { nextUsed := 1, lastCheckedUsed := 0, completedSinceCheck := 1, halted := false }
       (.notified true)
       (usedPreActs_obs sampleSplitCfgNoEi1 true (Or.inl rfl)) (by decide)
       (by simp [SplitUsedNotify.stepShouldOk, SplitUsedNotify.obligation, notifyCursorObligation,
             splitUsedNotifyObligation, sampleSplitCfgNoEi1, sampleSplitCfg,
             VIRTQ_AVAIL_F_NO_INTERRUPT, NotifyObligation.shouldHold])
       (hrec (usedPreActs ++ [.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0])
         (by simp [usedPreActs, SplitUsedNotify.AdmissibleDriverRun, splitDevCheckAvailFlagsOk])),
   by decide, by decide, by decide⟩

/-- Positive witness (`split.notify.dev_used_event_idx.should_not`):
    With `VIRTIO_F_EVENT_IDX`, `stepSplitQueue` satisfies `ShouldConformance` and skips a
    suppressed used-buffer notification on a reachable state (`used_event = 5` on `0 → 1`). -/
@[oasis "split.notify.dev_used_event_idx.should_not" witness, oasis_helper]
theorem pos_split_used_event_idx_should_not :
    SplitUsedNotify.ShouldConformance sampleSplitCfgEi1
      (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitCfgEi1)
      (usedPreActs ++ [.checkUsedNotify 0 5])).2.getLast? = some (.notified false) :=
  ⟨splitUsedNotify_ref_recommended _ _ _, by decide⟩

/-- Negative / mandatory-only witness (`split.notify.dev_used_event_idx.should_not`). -/
@[oasis "split.notify.dev_used_event_idx.should_not" witness, oasis_helper]
theorem neg_split_used_event_idx_should_not :
    let st := (runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitCfgEi1) usedPreActs).1
    let act := SplitQueueAction.checkUsedNotify 0 5
    SplitUsedNotify.MustConformance sampleSplitCfgEi1
      (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitUsedNotify.ShouldConformance sampleSplitCfgEi1
      (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st act).1 =
      (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB st act).1 ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st act).2 = .notified false ∧
    (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB st act).2 =
      .notified true :=
  ⟨splitUsedNotify_alwaysNotify_mandatory _ _ _,
   fun hrec =>
     runNotifyChecks_refutes_last
       (stepSplitUsedAlwaysNotify QueuePolicy.oasisStrict sampleGuestRam256MiB)
       SplitUsedNotify.advanceObs (SplitUsedNotify.stepShouldOk sampleSplitCfgEi1.features)
       usedPreActs (.checkUsedNotify 0 5)
       (initSplitDevState sampleSplitCfgEi1) {}
       { nextUsed := 1, lastCheckedUsed := 0, completedSinceCheck := 1, halted := false }
       (.notified true)
       (usedPreActs_obs sampleSplitCfgEi1 true (Or.inr rfl)) (by decide)
       (by
         have hne : virtqNeedEvent 5#16 1#16 0#16 = false := by decide
         have hlt : decide ((1 : Nat) ≥ U16_MOD) = false := by simp [U16_MOD]
         simp [SplitUsedNotify.stepShouldOk, SplitUsedNotify.obligation, notifyCursorObligation,
           splitUsedNotifyObligation, sampleSplitCfgEi1, sampleSplitCfg, hne, hlt,
           NotifyObligation.shouldHold])
       (hrec (usedPreActs ++ [.checkUsedNotify 0 5])
         (by simp [usedPreActs, SplitUsedNotify.AdmissibleDriverRun, splitDevCheckAvailFlagsOk])),
   by decide, by decide, by decide⟩

/-- Failing-machine witness (`split.notify.dev_used_no_event_idx`):
    Dropping a required notification (`avail.flags = 0`, arbitrary `used_event = 99`) refutes
    `SplitUsedNotify.MustConformance` while `ShouldConformance` still passes. -/
@[oasis_helper] theorem neg_split_used_no_event_idx_must_dropped :
    let st := (runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitCfgNoEi1) usedPreActs).1
    let act := SplitQueueAction.checkUsedNotify 0 99
    SplitUsedNotify.ShouldConformance sampleSplitCfgNoEi1
      (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitUsedNotify.MustConformance sampleSplitCfgNoEi1
      (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st act).1 =
      (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB st act).1 ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st act).2 = .notified true ∧
    (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB st act).2 =
      .notified false :=
  ⟨splitUsedNotify_neverNotify_recommended _ _ _,
   fun hmand =>
     runNotifyChecks_refutes_last
       (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB)
       SplitUsedNotify.advanceObs (SplitUsedNotify.stepMustOk sampleSplitCfgNoEi1.features)
       usedPreActs (.checkUsedNotify 0 99)
       (initSplitDevState sampleSplitCfgNoEi1) {}
       { nextUsed := 1, lastCheckedUsed := 0, completedSinceCheck := 1, halted := false }
       (.notified false)
       (usedPreActs_obs sampleSplitCfgNoEi1 false (Or.inl rfl)) (by decide)
       (by simp [SplitUsedNotify.stepMustOk, SplitUsedNotify.stepMustCheck,
             SplitUsedNotify.obligation, notifyCursorObligation, splitUsedNotifyObligation,
             sampleSplitCfgNoEi1, sampleSplitCfg, VIRTQ_AVAIL_F_NO_INTERRUPT,
             NotifyObligation.mustCheck])
       (hmand (usedPreActs ++ [.checkUsedNotify 0 99])
         (by simp [usedPreActs, SplitUsedNotify.AdmissibleDriverRun, splitDevCheckAvailFlagsOk])),
   by decide, by decide, by decide⟩

/-- Failing-machine witness (`split.notify.dev_used_event_idx`):
    With `VIRTIO_F_EVENT_IDX`, `avail.flags = VIRTQ_AVAIL_F_NO_INTERRUPT` is ignored; dropping
    the required notification on `used_event = 0` (`0 → 1`) refutes `MustConformance` while
    `ShouldConformance` still passes. -/
@[oasis_helper] theorem neg_split_used_event_idx_must_dropped :
    let st := (runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitCfgEi1) usedPreActs).1
    let act := SplitQueueAction.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0
    SplitUsedNotify.ShouldConformance sampleSplitCfgEi1
      (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitUsedNotify.MustConformance sampleSplitCfgEi1
      (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st act).1 =
      (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB st act).1 ∧
    (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB st act).2 = .notified true ∧
    (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB st act).2 =
      .notified false :=
  ⟨splitUsedNotify_neverNotify_recommended _ _ _,
   fun hmand =>
     runNotifyChecks_refutes_last
       (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB)
       SplitUsedNotify.advanceObs (SplitUsedNotify.stepMustOk sampleSplitCfgEi1.features)
       usedPreActs (.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0)
       (initSplitDevState sampleSplitCfgEi1) {}
       { nextUsed := 1, lastCheckedUsed := 0, completedSinceCheck := 1, halted := false }
       (.notified false)
       (usedPreActs_obs sampleSplitCfgEi1 false (Or.inr rfl)) (by decide)
       (by
         have hne : virtqNeedEvent 0#16 1#16 0#16 = true := by decide
         have hlt : decide ((1 : Nat) ≥ U16_MOD) = false := by simp [U16_MOD]
         simp [SplitUsedNotify.stepMustOk, SplitUsedNotify.stepMustCheck,
           SplitUsedNotify.obligation, notifyCursorObligation, splitUsedNotifyObligation,
           sampleSplitCfgEi1, sampleSplitCfg, hne, hlt, NotifyObligation.mustCheck])
       (hmand (usedPreActs ++ [.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0])
         (by simp [usedPreActs, SplitUsedNotify.AdmissibleDriverRun, splitDevCheckAvailFlagsOk])),
   by decide, by decide, by decide⟩

def devPopCompleteCycle (k : Nat) : List SplitQueueAction :=
  [.popAvail (BitVec.ofNat 16 (k + 1)) 0 sampleWrDesc0 [], .completeUsed 0 0]

def devPopCompleteCycles : Nat → List SplitQueueAction
  | 0 => []
  | k + 1 => devPopCompleteCycles k ++ devPopCompleteCycle k

private def usedLapState (k : Nat) (ring : List (Nat × UsedElem)) : SplitDevState :=
  { initSplitDevState sampleSplitCfgEi1 with
    nextAvail := BitVec.ofNat 16 k, nextUsed := BitVec.ofNat 16 k,
    completedSinceCheck := k, usedRing := ring }

private def usedLapObs (k : Nat) : SplitUsedNotify.Obs :=
  { nextUsed := BitVec.ofNat 16 k, lastCheckedUsed := 0,
    completedSinceCheck := k, halted := false }

private theorem splitUsed_admissible_append (xs ys : List SplitQueueAction)
    (hx : SplitUsedNotify.AdmissibleDriverRun xs)
    (hy : SplitUsedNotify.AdmissibleDriverRun ys) :
    SplitUsedNotify.AdmissibleDriverRun (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a _ ih =>
    cases a with
    | checkUsedNotify _ _ => exact ⟨hx.1, ih hx.2⟩
    | _ => exact ih hx

private theorem devPopCompleteCycles_admissible :
    ∀ k, SplitUsedNotify.AdmissibleDriverRun (devPopCompleteCycles k)
  | 0 => trivial
  | k + 1 => splitUsed_admissible_append _ _ (devPopCompleteCycles_admissible k) trivial

private theorem devPopComplete_one_step (k : Nat) (ring : List (Nat × UsedElem)) :
    runWithObs (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitUsedNotify.advanceObs (usedLapState k ring) (usedLapObs k) (devPopCompleteCycle k) =
    (usedLapState (k + 1) ((0, { id := 0, len := 0 }) :: ring.filter (fun p => p.1 != 0)),
     usedLapObs (k + 1)) := by
  dsimp only [runWithObs, devPopCompleteCycle, usedLapState, usedLapObs, List.foldl]
  have hbit : BitVec.ofNat 16 k + 1 = BitVec.ofNat 16 (k + 1) := by simp [BitVec.ofNat_add]
  have hpend : (BitVec.ofNat 16 (k + 1) - BitVec.ofNat 16 k).toNat = 1 := by
    rw [← hbit, BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hcfg1 : sampleSplitCfgEi1 =
      { size := 1, descAddr := 4096, driverAreaAddr := 12288, deviceAreaAddr := 16384,
        features := { eventIdx := true } } := rfl
  have hchain :
      chainSpecWithIndirect (ChainPolicy.oasis true) sampleSplitCfgEi1 sampleGuestRam256MiB
        (oracleOfSplitList sampleWrDesc0) (oracleOfSplitList []) 0 =
      .ok { readable := [], writable := [⟨0x10000, 16⟩], totalBytes := 16,
            stepsVisited := 1, indirectTableRange := none } := rfl
  have hdisj : splitChainRingDisjoint sampleSplitCfgEi1
      { readable := [], writable := [⟨0x10000, 16⟩], totalBytes := 16,
        stepsVisited := 1, indirectTableRange := none } = true := by decide
  have hself : chainWritableNoSelfAlias [] [⟨0x10000, 16⟩] = true := by decide
  have hcross : splitCrossReqNoAlias []
      { readable := [], writable := [⟨0x10000, 16⟩], totalBytes := 16,
        stepsVisited := 1, indirectTableRange := none } = true := by decide
  rw [hcfg1] at hchain hdisj
  have hpop :
      stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB
        { initSplitDevState sampleSplitCfgEi1 with
          nextAvail := BitVec.ofNat 16 k, nextUsed := BitVec.ofNat 16 k,
          completedSinceCheck := k, usedRing := ring }
        (.popAvail (BitVec.ofNat 16 (k + 1)) 0 sampleWrDesc0 []) =
      ({ initSplitDevState sampleSplitCfgEi1 with
          nextAvail := BitVec.ofNat 16 (k + 1), nextUsed := BitVec.ofNat 16 k,
          completedSinceCheck := k,
          inFlight := [{ headIdx := 0, readable := [], writable := [⟨0x10000, 16⟩],
                         writableCap := 16, stepsVisited := 1 }],
          usedRing := ring },
       .popped { headIdx := 0, readable := [], writable := [⟨0x10000, 16⟩],
                 writableCap := 16, stepsVisited := 1 }) := by
    dsimp only [stepSplitUsedNeverNotify]
    unfold stepSplitQueue
    dsimp only [initSplitDevState, QueuePolicy.oasisStrict]
    simp only [hpend, hcfg1, show BitVec.toNat (0 : BitVec 16) = 0 from rfl,
      show (1 > 1) = False by decide, show (1 == 0) = false by decide,
      show ((0 : Nat) ≥ 1) = False by decide, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, List.any_nil]
    rw [hchain]
    simp [deviceChainLimitOk, hdisj, splitIndirectTableRingDisjoint, hself,
      indirectTableWritableDisjoint, hcross]
    rw [← hbit]; rfl
  have hcomp :
      stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB
        { initSplitDevState sampleSplitCfgEi1 with
          nextAvail := BitVec.ofNat 16 (k + 1), nextUsed := BitVec.ofNat 16 k,
          completedSinceCheck := k,
          inFlight := [{ headIdx := 0, readable := [], writable := [⟨0x10000, 16⟩],
                         writableCap := 16, stepsVisited := 1 }],
          usedRing := ring }
        (.completeUsed 0 0) =
      ({ initSplitDevState sampleSplitCfgEi1 with
          nextAvail := BitVec.ofNat 16 (k + 1), nextUsed := BitVec.ofNat 16 (k + 1),
          completedSinceCheck := k + 1, inFlight := [],
          usedRing := (0, { id := 0, len := 0 }) :: ring.filter (fun p => p.1 != 0) },
       .completed { id := 0, len := 0 } true) := by
    dsimp only [stepSplitUsedNeverNotify]
    unfold stepSplitQueue
    simp [initSplitDevState, sampleSplitCfgEi1, sampleSplitCfg,
      U32_MOD, Nat.mod_one, BitVec.ofNat_add]
  rw [hpop, hcomp]
  simp [SplitUsedNotify.advanceObs]
  exact ⟨rfl, by rw [← hbit]; rfl⟩

private theorem devPopCompleteCycles_reach :
    ∀ k, ∃ ring : List (Nat × UsedElem),
      runWithObs (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB)
        SplitUsedNotify.advanceObs (initSplitDevState sampleSplitCfgEi1) {}
        (devPopCompleteCycles k) = (usedLapState k ring, usedLapObs k)
  | 0 => ⟨[], rfl⟩
  | k + 1 => by
    rcases devPopCompleteCycles_reach k with ⟨ring, hreach⟩
    refine ⟨(0, { id := 0, len := 0 }) :: ring.filter (fun p => p.1 != 0), ?_⟩
    show (devPopCompleteCycles k ++ devPopCompleteCycle k).foldl _ _ = _
    rw [List.foldl_append]
    change runWithObs _ _ (runWithObs _ _ _ _ (devPopCompleteCycles k)).1
      (runWithObs _ _ _ _ (devPopCompleteCycles k)).2 (devPopCompleteCycle k) = _
    rw [hreach]
    exact devPopComplete_one_step k ring

/-- Reachable full-lap (`U16_MOD = 65536` completions) witness under `VIRTIO_F_EVENT_IDX`:
    even though `nextUsed = 0 = lastCheckedUsed` so `virtqNeedEvent 42 0 0 = false`, the
    observer tracks `completedSinceCheck = U16_MOD`, requires `.mustNotify`, and
    `stepSplitUsedNeverNotify` fails `SplitUsedNotify.MustConformance`. -/
@[oasis_helper] theorem witness_split_used_full_lap_must_notify :
    virtqNeedEvent 42 0 0 = false ∧
    ∀ (n : Nat), n ≥ U16_MOD →
      let acts := devPopCompleteCycles n ++ [.checkUsedNotify 0 42]
      SplitUsedNotify.AdmissibleDriverRun acts ∧
      SplitUsedNotify.obligation sampleSplitCfgEi1.features
        { nextUsed := BitVec.ofNat 16 n, lastCheckedUsed := 0,
          completedSinceCheck := n, halted := false } 0 42 = some .mustNotify ∧
      ¬ SplitUsedNotify.runMust sampleSplitCfgEi1.features
        (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB)
        (initSplitDevState sampleSplitCfgEi1) {} acts := by
  refine ⟨by decide, fun n hn => ?_⟩
  have hne : (n == 0) = false := beq_false_of_ne (by unfold U16_MOD at hn; omega)
  have hge : decide (n ≥ U16_MOD) = true := decide_eq_true hn
  refine ⟨splitUsed_admissible_append _ _ (devPopCompleteCycles_admissible n) ⟨by decide, trivial⟩,
    ?_, ?_⟩
  · unfold SplitUsedNotify.obligation notifyCursorObligation
    simp only [sampleSplitCfgEi1, sampleSplitCfg, hne, hge,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · intro hrun
    have htail := runNotifyChecks_append
      (stepSplitUsedNeverNotify QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitUsedNotify.advanceObs (SplitUsedNotify.stepMustOk sampleSplitCfgEi1.features)
      (devPopCompleteCycles n) [.checkUsedNotify 0 42]
      (initSplitDevState sampleSplitCfgEi1) {} hrun
    rcases devPopCompleteCycles_reach n with ⟨ring, hreach⟩
    dsimp only [] at htail
    rw [hreach] at htail
    have hstep := htail.1
    unfold SplitUsedNotify.stepMustOk SplitUsedNotify.stepMustCheck stepSplitUsedNeverNotify
      stepSplitQueue SplitUsedNotify.obligation notifyCursorObligation usedLapState usedLapObs
      at hstep
    simp only [initSplitDevState, sampleSplitCfgEi1, sampleSplitCfg,
      splitDevCheckAvailFlagsOk, hne, hge, Bool.true_and,
      Bool.false_eq_true, ↓reduceIte, Bool.and_false,
      NotifyObligation.mustCheck] at hstep
    exact Bool.false_ne_true hstep

/-- Repeated check with no new work: after one completion and check, a second `.checkUsedNotify`
    has `completedSinceCheck = 0`, yields obligation `none` (not `some .shouldNotNotify`), and
    emitting `.notified true` satisfies both `stepMustOk` and `stepShouldOk`. -/
@[oasis_helper] theorem witness_split_used_idle_recheck_no_obligation :
    let res := runWithObs (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitUsedNotify.advanceObs (initSplitDevState sampleSplitCfgEi1) {}
      (usedPreActs ++ [.checkUsedNotify 0 0])
    res.2.completedSinceCheck = 0 ∧
    SplitUsedNotify.obligation sampleSplitCfgEi1.features res.2 0 0 = none ∧
    SplitUsedNotify.stepMustOk sampleSplitCfgEi1.features res.2
      (.checkUsedNotify 0 0) (.notified true) ∧
    SplitUsedNotify.stepShouldOk sampleSplitCfgEi1.features res.2
      (.checkUsedNotify 0 0) (.notified true) := by
  have hobl : SplitUsedNotify.obligation sampleSplitCfgEi1.features
      (runWithObs (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB)
        SplitUsedNotify.advanceObs (initSplitDevState sampleSplitCfgEi1) {}
        (usedPreActs ++ [.checkUsedNotify 0 0])).2 0 0 = none := by decide
  dsimp only []
  refine ⟨by decide, hobl, ?_, ?_⟩
  · dsimp only [SplitUsedNotify.stepMustOk, SplitUsedNotify.stepMustCheck]; rw [hobl]; rfl
  · dsimp only [SplitUsedNotify.stepShouldOk]; rw [hobl]; simp

/-- A prior `.faultTriggered` cannot mask a later `.completed` or a subsequent `.notified false`:
    `advanceObs` clears `halted` on `.completed`, and `stepMustOk` checks `obligation` on every
    `.notified` outcome regardless of `halted`. -/
@[oasis_helper] theorem splitUsed_fault_does_not_mask_later_completion :
    let obs1 := SplitUsedNotify.advanceObs {} (.kick 1)
      (.faultTriggered (.availJumpBeyondQueueSize 1 0 1))
    let obs2 := SplitUsedNotify.advanceObs obs1 (.completeUsed 0 0)
      (.completed { id := 0, len := 0 } true)
    obs1.halted = true ∧
    obs2.halted = false ∧
    obs2.completedSinceCheck = 1 ∧
    ¬ SplitUsedNotify.stepMustOk sampleSplitCfgNoEi1.features obs2
      (.checkUsedNotify 0 0) (.notified false) ∧
    ¬ SplitUsedNotify.stepMustOk sampleSplitCfgNoEi1.features { obs2 with halted := true }
      (.checkUsedNotify 0 0) (.notified false) := by
  simp [SplitUsedNotify.advanceObs, SplitUsedNotify.stepMustOk, SplitUsedNotify.stepMustCheck,
    SplitUsedNotify.obligation, notifyCursorObligation, splitUsedNotifyObligation,
    sampleSplitCfgNoEi1, sampleSplitCfg, VIRTQ_AVAIL_F_NO_INTERRUPT, NotifyObligation.mustCheck]

/-! ## 2. Split Driver Available-Buffer Notifications (`SplitAvailNotify`, §2.7.10.1) -/

/-- Non-spurious driver variant of `stepSplitCoupled`: runs `stepSplitCoupled` identically except
    suppressing caller-injected spurious kicks (`forceSpurious := false`). -/
def stepSplitCoupledNoSpurious (pol : QueuePolicy) (ram : RamLayout) : SplitAvailNotify.Step :=
  fun w act =>
    match act with
    | .drvCheckAndKick _ => stepSplitCoupled pol ram w (.drvCheckAndKick false)
    | other => stepSplitCoupled pol ram w other

/-- Mandatory-only driver variant of `stepSplitCoupled`: always kicks on `.drvCheckAndKick`. -/
def stepSplitAvailAlwaysKick (pol : QueuePolicy) (ram : RamLayout) : SplitAvailNotify.Step :=
  fun w act =>
    match act with
    | .drvCheckAndKick _ => stepSplitCoupled pol ram w (.drvCheckAndKick true)
    | other => stepSplitCoupled pol ram w other

/-- Mandatory-violating driver variant of `stepSplitCoupled`: updates notification tracking state
    via `splitDrvCheckAvailNotify` but never sends a kick. -/
def stepSplitAvailNeverKick (pol : QueuePolicy) (ram : RamLayout) : SplitAvailNotify.Step :=
  fun w act =>
    match act with
    | .drvCheckAndKick _ =>
      let (drv', _) := splitDrvCheckAvailNotify w.ring w.drv
      ({ w with drv := drv' }, .drvKickChecked false none)
    | other => stepSplitCoupled pol ram w other

private theorem splitQueue_cfg_preserved (pol : QueuePolicy) (ram : RamLayout)
    (st : SplitDevState) (act : SplitQueueAction) :
    (stepSplitQueue pol ram st act).1.cfg = st.cfg := by
  unfold stepSplitQueue
  split
  · rfl
  · cases act <;> dsimp only [] <;>
      repeat (first | split | simp [applySplitFault, initSplitDevState])

private theorem splitDevice_cfg_preserved (pol : QueuePolicy) (ram : RamLayout)
    (ring : SplitSharedRing) (dev : SplitDevState) (act : SplitDeviceAction) :
    (stepSplitDevice pol ram ring dev act).2.1.cfg = dev.cfg := by
  cases act with
  | kick => exact splitQueue_cfg_preserved pol ram dev _
  | popAvail =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    split <;> exact splitQueue_cfg_preserved pol ram dev _
  | completeUsed hid bw =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have h := splitQueue_cfg_preserved pol ram dev (.completeUsed hid bw)
    cases hsq : stepSplitQueue pol ram dev (.completeUsed hid bw) with
    | mk dev' out => rw [hsq] at h; cases out <;> exact h
  | checkUsedNotify => exact splitQueue_cfg_preserved pol ram dev _
  | updateAvailEvent uf ae =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have h := splitQueue_cfg_preserved pol ram dev (.updateAvailEvent uf ae)
    cases hsq : stepSplitQueue pol ram dev (.updateAvailEvent uf ae) with
    | mk dev' out => rw [hsq] at h; cases out <;> exact h

private theorem applySplitUsedCommit_preserves_event_fields (evs : List SplitUsedCommitEvent)
    (r : SplitSharedRing) :
    (applySplitUsedCommit r evs).usedFlags = r.usedFlags ∧
    (applySplitUsedCommit r evs).availEvent = r.availEvent := by
  induction evs generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons e _ ih =>
    have he : (applySplitUsedCommitEvent r e).usedFlags = r.usedFlags ∧
        (applySplitUsedCommitEvent r e).availEvent = r.availEvent := by
      cases e with
      | writeUsedId _ _ => dsimp only [applySplitUsedCommitEvent]; split <;> exact ⟨rfl, rfl⟩
      | writeUsedLen _ _ => dsimp only [applySplitUsedCommitEvent]; split <;> exact ⟨rfl, rfl⟩
      | writeUsedIdx _ => exact ⟨rfl, rfl⟩
    exact ⟨(ih _).1.trans he.1, (ih _).2.trans he.2⟩

private def SplitAvailObsMatches (cfg : VqConfig) (w : SplitCoupledWorld)
    (obs : SplitAvailNotify.Obs) : Prop :=
  w.drv.cfg = cfg ∧
  w.dev.cfg = cfg ∧
  w.drv.availIdxShadow = obs.nextAvail ∧
  w.drv.lastNotifiedAvail = obs.lastCheckedAvail ∧
  w.drv.publishedSinceNotify = obs.publishedSinceNotify ∧
  w.ring.usedFlags = obs.usedFlags ∧
  w.ring.availEvent = obs.availEvent

private theorem splitDrvStatefulShouldNotify_eq_obligation
    (cfg : VqConfig) (w : SplitCoupledWorld) (obs : SplitAvailNotify.Obs)
    (h : SplitAvailObsMatches cfg w obs) :
    splitDrvStatefulShouldNotify w.drv w.ring.usedFlags w.ring.availEvent =
      ((SplitAvailNotify.obligation cfg.features obs).map NotifyObligation.shouldSend).getD false := by
  rcases h with ⟨hcfg, _, hnext, hlast, hpub, huf, hae⟩
  unfold splitDrvStatefulShouldNotify SplitAvailNotify.obligation notifyCursorObligation
    splitAvailNotifyObligation
  rw [hcfg, hnext, hlast, hpub, huf, hae]
  by_cases hc : obs.publishedSinceNotify = 0
  · simp [hc]
  · simp only [beq_false_of_ne hc, Bool.false_eq_true, ↓reduceIte]
    cases cfg.features.eventIdx with
    | false =>
      simp only [Bool.false_eq_true, Bool.false_and, ↓reduceIte, Option.map_some, Option.getD_some]
      cases (obs.usedFlags &&& VIRTQ_USED_F_NO_NOTIFY) == 0 <;> rfl
    | true =>
      by_cases hlap : obs.publishedSinceNotify ≥ U16_MOD
      · simp [hlap, NotifyObligation.shouldSend]
      · simp only [Bool.true_and, decide_eq_false hlap, Bool.false_eq_true, ↓reduceIte,
          Option.map_some, Option.getD_some]
        cases virtqNeedEvent obs.availEvent obs.nextAvail obs.lastCheckedAvail <;> rfl

private theorem splitAvailObsMatches_step (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) (w : SplitCoupledWorld) (obs : SplitAvailNotify.Obs)
    (act : SplitCoupledAction) (h : SplitAvailObsMatches cfg w obs) :
    SplitAvailObsMatches cfg
      (stepSplitCoupled pol ram w act).1
      (SplitAvailNotify.advanceObs obs act (stepSplitCoupled pol ram w act).2) := by
  rcases h with ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
  have hcomp_pres : ∀ (hid : BitVec 16) (bw : Nat) (origAct : SplitCoupledAction)
      (hadv : ∀ out, SplitAvailNotify.advanceObs obs origAct (.devStep out) = obs),
      let r := stepSplitDevice pol ram w.ring w.dev (.completeUsed hid bw)
      SplitAvailObsMatches cfg
        { w with ring := r.1, dev := r.2.1, totalCompleted := w.totalCompleted +
            match r.2.2 with | .completed _ _ => 1 | _ => 0 }
        (SplitAvailNotify.advanceObs obs origAct (.devStep r.2.2)) := by
    intro hid bw origAct hadv
    have hcfgd := splitDevice_cfg_preserved pol ram w.ring w.dev (.completeUsed hid bw)
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents] at hcfgd ⊢
    cases hsq : stepSplitQueue pol ram w.dev (.completeUsed hid bw) with
    | mk dev' out =>
      rw [hsq] at hcfgd
      cases out with
      | completed elem _ =>
        rw [hadv _]
        have hev := applySplitUsedCommit_preserves_event_fields
          (emitSplitUsedCommit (if w.dev.cfg.size == 0 then 0 else w.dev.nextUsed.toNat % w.dev.cfg.size)
            elem dev'.nextUsed) w.ring
        exact ⟨hdcfg, hcfgd.trans hdevcfg, hnext, hlast, hpub, hev.1.trans huf, hev.2.trans hae⟩
      | _ =>
        rw [hadv _]
        exact ⟨hdcfg, hcfgd.trans hdevcfg, hnext, hlast, hpub, huf, hae⟩
  cases act with
  | drvPublishDirect rd wr =>
    dsimp only [stepSplitCoupled]
    cases hp : splitDrvPublishDirectBuffer pol ram w.ring w.drv rd wr with
    | none => exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
    | some t =>
      rcases t with ⟨ring', drv', req⟩
      dsimp only [splitDrvPublishDirectBuffer] at hp
      repeat (first | split at hp | cases hp)
      simp [SplitAvailNotify.advanceObs, SplitAvailObsMatches, hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae]
  | drvPublishIndirect ia rd wr =>
    dsimp only [stepSplitCoupled]
    cases hp : splitDrvPublishIndirect pol ram w.ring w.drv ia rd wr with
    | none => exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
    | some t =>
      rcases t with ⟨ring', drv', req⟩
      dsimp only [splitDrvPublishIndirect] at hp
      repeat (first | split at hp | cases hp)
      simp [SplitAvailNotify.advanceObs, SplitAvailObsMatches, hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae]
  | drvCheckAndKick force =>
    dsimp only [stepSplitCoupled, splitDrvCheckAvailNotify, SplitAvailNotify.advanceObs]
    by_cases hsend : (splitDrvStatefulShouldNotify w.drv w.ring.usedFlags w.ring.availEvent || force) = true
    · simp only [hsend, ↓reduceIte]
      have hcfgd := splitDevice_cfg_preserved pol ram w.ring w.dev .kick
      exact ⟨hdcfg, hcfgd.trans hdevcfg, hnext, hnext, rfl, huf, hae⟩
    · simp only [Bool.eq_false_iff.mpr hsend, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hdcfg, hdevcfg, hnext, hnext, rfl, huf, hae⟩
  | drvReceiveUsedNotify => exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
  | drvConsumeUsed =>
    dsimp only [stepSplitCoupled]
    cases hc : splitDrvConsumeUsed w.ring w.drv with
    | none => exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
    | some p =>
      rcases p with ⟨drv', _, _⟩
      dsimp only [splitDrvConsumeUsed] at hc
      repeat (first | split at hc | cases hc)
      exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
  | drvSetUsedNotifyHints af ue =>
    dsimp only [stepSplitCoupled]
    cases hh : splitDrvSetUsedNotifyHints w.ring w.drv af ue with
    | none => exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
    | some ring' =>
      dsimp only [splitDrvSetUsedNotifyHints] at hh
      split at hh <;> cases hh
      exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
  | devPopAvail =>
    have hcfgd := splitDevice_cfg_preserved pol ram w.ring w.dev .popAvail
    have hring : (stepSplitDevice pol ram w.ring w.dev .popAvail).1 = w.ring := by
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]; split <;> rfl
    exact ⟨hdcfg, hcfgd.trans hdevcfg, hnext, hlast, hpub,
      by dsimp only [stepSplitCoupled, SplitAvailNotify.advanceObs]; rw [hring]; exact huf,
      by dsimp only [stepSplitCoupled, SplitAvailNotify.advanceObs]; rw [hring]; exact hae⟩
  | devCompleteHead bw =>
    dsimp only [stepSplitCoupled]
    cases w.dev.inFlight with
    | nil => exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
    | cons req _ => exact hcomp_pres req.headIdx (min bw req.writableCap) (.devCompleteHead bw) (fun _ => rfl)
  | devCompleteById hid bw =>
    dsimp only [stepSplitCoupled]
    cases w.dev.cfg.features.inOrder with
    | true =>
      cases w.dev.inFlight with
      | nil => exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
      | cons req _ =>
        by_cases hc : (req.headIdx == hid && decide (bw ≤ req.writableCap) &&
            decide (bw < U32_MOD)) = true
        · simp only [hc, ↓reduceIte]
          exact hcomp_pres hid bw (.devCompleteById hid bw) (fun _ => rfl)
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
    | false =>
      cases w.dev.inFlight.find? (fun r => r.headIdx == hid) with
      | none => exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
      | some req =>
        by_cases hc : (decide (bw ≤ req.writableCap) && decide (bw < U32_MOD)) = true
        · simp only [hc, ↓reduceIte]
          exact hcomp_pres hid bw (.devCompleteById hid bw) (fun _ => rfl)
        · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
  | devCheckUsedNotify =>
    have hcfgd := splitDevice_cfg_preserved pol ram w.ring w.dev .checkUsedNotify
    dsimp only [stepSplitCoupled, stepSplitDevice, stepSplitDeviceWithCommitEvents] at hcfgd ⊢
    cases hsq : stepSplitQueue pol ram w.dev (.checkUsedNotify w.ring.availFlags w.ring.usedEvent) with
    | mk _ out => rw [hsq] at hcfgd; cases out <;> exact ⟨hdcfg, hcfgd.trans hdevcfg, hnext, hlast, hpub, huf, hae⟩
  | devUpdateAvailEvent uf ae =>
    dsimp only [stepSplitCoupled]
    split
    · exact ⟨hdcfg, hdevcfg, hnext, hlast, hpub, huf, hae⟩
    · have hcfgd := splitDevice_cfg_preserved pol ram w.ring w.dev (.updateAvailEvent uf ae)
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents] at hcfgd ⊢
      cases hsq : stepSplitQueue pol ram w.dev (.updateAvailEvent uf ae) with
      | mk _ out =>
        rw [hsq] at hcfgd
        cases out with
        | eventIdxUpdated => exact ⟨hdcfg, hcfgd.trans hdevcfg, hnext, hlast, hpub, rfl, rfl⟩
        | _ => exact ⟨hdcfg, hcfgd.trans hdevcfg, hnext, hlast, hpub, huf, hae⟩
  | resetAll =>
    simp [stepSplitCoupled, SplitAvailNotify.advanceObs, SplitAvailObsMatches,
      initSplitCoupledWorld, initSplitSharedRing, initSplitDriverState, initSplitDevState, hdevcfg]

private theorem splitAvail_variant_preserves_obs (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) (w : SplitCoupledWorld) (obs : SplitAvailNotify.Obs)
    (act : SplitCoupledAction) (forced : Bool) (h : SplitAvailObsMatches cfg w obs) :
    let fn : SplitAvailNotify.Step := fun w' a =>
      match a with
      | .drvCheckAndKick _ => stepSplitCoupled pol ram w' (.drvCheckAndKick forced)
      | other => stepSplitCoupled pol ram w' other
    SplitAvailObsMatches cfg (fn w act).1
      (SplitAvailNotify.advanceObs obs act (fn w act).2) := by
  cases act with
  | drvCheckAndKick f =>
    dsimp only []
    have hstep := splitAvailObsMatches_step pol ram cfg w obs (.drvCheckAndKick forced) h
    have hadv : ∀ out, SplitAvailNotify.advanceObs obs (.drvCheckAndKick forced) out =
        SplitAvailNotify.advanceObs obs (.drvCheckAndKick f) out := fun out => by cases out <;> rfl
    rwa [hadv] at hstep
  | _ => exact splitAvailObsMatches_step pol ram cfg w obs _ h

private theorem splitAvail_stepMust_of_shouldSend
    (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) (w : SplitCoupledWorld) (obs : SplitAvailNotify.Obs)
    (requested force : Bool) (hmatch : SplitAvailObsMatches cfg w obs) :
    SplitAvailNotify.stepMustOk cfg.features obs (.drvCheckAndKick requested)
      (stepSplitCoupled pol ram w (.drvCheckAndKick force)).2 := by
  dsimp only [SplitAvailNotify.stepMustOk, stepSplitCoupled, splitDrvCheckAvailNotify]
  have heq := splitDrvStatefulShouldNotify_eq_obligation cfg w obs hmatch
  cases hobl : SplitAvailNotify.obligation cfg.features obs with
  | none =>
    by_cases hk : (splitDrvStatefulShouldNotify w.drv w.ring.usedFlags w.ring.availEvent || force) = true <;>
      simp [hk]
  | some o =>
    rw [hobl] at heq; dsimp only [Option.map_some, Option.getD_some] at heq
    cases force with
    | true => simp [NotifyObligation.mustHold]
    | false =>
      simp only [Bool.or_false, heq]
      cases hs : o.shouldSend <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hs ▸ (notifyObligation_shouldSend_strict o).1
      · exact hs ▸ (notifyObligation_shouldSend_strict o).1

private theorem splitAvail_noSpurious_runStrict (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) :
    SplitAvailNotify.StrictConformance cfg (stepSplitCoupledNoSpurious pol ram) := by
  refine ⟨?_, ?_⟩
  · intro acts
    exact runNotifyChecks_of_inv (stepSplitCoupledNoSpurious pol ram) SplitAvailNotify.advanceObs
      (SplitAvailNotify.stepMustOk cfg.features) (fun _ => True) (SplitAvailObsMatches cfg)
      (fun w obs act _ hmatch _ =>
        ⟨by cases act <;> first
            | exact splitAvail_stepMust_of_shouldSend pol ram cfg w obs _ false hmatch
            | trivial,
         splitAvail_variant_preserves_obs pol ram cfg w obs act false hmatch, trivial⟩)
      acts (initSplitCoupledWorld cfg) {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial
  · intro acts
    exact runNotifyChecks_of_inv (stepSplitCoupledNoSpurious pol ram) SplitAvailNotify.advanceObs
      (SplitAvailNotify.stepShouldOk cfg.features) (fun _ => True) (SplitAvailObsMatches cfg)
      (fun w obs act _ hmatch _ => by
        refine ⟨?_, splitAvail_variant_preserves_obs pol ram cfg w obs act false hmatch, trivial⟩
        cases act with
        | drvCheckAndKick _ =>
          dsimp only [SplitAvailNotify.stepShouldOk, stepSplitCoupledNoSpurious,
            stepSplitCoupled, splitDrvCheckAvailNotify]
          have heq := splitDrvStatefulShouldNotify_eq_obligation cfg w obs hmatch
          cases hobl : SplitAvailNotify.obligation cfg.features obs with
          | none =>
            by_cases hk : (splitDrvStatefulShouldNotify w.drv w.ring.usedFlags w.ring.availEvent || false) = true <;>
              simp [hk]
          | some o =>
            rw [hobl] at heq; dsimp only [Option.map_some, Option.getD_some] at heq
            simp only [Bool.or_false, heq]
            cases hs : o.shouldSend <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · exact hs ▸ (notifyObligation_shouldSend_strict o).2
            · exact hs ▸ (notifyObligation_shouldSend_strict o).2
        | _ => trivial)
      acts (initSplitCoupledWorld cfg) {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial

/-- Reference `stepSplitCoupledNoSpurious` satisfies `SplitAvailNotify.MustConformance`
    across all policies, RAM layouts, and configurations (§2.7.10.1). -/
@[model_check "split.notify.drv_avail_event_idx", oasis_helper]
theorem splitAvailNotify_ref_mandatory (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) :
    SplitAvailNotify.MustConformance cfg (stepSplitCoupledNoSpurious pol ram) :=
  (splitAvail_noSpurious_runStrict pol ram cfg).1

/-- Reference `stepSplitCoupledNoSpurious` satisfies `SplitAvailNotify.ShouldConformance`
    across all policies, RAM layouts, and configurations (§2.7.10.1). -/
@[model_check "split.notify.drv_avail_event_idx.should_not",
  model_check "split.notify.drv_avail_no_event_idx.should_not", oasis_helper]
theorem splitAvailNotify_ref_recommended (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) :
    SplitAvailNotify.ShouldConformance cfg (stepSplitCoupledNoSpurious pol ram) :=
  (splitAvail_noSpurious_runStrict pol ram cfg).2

/-- §2.7.10.1: without `VIRTIO_F_EVENT_IDX`, reference `stepSplitCoupledNoSpurious` satisfies
    `SplitAvailNotify.ShouldConformance`. -/
@[oasis "split.notify.drv_avail_no_event_idx.should_not" obligation]
theorem splitAvailNotify_ref_recommended_no_eventIdx
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (_hno : cfg.features.eventIdx = false) :
    SplitAvailNotify.ShouldConformance cfg (stepSplitCoupledNoSpurious pol ram) :=
  splitAvailNotify_ref_recommended pol ram cfg

/-- §2.7.10.1: with `VIRTIO_F_EVENT_IDX`, reference `stepSplitCoupledNoSpurious` satisfies
    `SplitAvailNotify.ShouldConformance`. -/
@[oasis "split.notify.drv_avail_event_idx.should_not" obligation]
theorem splitAvailNotify_ref_recommended_eventIdx
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (_hei : cfg.features.eventIdx = true) :
    SplitAvailNotify.ShouldConformance cfg (stepSplitCoupledNoSpurious pol ram) :=
  splitAvailNotify_ref_recommended pol ram cfg

/-- Reference `stepSplitCoupledNoSpurious` satisfies `SplitAvailNotify.StrictConformance` across
    all policies, RAM layouts, and configurations (§2.7.10.1). -/
@[oasis_helper] theorem splitAvailNotify_ref_strict (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) :
    SplitAvailNotify.StrictConformance cfg (stepSplitCoupledNoSpurious pol ram) :=
  splitAvail_noSpurious_runStrict pol ram cfg

/-- Unmodified `stepSplitCoupled` satisfies `SplitAvailNotify.MustConformance` across all
    policies, RAM layouts, and configurations — even when `forceSpurious = true` (§2.7.10.1). -/
@[oasis_helper] theorem splitAvailNotify_coupled_mandatory (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) :
    SplitAvailNotify.MustConformance cfg (stepSplitCoupled pol ram) :=
  fun acts =>
    runNotifyChecks_of_inv (stepSplitCoupled pol ram) SplitAvailNotify.advanceObs
      (SplitAvailNotify.stepMustOk cfg.features) (fun _ => True) (SplitAvailObsMatches cfg)
      (fun w obs act _ hmatch _ =>
        ⟨by cases act <;> first
            | exact splitAvail_stepMust_of_shouldSend pol ram cfg w obs _ _ hmatch
            | trivial,
         splitAvailObsMatches_step pol ram cfg w obs act hmatch, trivial⟩)
      acts (initSplitCoupledWorld cfg) {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial

/-- §2.7.10.1: without `VIRTIO_F_EVENT_IDX`, unmodified `stepSplitCoupled` satisfies
    `SplitAvailNotify.MustConformance` even when `forceSpurious = true`. -/
@[oasis "split.notify.drv_avail_no_event_idx" obligation]
theorem splitAvailNotify_coupled_mandatory_no_eventIdx
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (_hno : cfg.features.eventIdx = false) :
    SplitAvailNotify.MustConformance cfg (stepSplitCoupled pol ram) :=
  splitAvailNotify_coupled_mandatory pol ram cfg

/-- §2.7.10.1: with `VIRTIO_F_EVENT_IDX`, unmodified `stepSplitCoupled` satisfies
    `SplitAvailNotify.MustConformance` even when `forceSpurious = true`. -/
@[oasis "split.notify.drv_avail_event_idx" obligation]
theorem splitAvailNotify_coupled_mandatory_eventIdx
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (_hei : cfg.features.eventIdx = true) :
    SplitAvailNotify.MustConformance cfg (stepSplitCoupled pol ram) :=
  splitAvailNotify_coupled_mandatory pol ram cfg

/-- `stepSplitAvailAlwaysKick` satisfies `SplitAvailNotify.MustConformance` across all
    policies, RAM layouts, and configurations. -/
@[oasis_helper] theorem splitAvailNotify_alwaysKick_mandatory (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) :
    SplitAvailNotify.MustConformance cfg (stepSplitAvailAlwaysKick pol ram) :=
  fun acts =>
    runNotifyChecks_of_inv (stepSplitAvailAlwaysKick pol ram) SplitAvailNotify.advanceObs
      (SplitAvailNotify.stepMustOk cfg.features) (fun _ => True) (SplitAvailObsMatches cfg)
      (fun w obs act _ hmatch _ =>
        ⟨by cases act <;> first
            | exact splitAvail_stepMust_of_shouldSend pol ram cfg w obs _ true hmatch
            | trivial,
         splitAvail_variant_preserves_obs pol ram cfg w obs act true hmatch, trivial⟩)
      acts (initSplitCoupledWorld cfg) {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial

/-- `stepSplitAvailNeverKick` satisfies `SplitAvailNotify.ShouldConformance` across all
    policies, RAM layouts, and configurations. -/
@[oasis_helper] theorem splitAvailNotify_neverKick_recommended (pol : QueuePolicy) (ram : RamLayout)
    (cfg : VqConfig) :
    SplitAvailNotify.ShouldConformance cfg (stepSplitAvailNeverKick pol ram) :=
  fun acts =>
    runNotifyChecks_of_inv (stepSplitAvailNeverKick pol ram) SplitAvailNotify.advanceObs
      (SplitAvailNotify.stepShouldOk cfg.features) (fun _ => True) (SplitAvailObsMatches cfg)
      (fun w obs act _ hmatch _ => by
        refine ⟨?_, ?_, trivial⟩
        · cases act with
          | drvCheckAndKick _ =>
            dsimp only [SplitAvailNotify.stepShouldOk, stepSplitAvailNeverKick]
            cases SplitAvailNotify.obligation cfg.features obs with
            | none => trivial
            | some o => simp [NotifyObligation.shouldHold]
          | _ => trivial
        · cases act with
          | drvCheckAndKick _ =>
            rcases hmatch with ⟨hdcfg, hdevcfg, hnext, _, _, huf, hae⟩
            exact ⟨hdcfg, hdevcfg, hnext, hnext, rfl, huf, hae⟩
          | _ => exact splitAvailObsMatches_step pol ram cfg w obs _ hmatch)
      acts (initSplitCoupledWorld cfg) {} ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ trivial

/-! ### 2b. Reachable Distinguishing Witnesses for `SplitAvailNotify` -/

def availPreActs (uf ae : BitVec 16) : List SplitCoupledAction :=
  [.devUpdateAvailEvent uf ae, .drvPublishDirect [] [⟨0x10000, 16⟩]]

/-- Positive witness (`split.notify.drv_avail_no_event_idx.should_not`):
    Without `VIRTIO_F_EVENT_IDX`, `stepSplitCoupledNoSpurious` satisfies `ShouldConformance`
    and skips a suppressed available-buffer kick (`used.flags = 1`). -/
@[oasis "split.notify.drv_avail_no_event_idx.should_not" witness, oasis_helper]
theorem pos_split_avail_no_event_idx_should_not :
    SplitAvailNotify.ShouldConformance sampleSplitCfgNoEi1
      (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitCoupledWorld sampleSplitCfgNoEi1)
      (availPreActs VIRTQ_USED_F_NO_NOTIFY 0 ++ [.drvCheckAndKick false])).2 =
      [.devStep .eventIdxUpdated, .drvPublished 0, .drvKickChecked false none] :=
  ⟨splitAvailNotify_ref_recommended _ _ _, by decide⟩

/-- Negative / mandatory-only witness (`split.notify.drv_avail_no_event_idx.should_not`). -/
@[oasis "split.notify.drv_avail_no_event_idx.should_not" witness, oasis_helper]
theorem neg_split_avail_no_event_idx_should_not :
    let w := (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitCoupledWorld sampleSplitCfgNoEi1) (availPreActs VIRTQ_USED_F_NO_NOTIFY 0)).1
    let act := SplitCoupledAction.drvCheckAndKick false
    SplitAvailNotify.MustConformance sampleSplitCfgNoEi1
      (stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitAvailNotify.ShouldConformance sampleSplitCfgNoEi1
      (stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitAvailNotify.ShouldConformance sampleSplitCfgNoEi1
      (stepSplitAvailAlwaysKick QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB w act).1 =
      (stepSplitAvailAlwaysKick QueuePolicy.oasisStrict sampleGuestRam256MiB w act).1 ∧
    (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB w act).2 =
      .drvKickChecked false none ∧
    (stepSplitAvailAlwaysKick QueuePolicy.oasisStrict sampleGuestRam256MiB w act).2 =
      .drvKickChecked true (some .spuriousKick) := by
  have hbad : ¬ SplitAvailNotify.stepShouldOk sampleSplitCfgNoEi1.features
      { nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
        usedFlags := VIRTQ_USED_F_NO_NOTIFY, availEvent := 0 }
      (.drvCheckAndKick false) (.drvKickChecked true (some .spuriousKick)) := by
    simp [SplitAvailNotify.stepShouldOk, SplitAvailNotify.obligation, notifyCursorObligation,
      splitAvailNotifyObligation, sampleSplitCfgNoEi1, sampleSplitCfg,
      VIRTQ_USED_F_NO_NOTIFY, NotifyObligation.shouldHold]
  exact ⟨splitAvailNotify_coupled_mandatory _ _ _,
    fun hrec => runNotifyChecks_refutes_last
      (stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitAvailNotify.advanceObs (SplitAvailNotify.stepShouldOk sampleSplitCfgNoEi1.features)
      (availPreActs VIRTQ_USED_F_NO_NOTIFY 0) (.drvCheckAndKick true)
      (initSplitCoupledWorld sampleSplitCfgNoEi1) {}
      { nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
        usedFlags := VIRTQ_USED_F_NO_NOTIFY, availEvent := 0 }
      (.drvKickChecked true (some .spuriousKick)) (by decide) (by decide) hbad
      (hrec _),
    fun hrec => runNotifyChecks_refutes_last
      (stepSplitAvailAlwaysKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitAvailNotify.advanceObs (SplitAvailNotify.stepShouldOk sampleSplitCfgNoEi1.features)
      (availPreActs VIRTQ_USED_F_NO_NOTIFY 0) (.drvCheckAndKick false)
      (initSplitCoupledWorld sampleSplitCfgNoEi1) {}
      { nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
        usedFlags := VIRTQ_USED_F_NO_NOTIFY, availEvent := 0 }
      (.drvKickChecked true (some .spuriousKick)) (by decide) (by decide) hbad
      (hrec _),
    by decide, by decide, by decide⟩

/-- Positive witness (`split.notify.drv_avail_event_idx.should_not`):
    With `VIRTIO_F_EVENT_IDX`, `stepSplitCoupledNoSpurious` satisfies `ShouldConformance` and
    skips a suppressed available-buffer kick (`avail_event = 5` on `0 → 1`). -/
@[oasis "split.notify.drv_avail_event_idx.should_not" witness, oasis_helper]
theorem pos_split_avail_event_idx_should_not :
    SplitAvailNotify.ShouldConformance sampleSplitCfgEi1
      (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitCoupledWorld sampleSplitCfgEi1)
      (availPreActs 0 5 ++ [.drvCheckAndKick false])).2 =
      [.devStep .eventIdxUpdated, .drvPublished 0, .drvKickChecked false none] :=
  ⟨splitAvailNotify_ref_recommended _ _ _, by decide⟩

/-- Negative / mandatory-only witness (`split.notify.drv_avail_event_idx.should_not`). -/
@[oasis "split.notify.drv_avail_event_idx.should_not" witness, oasis_helper]
theorem neg_split_avail_event_idx_should_not :
    let w := (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitCoupledWorld sampleSplitCfgEi1) (availPreActs 0 5)).1
    let act := SplitCoupledAction.drvCheckAndKick false
    SplitAvailNotify.MustConformance sampleSplitCfgEi1
      (stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitAvailNotify.ShouldConformance sampleSplitCfgEi1
      (stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitAvailNotify.ShouldConformance sampleSplitCfgEi1
      (stepSplitAvailAlwaysKick QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB w act).1 =
      (stepSplitAvailAlwaysKick QueuePolicy.oasisStrict sampleGuestRam256MiB w act).1 ∧
    (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB w act).2 =
      .drvKickChecked false none ∧
    (stepSplitAvailAlwaysKick QueuePolicy.oasisStrict sampleGuestRam256MiB w act).2 =
      .drvKickChecked true (some .spuriousKick) := by
  have hbad : ¬ SplitAvailNotify.stepShouldOk sampleSplitCfgEi1.features
      { nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
        usedFlags := 0, availEvent := 5 }
      (.drvCheckAndKick false) (.drvKickChecked true (some .spuriousKick)) := by
    have hne : virtqNeedEvent 5#16 1#16 0#16 = false := by decide
    simp [SplitAvailNotify.stepShouldOk, SplitAvailNotify.obligation, notifyCursorObligation,
      splitAvailNotifyObligation, sampleSplitCfgEi1, sampleSplitCfg, hne, U16_MOD,
      NotifyObligation.shouldHold]
  exact ⟨splitAvailNotify_coupled_mandatory _ _ _,
    fun hrec => runNotifyChecks_refutes_last
      (stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitAvailNotify.advanceObs (SplitAvailNotify.stepShouldOk sampleSplitCfgEi1.features)
      (availPreActs 0 5) (.drvCheckAndKick true)
      (initSplitCoupledWorld sampleSplitCfgEi1) {}
      { nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
        usedFlags := 0, availEvent := 5 }
      (.drvKickChecked true (some .spuriousKick)) (by decide) (by decide) hbad
      (hrec _),
    fun hrec => runNotifyChecks_refutes_last
      (stepSplitAvailAlwaysKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitAvailNotify.advanceObs (SplitAvailNotify.stepShouldOk sampleSplitCfgEi1.features)
      (availPreActs 0 5) (.drvCheckAndKick false)
      (initSplitCoupledWorld sampleSplitCfgEi1) {}
      { nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
        usedFlags := 0, availEvent := 5 }
      (.drvKickChecked true (some .spuriousKick)) (by decide) (by decide) hbad
      (hrec _),
    by decide, by decide, by decide⟩

/-- Failing-machine witness (`split.notify.drv_avail_no_event_idx`):
    Dropping a required kick (`used.flags = 0`, arbitrary `avail_event = 42`) refutes
    `SplitAvailNotify.MustConformance` while `ShouldConformance` still passes. -/
@[oasis_helper] theorem neg_split_avail_no_event_idx_must_dropped :
    let w := (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitCoupledWorld sampleSplitCfgNoEi1) (availPreActs 0 42)).1
    let act := SplitCoupledAction.drvCheckAndKick false
    SplitAvailNotify.ShouldConformance sampleSplitCfgNoEi1
      (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitAvailNotify.MustConformance sampleSplitCfgNoEi1
      (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB w act).1 =
      (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB w act).1 ∧
    (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB w act).2 =
      .drvKickChecked true (some .spuriousKick) ∧
    (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB w act).2 =
      .drvKickChecked false none :=
  ⟨splitAvailNotify_neverKick_recommended _ _ _,
   fun hmand => runNotifyChecks_refutes_last
     (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
     SplitAvailNotify.advanceObs (SplitAvailNotify.stepMustOk sampleSplitCfgNoEi1.features)
     (availPreActs 0 42) (.drvCheckAndKick false)
     (initSplitCoupledWorld sampleSplitCfgNoEi1) {}
     { nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
       usedFlags := 0, availEvent := 42 }
     (.drvKickChecked false none)
     (by decide) (by decide)
     (by simp [SplitAvailNotify.stepMustOk, SplitAvailNotify.obligation, notifyCursorObligation,
           splitAvailNotifyObligation, sampleSplitCfgNoEi1, sampleSplitCfg,
           VIRTQ_USED_F_NO_NOTIFY, NotifyObligation.mustHold])
     (hmand _),
   by decide, by decide, by decide⟩

/-- Failing-machine witness (`split.notify.drv_avail_event_idx`):
    With `VIRTIO_F_EVENT_IDX` and `avail_event = 0` on `0 → 1`, dropping the required kick refutes
    `SplitAvailNotify.MustConformance` while `ShouldConformance` still passes. -/
@[oasis_helper] theorem neg_split_avail_event_idx_must_dropped :
    let w := (runSplitCoupledTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitCoupledWorld sampleSplitCfgEi1) (availPreActs 0 0)).1
    let act := SplitCoupledAction.drvCheckAndKick false
    SplitAvailNotify.ShouldConformance sampleSplitCfgEi1
      (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    ¬ SplitAvailNotify.MustConformance sampleSplitCfgEi1
      (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB w act).1 =
      (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB w act).1 ∧
    (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB w act).2 =
      .drvKickChecked true (some .spuriousKick) ∧
    (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB w act).2 =
      .drvKickChecked false none :=
  ⟨splitAvailNotify_neverKick_recommended _ _ _,
   fun hmand => runNotifyChecks_refutes_last
     (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
     SplitAvailNotify.advanceObs (SplitAvailNotify.stepMustOk sampleSplitCfgEi1.features)
     (availPreActs 0 0) (.drvCheckAndKick false)
     (initSplitCoupledWorld sampleSplitCfgEi1) {}
     { nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
       usedFlags := 0, availEvent := 0 }
     (.drvKickChecked false none)
     (by decide) (by decide)
     (by
       have hne : virtqNeedEvent 0#16 1#16 0#16 = true := by decide
       simp [SplitAvailNotify.stepMustOk, SplitAvailNotify.obligation, notifyCursorObligation,
         splitAvailNotifyObligation, sampleSplitCfgEi1, sampleSplitCfg, hne, U16_MOD,
         NotifyObligation.mustHold])
     (hmand _),
   by decide, by decide, by decide⟩

def drvPublishDrainCycle : List SplitCoupledAction :=
  [.drvPublishDirect [] [⟨0x10000, 16⟩], .devPopAvail, .devCompleteHead 0, .drvConsumeUsed]

def drvPublishDrainCycles : Nat → List SplitCoupledAction
  | 0 => []
  | k + 1 => drvPublishDrainCycles k ++ drvPublishDrainCycle

private def availLapWorld (k : Nat) (ae : BitVec 16)
    (d0 : SplitDesc) (indTbls : List (Nat × List (Nat × SplitDesc)))
    (devRing : List (Nat × UsedElem)) : SplitCoupledWorld :=
  { ring := { descTable := [d0], indTables := indTbls, availFlags := 0,
              availIdx := BitVec.ofNat 16 k, availRing := [0], usedEvent := 0,
              usedFlags := 0, usedIdx := BitVec.ofNat 16 k,
              usedRing := [{ id := 0, len := 0 }], availEvent := ae }
    drv := { cfg := sampleSplitCfgEi1, availIdxShadow := BitVec.ofNat 16 k,
             lastNotifiedAvail := 0, publishedSinceNotify := k,
             lastSeenUsed := BitVec.ofNat 16 k, freeSlots := [0], activeReqs := [] }
    dev := { cfg := sampleSplitCfgEi1, nextAvail := BitVec.ofNat 16 k,
             nextUsed := BitVec.ofNat 16 k, lastCheckedUsed := 0,
             completedSinceCheck := k, inFlight := [], usedFlags := 0,
             availEvent := ae, usedRing := devRing, needsReset := false, faultReason := none }
    totalPublished := k, totalPopped := k, totalCompleted := k, totalConsumed := k }

private def availLapObs (k : Nat) (ae : BitVec 16) : SplitAvailNotify.Obs :=
  { nextAvail := BitVec.ofNat 16 k, lastCheckedAvail := 0,
    publishedSinceNotify := k, usedFlags := 0, availEvent := ae }

private theorem drvPublishDrain_one_step (k : Nat) (ae : BitVec 16)
    (d0 : SplitDesc) (indTbls : List (Nat × List (Nat × SplitDesc)))
    (devRing : List (Nat × UsedElem)) :
    runWithObs (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitAvailNotify.advanceObs (availLapWorld k ae d0 indTbls devRing) (availLapObs k ae)
      drvPublishDrainCycle =
    (availLapWorld (k + 1) ae sampleWrDesc (setIndTable indTbls 0 [])
       ((0, { id := 0, len := 0 }) :: devRing.filter (fun p => p.1 != 0)),
     availLapObs (k + 1) ae) := by
  dsimp only [runWithObs, drvPublishDrainCycle, availLapWorld, availLapObs, List.foldl]
  have hbit : BitVec.ofNat 16 k + 1 = BitVec.ofNat 16 (k + 1) := by simp [BitVec.ofNat_add]
  have hpend : (BitVec.ofNat 16 (k + 1) - BitVec.ofNat 16 k).toNat = 1 := by
    rw [← hbit, BitVec.add_comm, BitVec.add_sub_cancel]; decide
  have hmod : (BitVec.ofNat 16 k).toNat % 1 = 0 := Nat.mod_one _
  have hbuf : splitDrvBufferPolicyOk QueuePolicy.oasisStrict sampleGuestRam256MiB
      sampleSplitCfgEi1 [] 1 [] [⟨0x10000, 16⟩] none = true := by decide
  have hcfg1 : sampleSplitCfgEi1 =
      { size := 1, descAddr := 4096, driverAreaAddr := 12288, deviceAreaAddr := 16384,
        features := { eventIdx := true } } := rfl
  have hlookup : lookupIndTable (setIndTable indTbls 0 []) 0 = [] := by
    simp [lookupIndTable, setIndTable]
  have hchain :
      chainSpecWithIndirect (ChainPolicy.oasis true) sampleSplitCfgEi1 sampleGuestRam256MiB
        (oracleOfSplitList (indexedDescs [sampleWrDesc])) (oracleOfSplitList []) 0 =
      .ok { readable := [], writable := [⟨0x10000, 16⟩], totalBytes := 16,
            stepsVisited := 1, indirectTableRange := none } := rfl
  have hdisj : splitChainRingDisjoint sampleSplitCfgEi1
      { readable := [], writable := [⟨0x10000, 16⟩], totalBytes := 16,
        stepsVisited := 1, indirectTableRange := none } = true := by decide
  have hself : chainWritableNoSelfAlias [] [⟨0x10000, 16⟩] = true := by decide
  have hcross : splitCrossReqNoAlias []
      { readable := [], writable := [⟨0x10000, 16⟩], totalBytes := 16,
        stepsVisited := 1, indirectTableRange := none } = true := by decide
  rw [hcfg1] at hchain hdisj
  have hpub :
      splitDrvPublishDirectBuffer QueuePolicy.oasisStrict sampleGuestRam256MiB
        { descTable := [d0], indTables := indTbls, availFlags := 0,
          availIdx := BitVec.ofNat 16 k, availRing := [0], usedEvent := 0,
          usedFlags := 0, usedIdx := BitVec.ofNat 16 k,
          usedRing := [{ id := 0, len := 0 }], availEvent := ae }
        { cfg := sampleSplitCfgEi1, availIdxShadow := BitVec.ofNat 16 k,
          lastNotifiedAvail := 0, publishedSinceNotify := k,
          lastSeenUsed := BitVec.ofNat 16 k, freeSlots := [0], activeReqs := [] }
        [] [⟨0x10000, 16⟩] =
      some ({ descTable := [sampleWrDesc], indTables := setIndTable indTbls 0 [], availFlags := 0,
              availIdx := BitVec.ofNat 16 (k + 1), availRing := [0], usedEvent := 0,
              usedFlags := 0, usedIdx := BitVec.ofNat 16 k,
              usedRing := [{ id := 0, len := 0 }], availEvent := ae },
            { cfg := sampleSplitCfgEi1, availIdxShadow := BitVec.ofNat 16 (k + 1),
              lastNotifiedAvail := 0, publishedSinceNotify := k + 1,
              lastSeenUsed := BitVec.ofNat 16 k, freeSlots := [],
              activeReqs := [{ headIdx := 0, slots := [0], readable := [],
                               writable := [⟨0x10000, 16⟩], writableCap := 16,
                               indirectTableRange := none }] },
            { headIdx := 0, slots := [0], readable := [],
              writable := [⟨0x10000, 16⟩], writableCap := 16, indirectTableRange := none }) := by
    unfold sampleSplitCfgEi1 sampleSplitCfg at hbuf
    simp [splitDrvPublishDirectBuffer, sampleSplitCfgEi1, sampleSplitCfg, sampleWrDesc,
      MAX_QUEUE_SIZE, hbuf, splitDrvBuildDirectChainAux, writeIndexedEntries, Nat.mod_one]
    rw [← hbit]; rfl
  have hpop :
      stepSplitDevice QueuePolicy.oasisStrict sampleGuestRam256MiB
        { descTable := [sampleWrDesc], indTables := setIndTable indTbls 0 [], availFlags := 0,
          availIdx := BitVec.ofNat 16 (k + 1), availRing := [0], usedEvent := 0,
          usedFlags := 0, usedIdx := BitVec.ofNat 16 k,
          usedRing := [{ id := 0, len := 0 }], availEvent := ae }
        { cfg := sampleSplitCfgEi1, nextAvail := BitVec.ofNat 16 k,
          nextUsed := BitVec.ofNat 16 k, lastCheckedUsed := 0,
          completedSinceCheck := k, inFlight := [], usedFlags := 0,
          availEvent := ae, usedRing := devRing, needsReset := false, faultReason := none }
        .popAvail =
      ({ descTable := [sampleWrDesc], indTables := setIndTable indTbls 0 [], availFlags := 0,
         availIdx := BitVec.ofNat 16 (k + 1), availRing := [0], usedEvent := 0,
         usedFlags := 0, usedIdx := BitVec.ofNat 16 k,
         usedRing := [{ id := 0, len := 0 }], availEvent := ae },
       { cfg := sampleSplitCfgEi1, nextAvail := BitVec.ofNat 16 (k + 1),
         nextUsed := BitVec.ofNat 16 k, lastCheckedUsed := 0,
         completedSinceCheck := k,
         inFlight := [{ headIdx := 0, readable := [], writable := [⟨0x10000, 16⟩],
                        writableCap := 16, stepsVisited := 1 }],
         usedFlags := 0, availEvent := ae, usedRing := devRing,
         needsReset := false, faultReason := none },
       .popped { headIdx := 0, readable := [], writable := [⟨0x10000, 16⟩],
                 writableCap := 16, stepsVisited := 1 }) := by
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    simp only [hcfg1, hpend, hmod, show (1 == 0) = false by decide]
    unfold stepSplitQueue
    dsimp only [QueuePolicy.oasisStrict]
    simp only [hpend, hlookup, show ([0] : List (BitVec 16))[0]?.getD 0 = 0 from rfl,
      show BitVec.toNat (0 : BitVec 16) = 0 from rfl,
      show (1 > 1) = False by decide, show (1 == 0) = false by decide,
      show ((0 : Nat) ≥ 1) = False by decide, decide_false, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, List.any_nil]
    rw [hchain]
    simp [deviceChainLimitOk, hdisj, splitIndirectTableRingDisjoint, hself,
      indirectTableWritableDisjoint, hcross]
    rw [← hbit]; rfl
  have hcomp :
      stepSplitDevice QueuePolicy.oasisStrict sampleGuestRam256MiB
        { descTable := [sampleWrDesc], indTables := setIndTable indTbls 0 [], availFlags := 0,
          availIdx := BitVec.ofNat 16 (k + 1), availRing := [0], usedEvent := 0,
          usedFlags := 0, usedIdx := BitVec.ofNat 16 k,
          usedRing := [{ id := 0, len := 0 }], availEvent := ae }
        { cfg := sampleSplitCfgEi1, nextAvail := BitVec.ofNat 16 (k + 1),
          nextUsed := BitVec.ofNat 16 k, lastCheckedUsed := 0,
          completedSinceCheck := k,
          inFlight := [{ headIdx := 0, readable := [], writable := [⟨0x10000, 16⟩],
                         writableCap := 16, stepsVisited := 1 }],
          usedFlags := 0, availEvent := ae, usedRing := devRing,
          needsReset := false, faultReason := none }
        (.completeUsed 0 0) =
      ({ descTable := [sampleWrDesc], indTables := setIndTable indTbls 0 [], availFlags := 0,
         availIdx := BitVec.ofNat 16 (k + 1), availRing := [0], usedEvent := 0,
         usedFlags := 0, usedIdx := BitVec.ofNat 16 (k + 1),
         usedRing := [{ id := 0, len := 0 }], availEvent := ae },
       { cfg := sampleSplitCfgEi1, nextAvail := BitVec.ofNat 16 (k + 1),
         nextUsed := BitVec.ofNat 16 (k + 1), lastCheckedUsed := 0,
         completedSinceCheck := k + 1, inFlight := [], usedFlags := 0,
         availEvent := ae,
         usedRing := (0, { id := 0, len := 0 }) :: devRing.filter (fun p => p.1 != 0),
         needsReset := false, faultReason := none },
       .completed { id := 0, len := 0 } true) := by
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    unfold stepSplitQueue
    simp [sampleSplitCfgEi1, sampleSplitCfg, U32_MOD, Nat.mod_one,
      BitVec.ofNat_add, emitSplitUsedCommit, applySplitUsedCommit, applySplitUsedCommitEvent]
  have hcons :
      splitDrvConsumeUsed
        { descTable := [sampleWrDesc], indTables := setIndTable indTbls 0 [], availFlags := 0,
          availIdx := BitVec.ofNat 16 (k + 1), availRing := [0], usedEvent := 0,
          usedFlags := 0, usedIdx := BitVec.ofNat 16 (k + 1),
          usedRing := [{ id := 0, len := 0 }], availEvent := ae }
        { cfg := sampleSplitCfgEi1, availIdxShadow := BitVec.ofNat 16 (k + 1),
          lastNotifiedAvail := 0, publishedSinceNotify := k + 1,
          lastSeenUsed := BitVec.ofNat 16 k, freeSlots := [],
          activeReqs := [{ headIdx := 0, slots := [0], readable := [],
                           writable := [⟨0x10000, 16⟩], writableCap := 16,
                           indirectTableRange := none }] } =
      some ({ cfg := sampleSplitCfgEi1, availIdxShadow := BitVec.ofNat 16 (k + 1),
              lastNotifiedAvail := 0, publishedSinceNotify := k + 1,
              lastSeenUsed := BitVec.ofNat 16 (k + 1), freeSlots := [0], activeReqs := [] },
            { id := 0, len := 0 },
            { headIdx := 0, slots := [0], readable := [],
              writable := [⟨0x10000, 16⟩], writableCap := 16,
              indirectTableRange := none }) := by
    simp [splitDrvConsumeUsed, hpend, sampleSplitCfgEi1, sampleSplitCfg, Nat.mod_one]
    rw [← hbit]; rfl
  dsimp only [stepSplitAvailNeverKick, stepSplitCoupled]
  rw [hpub]
  dsimp only []
  rw [hpop]
  dsimp only []
  rw [show min 0 16 = 0 from rfl, hcomp]
  dsimp only []
  rw [hcons]
  simp only [SplitAvailNotify.advanceObs]
  rw [← hbit]

private theorem drvPublishDrainCycles_reach (ae : BitVec 16) :
    ∀ k, ∃ (d0 : SplitDesc) (indTbls : List (Nat × List (Nat × SplitDesc)))
           (devRing : List (Nat × UsedElem)),
      runWithObs (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
        SplitAvailNotify.advanceObs
        { ring := { initSplitSharedRing sampleSplitCfgEi1 with usedFlags := 0, availEvent := ae }
          drv := initSplitDriverState sampleSplitCfgEi1
          dev := { initSplitDevState sampleSplitCfgEi1 with usedFlags := 0, availEvent := ae }
          totalPublished := 0, totalPopped := 0, totalCompleted := 0, totalConsumed := 0 }
        { usedFlags := 0, availEvent := ae }
        (drvPublishDrainCycles k) =
      (availLapWorld k ae d0 indTbls devRing, availLapObs k ae)
  | 0 =>
    ⟨{ addr := 0, len := 0, flags := 0, next := 0 }, [], [], rfl⟩
  | k + 1 => by
    rcases drvPublishDrainCycles_reach ae k with ⟨d0, indTbls, devRing, hreach⟩
    refine ⟨sampleWrDesc, setIndTable indTbls 0 [],
            (0, { id := 0, len := 0 }) :: devRing.filter (fun p => p.1 != 0), ?_⟩
    show (drvPublishDrainCycles k ++ drvPublishDrainCycle).foldl _ _ = _
    rw [List.foldl_append]
    change runWithObs _ _ (runWithObs _ _ _ _ (drvPublishDrainCycles k)).1
      (runWithObs _ _ _ _ (drvPublishDrainCycles k)).2 drvPublishDrainCycle = _
    rw [hreach]
    exact drvPublishDrain_one_step k ae d0 indTbls devRing

/-- Reachable full-lap (`U16_MOD = 65536` publications) witness under `VIRTIO_F_EVENT_IDX`:
    even though `availIdx = 0 = lastCheckedAvail` so `virtqNeedEvent 42 0 0 = false`, the
    observer tracks `publishedSinceNotify = U16_MOD`, requires `.mustNotify`, and
    `stepSplitAvailNeverKick` fails `SplitAvailNotify.MustConformance`. -/
@[oasis_helper] theorem witness_split_avail_full_lap_must_notify :
    virtqNeedEvent 42 0 0 = false ∧
    ∀ (n : Nat), n ≥ U16_MOD →
      let acts := [.devUpdateAvailEvent 0 42] ++ drvPublishDrainCycles n ++
        [.drvCheckAndKick false]
      SplitAvailNotify.obligation sampleSplitCfgEi1.features
        { nextAvail := BitVec.ofNat 16 n, lastCheckedAvail := 0,
          publishedSinceNotify := n, usedFlags := 0, availEvent := 42 } = some .mustNotify ∧
      ¬ SplitAvailNotify.runMust sampleSplitCfgEi1.features
        (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
        (initSplitCoupledWorld sampleSplitCfgEi1) {} acts := by
  refine ⟨by decide, fun n hn => ?_⟩
  have hne : (n == 0) = false := beq_false_of_ne (by unfold U16_MOD at hn; omega)
  have hge : decide (n ≥ U16_MOD) = true := decide_eq_true hn
  constructor
  · unfold SplitAvailNotify.obligation notifyCursorObligation
    simp only [sampleSplitCfgEi1, sampleSplitCfg, hne, hge,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte]
  · intro hrun
    have htail1 :
        SplitAvailNotify.runMust sampleSplitCfgEi1.features
          (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
          { ring := { initSplitSharedRing sampleSplitCfgEi1 with usedFlags := 0, availEvent := 42 }
            drv := initSplitDriverState sampleSplitCfgEi1
            dev := { initSplitDevState sampleSplitCfgEi1 with usedFlags := 0, availEvent := 42 }
            totalPublished := 0, totalPopped := 0, totalCompleted := 0, totalConsumed := 0 }
          { usedFlags := 0, availEvent := 42 }
          (drvPublishDrainCycles n ++ [.drvCheckAndKick false]) := by
      have ht := hrun.2
      have hhead : SplitAvailNotify.advanceObs {} (.devUpdateAvailEvent 0 42)
          (stepSplitCoupled QueuePolicy.oasisStrict sampleGuestRam256MiB
            (initSplitCoupledWorld sampleSplitCfgEi1) (.devUpdateAvailEvent 0 42)).2 =
          { usedFlags := 0, availEvent := 42 } := by decide
      dsimp only [stepSplitAvailNeverKick] at ht ⊢
      rwa [hhead] at ht
    have htail2 := runNotifyChecks_append
      (stepSplitAvailNeverKick QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitAvailNotify.advanceObs (SplitAvailNotify.stepMustOk sampleSplitCfgEi1.features)
      (drvPublishDrainCycles n) [.drvCheckAndKick false] _ _ htail1
    rcases drvPublishDrainCycles_reach 42 n with ⟨d0, indTbls, devRing, hreach⟩
    dsimp only [] at htail2
    rw [hreach] at htail2
    have hstep := htail2.1
    unfold SplitAvailNotify.stepMustOk stepSplitAvailNeverKick splitDrvCheckAvailNotify
      SplitAvailNotify.obligation notifyCursorObligation availLapObs at hstep
    simp only [sampleSplitCfgEi1, sampleSplitCfg, hne, hge,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, NotifyObligation.mustHold] at hstep
    exact hstep trivial

/-- Repeated driver check with no new publications: after publishing and checking once, a second
    `.drvCheckAndKick` has `publishedSinceNotify = 0`, yields obligation `none` (not
    `some .shouldNotNotify`), and sending `true` satisfies both `stepMustOk` and `stepShouldOk`. -/
@[oasis_helper] theorem witness_split_avail_idle_recheck_no_obligation :
    let obsAfter := runWithObs
      (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB)
      SplitAvailNotify.advanceObs (initSplitCoupledWorld sampleSplitCfgEi1) {}
      [.drvPublishDirect [] [⟨0x10000, 16⟩], .drvCheckAndKick false]
    obsAfter.2.publishedSinceNotify = 0 ∧
    SplitAvailNotify.obligation sampleSplitCfgEi1.features obsAfter.2 = none ∧
    SplitAvailNotify.stepMustOk sampleSplitCfgEi1.features obsAfter.2
      (.drvCheckAndKick true) (.drvKickChecked true (some .spuriousKick)) ∧
    SplitAvailNotify.stepShouldOk sampleSplitCfgEi1.features obsAfter.2
      (.drvCheckAndKick true) (.drvKickChecked true (some .spuriousKick)) := by
  have hobl : SplitAvailNotify.obligation sampleSplitCfgEi1.features
      (runWithObs (stepSplitCoupledNoSpurious QueuePolicy.oasisStrict sampleGuestRam256MiB)
        SplitAvailNotify.advanceObs (initSplitCoupledWorld sampleSplitCfgEi1) {}
        [.drvPublishDirect [] [⟨0x10000, 16⟩], .drvCheckAndKick false]).2 = none := by decide
  dsimp only []
  refine ⟨by decide, hobl, ?_, ?_⟩
  · dsimp only [SplitAvailNotify.stepMustOk]; rw [hobl]; simp
  · dsimp only [SplitAvailNotify.stepShouldOk]; rw [hobl]; simp

/-- Direct `splitDrvCheckAvailNotify` witness for ignoring `used.flags` bit 0 under
    `VIRTIO_F_EVENT_IDX` (§2.7.10.1): `stepSplitCoupled`'s conforming device never sets
    `used.flags = 1` when `eventIdx = true`, so we witness bit-0 ignoring directly against
    `splitDrvCheckAvailNotify` and `SplitAvailNotify.obligation`. -/
@[oasis_helper] theorem witness_split_avail_event_idx_ignores_used_flags_bit0 :
    let ring : SplitSharedRing := {
      initSplitSharedRing sampleSplitCfgEi1 with
      usedFlags := VIRTQ_USED_F_NO_NOTIFY, availEvent := 0 }
    let drv : SplitDriverState := {
      initSplitDriverState sampleSplitCfgEi1 with
      availIdxShadow := 1, lastNotifiedAvail := 0, publishedSinceNotify := 1 }
    let obs : SplitAvailNotify.Obs := {
      nextAvail := 1, lastCheckedAvail := 0, publishedSinceNotify := 1,
      usedFlags := VIRTQ_USED_F_NO_NOTIFY, availEvent := 0 }
    SplitAvailNotify.obligation sampleSplitCfgEi1.features obs = some .mustNotify ∧
    (splitDrvCheckAvailNotify ring drv).2 = true := by
  decide

/-- Bridges `SplitAvailNotify.MustConformance` and `NotifyObligation.mustHold` to the
    executable decision `splitShouldSendAvailNotify`: after any prefix trace reaching `r`
    with pending publications below a full `2^16` lap, a conformant `.drvCheckAndKick` must send
    whenever `splitShouldSendAvailNotify` returns `true` (§2.7.10.1). -/
@[model_check "split.notify.drv_avail_no_event_idx", oasis_helper]
theorem splitAvailNotify_mandatory_links_shouldSend
    (cfg : VqConfig) (step : SplitAvailNotify.Step)
    (hconf : SplitAvailNotify.MustConformance cfg step)
    (prefixActs : List SplitCoupledAction) (force : Bool)
    (r : SplitCoupledWorld × SplitAvailNotify.Obs)
    (hr : runWithObs step SplitAvailNotify.advanceObs (initSplitCoupledWorld cfg) {} prefixActs = r)
    (hpend : r.2.publishedSinceNotify > 0)
    (hnoLap : ¬ (cfg.features.eventIdx = true ∧ r.2.publishedSinceNotify ≥ U16_MOD)) :
    match (step r.1 (.drvCheckAndKick force)).2 with
    | .drvKickChecked sent _ =>
      (splitAvailNotifyObligation cfg.features r.2.usedFlags r.2.availEvent
        r.2.nextAvail r.2.lastCheckedAvail).mustHold sent ∧
      (splitShouldSendAvailNotify cfg.features r.2.usedFlags r.2.availEvent
        r.2.nextAvail r.2.lastCheckedAvail = true → sent = true)
    | _ => False := by
  have htail := runNotifyChecks_append step SplitAvailNotify.advanceObs
    (SplitAvailNotify.stepMustOk cfg.features) prefixActs [.drvCheckAndKick force]
    (initSplitCoupledWorld cfg) {} (hconf (prefixActs ++ [.drvCheckAndKick force]))
  dsimp only [] at htail
  rw [hr] at htail
  have hstep := htail.1
  have hnz : (r.2.publishedSinceNotify == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpend)
  have hnlap : (cfg.features.eventIdx && decide (r.2.publishedSinceNotify >= U16_MOD)) = false := by
    cases hfe : cfg.features.eventIdx with
    | false => rfl
    | true => simp [show ¬ (r.2.publishedSinceNotify ≥ U16_MOD) from fun hg => hnoLap ⟨hfe, hg⟩]
  dsimp only [SplitAvailNotify.stepMustOk, SplitAvailNotify.obligation,
    notifyCursorObligation] at hstep
  simp only [hnz, hnlap, Bool.false_eq_true, ↓reduceIte] at hstep
  cases hout : (step r.1 (.drvCheckAndKick force)).2 with
  | drvKickChecked sent _ =>
    rw [hout] at hstep
    refine ⟨hstep, fun hss => ?_⟩
    unfold splitShouldSendAvailNotify at hss
    cases ho : splitAvailNotifyObligation cfg.features r.2.usedFlags r.2.availEvent
        r.2.nextAvail r.2.lastCheckedAvail with
    | mustNotify => exact hstep ho
    | shouldNotNotify => simp [ho, NotifyObligation.shouldSend] at hss
    | mayNotify => simp [ho, NotifyObligation.shouldSend] at hss
  | _ => rw [hout] at hstep; exact hstep

end LeanVirtio.Strong
