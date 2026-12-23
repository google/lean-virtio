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
# Scoped Machine-Level Proofs & Separating Witnesses for Split Notifications (§2.7.7.2, §2.7.10.1)

Proves:
1. Reference strict conformance (`MustConformance ∧ ShouldConformance`) for
   `stepSplitQueue`.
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
@[oasis "split.notify.dev_used_no_event_idx" refinement,
  oasis "split.notify.dev_used_event_idx" refinement]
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

/-- Reference `stepSplitQueue` satisfies `SplitUsedNotify.ShouldConformance` across all
    policies, RAM layouts, and configurations (§2.7.7.2). -/
@[oasis "split.notify.dev_used_no_event_idx.should_not" refinement,
  oasis "split.notify.dev_used_event_idx.should_not" refinement]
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

/-- Reference `stepSplitQueue` satisfies `SplitUsedNotify.StrictConformance` across all
    policies, RAM layouts, and configurations (§2.7.7.2). -/
theorem splitUsedNotify_ref_strict (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig) :
    SplitUsedNotify.StrictConformance cfg (stepSplitQueue pol ram) :=
  ⟨splitUsedNotify_ref_mandatory pol ram cfg, splitUsedNotify_ref_recommended pol ram cfg⟩

/-- A device that always notifies on non-faulting checks still satisfies
    `SplitUsedNotify.MustConformance` across all policies, RAM layouts, and configs. -/
theorem splitUsedNotify_alwaysNotify_mandatory (pol : QueuePolicy) (ram : RamLayout)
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
theorem splitUsedNotify_neverNotify_recommended (pol : QueuePolicy) (ram : RamLayout)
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
@[oasis "split.notify.dev_used_no_event_idx.should_not" witness]
theorem pos_split_used_no_event_idx_should_not :
    SplitUsedNotify.ShouldConformance sampleSplitCfgNoEi1
      (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitCfgNoEi1)
      (usedPreActs ++ [.checkUsedNotify VIRTQ_AVAIL_F_NO_INTERRUPT 0])).2.getLast? =
      some (.notified false) :=
  ⟨splitUsedNotify_ref_recommended _ _ _, by decide⟩

/-- Negative / mandatory-only witness (`split.notify.dev_used_no_event_idx.should_not`). -/
@[oasis "split.notify.dev_used_no_event_idx.should_not" witness]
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
@[oasis "split.notify.dev_used_event_idx.should_not" witness]
theorem pos_split_used_event_idx_should_not :
    SplitUsedNotify.ShouldConformance sampleSplitCfgEi1
      (stepSplitQueue QueuePolicy.oasisStrict sampleGuestRam256MiB) ∧
    (runSplitQueueTrace QueuePolicy.oasisStrict sampleGuestRam256MiB
      (initSplitDevState sampleSplitCfgEi1)
      (usedPreActs ++ [.checkUsedNotify 0 5])).2.getLast? = some (.notified false) :=
  ⟨splitUsedNotify_ref_recommended _ _ _, by decide⟩

/-- Negative / mandatory-only witness (`split.notify.dev_used_event_idx.should_not`). -/
@[oasis "split.notify.dev_used_event_idx.should_not" witness]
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
theorem neg_split_used_no_event_idx_must_dropped :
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
theorem neg_split_used_event_idx_must_dropped :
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
theorem witness_split_used_full_lap_must_notify :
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
theorem witness_split_used_idle_recheck_no_obligation :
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
theorem splitUsed_fault_does_not_mask_later_completion :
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

end LeanVirtio.Strong
