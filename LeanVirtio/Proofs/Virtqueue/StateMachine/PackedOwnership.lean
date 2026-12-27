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

module

public import LeanVirtio.Proofs.Virtqueue.StateMachine.Queue
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Queue
public import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
meta import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device

public section

namespace LeanVirtio.PackedOwnership

/-- A device store cannot change a descriptor after the device marks it used. -/
@[oasis "packed.desc.dev_no_change_after_used" obligation]
theorem device_no_change_after_used (d : PackedDesc) (op : Store)
    (result : Phase × PackedDesc) (h : store .device .used d op = some result) :
    result.2 = d := by
  by_cases he : op.apply d = d <;> simp [store, he, guard, Option.bind_eq_some_iff] at h
  cases h
  rfl

/-- A driver store cannot change a descriptor after the driver makes it available. -/
@[oasis "packed.desc.drv_no_change_after_avail" obligation]
theorem driver_no_change_after_avail (d : PackedDesc) (op : Store)
    (result : Phase × PackedDesc) (h : store .driver .available d op = some result) :
    result.2 = d := by
  by_cases he : op.apply d = d <;> simp [store, he, guard, Option.bind_eq_some_iff] at h
  cases h
  rfl

/-- A device store is permitted precisely when it respects the handoff to the driver. -/
@[model_check "packed.desc.dev_no_change_after_used"]
private theorem device_store_iff (p : Phase) (d : PackedDesc) (op : Store) :
    (store .device p d op).isSome = true ↔ DeviceStable p d (op.apply d) := by
  cases p <;> by_cases h : op.apply d = d <;> simp [store, DeviceStable, h, guard]

/-- Neither publication nor completion permits the driver to reuse a descriptor. -/
@[model_check "packed.desc.drv_no_change_after_avail",
  model_check "packed.desc.drv_observe_used_before_reuse"]
private theorem driver_store_iff (p : Phase) (d : PackedDesc) (op : Store) :
    (store .driver p d op).isSome = true ↔
      DriverStable p d (op.apply d) ∧ ObserveBeforeReuse p d (op.apply d) := by
  cases p <;> by_cases h : op.apply d = d <;> simp [store, DriverStable, ObserveBeforeReuse, h, guard]

/-- Both publications take effect at the flag change, including on the reverse wrap. -/
@[oasis_helper]
theorem publication_transfers (d : PackedDesc) (op : Store) :
    ((op.apply d).availBit ≠ d.availBit → store .driver .driver d op = some (.available, op.apply d)) ∧
    ((op.apply d).usedBit ≠ d.usedBit → store .device .available d op = some (.used, op.apply d)) := by
  constructor <;> intro h <;> have hne : op.apply d ≠ d := fun he => h (by rw [he])
  all_goals simp [store, hne, h, guard]

/-- A writer cannot change a protected slot or give itself permission to do so. -/
private def Protected (writer : Writer) (s : State) (i : Nat) : Prop :=
  s.phases[i]? ≠ some (if writer = .driver then Phase.driver else Phase.available)

private theorem write_frame {s t : State} {writer : Writer} {slot i : Nat} {op : Store}
    (h : write s writer slot op = some t) (hp : Protected writer s i) :
    t.phases[i]? = s.phases[i]? ∧ t.world.ring.descRing[i]? = s.world.ring.descRing[i]? := by
  simp [write, Option.bind_eq_some_iff] at h
  rcases h with ⟨d, hd, p, hp', q, d', hs, rfl⟩
  by_cases he : slot = i
  · subst slot
    have heq : (q, d') = (p, d) := by
      cases writer <;> cases p <;> by_cases hn : op.apply d = d <;>
        simp_all [Protected, store, guard, Option.bind_eq_some_iff]
    cases heq
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hd
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hp'
    simp [hi, hj]
  · simp [List.getElem?_set_ne he]

/-- §2.8.15–16: across any sequence of field and flag stores by the same writer,
    all slots it does not own retain their full contents, including the flag word. -/
@[model_check "packed.desc.dev_no_change_after_used",
  model_check "packed.desc.drv_no_change_after_avail",
  model_check "packed.desc.drv_observe_used_before_reuse", oasis_helper]
theorem commit_preserves_descriptor {s t : State} {writer : Writer} {slots : List Nat}
    {target : PackedCoupledWorld} {i : Nat} (h : commit s writer slots target = some t)
    (hp : s.phases[i]? ≠ some (if writer = .driver then Phase.driver else Phase.available)) :
    t.phases[i]? = s.phases[i]? ∧ t.world.ring.descRing[i]? = s.world.ring.descRing[i]? := by
  induction slots generalizing s with
  | nil =>
    simp [commit, guard, Option.bind_eq_some_iff] at h
    rcases h with ⟨he, rfl⟩
    simp [he]
  | cons j js ih =>
    simp [commit, guard, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, _, hu, _, hv, _, hrest⟩
    have ⟨h₁, h₂⟩ := write_frame hu (i := i) hp
    have ⟨h₃, h₄⟩ := write_frame hv (i := i) (by unfold Protected; rwa [h₁])
    have ⟨h₅, h₆⟩ := ih hrest (by rwa [h₃, h₁])
    exact ⟨h₅.trans (h₃.trans h₁), h₆.trans (h₄.trans h₂)⟩

private theorem poll_reads_used {w : PackedCoupledWorld} {drv : PackedDriverState} {count : Nat}
    (h : poll w = some (drv, count)) :
    ∃ d, w.ring.descRing[w.drv.usedCursor.index]? = some d ∧
      packedDescIsUsed d w.drv.usedCursor.wrapCounter = true := by
  cases hd : w.ring.descRing[w.drv.usedCursor.index]? with
  | none => simp [poll, packedDrvConsumeUsed, packedDrvConsumeUsedInOrder, hd] at h
  | some d =>
    refine ⟨d, rfl, ?_⟩
    have hs := (Strong.packedDrvUsedNextIgnoredCheck_iff w.drv.usedCursor.wrapCounter d
      (packedDrvConsumeUsedDesc w.drv.usedCursor.wrapCounter d)).mp (by simp [packedDrvUsedNextIgnoredCheck])
    rcases hs with ⟨hu, _⟩ | ⟨_, hn⟩
    · exact hu
    · simp [poll, packedDrvConsumeUsed, packedDrvConsumeUsedInOrder, hd, hn] at h

private theorem release_mem (slots : List Nat) (ps : List Phase) (i : Nat)
    (h : ps[i]? ≠ some .driver)
    (h' : (slots.foldl (fun acc j => acc.set j .driver) ps)[i]? = some .driver) :
    i ∈ slots := by
  induction slots generalizing ps with
  | nil => exact False.elim (h h')
  | cons j js ih =>
    by_cases he : j = i
    · simp [he]
    · exact List.mem_cons_of_mem j (ih (ps.set j .driver) (by simpa [List.getElem?_set_ne he]) h')

/-- Any reclaimed slot is covered by a successful read from the current used cursor,
    not merely by a completion or a change to the driver's private counters. -/
@[model_check "packed.desc.drv_observe_used_before_reuse"]
private theorem reuse_requires_observation {s t : State} {i : Nat} (h : observe s = some t)
    (held : s.phases[i]? ≠ some .driver) (free : t.phases[i]? = some .driver) : Observed s i := by
  simp [observe, guard, Option.bind_eq_some_iff] at h
  rcases h with ⟨hhead, drv, n, hp, _, rfl⟩
  obtain ⟨d, hd, hu⟩ := poll_reads_used hp
  exact ⟨d, drv, n, hhead, hd, hu, hp, release_mem _ _ _ held free⟩

private theorem write_no_release {s t : State} {writer : Writer} {slot i : Nat} {op : Store}
    (h : write s writer slot op = some t) (free : t.phases[i]? = some .driver) :
    s.phases[i]? = some .driver := by
  simp [write, Option.bind_eq_some_iff] at h
  rcases h with ⟨d, _, p, hp, q, _, hs, rfl⟩
  by_cases he : slot = i
  · subst slot
    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp hp
    simp [hi] at free
    subst q
    cases writer <;> cases p <;> by_cases hn : op.apply d = d <;>
      simp_all [store, guard, Option.bind_eq_some_iff] <;> split at hs <;> simp_all
  · simpa [List.getElem?_set_ne he] using free

private theorem commit_no_release {s t : State} {writer : Writer} {slots : List Nat}
    {target : PackedCoupledWorld} {i : Nat} (h : commit s writer slots target = some t)
    (free : t.phases[i]? = some .driver) : s.phases[i]? = some .driver := by
  induction slots generalizing s with
  | nil =>
    simp [commit, guard, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, rfl⟩
    exact free
  | cons j js ih =>
    simp [commit, guard, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, _, _, hu, _, hv, _, hrest⟩
    exact write_no_release hu (write_no_release hv (ih hrest))

private theorem finish_no_release {s t : State} {heads : List Nat} {target : PackedCoupledWorld}
    {i : Nat} (h : finish s heads target = some t) (free : t.phases[i]? = some .driver) :
    s.phases[i]? = some .driver := by
  have skip (slots : List Nat) (ps : List Phase)
      (h : (slots.foldl (fun acc j => acc.set j .skipped) ps)[i]? = some .driver) :
      ps[i]? = some .driver := by
    induction slots generalizing ps with
    | nil => exact h
    | cons j js ih =>
      have hj := ih (ps.set j .skipped) h
      rw [List.getElem?_set] at hj
      split at hj <;> simp_all
  simp [finish, guard, Option.bind_eq_some_iff] at h
  rcases h with ⟨p, hc, _, rfl⟩
  exact commit_no_release hc (skip _ _ free)

/-- In a running queue, the only way a slot becomes writable by the driver is through
    a successful observation covering that slot. Reset starts a new ownership cycle. -/
private theorem step_reuse_requires_observation {s t : State} {pol : QueuePolicy} {ram : RamLayout}
    {act : PackedCoupledAction} {i : Nat} (h : step pol ram s act = some t) (hr : act ≠ .resetAll)
    (held : s.phases[i]? ≠ some .driver) (free : t.phases[i]? = some .driver) :
    act = .drvConsumeUsed ∧ Observed s i := by
  unfold step at h
  dsimp only at h
  split at h
  · contradiction
  · cases ho : observe s with
    | none => simp [ho] at h; subst t; contradiction
    | some u =>
      simp [ho] at h
      subst t
      exact ⟨rfl, reuse_requires_observation ho held free⟩
  · split at h
    · exact False.elim (held (commit_no_release h free))
    · exact False.elim (held (finish_no_release h free))
    · simp [guard, Option.bind_eq_some_iff] at h
      rcases h with ⟨_, rfl⟩
      exact False.elim (held free)

private theorem trace_observes_slot {pol : QueuePolicy} {ram : RamLayout}
    {s t : State} {events : List (State × PackedCoupledAction)} {slot : Nat}
    (trace : RunningTrace pol ram s events t)
    (held : s.phases[slot]? ≠ some .driver) (free : t.phases[slot]? = some .driver) :
    ∃ seen, (seen, .drvConsumeUsed) ∈ events ∧ Observed seen slot := by
  induction trace with
  | nil => exact False.elim (held free)
  | @cons s t last act events notReset next rest ih =>
    by_cases released : t.phases[slot]? = some .driver
    · obtain ⟨rfl, observed⟩ := step_reuse_requires_observation next notReset held released
      exact ⟨s, by simp, observed⟩
    · obtain ⟨seen, mem, observed⟩ := ih released free
      exact ⟨seen, List.mem_cons_of_mem _ mem, observed⟩

/-- After publishing a slot, a driver must observe a used completion covering it
    before changing that descriptor again in the same running queue. -/
@[oasis "packed.desc.drv_observe_used_before_reuse" obligation]
theorem driver_observes_used_before_reuse {pol : QueuePolicy} {ram : RamLayout}
    {published before after : State} {events : List (State × PackedCoupledAction)}
    {slot : Nat} {op : Store}
    (available : published.phases[slot]? = some .available)
    (trace : RunningTrace pol ram published events before)
    (written : write before .driver slot op = some after)
    (changed : after.world.ring.descRing[slot]? ≠ before.world.ring.descRing[slot]?) :
    ∃ seen, (seen, .drvConsumeUsed) ∈ events ∧ Observed seen slot := by
  apply trace_observes_slot trace (by simp [available])
  simp [write, Option.bind_eq_some_iff] at written
  obtain ⟨d, hd, phase, hp, next, d', stored, rfl⟩ := written
  have hne : op.apply d ≠ d := by
    intro he
    have heq : (phase, d) = (next, d') := by simpa [store, he] using stored
    cases heq
    have inBounds := (List.getElem?_eq_some_iff.mp hd).1
    apply changed
    change (before.world.ring.descRing.set slot d)[slot]? = before.world.ring.descRing[slot]?
    calc
      _ = some d := by simp [inBounds]
      _ = _ := hd.symm
  cases phase <;> simp_all [store, guard, Option.bind_eq_some_iff]

namespace Examples

@[expose] def cfg : VqConfig := {
  size := 2, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000
  features := { ringPacked := true, indirectDesc := true }
}

@[expose] def advance (s : State) (act : PackedCoupledAction) : Option State :=
  step {} { ranges := [⟨0, 0x100000⟩] } s act

@[expose] def publish : PackedCoupledAction :=
  .drvPublishDirect 7 [⟨0x4000, 8⟩] [⟨0x5000, 16⟩]

@[expose] def complete (s : State) : Option State := do
  let posted ← advance s publish
  let popped ← advance posted .devPopAvail
  advance popped (.devCompleteHead 8)

/-- Two laps of a two-slot chain. Only the head changes USED, including the 1 → 0 flip. -/
@[oasis "packed.desc.dev_no_change_after_used" witness,
  oasis "packed.desc.drv_no_change_after_avail" witness,
  oasis "packed.desc.drv_observe_used_before_reuse" witness]
private theorem pos_ownership_cycle :
    (do
      let first ← complete (init cfg)
      let reclaimed ← observe first
      let second ← complete reclaimed
      let head ← second.world.ring.descRing[0]?
      let final ← observe second
      pure (first.phases, reclaimed.phases, second.phases, head.usedBit, final.world.consumedSlots)) =
    some ([.used, .skipped], [.driver, .driver], [.used, .skipped], false, 4) := by decide

/-- A field or flag change after the driver publishes AVAIL is rejected. -/
@[oasis "packed.desc.drv_no_change_after_avail" witness]
private theorem neg_driver_after_avail :
    (advance (init cfg) publish).map (fun s =>
      (write s .driver 0 (.fields 0 0 0), write s .driver 1 (.flags 0))) = some (none, none) := by
  decide

/-- A used descriptor is immutable for the device both before and after the poll. -/
@[oasis "packed.desc.dev_no_change_after_used" witness]
private theorem neg_device_after_used :
    (do
      let s ← complete (init cfg)
      let t ← observe s
      pure (write s .device 0 (.fields 0 9 7), write s .device 1 (.flags 0),
        write t .device 0 (.flags 0))) = some (none, none, none) := by
  decide

/-- The same driver write fails before the read and succeeds after it. -/
@[oasis "packed.desc.drv_observe_used_before_reuse" witness]
private theorem neg_reuse_without_observation :
    (do
      let s ← complete (init cfg)
      let t ← observe s
      let op := Store.fields 0x6000 16 1
      pure (write s .driver 0 op, (write t .driver 0 op).isSome)) = some (none, true) := by decide

private def twoPopped (inOrder : Bool) : Option State := do
  let s := init { cfg with features.inOrder := inOrder }
  let a ← advance s (.drvPublishDirect 3 [] [⟨0x4000, 8⟩])
  let b ← advance a (.drvPublishIndirect 5 0x6000 [] [⟨0x5000, 8⟩])
  let c ← advance b .devPopAvail
  advance c .devPopAvail

-- A poll before completion is not evidence of a USED change.
#guard (twoPopped false).map observe == some none

-- One batch observation covers both slots, but only the first has a USED store.
#guard (do
  let s ← twoPopped true
  let t ← completeBatch s 2 4
  let u ← advance t .drvConsumeUsed
  pure (t.phases, u.phases)) == some ([.used, .skipped], [.driver, .driver])

-- Two distinct used heads require two observations, even for one multi-buffer request.
#guard (do
  let s ← twoPopped false
  let t ← completeMulti s [8, 4]
  let u ← observe t
  let v ← observe u
  pure (t.phases, u.phases, v.phases)) == some ([.used, .used], [.driver, .used], [.driver, .driver])

-- Out-of-order completion returns the used cursor slot, not the original request slot.
#guard (do
  let s ← twoPopped false
  let t ← advance s (.devCompleteById 5 4)
  let u ← observe t
  pure (t.phases, u.phases)) == some ([.used, .available], [.driver, .available])

end Examples

end LeanVirtio.PackedOwnership
