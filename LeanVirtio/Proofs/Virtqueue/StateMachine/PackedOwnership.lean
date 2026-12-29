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

public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipSim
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
private theorem device_store_after_used (d : PackedDesc) (op : Store)
    (result : Phase × PackedDesc) (h : store .device .used d op = some result) :
    result.2 = d := by
  by_cases he : op.apply d = d <;> simp [store, he, guard, Option.bind_eq_some_iff] at h
  cases h
  rfl

/-- A driver store cannot change a descriptor after the driver makes it available. -/
private theorem driver_store_after_avail (d : PackedDesc) (op : Store)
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
    · rw [atHead_true] at h
      exact False.elim (held (commit_no_release h free))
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

/-! ## Descriptor stability between handoffs -/

/-- Slots published by a successful driver action, including the tails of a chain. -/
def Publishes (pol : QueuePolicy) (ram : RamLayout) (s : State) (act : PackedCoupledAction)
    (slot : Nat) : Prop :=
  ∃ id count, (stepPackedCoupled pol ram s.world act).2 = .drvPublished id count ∧
    slot ∈ packedChainSlots s.world.drv.cfg.size s.world.drv.availCursor.index count

/-- A completion returns its used head and the slots skipped by that head. -/
def Returns (pol : QueuePolicy) (ram : RamLayout) (s : State) (act : PackedCoupledAction)
    (slot : Nat) : Prop :=
  let (target, out) := stepPackedCoupled pol ram s.world act
  ∃ id len pos, out = .devStep (.completed id len pos) ∧
    (slot = pos.index ∨ slot ∈ packedChainSlots s.world.dev.cfg.size s.world.dev.usedCursor.index
      (target.completedSlots - s.world.completedSlots))

private theorem store_phase {writer : Writer} {p q : Phase} {d d' : PackedDesc} {op : Store}
    (h : store writer p d op = some (q, d')) :
    q = p ∨ q = (if writer = .driver then Phase.available else Phase.used) := by
  by_cases same : op.apply d = d
  · simp [store, same] at h
    exact .inl h.1.symm
  cases writer <;> simp [store, same, guard, Option.bind_eq_some_iff] at h ⊢ <;> grind

private theorem commit_phase {s t : State} {writer : Writer} {slots : List Nat}
    {target : PackedCoupledWorld} (h : commit s writer slots target = some t) (i : Nat) :
    t.phases[i]? = if i ∈ slots then
      some (if writer = .driver then Phase.available else Phase.used) else s.phases[i]? := by
  induction slots generalizing s with
  | nil =>
    simp [commit, guard, Option.bind_eq_some_iff] at h
    rcases h with ⟨_, rfl⟩
    simp
  | cons j js ih =>
    simp [commit, guard, Option.bind_eq_some_iff] at h
    obtain ⟨d, _, mid, fields, posted, flags, flip, rest⟩ := h
    rw [ih rest]
    by_cases hmem : i ∈ js
    · simp [hmem]
    simp only [List.mem_cons, hmem, or_false, ite_false]
    simp [write, Option.bind_eq_some_iff] at fields flags
    obtain ⟨old, _, p, hp, q, staged, h₁, rfl⟩ := fields
    obtain ⟨_, _, _, hq, r, _, h₂, rfl⟩ := flags
    by_cases he : i = j
    · subst j
      have hi := (List.getElem?_eq_some_iff.mp hp).1
      simp [hi] at hq flip ⊢
      simp [hi] at hp
      have := store_phase h₁
      have := store_phase h₂
      grind
    · simp [he, List.getElem?_set_ne (Ne.symm he)]

private theorem observe_available_iff {s t : State} {pol : QueuePolicy} {ram : RamLayout}
    (h : Coupled pol ram s) (ho : observe s = some t) (i : Nat) :
    t.phases[i]? = some .available ↔ s.phases[i]? = some .available := by
  simp [observe, guard, Option.bind_eq_some_iff] at ho
  obtain ⟨head, drv, count, _, tails, rfl⟩ := ho
  dsimp only
  rw [foldl_set_getElem?]
  split
  · rename_i hm
    have ⟨hsz, _⟩ := Strong.packedWF_size_bounds h.world_inv.wf
    have hidx : s.world.drv.usedCursor.index < s.world.drv.cfg.size := by
      rw [h.world_inv.cfg_eq, h.world_inv.drv_used_eq, Strong.packedPos_index hsz]
      exact Nat.mod_lt _ hsz
    have mem := hm.1
    have htail : i = s.world.drv.usedCursor.index ∨ i ∈
        (packedChainSlots s.world.drv.cfg.size s.world.drv.usedCursor.index count).drop 1 := by
      have hn : s.world.drv.cfg.size ≠ 0 := by omega
      cases count with
      | zero => simp [packedChainSlots] at mem
      | succ n =>
        simpa [packedChainSlots, hn, List.range_succ_eq_map, Nat.mod_eq_of_lt hidx] using mem
    rcases htail with rfl | ht
    · simp [head]
    · have := tails i (by simpa using ht)
      simp [this]
  · rfl

private theorem step_available_iff {pol : QueuePolicy} {ram : RamLayout} {s t : State}
    {act : PackedCoupledAction} (h : Coupled pol ram s) (next : step pol ram s act = some t)
    (hr : act ≠ .resetAll) (i : Nat) :
    t.phases[i]? = some .available ↔ Publishes pol ram s act i ∨
      (s.phases[i]? = some .available ∧ ¬ Returns pol ram s act i) := by
  unfold step at next
  dsimp only at next
  split at next
  · contradiction
  · have same : t.phases[i]? = some .available ↔ s.phases[i]? = some .available := by
      cases ho : observe s with
      | none => simp [ho] at next; subst t; rfl
      | some u => simp [ho] at next; subst t; exact observe_available_iff h ho i
    rw [same]
    cases hc : packedDrvConsumeUsed s.world.ring s.world.drv <;>
      simp [Publishes, Returns, stepPackedCoupled, hc]
  · unfold Publishes Returns
    generalize stepPackedCoupled pol ram s.world act = res at next ⊢
    obtain ⟨target, out⟩ := res
    dsimp only at next ⊢
    split at next
    · rename_i id count
      let slots := packedChainSlots s.world.drv.cfg.size s.world.drv.availCursor.index count
      have perm : (slots.rotateLeft 1).Perm slots := by
        unfold List.rotateLeft
        dsimp only
        split
        · exact List.Perm.refl _
        · exact List.perm_append_comm.trans (by rw [List.take_append_drop])
      rw [atHead_true] at next
      rw [commit_phase next i]
      unfold slots at perm
      simp only [perm.mem_iff]
      split <;> simp <;> grind
    · rename_i id len pos
      simp [finish, guard, Option.bind_eq_some_iff] at next
      obtain ⟨posted, hc, hskip, rfl⟩ := next
      dsimp only
      rw [foldl_set_getElem?]
      have hpost := commit_phase hc i
      let slots := packedChainSlots s.world.dev.cfg.size s.world.dev.usedCursor.index
        (target.completedSlots - s.world.completedSlots)
      by_cases head : i = pos.index
      · simp [head] at hpost ⊢
        simp [hpost]
      by_cases mem : i ∈ slots
      · have hi : posted.phases[i]? = some .available := hskip i mem head
        have bound := (List.getElem?_eq_some_iff.mp hi).1
        simp [head, show i ∈ packedChainSlots _ _ _ from mem, bound]
      · simp [head] at hpost
        simp [head, show i ∉ packedChainSlots _ _ _ from mem, hpost]
    · simp [guard, Option.bind_eq_some_iff] at next
      obtain ⟨_, rfl⟩ := next
      grind

private theorem coupled_next {pol : QueuePolicy} {ram : RamLayout} {s t : State}
    {act : PackedCoupledAction} (h : Coupled pol ram s) (next : step pol ram s act = some t) :
    Coupled pol ram t := by
  obtain ⟨u, hu, hc, _⟩ := step_simulates pol ram s act h
  rw [next] at hu
  cases hu
  exact hc

private theorem trace_handoff {pol : QueuePolicy} {ram : RamLayout} {s t : State}
    {events : List (State × PackedCoupledAction)} {slot : Nat} (h : Coupled pol ram s)
    (trace : RunningTrace pol ram s events t) :
    (s.phases[slot]? ≠ some .available → t.phases[slot]? = some .available →
      ∃ w act, (w, act) ∈ events ∧ Publishes pol ram w act slot) ∧
    (s.phases[slot]? = some .available → t.phases[slot]? ≠ some .available →
      ∃ w act, (w, act) ∈ events ∧ Returns pol ram w act slot) := by
  induction trace with
  | nil => simp
  | @cons s u last act events notReset next rest ih =>
    have change := step_available_iff h next notReset slot
    obtain ⟨publish, complete⟩ := ih (coupled_next h next)
    constructor
    · intro held free
      by_cases hu : u.phases[slot]? = some .available
      · exact ⟨s, act, by simp, (change.mp hu).resolve_right (fun ha => held ha.1)⟩
      obtain ⟨w, a, mem, pub⟩ := publish hu free
      exact ⟨w, a, List.mem_cons_of_mem _ mem, pub⟩
    · intro free held
      by_cases ret : Returns pol ram s act slot
      · exact ⟨s, act, by simp, ret⟩
      obtain ⟨w, a, mem, done⟩ := complete (change.mpr (.inr ⟨free, ret⟩)) held
      exact ⟨w, a, List.mem_cons_of_mem _ mem, done⟩

/-- After the device flips USED, another device change to that descriptor requires
    an intervening driver publication of the same slot. A driver poll is not enough. -/
@[oasis "packed.desc.dev_no_change_after_used" obligation]
theorem device_no_change_after_used {pol : QueuePolicy} {ram : RamLayout}
    {s before after : State} {events : List (State × PackedCoupledAction)}
    {act : PackedCoupledAction} {id len : Nat} {pos : PackedIndex} {op : Store}
    (h : Coupled pol ram s)
    (used : (stepPackedCoupled pol ram s.world act).2 = .devStep (.completed id len pos))
    (trace : RunningTrace pol ram s ((s, act) :: events) before)
    (written : write before .device pos.index op = some after)
    (changed : after.world.ring.descRing[pos.index]? ≠ before.world.ring.descRing[pos.index]?) :
    ∃ w a, (w, a) ∈ events ∧ Publishes pol ram w a pos.index := by
  cases trace with
  | @cons _ returned _ _ _ hr next rest =>
    have held : returned.phases[pos.index]? ≠ some .available := by
      rw [Ne, step_available_iff h next hr]
      have ret : Returns pol ram s act pos.index := ⟨id, len, pos, used, .inl rfl⟩
      simp [Publishes, used, ret]
    apply (trace_handoff (coupled_next h next) rest).1 held
    apply Classical.byContradiction
    intro hp
    exact changed (write_frame written (i := pos.index) hp).2

/-- After the driver flips AVAIL, another driver change requires a completion covering
    that slot. The completion may return a chain without writing USED on each tail. -/
@[oasis "packed.desc.drv_no_change_after_avail" obligation]
theorem driver_no_change_after_avail {pol : QueuePolicy} {ram : RamLayout}
    {s before after : State} {events : List (State × PackedCoupledAction)}
    {act : PackedCoupledAction} {slot : Nat} {op : Store}
    (h : Coupled pol ram s)
    (avail : Publishes pol ram s act slot)
    (trace : RunningTrace pol ram s ((s, act) :: events) before)
    (written : write before .driver slot op = some after)
    (changed : after.world.ring.descRing[slot]? ≠ before.world.ring.descRing[slot]?) :
    ∃ w a, (w, a) ∈ events ∧ Returns pol ram w a slot := by
  cases trace with
  | cons hr next rest =>
    have available := (step_available_iff h next hr slot).mpr (.inl avail)
    apply (trace_handoff (coupled_next h next) rest).2 available
    intro held
    exact changed (write_frame written (i := slot) (by simp [Protected, held])).2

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

/-! ## Publishing a scatter-gather list (§2.8.17) -/

@[model_check "packed.sg.drv_head_avail_last"]
private theorem tailsAvailable_iff (drv : PackedDriverState) (count : Nat) (staged : State) :
    tailsAvailable drv count staged = true ↔ TailsAvailable drv count staged := by
  simp only [tailsAvailable, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, TailsAvailable]
  constructor
  · exact fun h k pos hk => (h k hk).resolve_left (Nat.ne_of_gt pos)
  · intro h k hk
    by_cases zero : k = 0
    · exact Or.inl zero
    · exact Or.inr (h k (by omega) hk)

/-- The last flag store changes only the head. Thus the staged ring already agrees
    with the committed ring on every continuation, regardless of their store order. -/
private theorem check_last_store {s t : State} {target : PackedCoupledWorld}
    {head : Nat} {tails : List Nat} {check : (staged : State) → Bool}
    (fresh : head ∉ tails)
    (ready : ∀ staged : State, (∀ i, head ≠ i →
      staged.world.ring.descRing[i]? = target.ring.descRing[i]?) → check staged = true)
    (run : commit s .driver (tails ++ [head]) target = some t) :
    commit s .driver (tails ++ [head]) target (atHead head check) = some t := by
  induction tails generalizing s with
  | nil =>
    simp [commit, guard, atHead, Option.bind_eq_some_iff] at run ⊢
    obtain ⟨d, hd, staged, fields, posted, flags, flip, ring, done⟩ := run
    refine ⟨d, hd, staged, fields, ready staged ?_, posted, flags, flip, ring, done⟩
    intro i hi
    rw [← ring]
    simp [write, Option.bind_eq_some_iff] at flags
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := flags
    simp [List.getElem?_set_ne hi]
  | cons i rest ih =>
    simp only [List.mem_cons, not_or] at fresh
    simp [commit, guard, atHead, Ne.symm fresh.1, Option.bind_eq_some_iff] at run ⊢
    obtain ⟨d, hd, staged, fields, posted, flags, flip, next⟩ := run
    exact ⟨d, hd, staged, fields, posted, flags, flip, ih fresh.2 next⟩

private theorem rotate_chain {size head count : Nat} (bound : head < size)
    (positive : 0 < count) (fits : count ≤ size) :
    ∃ tails, head ∉ tails ∧ (packedChainSlots size head count).rotateLeft 1 = tails ++ [head] := by
  have hs : 0 < size := by omega
  have nd := Strong.packedChainSlots_nodup (base := head) hs fits
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have nonzero : (size == 0) = false := by simp; omega
  simp only [packedChainSlots, nonzero, Bool.false_eq_true,
    ↓reduceIte, List.range_succ_eq_map, List.map_cons, Nat.add_zero, Nat.mod_eq_of_lt bound] at nd ⊢
  refine ⟨_, (List.nodup_cons.mp nd).1, ?_⟩
  unfold List.rotateLeft
  dsimp only
  split
  · simp_all
  · rename_i h
    rw [Nat.mod_eq_of_lt (Nat.lt_of_not_ge h)]
    rfl

/-- §2.8.17: checking all continuation flags immediately before the head flag store
    never rejects a direct publication by the coupled driver. This is store order,
    not a claim about propagation to another processor. -/
@[oasis "packed.sg.drv_head_avail_last" obligation]
theorem driver_head_available_last {pol : QueuePolicy} {ram : RamLayout} {s t : State}
    {id : Nat} {readable writable : List GuestRange} (h : Coupled pol ram s)
    (next : step pol ram s (.drvPublishDirect id readable writable) = some t) :
    step pol ram s (.drvPublishDirect id readable writable) (tailsAvailable s.world.drv) = some t := by
  have inv := h.world_inv
  have post := (Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    (.drvPublishDirect id readable writable) inv).1
  cases pub : packedDrvPublishDirect pol ram s.world.ring s.world.drv id readable writable with
  | none => simpa [step, stepPackedCoupled, pub] using next
  | some result =>
    obtain ⟨ring, drv, req⟩ := result
    simp only [step, stepPackedCoupled, pub] at post next ⊢
    obtain ⟨pos, space, _⟩ := Strong.packedDrvPublishDirect_space_before_publish pub
    have hs := (Strong.packedWF_size_bounds inv.wf).1
    have bound : s.world.drv.availCursor.index < s.world.drv.cfg.size := by
      rw [inv.cfg_eq, inv.drv_avail_eq, Strong.packedPos_index hs]
      exact Nat.mod_lt _ hs
    obtain ⟨tails, fresh, order⟩ := rotate_chain bound pos (by omega)
    rw [atHead_true] at next
    rw [order] at next ⊢
    refine check_last_store fresh ?_ next
    intro staged frame
    apply (tailsAvailable_iff _ _ _).mpr
    intro k positive hk
    dsimp only
    rw [inv.cfg_eq] at space
    have ne := Strong.mod_ne_of_lt_sub (size := s.world.dev.cfg.size)
      (a := s.world.publishedSlots) (b := s.world.publishedSlots + k) (by omega) (by omega)
    rw [inv.drv_avail_eq, inv.cfg_eq, Strong.packedPos_advance, Strong.packedPos_index hs]
    rw [frame _ (by rw [inv.drv_avail_eq, Strong.packedPos_index hs]; exact ne)]
    have ha := post.window_avail (s.world.publishedSlots + k) (by dsimp; omega)
      (by dsimp; omega) (by dsimp; omega)
    have hu := post.uncompleted_used (s.world.publishedSlots + k)
      (by dsimp; have := inv.u_le_a; have := inv.a_le_p; omega) (by dsimp; omega)
    dsimp only at ha hu ⊢
    cases hd : ring.descRing[(s.world.publishedSlots + k) % s.world.dev.cfg.size]? <;>
      simp [hd] at ha hu
    simp [Strong.PackedDesc.isAvailable_iff, ha, hu]

namespace Completion

private theorem awaitingFirstStore_step {pol : QueuePolicy} {ram : RamLayout} {b t : Burst} {a : Action}
    (h : step pol ram b a = some t) :
    b.awaitingFirstStore.map Head.id ++ completions [a] = starts [a] ++ t.awaitingFirstStore.map Head.id := by
  cases a with
  | complete id written =>
    simp [step, Option.bind_eq_some_iff, guard] at h
    rcases h with ⟨target, head, _, hid, rfl⟩
    simp [completions, starts, hid]
  | start id =>
    cases hr : b.awaitingFirstStore with
    | nil => simp [step, hr] at h
    | cons head rest =>
      simp [step, hr, Option.bind_eq_some_iff, guard] at h
      rcases h with ⟨hid, live, _, rfl⟩
      simp [completions, starts, hid]
  | publish id =>
    simp [step, Option.bind_eq_some_iff] at h
    rcases h with ⟨head, _, live, _, rfl⟩
    simp [completions, starts]

private theorem awaitingFirstStore_run {pol : QueuePolicy} {ram : RamLayout} {b t : Burst} {as : List Action}
    (h : run pol ram b as = some t) :
    b.awaitingFirstStore.map Head.id ++ completions as = starts as ++ t.awaitingFirstStore.map Head.id := by
  induction as generalizing b with
  | nil =>
    simp [run] at h
    subst t
    simp [starts, completions]
  | cons a rest ih =>
    change (step pol ram b a).bind (fun next => run pol ram next rest) = some t at h
    obtain ⟨next, ha, hs⟩ := Option.bind_eq_some_iff.mp h
    have hc : completions (a :: rest) = completions [a] ++ completions rest := by
      simp [completions, ← List.filterMap_append]
    have hw : starts (a :: rest) = starts [a] ++ starts rest := by
      simp [starts, ← List.filterMap_append]
    rw [hc, hw, ← List.append_assoc, awaitingFirstStore_step ha, List.append_assoc, ih hs, List.append_assoc]

/-- The first store writes the selected buffer's fields into the live ring. -/
private theorem start_store {pol : QueuePolicy} {ram : RamLayout} {b t : Burst} {id : Nat}
    (h : step pol ram b (.start id) = some t) :
    ∃ head, b.awaitingFirstStore.head? = some head ∧ head.id = id ∧
      write b.storeState .device head.slot (.fields head.desc.addr head.desc.len head.desc.id) =
        some t.storeState := by
  cases hr : b.awaitingFirstStore with
  | nil => simp [step, hr] at h
  | cons head rest =>
    simp [step, hr, Option.bind_eq_some_iff, guard] at h
    obtain ⟨hid, live, hw, rfl⟩ := h
    exact ⟨head, rfl, hid, hw⟩

private def queueActions (actions : List Action) : List PackedCoupledAction :=
  actions.filterMap fun | .complete id n => some (.devCompleteById id n) | _ => none

private theorem completionState_run {pol : QueuePolicy} {ram : RamLayout} {b t : Burst} {as : List Action}
    (h : run pol ram b as = some t) :
    PackedOwnership.run pol ram b.completionState (queueActions as) = some t.completionState := by
  induction as generalizing b with
  | nil =>
    simp [run] at h
    subst t
    rfl
  | cons a rest ih =>
    change (step pol ram b a).bind (fun next => run pol ram next rest) = some t at h
    obtain ⟨next, ha, hs⟩ := Option.bind_eq_some_iff.mp h
    have hr := ih hs
    cases a with
    | complete id written =>
      simp [step, reserve, Option.bind_eq_some_iff, guard] at ha
      rcases ha with ⟨target, head, ⟨s, hstep, _, d, _, rfl, rfl⟩, _, rfl⟩
      simpa [queueActions, PackedOwnership.run, hstep] using hr
    | start id =>
      cases he : b.awaitingFirstStore with
      | nil => simp [step, he] at ha
      | cons head rest =>
        simp [step, he, Option.bind_eq_some_iff, guard] at ha
        obtain ⟨_, live, _, rfl⟩ := ha
        exact hr
    | publish id =>
      simp [step, Option.bind_eq_some_iff] at ha
      obtain ⟨head, _, live, _, rfl⟩ := ha
      exact hr

/-- At a drained boundary, the observed ring matches the coupled execution of the
    same completions, even when the flag stores finished out of order. -/
@[model_check "packed.ring.write_start_in_completion_order"]
private theorem drain_simulates {pol : QueuePolicy} {ram : RamLayout} {s u : State} {t : Burst}
    {actions : List Action} (hc : Coupled pol ram s)
    (h : run pol ram { storeState := s, completionState := s } actions = some t) (hd : drain t = some u) :
    Coupled pol ram u ∧ u.world = (runPackedCoupledTrace pol ram s.world (queueActions actions)).1 ∧
      t.storeState.world.ring.descRing = u.world.ring.descRing := by
  obtain ⟨v, hv, hvc, hvw⟩ := run_simulates_from pol ram s (queueActions actions) hc
  have he : v = t.completionState := Option.some.inj (hv.symm.trans (completionState_run h))
  simp [drain, guard, Option.bind_eq_some_iff] at hd
  obtain ⟨_, heq, rfl⟩ := hd
  exact ⟨he ▸ hvc, he ▸ hvw, heq⟩

@[model_check "packed.ring.write_start_in_completion_order"]
private theorem run_order {pol : QueuePolicy} {ram : RamLayout} {b t : Burst}
    {actions : List Action} (h : run pol ram b actions = some t) (empty : b.awaitingFirstStore = []) :
    StartsInCompletionOrder actions := by
  have eq := awaitingFirstStore_run h
  rw [empty, List.map_nil, List.nil_append] at eq
  exact ⟨t.awaitingFirstStore.map Head.id, eq.symm⟩

/-- §2.8.12: the device starts used-descriptor writes in processing-completion order. -/
@[oasis "packed.ring.write_start_in_completion_order" obligation]
theorem write_start_in_completion_order {pol : QueuePolicy} {ram : RamLayout} {s : State}
    {t : Burst} {actions : List Action}
    (h : run pol ram { storeState := s, completionState := s } actions = some t) :
    StartsInCompletionOrder actions := run_order h rfl

end Completion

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

-- Check that the observer runs on the actual head store of a two-slot list.
#guard (step {} { ranges := [⟨0, 0x100000⟩] } (init cfg) publish
  (fun count _ => count != 2)) == none
#guard (step {} { ranges := [⟨0, 0x100000⟩] } (init cfg) publish
  (tailsAvailable (init cfg).world.drv)).map (·.world.publishedSlots) == some 2

/-- A singleton followed by a two-slot list whose head and tail have opposite wraps. -/
@[oasis "packed.sg.drv_head_avail_last" witness]
private theorem pos_head_last_wrap :
    (do
      let start := init cfg
      let single ← step {} { ranges := [⟨0, 0x100000⟩] } start
        (.drvPublishDirect 1 [] [⟨0x6000, 8⟩]) (tailsAvailable start.world.drv)
      let popped ← advance single .devPopAvail
      let done ← advance popped (.devCompleteHead 8)
      let ready ← observe done
      let posted ← step {} { ranges := [⟨0, 0x100000⟩] } ready publish (tailsAvailable ready.world.drv)
      pure (ready.world.drv.availCursor.index, posted.world.publishedSlots)) = some (1, 3) := by
  decide

/-- The same final ring passes ownership checks in either order. Only publishing
    the head first fails the check at the flag store. -/
@[oasis "packed.sg.drv_head_avail_last" witness]
private theorem neg_head_first :
    (do
      let s := init cfg
      let posted ← advance s publish
      let early ← commit s .driver [0, 1] posted.world
      let check := atHead s.world.drv.availCursor.index (tailsAvailable s.world.drv 2)
      pure (early == posted, commit s .driver [0, 1] posted.world check,
        commit s .driver [1, 0] posted.world check == some posted)) = some (true, none, true) := by
  decide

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

-- The completion returns both slots. Polling allows driver reuse, but only a new
-- publication lets the device change the descriptor again.
private example :
    (do
      let posted ← advance (init cfg) publish
      let popped ← advance posted .devPopAvail
      let returned ← advance popped (.devCompleteHead 8)
      let reclaimed ← observe returned
      let reposted ← advance reclaimed publish
      let op := Store.fields 0 0 0
      pure (write popped .driver 1 op, write returned .driver 1 op,
        (write reclaimed .driver 1 op).isSome, write reclaimed .device 0 op,
        (write reposted .device 0 op).isSome)) = some (none, none, true, none, true) := by decide

private def twoPopped (inOrder : Bool) : Option State := do
  let s := init { cfg with features.inOrder := inOrder }
  let a ← advance s (.drvPublishDirect 3 [] [⟨0x4000, 8⟩])
  let b ← advance a (.drvPublishIndirect 5 0x6000 [] [⟨0x5000, 8⟩])
  let c ← advance b .devPopAvail
  advance c .devPopAvail

private def burst (actions : List Completion.Action) (inOrder := false) : Option Completion.Burst := do
  let s ← twoPopped inOrder
  Completion.run {} { ranges := [⟨0, 0x100000⟩] } { storeState := s, completionState := s } actions

-- Submit 3, 5; complete and start 5, 3; publish 3, 5. The first head stays unavailable
-- to the driver while the second already carries USED.
@[oasis "packed.ring.write_start_in_completion_order" witness]
private theorem pos_reordered_publication :
    (do
      let b ← burst [.complete 5 4, .complete 3 2, .start 5, .start 3, .publish 3]
      let t ← Completion.step {} { ranges := [⟨0, 0x100000⟩] } b (.publish 5)
      let s ← Completion.drain t
      pure (b.storeState.phases, s.world.ring.descRing.map (fun d => d.id.toNat))) =
        some ([.available, .used], [5, 3]) := by decide

@[oasis "packed.ring.write_start_in_completion_order" witness]
private theorem neg_reordered_start :
    burst [.complete 5 4, .complete 3 2, .start 3] = none := by decide

#guard (burst [.complete 5 4, .start 5]).map (fun b =>
  (b.storeState.world.ring.descRing.map (fun d => d.id.toNat), b.storeState.phases)) ==
    some ([5, 5], [.available, .available])
#guard burst [.complete 5 4, .publish 5] == none
#guard burst [.complete 5 4] true == none
#guard burst [.complete 5 4, .complete 5 4] == none
#guard burst [.complete 5 9] == none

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
