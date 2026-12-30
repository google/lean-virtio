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

public import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import LeanVirtio.Spec.Virtqueue.Packed

public section

namespace LeanVirtio.PackedOwnership

@[simp, oasis_helper]
theorem atHead_true (head : Nat) : atHead head (fun _ => true) = fun _ _ => true := by
  funext slot staged
  simp [atHead]

/-- Updating slots via `foldl` with `List.set` preserves the list length. -/
@[oasis_helper]
theorem foldl_set_length {α : Type} (slots : List Nat) (ps : List α) (v : α) :
    (slots.foldl (fun acc i => acc.set i v) ps).length = ps.length := by
  induction slots generalizing ps with
  | nil => rfl
  | cons i rest ih =>
    simpa [List.foldl_cons, List.length_set] using ih (ps.set i v)

/-- Pointwise lookup after updating a list of slots via `foldl` with `List.set`. -/
@[oasis_helper]
theorem foldl_set_getElem? {α : Type} (slots : List Nat) (ps : List α) (v : α) (j : Nat) :
    (slots.foldl (fun acc i => acc.set i v) ps)[j]? =
      if j ∈ slots ∧ j < ps.length then some v else ps[j]? := by
  induction slots generalizing ps with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons, ih, List.length_set]
    by_cases hji : j = i
    · subst hji
      by_cases hj : j < ps.length
      · simp [hj]
      · simp [hj]
    · simp [hji, List.getElem?_set_ne (Ne.symm hji)]

private theorem store_fields_eq_some {writer : Writer} {dOld d : PackedDesc} :
    store writer
      (if writer = .driver then Phase.driver else Phase.available)
      dOld
      (.fields d.addr d.len d.id) =
    some
      (if writer = .driver then Phase.driver else Phase.available,
       { dOld with addr := d.addr, len := d.len, id := d.id }) := by
  cases writer <;>
    by_cases heq : ({ dOld with addr := d.addr, len := d.len, id := d.id } : PackedDesc) = dOld <;>
    simp [store, Store.apply, guard, heq, PackedDesc.availBit, PackedDesc.usedBit]

private theorem store_flags_eq_some {writer : Writer} {dOld d : PackedDesc}
    (hflip : if writer = .driver then d.availBit ≠ dOld.availBit else d.usedBit ≠ dOld.usedBit) :
    store writer
      (if writer = .driver then Phase.driver else Phase.available)
      { dOld with addr := d.addr, len := d.len, id := d.id }
      (.flags d.flags) =
    some (if writer = .driver then Phase.available else Phase.used, d) := by
  cases dOld with | mk addrOld lenOld idOld flagsOld =>
  cases d with | mk addrNew lenNew idNew flagsNew =>
  cases writer <;> simp only [↓reduceIte, reduceCtorEq] at hflip ⊢
  · have hfl : flagsNew ≠ flagsOld := fun h => hflip (by simp [PackedDesc.availBit, h])
    simp [store, Store.apply, guard, PackedDesc.availBit, hfl] at hflip ⊢
    exact hflip
  · have hfl : flagsNew ≠ flagsOld := fun h => hflip (by simp [PackedDesc.usedBit, h])
    simp [store, Store.apply, guard, PackedDesc.usedBit, hfl] at hflip ⊢
    exact hflip

/-- Replaying field and flag stores across distinct writable slots whose publication
    bit flips succeeds and updates exactly those slots' ownership phases. -/
@[oasis_helper]
theorem commit_eq_some {s : State} {writer : Writer} {slots : List Nat}
    {target : PackedCoupledWorld}
    (hnodup : slots.Nodup)
    (hlen : s.world.ring.descRing.length = target.ring.descRing.length)
    (hbnd : ∀ i ∈ slots, i < target.ring.descRing.length)
    (hph_bnd : ∀ i ∈ slots, i < s.phases.length)
    (hframe : ∀ j, j ∉ slots → s.world.ring.descRing[j]? = target.ring.descRing[j]?)
    (hphase : ∀ i ∈ slots,
      s.phases[i]? = some (if writer = .driver then Phase.driver else Phase.available))
    (hflip : ∀ i ∈ slots, ∀ dOld dNew,
      s.world.ring.descRing[i]? = some dOld →
      target.ring.descRing[i]? = some dNew →
      (if writer = .driver then dNew.availBit ≠ dOld.availBit else dNew.usedBit ≠ dOld.usedBit)) :
    commit s writer slots target =
      some {
        world := target
        phases := slots.foldl
          (fun ps i => ps.set i (if writer = .driver then Phase.available else Phase.used))
          s.phases
      } := by
  let pOld := if writer = .driver then Phase.driver else Phase.available
  let pNew := if writer = .driver then Phase.available else Phase.used
  induction slots generalizing s with
  | nil =>
    have hring : s.world.ring.descRing = target.ring.descRing := by
      apply List.ext_getElem?
      intro j
      exact hframe j (by simp)
    simp [commit, hring, guard]
  | cons i rest ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hi_not_mem, hnodup_rest⟩ := hnodup
    have hi_tgt : i < target.ring.descRing.length := hbnd i (by simp)
    have hi_src : i < s.world.ring.descRing.length := by omega
    have hi_ph : i < s.phases.length := hph_bnd i (by simp)
    let d := target.ring.descRing[i]
    let dOld := s.world.ring.descRing[i]
    have hd_tgt : target.ring.descRing[i]? = some d := List.getElem?_eq_getElem hi_tgt
    have hd_src : s.world.ring.descRing[i]? = some dOld := List.getElem?_eq_getElem hi_src
    have hp_src : s.phases[i]? = some pOld := hphase i (by simp)
    let dMid : PackedDesc := { dOld with addr := d.addr, len := d.len, id := d.id }
    let staged : State := {
      world := { s.world with ring.descRing := s.world.ring.descRing.set i dMid }
      phases := s.phases.set i pOld
    }
    have hwrite1 : write s writer i (.fields d.addr d.len d.id) = some staged := by
      unfold write
      simp only [bind, Option.bind, hd_src, hp_src]
      change (store writer pOld dOld (.fields d.addr d.len d.id)).bind _ = some staged
      rw [store_fields_eq_some]
      rfl
    have hd_mid : staged.world.ring.descRing[i]? = some dMid := by
      simp [staged, hi_src]
    have hp_mid : staged.phases[i]? = some pOld := by
      simp [staged, hi_ph]
    have hflip_i :
        if writer = .driver then d.availBit ≠ dOld.availBit else d.usedBit ≠ dOld.usedBit :=
      hflip i (by simp) dOld d hd_src hd_tgt
    let published : State := {
      world := { s.world with ring.descRing := s.world.ring.descRing.set i d }
      phases := s.phases.set i pNew
    }
    have hwrite2 : write staged writer i (.flags d.flags) = some published := by
      unfold write
      simp only [bind, Option.bind, hd_mid, hp_mid]
      change (store writer pOld dMid (.flags d.flags)).bind _ = some published
      rw [store_flags_eq_some hflip_i]
      simp [published, staged, pNew]
    have hp_ne : pOld ≠ pNew := by
      cases writer <;> simp [pOld, pNew]
    have hp_pub : published.phases[i]? = some pNew := by
      simp [published, hi_ph]
    have hguard : (s.phases[i]? != published.phases[i]?) = true := by
      simp [hp_src, hp_pub, hp_ne]
    unfold commit
    simp only [bind, Option.bind, hd_tgt, hwrite1, hwrite2, hguard, guard, ↓reduceIte, pure,
      List.foldl_cons]
    refine ih hnodup_rest ?_ ?_ ?_ ?_ ?_ ?_
    · simpa [published] using hlen
    · intro j hj
      exact hbnd j (List.mem_cons_of_mem i hj)
    · intro j hj
      simpa [published] using hph_bnd j (List.mem_cons_of_mem i hj)
    · intro j hj
      by_cases hji : j = i
      · subst hji
        simpa [published, hi_src] using hd_tgt.symm
      · have hj_all : j ∉ i :: rest := by simp [hji, hj]
        simpa [published, List.getElem?_set_ne (Ne.symm hji)] using hframe j hj_all
    · intro j hj
      have hji : i ≠ j := fun h => hi_not_mem (h ▸ hj)
      simpa [published, List.getElem?_set_ne hji] using hphase j (List.mem_cons_of_mem i hj)
    · intro j hj dOld' dNew' hOld hNew
      have hji : i ≠ j := fun h => hi_not_mem (h ▸ hj)
      have hOld' : s.world.ring.descRing[j]? = some dOld' := by
        simpa [published, List.getElem?_set_ne hji] using hOld
      exact hflip j (List.mem_cons_of_mem i hj) dOld' dNew' hOld' hNew

end LeanVirtio.PackedOwnership
