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
Consumption (`drvConsumeUsed` + exact `observe` matching), `devPopAvail`, and
non-descriptor transitions for `PackedOwnership.step` over `stepPackedCoupled`.
-/

module

public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipCoupling
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipCoupling
public import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedReplay
import all LeanVirtio.Proofs.Virtqueue.StateMachine.PackedReplay
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Packed
public import LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipPublish
import LeanVirtio.Proofs.Virtqueue.StateMachine.PackedOwnershipComplete
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import LeanVirtio.Spec.Basic
import LeanVirtio.Spec.Features
import LeanVirtio.Spec.Virtqueue.Common
import LeanVirtio.Spec.Virtqueue.Packed
import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import LeanVirtio.Spec.Virtqueue.StateMachine.Device

public section

namespace LeanVirtio.PackedOwnership

/-! ## 1. Non-Descriptor Step Helper & Unchanged-Phase Transitions -/

private theorem step_of_no_desc_change {pol : QueuePolicy} {ram : RamLayout}
    {s : State} {act : PackedCoupledAction}
    (hnotReset : act ≠ .resetAll)
    (hnotConsume : act ≠ .drvConsumeUsed)
    (hnotPub : ∀ bid count, (stepPackedCoupled pol ram s.world act).2 ≠ .drvPublished bid count)
    (hnotComp : ∀ bid written usedAt,
      (stepPackedCoupled pol ram s.world act).2 ≠ .devStep (.completed bid written usedAt))
    (hdesc : (stepPackedCoupled pol ram s.world act).1.ring.descRing = s.world.ring.descRing) :
    step pol ram s act = some { s with world := (stepPackedCoupled pol ram s.world act).1 } := by
  cases hact : act with
  | resetAll => exact absurd hact hnotReset
  | drvConsumeUsed => exact absurd hact hnotConsume
  | drvPublishDirect _ _ _ | drvPublishIndirect _ _ _ _ | drvCheckAndKick _
  | drvSetEventSuppression _ _ | devPopAvail | devCompleteHead _ | devCompleteById _ _
  | devCheckUsedNotify | devUpdateDeviceEvent _ _ =>
    rw [hact] at hnotPub hnotComp hdesc
    unfold step
    dsimp only
    cases h : stepPackedCoupled pol ram s.world _ with
    | mk target out =>
      rw [h] at hnotPub hnotComp hdesc
      have hbeq : (s.world.ring.descRing == target.ring.descRing) = true :=
        beq_iff_eq.mpr hdesc.symm
      cases out with
      | drvPublished b c => exact absurd rfl (hnotPub b c)
      | devStep o =>
        cases o with
        | completed b wr u => exact absurd rfl (hnotComp b wr u)
        | _ => simp [guard, hbeq]
      | _ => simp [guard, hbeq]

private theorem coupled_of_ring_meta_change {pol : QueuePolicy} {ram : RamLayout}
    {s : State} {target : PackedCoupledWorld}
    (h : Coupled pol ram s)
    (hinv' : Strong.PackedCoupledInv pol ram target)
    (hcfg : target.dev.cfg = s.world.dev.cfg)
    (hdesc : target.ring.descRing = s.world.ring.descRing)
    (hind : target.ring.indTables = s.world.ring.indTables)
    (hact : target.drv.activeReqs = s.world.drv.activeReqs)
    (hinF : target.dev.inFlight = s.world.dev.inFlight)
    (hc : target.consumedSlots = s.world.consumedSlots)
    (hu : target.completedSlots = s.world.completedSlots)
    (ha : target.poppedSlots = s.world.poppedSlots)
    (hp : target.publishedSlots = s.world.publishedSlots) :
    Coupled pol ram { s with world := target } := by
  have ⟨hsz, _⟩ := Strong.packedWF_size_bounds h.1.wf
  rcases h with ⟨_, wit, hph, hfifo⟩
  refine coupled_of_expected hinv'
    (cs := wit.completedEntries) (inF := wit.inFlightPairs) (unp := wit.unpopped)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · dsimp only; rw [hcfg, hdesc, hc]; exact wit.completed_ok
  · dsimp only; rw [hu, hc]; exact wit.comp_span
  · intro c hc'; dsimp only; rw [hact]; exact witness_mem_completed wit hc'
  · dsimp only; rw [hinF]; exact wit.inflight_eq
  · intro p hp'; exact (wit.inflight_match p hp').1
  · intro p hp'; dsimp only; rw [hact]; exact witness_mem_inFlight wit hp'
  · dsimp only
    rw [hcfg, ha]
    apply Strong.PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok (fun _ hp' => hp')
    · intro _ _ _; rw [hdesc]
    · intro _ _ _; rw [hind]
  · dsimp only; rw [hp, ha]; exact wit.unpopped_span
  · intro e he; dsimp only; rw [hact]; exact witness_mem_unpopped wit he
  · exact hph.transfer (congrArg VqConfig.size hcfg) hc hu hp rfl
  · intro hio; dsimp only at hio ⊢; rw [hcfg] at hio; rw [hact]; exact hfifo hio

@[oasis_helper]
theorem step_drvCheckAndKick_simulates {pol : QueuePolicy} {ram : RamLayout}
    {s : State} (forceSpurious : Bool) (h : Coupled pol ram s) :
    ∃ t, step pol ram s (.drvCheckAndKick forceSpurious) = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world (.drvCheckAndKick forceSpurious)).1 := by
  have hpres := Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    (.drvCheckAndKick forceSpurious) h.1
  have hinv' := hpres.1
  have hnot_kf := hpres.2.2.2.1
  have hstep : step pol ram s (.drvCheckAndKick forceSpurious) =
      some { s with world := (stepPackedCoupled pol ram s.world (.drvCheckAndKick forceSpurious)).1 } := by
    apply step_of_no_desc_change (by simp) (by simp)
    · intro _ _ hc; simp [stepPackedCoupled] at hc; split at hc <;> cases hc
    · intro _ _ _ hc; simp [stepPackedCoupled] at hc; split at hc <;> cases hc
    · simp [stepPackedCoupled]; split <;> simp [stepPackedDevice]
  refine ⟨_, hstep, ?_, rfl⟩
  have hsub : (stepPackedCoupled pol ram s.world (.drvCheckAndKick forceSpurious)).1 =
      { s.world with drv := { s.world.drv with
          lastNotifiedAvail := s.world.drv.availCursor
          publishedSlotsSinceNotify := 0 } } := by
    dsimp only [stepPackedCoupled, packedDrvCheckAvailNotify] at hnot_kf ⊢
    by_cases hsend : (packedDrvStatefulShouldNotify s.world.drv s.world.ring.deviceEventMode
        s.world.ring.deviceEventOff || forceSpurious) = true
    · simp only [hsend, ↓reduceIte, stepPackedDevice, stepPackedQueue, h.1.no_fault.1,
        Bool.and_false, Bool.false_eq_true] at hnot_kf ⊢
      by_cases h1 : pol.checkAvailIdxBounds = true ∧ s.world.dev.cfg.size ≤ s.world.drv.availCursor.index
      · exfalso
        have ⟨hsz, _⟩ := Strong.packedWF_size_bounds h.1.wf
        rw [h.1.drv_avail_eq, Strong.packedPos_index hsz] at h1
        have := Nat.mod_lt s.world.publishedSlots hsz
        omega
      · simp [h1] at hnot_kf ⊢
        by_cases h2 : pol.checkPackedNotifyPayload = true ∧
            packedKickPayloadReachable s.world.dev.cfg.size s.world.dev.usedCursor
              s.world.drv.availCursor.index s.world.drv.availCursor.wrapCounter = false
        · exfalso
          have h1' : (pol.checkAvailIdxBounds && decide (s.world.drv.availCursor.index ≥ s.world.dev.cfg.size)) = false := by
            cases hb : pol.checkAvailIdxBounds
            · rfl
            · simp only [hb, true_and] at h1
              simp [Nat.lt_of_not_ge h1]
          have hbad := hpres.2.2.2.1 s.world.drv.availCursor.index s.world.drv.availCursor.wrapCounter
            (.invalidNotificationWrap s.world.drv.availCursor.index
              s.world.drv.availCursor.wrapCounter s.world.dev.usedCursor)
          have hkick : (stepPackedDevice pol ram s.world.ring s.world.dev
              (.kick s.world.drv.availCursor.index s.world.drv.availCursor.wrapCounter)).2.2 =
              .faultTriggered (.invalidNotificationWrap s.world.drv.availCursor.index
                s.world.drv.availCursor.wrapCounter s.world.dev.usedCursor) := by
            simp [stepPackedDevice, stepPackedQueue, h.1.no_fault.1, h1', h2]
          exact hbad (by
            cases hd : stepPackedDevice pol ram s.world.ring s.world.dev
                (.kick s.world.drv.availCursor.index s.world.drv.availCursor.wrapCounter) with
            | mk r rest =>
              cases rest with
              | mk dv out =>
                rw [hd] at hkick
                dsimp only at hkick
                rw [hkick]
                cases hb : (packedDrvStatefulShouldNotify s.world.drv
                    s.world.ring.deviceEventMode s.world.ring.deviceEventOff || forceSpurious)
                · simp_all
                · simp_all; rfl)
        · simp [h2]
    · simp [hsend]
  have hinv_sub : Strong.PackedCoupledInv pol ram
      { s.world with drv := { s.world.drv with
          lastNotifiedAvail := s.world.drv.availCursor
          publishedSlotsSinceNotify := 0 } } := by
    rw [← hsub]; exact hinv'
  rw [hsub]
  exact coupled_of_ring_meta_change h hinv_sub rfl rfl rfl rfl rfl rfl rfl rfl rfl

@[oasis_helper]
theorem step_drvSetEventSuppression_simulates {pol : QueuePolicy} {ram : RamLayout}
    {s : State} (mode : RingEventMode) (eventOff : PackedIndex) (h : Coupled pol ram s) :
    ∃ t, step pol ram s (.drvSetEventSuppression mode eventOff) = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world (.drvSetEventSuppression mode eventOff)).1 := by
  have hinv' := (Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    (.drvSetEventSuppression mode eventOff) h.1).1
  have hres_eq : ∀ r', packedDrvSetEventSuppression s.world.ring s.world.drv mode eventOff = some r' →
      r'.descRing = s.world.ring.descRing ∧ r'.indTables = s.world.ring.indTables := by
    intro r' hr
    unfold packedDrvSetEventSuppression at hr
    split at hr
    · cases hr
    · injection hr with hr; subst hr; exact ⟨rfl, rfl⟩
  have hstep : step pol ram s (.drvSetEventSuppression mode eventOff) =
      some { s with world := (stepPackedCoupled pol ram s.world (.drvSetEventSuppression mode eventOff)).1 } := by
    apply step_of_no_desc_change (by simp) (by simp)
    · intro _ _ hc; simp [stepPackedCoupled] at hc; split at hc <;> cases hc
    · intro _ _ _ hc; simp [stepPackedCoupled] at hc; split at hc <;> cases hc
    · dsimp only [stepPackedCoupled]
      cases hr : packedDrvSetEventSuppression s.world.ring s.world.drv mode eventOff with
      | none => rfl
      | some r' => exact (hres_eq r' hr).1
  refine ⟨_, hstep, ?_, rfl⟩
  cases hr : packedDrvSetEventSuppression s.world.ring s.world.drv mode eventOff with
  | none =>
    simp [stepPackedCoupled, hr]
    exact h
  | some r' =>
    have ⟨hd, hi⟩ := hres_eq r' hr
    have hinv_r : Strong.PackedCoupledInv pol ram { s.world with ring := r' } := by
      simpa [stepPackedCoupled, hr] using hinv'
    have hsub : (stepPackedCoupled pol ram s.world (.drvSetEventSuppression mode eventOff)).1 =
        { s.world with ring := r' } := by
      simp [stepPackedCoupled, hr]
    rw [hsub]
    exact coupled_of_ring_meta_change h hinv_r rfl hd hi rfl rfl rfl rfl rfl rfl

@[oasis_helper]
theorem step_devCheckUsedNotify_simulates {pol : QueuePolicy} {ram : RamLayout}
    {s : State} (h : Coupled pol ram s) :
    ∃ t, step pol ram s .devCheckUsedNotify = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world .devCheckUsedNotify).1 := by
  have hinv' := (Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    .devCheckUsedNotify h.1).1
  have hstep_q : stepPackedQueue pol ram s.world.dev
      (.checkUsedNotify s.world.ring.driverEventMode s.world.ring.driverEventOff) =
      ({ s.world.dev with lastCheckedUsed := s.world.dev.usedCursor, completedSinceCheck := 0 },
       .notified (packedStatefulShouldNotify s.world.dev s.world.ring.driverEventMode
         s.world.ring.driverEventOff)) := by
    unfold stepPackedQueue
    have hnr : (PackedQueueAction.checkUsedNotify s.world.ring.driverEventMode
        s.world.ring.driverEventOff != .resetQueue && s.world.dev.needsReset) = false := by
      simp [h.1.no_fault.1]
    rw [ite_eq_right (by simp [hnr])]
    dsimp only
    rw [h.1.drv_event_ok]
    simp
  have heq : stepPackedCoupled pol ram s.world .devCheckUsedNotify =
      ({ s.world with dev := { s.world.dev with
          lastCheckedUsed := s.world.dev.usedCursor
          completedSinceCheck := 0 } },
       .devStep (.notified (packedStatefulShouldNotify s.world.dev
          s.world.ring.driverEventMode s.world.ring.driverEventOff))) := by
    simp [stepPackedCoupled, stepPackedDevice, hstep_q]
  have hstep : step pol ram s .devCheckUsedNotify =
      some { s with world := (stepPackedCoupled pol ram s.world .devCheckUsedNotify).1 } := by
    apply step_of_no_desc_change (by simp) (by simp)
    · intro _ _ hc; simp [heq] at hc
    · intro _ _ _ hc; simp [heq] at hc
    · simp [heq]
  refine ⟨_, hstep, ?_, rfl⟩
  have hsub : (stepPackedCoupled pol ram s.world .devCheckUsedNotify).1 =
      { s.world with dev := { s.world.dev with
          lastCheckedUsed := s.world.dev.usedCursor
          completedSinceCheck := 0 } } :=
    congrArg Prod.fst heq
  have hinv_sub : Strong.PackedCoupledInv pol ram
      { s.world with dev := { s.world.dev with
          lastCheckedUsed := s.world.dev.usedCursor
          completedSinceCheck := 0 } } := by
    rw [← hsub]; exact hinv'
  rw [hsub]
  exact coupled_of_ring_meta_change h hinv_sub rfl rfl rfl rfl rfl rfl rfl rfl rfl

@[oasis_helper]
theorem step_devUpdateDeviceEvent_simulates {pol : QueuePolicy} {ram : RamLayout}
    {s : State} (mode : RingEventMode) (eventOff : PackedIndex) (h : Coupled pol ram s) :
    ∃ t, step pol ram s (.devUpdateDeviceEvent mode eventOff) = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world (.devUpdateDeviceEvent mode eventOff)).1 := by
  have hinv' := (Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    (.devUpdateDeviceEvent mode eventOff) h.1).1
  have hdev_eq : stepPackedDevice pol ram s.world.ring s.world.dev (.updateDeviceEvent mode eventOff) =
      if !packedDevCheckEventParamsOk s.world.dev.cfg.features s.world.dev.cfg.size mode eventOff then
        (s.world.ring, s.world.dev, .spuriousKick)
      else
        ({ s.world.ring with deviceEventMode := mode, deviceEventOff := eventOff },
         s.world.dev, .spuriousKick) := by
    simp [stepPackedDevice, h.1.no_fault.1]
  have hstep : step pol ram s (.devUpdateDeviceEvent mode eventOff) =
      some { s with world := (stepPackedCoupled pol ram s.world (.devUpdateDeviceEvent mode eventOff)).1 } := by
    apply step_of_no_desc_change (by simp) (by simp)
    · intro _ _ hc; simp [stepPackedCoupled, hdev_eq] at hc
    · intro _ _ _ hc; simp [stepPackedCoupled, hdev_eq] at hc; split at hc <;> cases hc
    · dsimp only [stepPackedCoupled]; rw [hdev_eq]; split <;> rfl
  refine ⟨_, hstep, ?_, rfl⟩
  have hsub : (stepPackedCoupled pol ram s.world (.devUpdateDeviceEvent mode eventOff)).1 =
      if !packedDevCheckEventParamsOk s.world.dev.cfg.features s.world.dev.cfg.size mode eventOff then
        s.world
      else
        { s.world with ring := { s.world.ring with
            deviceEventMode := mode, deviceEventOff := eventOff } } := by
    dsimp only [stepPackedCoupled]
    rw [hdev_eq]
    split <;> rfl
  have hinv_sub : Strong.PackedCoupledInv pol ram
      (if !packedDevCheckEventParamsOk s.world.dev.cfg.features s.world.dev.cfg.size mode eventOff then
        s.world
      else
        { s.world with ring := { s.world.ring with
            deviceEventMode := mode, deviceEventOff := eventOff } }) := by
    rw [← hsub]; exact hinv'
  rw [hsub]
  by_cases hbad : (!packedDevCheckEventParamsOk s.world.dev.cfg.features s.world.dev.cfg.size mode eventOff) = true
  · rw [ite_eq_left hbad]; exact h
  · rw [ite_eq_right hbad] at hinv_sub ⊢
    exact coupled_of_ring_meta_change h hinv_sub rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-! ## 3. Device Pop (`devPopAvail`) Simulation -/

@[oasis_helper]
theorem step_devPopAvail_simulates {pol : QueuePolicy} {ram : RamLayout}
    {s : State} (h : Coupled pol ram s) :
    ∃ t, step pol ram s .devPopAvail = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world .devPopAvail).1 := by
  have hpres := Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    .devPopAvail h.1
  have hinv' := hpres.1
  have hnot_fault := hpres.2.1
  have ⟨hsz, _⟩ := Strong.packedWF_size_bounds h.1.wf
  rcases h with ⟨hinv, wit, hph, hfifo⟩
  have hnr : (PackedQueueAction.popAvail (indexedDescs s.world.ring.descRing)
      (lookupIndTable s.world.ring.indTables s.world.dev.availCursor.index) != .resetQueue &&
      s.world.dev.needsReset) = false := by
    simp [hinv.no_fault.1]
  have hstep : step pol ram s .devPopAvail =
      some { s with world := (stepPackedCoupled pol ram s.world .devPopAvail).1 } := by
    apply step_of_no_desc_change (by simp) (by simp)
    · intro _ _ hc; simp [stepPackedCoupled] at hc
    · intro _ _ _ hc
      dsimp only [stepPackedCoupled, stepPackedDevice] at hc
      unfold stepPackedQueue at hc
      rw [ite_eq_right (by simp [hnr])] at hc
      dsimp only at hc
      cases hs : packedChainSpecWithIndirect pol.chainPolicy s.world.dev.cfg ram
          (oracleOfPackedList (indexedDescs s.world.ring.descRing))
          (oracleOfPackedList (lookupIndTable s.world.ring.indTables s.world.dev.availCursor.index))
          s.world.dev.availCursor with
      | error _ => simp [hs] at hc
      | ok opt =>
        cases opt with
        | none => simp [hs] at hc
        | some vc =>
          rw [hs] at hc
          dsimp only at hc
          repeat (first
            | (split at hc <;> try cases hc)
            | cases hc)
    · simp [stepPackedCoupled, stepPackedDevice]
  refine ⟨_, hstep, ?_, rfl⟩
  by_cases hap : s.world.poppedSlots = s.world.publishedSlots
  · obtain ⟨d, hd_get, hd_ab⟩ := hinv.availBit_at_published
    have hspec_none : packedChainSpecWithIndirect pol.chainPolicy s.world.dev.cfg ram
        (oracleOfPackedList (indexedDescs s.world.ring.descRing))
        (oracleOfPackedList (lookupIndTable s.world.ring.indTables s.world.dev.availCursor.index))
        s.world.dev.availCursor = .ok none := by
      unfold packedChainSpecWithIndirect
      have hsz0 : (s.world.dev.cfg.size == 0) = false := by simp; omega
      have hav_lt : ¬ (s.world.dev.availCursor.index ≥ s.world.dev.cfg.size) := by
        rw [hinv.dev_avail_eq, Strong.packedPos_index hsz]; exact Nat.not_le_of_gt (Nat.mod_lt _ hsz)
      rw [ite_eq_right (by simp [hsz0]), ite_eq_right hav_lt,
          Strong.oracleOfPackedList_indexedDescs, hinv.dev_avail_eq, hap,
          Strong.packedPos_index hsz, hd_get]
      dsimp only
      have hnot_av : (!d.isAvailable (Strong.packedPos s.world.dev.cfg.size s.world.publishedSlots).wrapCounter) = true := by
        unfold PackedDesc.isAvailable
        rw [hd_ab]
        cases (Strong.packedPos s.world.dev.cfg.size s.world.publishedSlots).wrapCounter <;> simp
      rw [ite_eq_left hnot_av]
    have hsame : (stepPackedCoupled pol ram s.world .devPopAvail).1 = s.world := by
      dsimp only [stepPackedCoupled, stepPackedDevice]
      unfold stepPackedQueue
      rw [ite_eq_right (by simp [hnr])]
      dsimp only
      rw [hspec_none]
      simp
    rw [hsame]
    exact ⟨hinv, wit, hph, hfifo⟩
  · have ha_lt_p : s.world.poppedSlots < s.world.publishedSlots := by have := hinv.a_le_p; omega
    cases hunp : wit.unpopped with
    | nil =>
      have hsp := wit.unpopped_span
      rw [hunp] at hsp; unfold Strong.packedUnpoppedSpan at hsp; simp at hsp; omega
    | cons e0 restU =>
      have hunp_ok := wit.unpopped_ok
      rw [hunp] at hunp_ok
      rcases hunp_ok with ⟨he0_pos, _, he0_tbl, he0_ind, he0_spec,
        he0_bid, he0_na, _, _, _, _, _, _, he0_self_d, hrest_unp⟩
      have hspan_u : Strong.packedUnpoppedSpan (e0 :: restU) =
          e0.req.slotCount + Strong.packedUnpoppedSpan restU := by
        unfold Strong.packedUnpoppedSpan; simp
      have hsc_le_pa : e0.req.slotCount ≤ s.world.publishedSlots - s.world.poppedSlots := by
        have hsp := wit.unpopped_span
        rw [hunp, hspan_u] at hsp; omega
      have hspec_tbl : packedChainSpecWithIndirect pol.chainPolicy s.world.dev.cfg ram
          (oracleOfPackedList (indexedDescs s.world.ring.descRing))
          (oracleOfPackedList (lookupIndTable s.world.ring.indTables s.world.dev.availCursor.index))
          s.world.dev.availCursor = .ok (some e0.vc) := by
        rw [hinv.dev_avail_eq, Strong.packedPos_index hsz, he0_ind]
        apply Strong.packedChainSpecWithIndirect_mono_ok_some _ _ _ _ _ _ _ _ _ he0_spec
        intro _ idx d hrd
        rw [Strong.oracleOfPackedList_indexedDescs]
        exact he0_tbl (idx, d) (Strong.oracleOfPackedList_mem hrd)
      have hdist_eq : packedRingDistance s.world.dev.cfg.size s.world.dev.availCursor e0.vc.nextAvail =
          e0.req.slotCount := by
        rw [hinv.dev_avail_eq, he0_na, ← Strong.packedPos_advance]
        exact Strong.packedRingDistance_advance_eq (Strong.packedPos_wf hsz s.world.poppedSlots)
          (by have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega)
      let ireq0 : PackedInFlightReq := {
        wireId := e0.vc.wireId
        headSlot := s.world.dev.availCursor.index
        slotCount := e0.req.slotCount
        readable := e0.vc.readable
        writable := e0.vc.writable
        writableCap := (e0.vc.writable.map GuestRange.len).sum
      }
      have hpop_eq : (stepPackedCoupled pol ram s.world .devPopAvail).1 =
          { s.world with
            dev := { s.world.dev with
              availCursor := e0.vc.nextAvail
              inFlight := s.world.dev.inFlight ++ [ireq0]
              deviceOwnedSlots := s.world.dev.deviceOwnedSlots ++
                packedChainSlots s.world.dev.cfg.size s.world.dev.availCursor.index e0.req.slotCount }
            poppedSlots := s.world.poppedSlots + e0.req.slotCount } := by
        dsimp only [stepPackedCoupled, stepPackedDevice] at hnot_fault ⊢
        let rd := indexedDescs s.world.ring.descRing
        let ind := lookupIndTable s.world.ring.indTables s.world.dev.availCursor.index
        have hq : ∀ r, (stepPackedQueue pol ram s.world.dev (.popAvail rd ind)).2 ≠ .faultTriggered r := by
          intro r hc
          apply hnot_fault r
          change (PackedCoupledOutcome.devStep (stepPackedQueue pol ram s.world.dev (.popAvail rd ind)).2) = _
          rw [hc]
        change ({ s.world with
            dev := (stepPackedQueue pol ram s.world.dev (.popAvail rd ind)).1
            poppedSlots := s.world.poppedSlots +
              match (stepPackedQueue pol ram s.world.dev (.popAvail rd ind)).2 with
              | .popped req => req.slotCount
              | _ => 0 }) = _
        have hq_eq : stepPackedQueue pol ram s.world.dev (.popAvail rd ind) =
            ({ s.world.dev with
                availCursor := e0.vc.nextAvail
                inFlight := s.world.dev.inFlight ++ [ireq0]
                deviceOwnedSlots := s.world.dev.deviceOwnedSlots ++
                  packedChainSlots s.world.dev.cfg.size s.world.dev.availCursor.index e0.req.slotCount },
              .popped ireq0) := by
          have hspec_tbl' : packedChainSpecWithIndirect pol.chainPolicy s.world.dev.cfg ram
              (oracleOfPackedList rd) (oracleOfPackedList ind) s.world.dev.availCursor =
              .ok (some e0.vc) := hspec_tbl
          unfold stepPackedQueue at hq ⊢
          rw [ite_eq_right (by simp [rd, ind, hnr])] at hq ⊢
          simp only [hspec_tbl'] at hq ⊢
          rw [hdist_eq] at hq ⊢
          split at hq
          · exact absurd rfl (hq _)
          · rename_i h1
            simp only [h1, Bool.false_eq_true, ↓reduceIte] at hq ⊢
            split at hq
            · exact absurd rfl (hq _)
            · rename_i h2
              simp only [h2, Bool.false_eq_true, ↓reduceIte] at hq ⊢
              split at hq
              · exact absurd rfl (hq _)
              · rename_i h3
                simp only [h3, Bool.false_eq_true, ↓reduceIte] at hq ⊢
                split at hq
                · exact absurd rfl (hq _)
                · rename_i hown
                  by_cases h4 : (pol.forbidBufferRingAliasing &&
                      (!packedChainRingDisjoint s.world.dev.cfg e0.vc ||
                       !packedIndirectTableRingDisjoint s.world.dev.cfg e0.vc.indirectTableRange)) = true
                  · rw [ite_eq_left h4] at hq
                    exact absurd rfl (hq _)
                  · rw [ite_eq_right h4] at hq ⊢
                    by_cases h5 : (pol.forbidBufferSelfAliasing &&
                        (!chainWritableNoSelfAlias e0.vc.readable e0.vc.writable ||
                         !indirectTableWritableDisjoint e0.vc.writable e0.vc.indirectTableRange ||
                         !packedCrossReqNoAlias s.world.dev.inFlight e0.vc)) = true
                    · rw [ite_eq_left h5] at hq
                      exact absurd rfl (hq _)
                    · rw [ite_eq_right h5]
        rw [hq_eq]
      rw [hpop_eq]
      apply coupled_of_expected (by rw [← hpop_eq]; exact hinv')
        (cs := wit.completedEntries)
        (inF := wit.inFlightPairs ++ [(e0.req, ireq0)])
        (unp := restU)
      · exact wit.completed_ok
      · exact wit.comp_span
      · intro c hc; exact witness_mem_completed wit hc
      · dsimp only; rw [List.map_append, List.map_singleton, wit.inflight_eq]
      · intro p hp
        rcases List.mem_append.mp hp with hp_old | hp_new
        · exact (wit.inflight_match p hp_old).1
        · simp only [List.mem_singleton] at hp_new; subst hp_new
          exact he0_bid.symm
      · intro p hp
        rcases List.mem_append.mp hp with hp_old | hp_new
        · exact witness_mem_inFlight wit hp_old
        · simp only [List.mem_singleton] at hp_new; subst hp_new
          exact witness_mem_unpopped wit (by rw [hunp]; simp)
      · dsimp only
        have hrest_step : ∀ {us : List Strong.PackedUnpoppedEntry} {cur : Nat},
            Strong.PackedUnpoppedListOk pol ram s.world.dev.cfg wit.inFlightPairs s.world.ring cur us →
            (pol.forbidBufferSelfAliasing = true →
              ∀ e ∈ us, Strong.packedPairNoAlias e0.req e.vc) →
            Strong.PackedUnpoppedListOk pol ram s.world.dev.cfg
              (wit.inFlightPairs ++ [(e0.req, ireq0)]) s.world.ring cur us := by
          intro us cur hok hcross
          induction us generalizing cur with
          | nil => trivial
          | cons e rs ih =>
            rcases hok with ⟨hsc, hslots, htbl, hind0, hspec, hbid, hna, hrd, hwr, hcap,
              hireg, hlim, hring_d, hself_d, hrs⟩
            refine ⟨hsc, hslots, htbl, hind0, hspec, hbid, hna, hrd, hwr, hcap,
              hireg, hlim, hring_d, ?_, ih hrs (fun hsp e' he' =>
                hcross hsp e' (List.mem_cons_of_mem _ he'))⟩
            intro hsp
            obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hself_d hsp
            refine ⟨hs1, hs2, hs3, ?_, hs5⟩
            intro p hp
            rcases List.mem_append.mp hp with hp_old | hp_new
            · exact hs4 p hp_old
            · simp only [List.mem_singleton] at hp_new; subst hp_new
              exact hcross hsp e List.mem_cons_self
        exact hrest_step hrest_unp (fun hsp => (he0_self_d hsp).2.2.2.2)
      · dsimp only
        have hsp := wit.unpopped_span
        rw [hunp, hspan_u] at hsp
        omega
      · intro e he
        exact witness_mem_unpopped wit (by rw [hunp]; exact List.mem_cons_of_mem _ he)
      · exact hph.transfer rfl rfl rfl rfl rfl
      · intro hio
        dsimp only at hio ⊢
        have hf := hfifo hio
        rw [hunp] at hf
        simpa [List.append_assoc] using hf

/-! ## 4. Driver Consumption (`drvConsumeUsed`) & Exact Observation Matching -/

private theorem poll_eq_of_pending {pol : QueuePolicy} {ram : RamLayout}
    {s : State} {wit : Strong.PackedCoupledWitness pol ram s.world}
    {c0 : Strong.PackedCompletedEntry} {restC : List Strong.PackedCompletedEntry}
    (h : Coupled pol ram s)
    (hcs : wit.completedEntries = c0 :: restC)
    (hfifo : s.world.dev.cfg.features.inOrder = true →
      s.world.drv.activeReqs =
        wit.completedEntries.map (·.req) ++
        wit.inFlightPairs.map Prod.fst ++
        wit.unpopped.map (·.req)) :
    let drv' : PackedDriverState := {
      s.world.drv with
      usedCursor := s.world.drv.usedCursor.advance s.world.drv.cfg.size c0.req.slotCount
      usedSlotsInRing := s.world.drv.usedSlotsInRing - c0.req.slotCount
      activeReqs := s.world.drv.activeReqs.erase c0.req
    }
    packedDrvConsumeUsed s.world.ring s.world.drv =
      some (drv', c0.req.bufferId, c0.writtenBytes, c0.req) ∧
    poll s.world = some (drv', c0.req.slotCount) := by
  have hinv := h.1
  have ⟨hsz, _⟩ := Strong.packedWF_size_bounds hinv.wf
  have hcomp := wit.completed_ok
  rw [hcs] at hcomp
  rcases hcomp with ⟨_, _, hc0_ring, _⟩
  have hc0_act : c0.req ∈ s.world.drv.activeReqs := witness_mem_completed wit (by rw [hcs]; simp)
  have hfind := Strong.find?_key_eq_some_of_mem (·.bufferId) wit.active_nodup hc0_act
  have hv := wit.reqs_valid c0.req hc0_act
  have ⟨_, _, _, hcons_desc⟩ := Strong.packedEncodeUsedFlags_bits_and_write
    c0.req.bufferId c0.writtenBytes
    (Strong.packedPos s.world.dev.cfg.size s.world.consumedSlots).wrapCounter
    hv.2.1 (by have := hv.2.2; omega)
  have hsz0 : (s.world.drv.cfg.size == 0) = false := by rw [hinv.cfg_eq]; simp; omega
  have hcons : packedDrvConsumeUsed s.world.ring s.world.drv =
      some ({ s.world.drv with
              usedCursor := s.world.drv.usedCursor.advance s.world.drv.cfg.size c0.req.slotCount
              usedSlotsInRing := s.world.drv.usedSlotsInRing - c0.req.slotCount
              activeReqs := s.world.drv.activeReqs.erase c0.req },
            c0.req.bufferId, c0.writtenBytes, c0.req) := by
    unfold packedDrvConsumeUsed
    rw [ite_eq_right (by simp [hsz0]), hinv.drv_used_eq, Strong.packedPos_index hsz, hc0_ring]
    dsimp only
    rw [hcons_desc]
    dsimp only
    rw [hfind]
  refine ⟨hcons, ?_⟩
  unfold poll
  cases hio : s.world.drv.cfg.features.inOrder
  · simp [hcons]
  · simp only [↓reduceIte]
    have hio_dev : s.world.dev.cfg.features.inOrder = true := by rwa [← hinv.cfg_eq]
    have hact_eq := hfifo hio_dev
    rw [hcs] at hact_eq
    simp only [List.map_cons, List.cons_append] at hact_eq
    have hspan_c := wit.comp_span
    rw [hcs] at hspan_c
    unfold Strong.packedCompletedSpan at hspan_c
    simp only [List.map_cons, List.sum_cons] at hspan_c
    have hslots_le : c0.req.slotCount ≤ s.world.drv.usedSlotsInRing := by
      rw [hinv.drv_slots_eq]
      have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
    have hcons_io : packedDrvConsumeUsedInOrder s.world.ring s.world.drv =
        some ({ s.world.drv with
                usedCursor := s.world.drv.usedCursor.advance s.world.drv.cfg.size c0.req.slotCount
                usedSlotsInRing := s.world.drv.usedSlotsInRing - c0.req.slotCount
                activeReqs := s.world.drv.activeReqs.erase c0.req },
              c0.req.bufferId, c0.writtenBytes, [c0.req]) := by
      unfold packedDrvConsumeUsedInOrder
      rw [ite_eq_right (by simp [hio, hsz0]), hinv.drv_used_eq,
          Strong.packedPos_index hsz, hc0_ring]
      dsimp only
      rw [hcons_desc]
      dsimp only
      rw [hact_eq]
      simp [List.findIdx?, List.findIdx?.go, List.erase_cons_head, Nat.not_lt_of_ge hslots_le]
    simp [hcons_io]

/-- Observation succeeds precisely when a completed entry awaits consumption; when `C < U`,
    `step .drvConsumeUsed` executes `observe s` without taking the `.getD s` fallback. -/
@[oasis_helper]
theorem observe_matches_pending {pol : QueuePolicy} {ram : RamLayout}
    {s : State} (h : Coupled pol ram s) :
    (s.world.consumedSlots = s.world.completedSlots →
      observe s = none ∧ (stepPackedCoupled pol ram s.world .drvConsumeUsed).1 = s.world) ∧
    (s.world.consumedSlots < s.world.completedSlots →
      ∃ t, observe s = some t ∧
        Coupled pol ram t ∧
        t.world = (stepPackedCoupled pol ram s.world .drvConsumeUsed).1) := by
  have hinv := h.1
  have ⟨hsz, _⟩ := Strong.packedWF_size_bounds hinv.wf
  have hinv_step := (Strong.stepPackedCoupled_preserves_inv_and_never_faults pol ram s.world
    .drvConsumeUsed hinv).1
  rcases h with ⟨_, wit, hph, hfifo⟩
  constructor
  · intro heq
    have hnot_used : s.phases[s.world.drv.usedCursor.index]? ≠ some .used := by
      rw [hinv.drv_used_eq, Strong.packedPos_index hsz]
      by_cases hup : s.world.completedSlots < s.world.publishedSlots
      · have hav := hph.available s.world.completedSlots (Nat.le_refl _) hup
        rw [← heq] at hav
        rw [hav]; simp
      · have hcp : s.world.consumedSlots = s.world.publishedSlots := by
          have := hinv.u_le_a; have := hinv.a_le_p; omega
        have hfr := hph.free (s.world.consumedSlots % s.world.dev.cfg.size)
          (Nat.mod_lt _ hsz) (by intro q hlo hhi; omega)
        rw [hfr]; simp
    have hobs_none : observe s = none := by
      unfold observe
      dsimp only [bind, Option.bind, guard]
      cases hp : s.phases[s.world.drv.usedCursor.index]? with
      | none => rfl
      | some ph =>
        by_cases hph_u : (ph == .used) = true
        · exfalso; exact hnot_used (by rw [hp, beq_iff_eq.mp hph_u])
        · simp [hph_u, failure]
    have hcons_none : packedDrvConsumeUsed s.world.ring s.world.drv = none := by
      cases hres : packedDrvConsumeUsed s.world.ring s.world.drv with
      | none => rfl
      | some _ =>
        have hsome : (packedDrvConsumeUsed s.world.ring s.world.drv).isSome = true := by simp [hres]
        have := (Strong.packedCoupled_consumeUsed_isSome_iff hinv).mp hsome
        omega
    exact ⟨hobs_none, by dsimp only [stepPackedCoupled]; rw [hcons_none]⟩
  · intro hlt
    cases hcs : wit.completedEntries with
    | nil =>
      have hsp := wit.comp_span
      rw [hcs] at hsp; unfold Strong.packedCompletedSpan at hsp; simp at hsp; omega
    | cons c0 restC =>
      have hc0_act : c0.req ∈ s.world.drv.activeReqs :=
        witness_mem_completed wit (by rw [hcs]; simp)
      have hc0_pos : 0 < c0.req.slotCount := (wit.reqs_valid c0.req hc0_act).1
      have hspan_c := wit.comp_span
      rw [hcs] at hspan_c
      unfold Strong.packedCompletedSpan at hspan_c
      simp only [List.map_cons, List.sum_cons] at hspan_c
      have hsc_le_sz : c0.req.slotCount ≤ s.world.dev.cfg.size := by
        have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap; omega
      have hcomp_ph := hph.completed
      rw [hcs] at hcomp_ph
      rcases hcomp_ph with ⟨hhead_ph, hskip_ph, hrest_ph⟩
      have ⟨hcons, hpoll⟩ := poll_eq_of_pending ⟨hinv, wit, hph, hfifo⟩ hcs hfifo
      let slots := packedChainSlots s.world.drv.cfg.size s.world.drv.usedCursor.index c0.req.slotCount
      have hslots_eq : slots = packedChainSlots s.world.dev.cfg.size
          (s.world.consumedSlots % s.world.dev.cfg.size) c0.req.slotCount := by
        dsimp only [slots]
        rw [hinv.cfg_eq, hinv.drv_used_eq, Strong.packedPos_index hsz]
      have hdrop_skip : (slots.drop 1 |>.all fun i => s.phases[i]? == some .skipped) = true := by
        rw [List.all_eq_true]
        intro i hi
        have hne : (s.world.dev.cfg.size == 0) = false := by simp; omega
        rw [hslots_eq] at hi
        unfold packedChainSlots at hi
        simp only [hne, Bool.false_eq_true, ↓reduceIte, ← List.map_drop, List.mem_map] at hi
        rcases hi with ⟨j, hj, rfl⟩
        have hj_mem : j ∈ List.range c0.req.slotCount := List.mem_of_mem_drop hj
        have hj_pos : 1 ≤ j := by
          rw [List.range_eq_range', List.drop_range'] at hj
          simp at hj; omega
        have hj_ub : j < c0.req.slotCount := List.mem_range.mp hj_mem
        rw [Nat.mod_add_mod, hskip_ph j hj_pos hj_ub]
        rfl
      let drv' : PackedDriverState := {
        s.world.drv with
        usedCursor := s.world.drv.usedCursor.advance s.world.drv.cfg.size c0.req.slotCount
        usedSlotsInRing := s.world.drv.usedSlotsInRing - c0.req.slotCount
        activeReqs := s.world.drv.activeReqs.erase c0.req
      }
      let target : PackedCoupledWorld :=
        { s.world with drv := drv', consumedSlots := s.world.consumedSlots + c0.req.slotCount }
      let t : State := {
        world := target
        phases := slots.foldl (fun ps i => ps.set i .driver) s.phases
      }
      have hobs : observe s = some t := by
        unfold observe
        have hh : s.phases[s.world.drv.usedCursor.index]? = some .used := by
          rw [hinv.drv_used_eq, Strong.packedPos_index hsz]; exact hhead_ph
        have htail : ∀ i ∈ slots.tail, s.phases[i]? = some .skipped := fun i hi =>
          beq_iff_eq.mp (List.all_eq_true.mp hdrop_skip i (by simpa [List.drop_one] using hi))
        simp [bind, Option.bind, guard, pure, failure, hh, hpoll, t, target, drv', slots]
        rw [ite_eq_left htail]
      have hstep_eq : (stepPackedCoupled pol ram s.world .drvConsumeUsed).1 = target := by
        dsimp only [stepPackedCoupled]; rw [hcons]
      have hmem_slots_iff : ∀ i, i ∈ slots ↔
          ∃ j < c0.req.slotCount, i = (s.world.consumedSlots + j) % s.world.dev.cfg.size := by
        intro i
        rw [hslots_eq, Strong.mem_packedChainSlots_iff hsz]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, Nat.mod_add_mod _ _ _⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, (Nat.mod_add_mod _ _ _).symm⟩
      have hnot_mem_after : ∀ q, s.world.consumedSlots + c0.req.slotCount ≤ q →
          q < s.world.publishedSlots → q % s.world.dev.cfg.size ∉ slots := by
        intro q hlo hhi hmem
        obtain ⟨j, hj, hmod⟩ := (hmem_slots_iff _).mp hmem
        exact Strong.mod_ne_of_lt_sub (a := s.world.consumedSlots + j) (b := q)
          (by omega) (by have := hinv.p_le_cap; omega) hmod.symm
      have hc0_ne_tail : ∀ r, r ∈ restC.map (·.req) ++ wit.inFlightPairs.map Prod.fst ++
          wit.unpopped.map (·.req) → r ≠ c0.req := by
        intro r hr heq; subst heq
        have hall := wit.all_nodup
        rw [hcs] at hall
        simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_map] at hall
        exact hall.1 ⟨c0.req, hr, rfl⟩
      have ht_coupled : Coupled pol ram t := by
        apply coupled_of_expected (show Strong.PackedCoupledInv pol ram target by
          rw [← hstep_eq]; exact hinv_step)
          (cs := restC) (inF := wit.inFlightPairs) (unp := wit.unpopped)
        · have hcomp' := wit.completed_ok
          rw [hcs] at hcomp'
          exact hcomp'.2.2.2
        · dsimp only [t, target]
          have hsp := wit.comp_span; rw [hcs] at hsp
          unfold Strong.packedCompletedSpan at hsp ⊢
          simp only [List.map_cons, List.sum_cons] at hsp
          omega
        · intro c hc
          dsimp only [t, target, drv']
          rw [Strong.mem_erase_iff_of_nodup_key (·.bufferId) wit.active_nodup c0.req c.req]
          have hmem_tail : c.req ∈ restC.map (·.req) ++ wit.inFlightPairs.map Prod.fst ++
              wit.unpopped.map (·.req) :=
            List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hc, rfl⟩))
          exact ⟨witness_mem_completed wit (by rw [hcs]; simp [hc]), hc0_ne_tail c.req hmem_tail⟩
        · exact wit.inflight_eq
        · intro p hp; exact (wit.inflight_match p hp).1
        · intro p hp
          dsimp only [t, target, drv']
          rw [Strong.mem_erase_iff_of_nodup_key (·.bufferId) wit.active_nodup c0.req p.1]
          have hmem_tail : p.1 ∈ restC.map (·.req) ++ wit.inFlightPairs.map Prod.fst ++
              wit.unpopped.map (·.req) :=
            List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))
          exact ⟨witness_mem_inFlight wit hp, hc0_ne_tail p.1 hmem_tail⟩
        · exact wit.unpopped_ok
        · exact wit.unpopped_span
        · intro e he
          dsimp only [t, target, drv']
          rw [Strong.mem_erase_iff_of_nodup_key (·.bufferId) wit.active_nodup c0.req e.req]
          have hmem_tail : e.req ∈ restC.map (·.req) ++ wit.inFlightPairs.map Prod.fst ++
              wit.unpopped.map (·.req) :=
            List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)
          exact ⟨witness_mem_unpopped wit he, hc0_ne_tail e.req hmem_tail⟩
        · intro next entries
          refine {
            len := by dsimp only [t]; rw [foldl_set_length]; exact hph.len
            completed := by
              rw [entries]
              have hrest_span : Strong.packedCompletedSpan restC =
                  s.world.completedSlots - (s.world.consumedSlots + c0.req.slotCount) := by
                have hsp := wit.comp_span; rw [hcs] at hsp
                unfold Strong.packedCompletedSpan at hsp ⊢
                simp only [List.map_cons, List.sum_cons] at hsp
                omega
              apply completedPhasesOk_congr (s := s) (t := t) (cs := restC)
                (cur := s.world.consumedSlots + c0.req.slotCount) hrest_ph rfl rfl
              · intro c hc
                exact (wit.reqs_valid c.req (witness_mem_completed wit (by rw [hcs]; simp [hc]))).1
              · intro q hlo hhi
                dsimp only [t]
                rw [foldl_set_getElem?, ite_eq_right (by
                  rintro ⟨hmem, _⟩
                  exact hnot_mem_after q hlo (by
                    have := hinv.u_le_a; have := hinv.a_le_p; omega) hmem)]
            available := by
              intro q hlo hhi
              dsimp only [t, target]
              rw [foldl_set_getElem?, ite_eq_right (by
                rintro ⟨hmem, _⟩
                exact hnot_mem_after q (by
                  dsimp only [t, target] at hlo
                  have hsp := wit.comp_span; rw [hcs] at hsp
                  unfold Strong.packedCompletedSpan at hsp
                  simp only [List.map_cons, List.sum_cons] at hsp
                  omega) hhi hmem)]
              exact hph.available q hlo hhi
            free := by
              intro idx hidx hnot_in
              dsimp only [t, target] at hnot_in ⊢
              rw [foldl_set_getElem?]
              by_cases hmem : idx ∈ slots
              · rw [ite_eq_left ⟨hmem, by rw [hph.len]; exact hidx⟩]
              · rw [ite_eq_right (by rintro ⟨hm, _⟩; exact hmem hm)]
                apply hph.free idx hidx
                intro q hlo hhi heq
                by_cases hq_old : q < s.world.consumedSlots + c0.req.slotCount
                · apply hmem
                  exact (hmem_slots_iff idx).mpr ⟨q - s.world.consumedSlots, by omega,
                    by rwa [show s.world.consumedSlots + (q - s.world.consumedSlots) = q by omega]⟩
                · exact hnot_in q (by omega) hhi heq
          }
        · intro hio
          dsimp only [t, target, drv'] at hio ⊢
          have hf := hfifo hio
          rw [hcs] at hf
          simp only [List.map_cons, List.cons_append] at hf
          rw [hf, List.erase_cons_head]
      exact ⟨t, hobs, ht_coupled, hstep_eq.symm⟩

@[oasis_helper]
theorem step_drvConsumeUsed_simulates {pol : QueuePolicy} {ram : RamLayout}
    {s : State} (h : Coupled pol ram s) :
    ∃ t, step pol ram s .drvConsumeUsed = some t ∧ Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world .drvConsumeUsed).1 := by
  have hmatch := observe_matches_pending h
  by_cases hlt : s.world.consumedSlots < s.world.completedSlots
  · obtain ⟨t, hobs, ht, hw⟩ := hmatch.2 hlt
    exact ⟨t, by simp [step, hobs], ht, hw⟩
  · have heq : s.world.consumedSlots = s.world.completedSlots := by have := h.1.c_le_u; omega
    obtain ⟨hobs, hw⟩ := hmatch.1 heq
    exact ⟨s, by simp [step, hobs], h, hw.symm⟩

/-! ## 5. All-Actions Step & Multi-Step Trace Simulation -/

/-- Every action of `stepPackedCoupled` is simulated faithfully by `PackedOwnership.step`
    from any coupled state, across all queue policies, ring sizes, wrap laps, out-of-order
    and `VIRTIO_F_IN_ORDER` execution, and queue resets. `completeBatch` and `completeMulti`
    are separate operations, not actions of `stepPackedCoupled`. -/
@[model_check "packed.desc.dev_no_change_after_used",
  model_check "packed.desc.drv_no_change_after_avail",
  model_check "packed.desc.drv_observe_used_before_reuse",
  model_check "packed.sg.drv_head_avail_last", oasis_helper]
theorem step_simulates (pol : QueuePolicy) (ram : RamLayout) (s : State)
    (act : PackedCoupledAction) (h : Coupled pol ram s) :
    ∃ t, step pol ram s act = some t ∧
      Coupled pol ram t ∧
      t.world = (stepPackedCoupled pol ram s.world act).1 := by
  cases act with
  | drvPublishDirect bufferId readable writable =>
    exact step_drvPublishDirect_simulates bufferId readable writable h
  | drvPublishIndirect bufferId indTableAddr readable writable =>
    exact step_drvPublishIndirect_simulates bufferId indTableAddr readable writable h
  | drvCheckAndKick forceSpurious =>
    exact step_drvCheckAndKick_simulates forceSpurious h
  | drvConsumeUsed =>
    exact step_drvConsumeUsed_simulates h
  | drvSetEventSuppression mode eventOff =>
    exact step_drvSetEventSuppression_simulates mode eventOff h
  | devPopAvail =>
    exact step_devPopAvail_simulates h
  | devCompleteHead bytesWritten =>
    exact step_devCompleteHead_simulates bytesWritten h
  | devCompleteById bufferId bytesWritten =>
    exact step_devCompleteById_simulates bufferId bytesWritten h
  | devCheckUsedNotify =>
    exact step_devCheckUsedNotify_simulates h
  | devUpdateDeviceEvent mode eventOff =>
    exact step_devUpdateDeviceEvent_simulates mode eventOff h
  | resetAll =>
    exact step_resetAll_simulates h

/-- Execute a finite sequence of coupled actions at descriptor-store granularity. -/
@[expose] def run (pol : QueuePolicy) (ram : RamLayout) (s : State) :
    List PackedCoupledAction → Option State
  | [] => some s
  | act :: rest =>
    match step pol ram s act with
    | none => none
    | some t => run pol ram t rest

/-- From any coupled state, `PackedOwnership.run` simulates `runPackedCoupledTrace` for
    arbitrary action sequences, including `.resetAll`. -/
@[oasis_helper]
theorem run_simulates_from (pol : QueuePolicy) (ram : RamLayout) (s : State)
    (actions : List PackedCoupledAction) (h : Coupled pol ram s) :
    ∃ t, run pol ram s actions = some t ∧
      Coupled pol ram t ∧
      t.world = (runPackedCoupledTrace pol ram s.world actions).1 := by
  induction actions generalizing s with
  | nil => exact ⟨s, rfl, h, rfl⟩
  | cons act rest ih =>
    obtain ⟨s1, hstep, h1, hw1⟩ := step_simulates pol ram s act h
    obtain ⟨t, hrun, ht, hwt⟩ := ih s1 h1
    refine ⟨t, by simp [run, hstep, hrun], ht, ?_⟩
    cases hr : stepPackedCoupled pol ram s.world act with
    | mk w1 out =>
      rw [hr] at hw1
      dsimp only at hw1
      simp only [runPackedCoupledTrace, hr]
      rw [← hw1]
      exact hwt

/-- From any well-formed initial Packed queue, `PackedOwnership.run` simulates
    `runPackedCoupledTrace` for arbitrary action sequences, including `.resetAll`. -/
@[oasis_helper]
theorem run_simulates (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (actions : List PackedCoupledAction) (hwf : cfg.packedWF ram = true) :
    ∃ t, run pol ram (init cfg) actions = some t ∧
      Coupled pol ram t ∧
      t.world = (runPackedCoupledTrace pol ram (initPackedCoupledWorld cfg) actions).1 :=
  run_simulates_from pol ram (init cfg) actions (init_coupled pol ram cfg hwf)

/-- Every reset-free coupled action sequence produces a `RunningTrace` matching
    `runPackedCoupledTrace`, linking directly to `driver_observes_used_before_reuse`. -/
@[oasis_helper]
theorem run_runningTrace_of_no_reset (pol : QueuePolicy) (ram : RamLayout) (s : State)
    (actions : List PackedCoupledAction) (h : Coupled pol ram s)
    (hnoReset : .resetAll ∉ actions) :
    ∃ events t,
      run pol ram s actions = some t ∧
      Coupled pol ram t ∧
      t.world = (runPackedCoupledTrace pol ram s.world actions).1 ∧
      events.map Prod.snd = actions ∧
      RunningTrace pol ram s events t := by
  induction actions generalizing s with
  | nil => exact ⟨[], s, rfl, h, rfl, rfl, .nil s⟩
  | cons act rest ih =>
    have hnot : act ≠ .resetAll := fun he => hnoReset (by simp [he])
    have hrest_no : .resetAll ∉ rest := fun hm => hnoReset (List.mem_cons_of_mem _ hm)
    obtain ⟨s1, hstep, h1, hw1⟩ := step_simulates pol ram s act h
    obtain ⟨events, t, hrun, ht, hwt, hmap, htr⟩ := ih s1 h1 hrest_no
    refine ⟨(s, act) :: events, t, by simp [run, hstep, hrun], ht, ?_, by simp [hmap],
      .cons hnot hstep htr⟩
    cases hr : stepPackedCoupled pol ram s.world act with
    | mk w1 out =>
      rw [hr] at hw1
      dsimp only at hw1
      simp only [runPackedCoupledTrace, hr]
      rw [← hw1]
      exact hwt

/-! ## 6. Non-Vacuity Witnesses -/

namespace SimExamples

private def testRam : RamLayout := { ranges := [⟨0, 0x100000⟩] }

private def mkCfg (size : Nat) (inOrder indirectDesc : Bool) : VqConfig :=
  { size := size
    descAddr := 0x1000
    driverAreaAddr := 0x2000
    deviceAreaAddr := 0x3000
    features := { ringPacked := true, indirectDesc := indirectDesc, eventIdx := true,
                  inOrder := inOrder } }

-- Size = 1 under oasisStrict: full lap, reject-when-full, consume (C < U then C = U),
-- second lap flipping AVAIL and USED 1 → 0, and resetAll.
private example :
    let cfg := mkCfg 1 false false
    let pol := QueuePolicy.oasisStrict
    let trace : List PackedCoupledAction :=
      [ .drvPublishDirect 1 [] [⟨0x4000, 8⟩]
      , .drvPublishDirect 2 [] [⟨0x5000, 8⟩]
      , .drvCheckAndKick false
      , .devPopAvail
      , .devCompleteHead 4
      , .drvConsumeUsed
      , .drvConsumeUsed
      , .drvPublishDirect 3 [] [⟨0x4000, 8⟩]
      , .devPopAvail
      , .devCompleteHead 2
      ]
    cfg.packedWF testRam = true ∧
    (match run pol testRam (init cfg) trace with
     | some t =>
       t.world == (runPackedCoupledTrace pol testRam (initPackedCoupledWorld cfg) trace).1 &&
       t.phases == [.used] &&
       ((t.world.ring.descRing[0]?).map (fun d => (d.availBit, d.usedBit)) == some (false, false)) &&
       (observe t).isSome &&
       (match run pol testRam t [.drvConsumeUsed] with
        | some u => (observe u).isNone &&
            (run pol testRam u [.resetAll] == some (init cfg))
        | none => false)
     | none => false) = true := by decide

-- Non-power-of-two size = 3 under oasisStrict: indirect publish (accepted & rejected),
-- multi-lap wrap-spanning direct chain, OOO completion leaving wrap-spanning used/skipped
-- pair (U = 2 → slot 2 `.used`, slot 0 `.skipped`), and observe reclaiming across the wrap.
private example :
    let cfg := mkCfg 3 false true
    let pol := QueuePolicy.oasisStrict
    let trace : List PackedCoupledAction :=
      [ .drvPublishIndirect 10 0x6000 [⟨0x4000, 4⟩] [⟨0x5000, 8⟩]
      , .drvPublishIndirect 10 0x6100 [] [⟨0x5100, 8⟩]
      , .drvPublishIndirect 11 0x6200 [] [⟨0x5200, 8⟩]
      , .devPopAvail
      , .devPopAvail
      , .devCompleteById 11 5
      , .drvConsumeUsed
      , .devCompleteById 10 4
      , .drvConsumeUsed
      , .drvPublishDirect 12 [⟨0x4300, 4⟩] [⟨0x5300, 8⟩]
      , .devPopAvail
      , .devCompleteHead 6
      ]
    cfg.packedWF testRam = true ∧
    (match run pol testRam (init cfg) trace with
     | some t =>
       t.world == (runPackedCoupledTrace pol testRam (initPackedCoupledWorld cfg) trace).1 &&
       t.phases == [.skipped, .driver, .used] &&
       t.world.completedSlots == 4 &&
       t.world.consumedSlots == 2 &&
       ((observe t).map (fun u => (u.phases, u.world.consumedSlots)) ==
         some ([.driver, .driver, .driver], 4))
     | none => false) = true := by decide

-- IN_ORDER size = 3 under oasisStrict: direct + indirect publish, pop, in-order complete,
-- drvConsumeUsed exercising packedDrvConsumeUsedInOrder, and observe returning none when C = U.
private example :
    let cfg := mkCfg 3 true true
    let pol := QueuePolicy.oasisStrict
    let trace : List PackedCoupledAction :=
      [ .drvPublishDirect 20 [⟨0x4000, 4⟩] [⟨0x5000, 8⟩]
      , .drvPublishIndirect 21 0x6000 [] [⟨0x5100, 8⟩]
      , .devPopAvail
      , .devPopAvail
      , .devCompleteById 21 4
      , .devCompleteHead 3
      , .drvConsumeUsed
      , .devCompleteById 21 4
      , .drvConsumeUsed
      ]
    cfg.packedWF testRam = true ∧
    (match run pol testRam (init cfg) trace with
     | some t =>
       t.world == (runPackedCoupledTrace pol testRam (initPackedCoupledWorld cfg) trace).1 &&
       t.phases == [.driver, .driver, .driver] &&
       t.world.completedSlots == 3 &&
       t.world.consumedSlots == 3 &&
       (observe t).isNone
     | none => false) = true := by decide

end SimExamples

end LeanVirtio.PackedOwnership
