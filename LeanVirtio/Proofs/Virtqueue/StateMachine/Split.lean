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
Closed-Loop Driver ↔ Device Compatibility, Chain Acceptance, Publish Completeness,
Cursor Lockstep, Dekker Drain-Recheck, & Round-Trip Theorems for the Split Virtqueue
Driver & Device State Machines (§2.7, §2.7.12–§2.7.14):
1. Genuine Driver-to-Device Chain Acceptance (`splitDrvDirectChain_accepted`,
   `splitDrvIndirectChain_accepted`): proves by induction that chains formatted by the
   Split Driver (`splitDrvBuildDirectChainAux`) are accepted by the
   Device's `chainSpecWithIndirect` across every `pol : QueuePolicy`.
2. `SplitCoupledInv` & Driver Publish Completeness (`splitDrvPublishDirectBuffer_complete`,
   `splitDrvPublishIndirect_complete`): proves free-list descriptor conservation and that
   every valid Driver request in a reachable world with free ring space succeeds (`some`).
3. `stepSplitCoupled_preserves_inv_and_never_faults` &
   `runSplitCoupledTrace_no_spurious_needsReset_and_cursor_sync`: proves universally across
   **all** `pol : QueuePolicy` (including `QueuePolicy.oasisStrict`) and **all** interleaved
   Driver/Device action traces that `dev.needsReset` is never triggered and
   `0 ≤ C ≤ U ≤ A ≤ P ≤ C + cfg.size` holds in lockstep.
4. `splitCoupled_complete_then_consume_roundtrip`, `splitCoupled_drainAllUsed_drains_to_empty`,
   & `splitCoupled_drainUsedWithRecheck_complete_and_wakeup`: proves end-to-end payload
   prefix conservation and §2.7.14 Dekker disable-drain-enable-recheck completeness across
   concurrent Device completions without lost wakeups.
5. `witness_split_coupled_closed_loop_ooo_and_indirect`: constructive multi-step closed-loop
   execution witness under `QueuePolicy.oasisStrict`.
-/

module

public import LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
import all LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
import all LeanVirtio.Proofs.Virtqueue.Split.Indirect
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed

public section

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## 1. Auxiliary Free-List & `SplitQueue` Helpers -/

@[oasis_helper] theorem length_filter_ne_of_nodup_mem {xs : List Nat} {y : Nat}
    (hnd : xs.Nodup) (hy : y ∈ xs) :
    (xs.filter (fun x => x != y)).length + 1 = xs.length := by
  induction xs with
  | nil => cases hy
  | cons x rs ih =>
    simp only [List.nodup_cons] at hnd
    by_cases hxy : x = y
    · subst hxy
      have hall : rs.filter (fun z => z != x) = rs := by
        rw [List.filter_eq_self]
        intro z hz
        exact bne_iff_ne.mpr (fun hzeq => hnd.1 (hzeq ▸ hz))
      simp [hall]
    · rcases List.mem_cons.mp hy with rfl | hy_rs
      · exact absurd rfl hxy
      · have hne_b : (x != y) = true := bne_iff_ne.mpr hxy
        simp only [List.filter_cons, hne_b, ↓reduceIte, List.length_cons]
        have := ih hnd.2 hy_rs
        omega

@[oasis_helper] theorem length_filter_not_contains_add {xs ys : List Nat}
    (hxs_nd : xs.Nodup) (hys_nd : ys.Nodup) (hsub : ∀ y ∈ ys, y ∈ xs) :
    (xs.filter (fun x => !ys.contains x)).length + ys.length = xs.length := by
  induction ys generalizing xs with
  | nil =>
    simp
  | cons y rs ih =>
    simp only [List.nodup_cons] at hys_nd
    let xs1 := xs.filter (fun x => !rs.contains x)
    have hxs1_nd : xs1.Nodup := hxs_nd.filter _
    have hy_in_xs1 : y ∈ xs1 := by
      simp only [xs1, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      exact ⟨hsub y List.mem_cons_self, hys_nd.1⟩
    have hfilt_eq : ∀ zs : List Nat,
        zs.filter (fun x => !((y :: rs).contains x)) =
          (zs.filter (fun x => !rs.contains x)).filter (fun x => x != y) := by
      intro zs
      induction zs with
      | nil => rfl
      | cons z tl iht =>
        simp only [List.filter_cons, List.contains_cons, Bool.not_or]
        cases hzr : rs.contains z <;> cases hzy : (z == y) <;> simp [bne, hzy]
    rw [hfilt_eq xs]
    have h1 := length_filter_ne_of_nodup_mem hxs1_nd hy_in_xs1
    have h2 := ih hxs_nd hys_nd.2 (fun z hz => hsub z (List.mem_cons_of_mem _ hz))
    simp only [xs1, List.length_cons] at h1 h2 ⊢
    omega

@[oasis_helper] theorem stepSplitQueue_cfg (pol : QueuePolicy) (ram : RamLayout)
    (st : SplitDevState) (act : SplitQueueAction) :
    (stepSplitQueue pol ram st act).1.cfg = st.cfg := by
  unfold stepSplitQueue
  split
  · rfl
  · cases act with
    | resetQueue => rfl
    | kick _ => dsimp only; split <;> simp [applySplitFault_cfg]
    | checkUsedNotify _ _ => dsimp only; split <;> simp [applySplitFault_cfg]
    | updateAvailEvent _ _ => dsimp only; split <;> simp [applySplitFault_cfg]
    | completeUsed _ _ =>
      dsimp only
      split
      · simp [applySplitFault_cfg]
      · split
        · simp [applySplitFault_cfg]
        · split
          · simp [applySplitFault_cfg]
          · split <;> simp [applySplitFault_cfg]
    | popAvail _ _ _ _ =>
      dsimp only
      split
      · simp [applySplitFault_cfg]
      · split
        · rfl
        · split
          · simp [applySplitFault_cfg]
          · split
            · simp [applySplitFault_cfg]
            · split
              · simp [applySplitFault_cfg]
              · split
                · simp [applySplitFault_cfg]
                · split
                  · simp [applySplitFault_cfg]
                  · split
                    · simp [applySplitFault_cfg]
                    · split <;> simp [applySplitFault_cfg]

@[oasis_helper] theorem stepSplitDevice_cfg (pol : QueuePolicy) (ram : RamLayout)
    (ring : SplitSharedRing) (dev : SplitDevState) (act : SplitDeviceAction) :
    (stepSplitDevice pol ram ring dev act).2.1.cfg = dev.cfg := by
  cases act with
  | kick => exact stepSplitQueue_cfg pol ram dev _
  | popAvail =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    split <;> exact stepSplitQueue_cfg pol ram dev _
  | completeUsed headIdx bytesWritten =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have h := stepSplitQueue_cfg pol ram dev (.completeUsed headIdx bytesWritten)
    cases hsq : stepSplitQueue pol ram dev (.completeUsed headIdx bytesWritten) with
    | mk dev' out =>
      rw [hsq] at h
      cases out <;> exact h
  | checkUsedNotify => exact stepSplitQueue_cfg pol ram dev _
  | updateAvailEvent uf ae =>
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have h := stepSplitQueue_cfg pol ram dev (.updateAvailEvent uf ae)
    cases hsq : stepSplitQueue pol ram dev (.updateAvailEvent uf ae) with
    | mk dev' out =>
      rw [hsq] at h
      cases out <;> exact h

@[oasis_helper] theorem stepSplitCoupled_cfg (pol : QueuePolicy) (ram : RamLayout)
    (w : SplitCoupledWorld) (act : SplitCoupledAction) :
    (stepSplitCoupled pol ram w act).1.dev.cfg = w.dev.cfg := by
  cases act with
  | drvPublishDirect rd wr =>
    dsimp only [stepSplitCoupled]
    cases splitDrvPublishDirectBuffer pol ram w.ring w.drv rd wr <;> rfl
  | drvPublishIndirect ia rd wr =>
    dsimp only [stepSplitCoupled]
    cases splitDrvPublishIndirect pol ram w.ring w.drv ia rd wr <;> rfl
  | drvCheckAndKick f =>
    dsimp only [stepSplitCoupled]
    split
    · exact stepSplitDevice_cfg pol ram w.ring w.dev .kick
    · rfl
  | drvReceiveUsedNotify => rfl
  | drvConsumeUsed =>
    dsimp only [stepSplitCoupled]
    cases splitDrvConsumeUsed w.ring w.drv <;> rfl
  | drvSetUsedNotifyHints af ue =>
    dsimp only [stepSplitCoupled]
    cases splitDrvSetUsedNotifyHints w.ring w.drv af ue <;> rfl
  | devPopAvail =>
    exact stepSplitDevice_cfg pol ram w.ring w.dev .popAvail
  | devCompleteHead bw =>
    dsimp only [stepSplitCoupled]
    cases w.dev.inFlight with
    | nil => rfl
    | cons r _ =>
      exact stepSplitDevice_cfg pol ram w.ring w.dev (.completeUsed r.headIdx (min bw r.writableCap))
  | devCompleteById hid bw =>
    dsimp only [stepSplitCoupled]
    by_cases hio : w.dev.cfg.features.inOrder = true
    · simp only [hio, ↓reduceIte]
      cases w.dev.inFlight with
      | nil => rfl
      | cons r _ =>
        by_cases hc : (r.headIdx == hid && decide (bw ≤ r.writableCap) && decide (bw < U32_MOD)) = true
        · simp only [hc, ↓reduceIte]
          exact stepSplitDevice_cfg pol ram w.ring w.dev (.completeUsed hid bw)
        · have hcf := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    · have hiof := Bool.eq_false_iff.mpr hio
      simp only [hiof, Bool.false_eq_true, ↓reduceIte]
      cases w.dev.inFlight.find? (fun r => r.headIdx == hid) with
      | none => rfl
      | some r =>
        by_cases hc : (decide (bw ≤ r.writableCap) && decide (bw < U32_MOD)) = true
        · simp only [hc, ↓reduceIte]
          exact stepSplitDevice_cfg pol ram w.ring w.dev (.completeUsed hid bw)
        · have hcf := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
  | devCheckUsedNotify =>
    exact stepSplitDevice_cfg pol ram w.ring w.dev .checkUsedNotify
  | devUpdateAvailEvent uf ae =>
    dsimp only [stepSplitCoupled]
    by_cases hb : (!splitDeviceUsedFlagsCheck w.dev.cfg.features uf) = true
    · simp only [hb, ↓reduceIte]
    · have hbf := Bool.eq_false_iff.mpr hb
      simp only [hbf, Bool.false_eq_true, ↓reduceIte]
      have h := stepSplitDevice_cfg pol ram w.ring w.dev (.updateAvailEvent uf ae)
      cases hst : stepSplitDevice pol ram w.ring w.dev (.updateAvailEvent uf ae) with
      | mk r' rest =>
        cases rest with
        | mk d' out =>
          rw [hst] at h
          exact h
  | resetAll => rfl

@[oasis_helper] theorem splitWF_size_bounds {cfg : VqConfig} {ram : RamLayout}
    (hwf : cfg.splitWF ram = true) :
    0 < cfg.size ∧ cfg.size ≤ MAX_QUEUE_SIZE := by
  have hok := (splitWF_iff_layoutOk cfg ram).mp hwf
  exact ⟨hok.size_pos, hok.size_le_max⟩

@[oasis_helper] theorem splitDevCheckAvailFlagsOk_of_driverOk {features : VqFeatures} {flags : BitVec 16}
    (hok : SplitDriverAvailFlagsOk features flags) :
    splitDevCheckAvailFlagsOk flags = true := by
  unfold SplitDriverAvailFlagsOk at hok
  unfold splitDevCheckAvailFlagsOk
  cases hei : features.eventIdx
  · simp only [hei, Bool.false_eq_true, ↓reduceIte] at hok
    rcases hok with rfl | rfl <;> decide
  · simp only [hei, ↓reduceIte] at hok
    subst hok; decide

/-! ## 2. Genuine Driver-to-Device Split Chain Acceptance Theorems (§2.7.5, §2.7.5.3, §2.7.13.1) -/

@[oasis_helper] theorem splitDrvBuildDirectChainAux_map_fst {slots : List Nat} {segs : List (GuestRange × Bool)}
    (hlen : slots.length = segs.length) :
    (splitDrvBuildDirectChainAux slots segs).map Prod.fst = slots := by
  induction slots generalizing segs with
  | nil =>
    cases segs with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons s rest ih =>
    cases segs with
    | nil => simp at hlen
    | cons sg restSegs =>
      rcases sg with ⟨reg, isW⟩
      cases rest with
      | nil =>
        cases restSegs with
        | nil => rfl
        | cons _ _ => simp at hlen
      | cons s2 rs =>
        cases restSegs with
        | nil => simp at hlen
        | cons sg2 rgs =>
          unfold splitDrvBuildDirectChainAux
          simp only [List.map_cons]
          congr 1
          exact ih (by simp only [List.length_cons] at hlen ⊢; omega)

@[oasis_helper] theorem splitDrvBuildDirectChainAux_walk_accepted
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (allPairs : List (Nat × SplitDesc)) (indRd : SplitIndirectOracle)
    (slots : List Nat) (segs : List (GuestRange × Bool))
    (fuel : Nat) (step : StepIdx) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat)
    (hne : segs ≠ [])
    (hlen : slots.length = segs.length)
    (hfuel : segs.length ≤ fuel)
    (hsz : cfg.size ≤ MAX_QUEUE_SIZE)
    (hbnd : ∀ s ∈ slots, s < cfg.size)
    (hfit : ∀ sg ∈ segs, sg.1.addr < U64_MOD ∧ sg.1.len < U32_MOD)
    (hnd_all : (allPairs.map Prod.fst).Nodup)
    (hsub : ∀ p ∈ splitDrvBuildDirectChainAux slots segs, p ∈ allPairs)
    (hinOrd : cfg.features.inOrder = true → ∀ k (hk : k + 1 < slots.length),
      slots[k + 1] = (if slots[k] + 1 = cfg.size then 0 else slots[k] + 1))
    (hram : ∀ sg ∈ segs, sg.1.len > 0 → ram.validRange sg.1 = true)
    (hsw : seenWrite = true → ∀ sg ∈ segs, sg.2 = true)
    (hord : segs.Pairwise (fun a b => a.2 = true → b.2 = true))
    (htot : totalBytes + (segs.map (fun sg => sg.1.len)).sum ≤ U32_MOD) :
    walkSplitChainWithIndirect pol cfg ram (oracleOfSplitList allPairs) indRd
      fuel step (slots[0]'(by rw [hlen]; cases segs with | nil => exact absurd rfl hne | cons _ _ => simp))
      seenWrite readAcc writeAcc totalBytes =
      .ok {
        readable     := readAcc ++ (segs.filter (fun sg => !sg.2 && decide (sg.1.len > 0))).map Prod.fst
        writable     := writeAcc ++ (segs.filter (fun sg => sg.2 && decide (sg.1.len > 0))).map Prod.fst
        totalBytes   := totalBytes + (segs.map (fun sg => sg.1.len)).sum
        stepsVisited := step + segs.length
      } := by
  induction segs generalizing slots fuel step seenWrite readAcc writeAcc totalBytes with
  | nil => exact absurd rfl hne
  | cons sg restSegs ih =>
    rcases sg with ⟨reg, isW⟩
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      cases slots with
      | nil => simp at hlen
      | cons s restSlots =>
        cases restSegs with
        | nil =>
          cases restSlots with
          | cons _ _ => simp at hlen
          | nil =>
            let d : SplitDesc := {
              addr := BitVec.ofNat 64 reg.addr, len := BitVec.ofNat 32 reg.len,
              flags := if isW then VIRTQ_DESC_F_WRITE else 0, next := 0 }
            have ⟨haddr_lt, hlen_lt⟩ := hfit (reg, isW) List.mem_cons_self
            have hda : d.addr.toNat = reg.addr :=
              Nat.mod_eq_of_lt haddr_lt
            have hdl : d.len.toNat = reg.len :=
              Nat.mod_eq_of_lt hlen_lt
            have hd_in : (s, d) ∈ allPairs := hsub (s, d) List.mem_cons_self
            have hrd := oracleOfSplitList_of_nodup_mem hnd_all hd_in step
            have hs_lt : s < cfg.size := hbnd s List.mem_cons_self
            have hind_f : d.isIndirect = false := by
              dsimp only [d, SplitDesc.isIndirect]; cases isW <;> decide
            have hnext_f : d.hasNext = false := by
              dsimp only [d, SplitDesc.hasNext]; cases isW <;> decide
            have hisW_eq : d.isWrite = isW := by
              dsimp only [d, SplitDesc.isWrite]; cases isW <;> decide
            have hreg_eq : d.toRange = reg := by
              cases reg; simp only [SplitDesc.toRange, hda, hdl]
            unfold walkSplitChainWithIndirect
            simp only [List.getElem_cons_zero]
            rw [ite_eq_right (by omega), hrd]
            dsimp only
            rw [hind_f, ite_eq_right Bool.false_ne_true]
            have hinOrd_f : (cfg.features.inOrder && !splitRingInOrderNextOk cfg.size s d) = false := by
              unfold splitRingInOrderNextOk; rw [hnext_f]; simp
            rw [hinOrd_f, ite_eq_right Bool.false_ne_true]
            have hseg_ok : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true := by
              rw [hdl]
              by_cases hpos : reg.len > 0
              · rw [ite_eq_left hpos, hreg_eq]
                exact hram (reg, isW) List.mem_cons_self hpos
              · exact ite_eq_right hpos
            rw [hseg_ok]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hraw_f : (seenWrite && !d.isWrite &&
                (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false := by
              rw [hisW_eq]
              cases hsw_b : seenWrite
              · simp
              · have hw_t : isW = true := hsw hsw_b (reg, isW) List.mem_cons_self
                simp [hw_t]
            rw [hraw_f, ite_eq_right Bool.false_ne_true]
            have htot_ok : ¬ (totalBytes + d.len.toNat > U32_MOD) := by
              rw [hdl]
              simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at htot ⊢
              omega
            rw [ite_eq_right htot_ok]
            simp only [hnext_f, Bool.false_eq_true, ↓reduceIte]
            congr 1
            rw [hisW_eq, hreg_eq, hdl]
            cases isW <;> by_cases hp : reg.len > 0 <;> simp [hp]
        | cons sg2 tlSegs =>
          cases restSlots with
          | nil => simp at hlen
          | cons s2 tlSlots =>
            let d : SplitDesc := {
              addr := BitVec.ofNat 64 reg.addr, len := BitVec.ofNat 32 reg.len,
              flags := (if isW then VIRTQ_DESC_F_WRITE else 0) ||| VIRTQ_DESC_F_NEXT,
              next := BitVec.ofNat 16 s2 }
            have ⟨haddr_lt, hlen_lt⟩ := hfit (reg, isW) List.mem_cons_self
            have hda : d.addr.toNat = reg.addr :=
              Nat.mod_eq_of_lt haddr_lt
            have hdl : d.len.toNat = reg.len :=
              Nat.mod_eq_of_lt hlen_lt
            have hs2_lt_cfg : s2 < cfg.size := hbnd s2 (List.mem_cons_of_mem _ List.mem_cons_self)
            have hnext_d : d.next.toNat = s2 := by
              dsimp only [d]; rw [BitVec.toNat_ofNat]
              exact Nat.mod_eq_of_lt (by unfold MAX_QUEUE_SIZE at hsz; omega)
            have hd_in : (s, d) ∈ allPairs := hsub (s, d) List.mem_cons_self
            have hrd := oracleOfSplitList_of_nodup_mem hnd_all hd_in step
            have hs_lt : s < cfg.size := hbnd s List.mem_cons_self
            have hind_f : d.isIndirect = false := by
              dsimp only [d, SplitDesc.isIndirect]; cases isW <;> decide
            have hnext_t : d.hasNext = true := by
              dsimp only [d, SplitDesc.hasNext]; cases isW <;> decide
            have hisW_eq : d.isWrite = isW := by
              dsimp only [d, SplitDesc.isWrite]; cases isW <;> decide
            have hreg_eq : d.toRange = reg := by
              cases reg; simp only [SplitDesc.toRange, hda, hdl]
            unfold walkSplitChainWithIndirect
            simp only [List.getElem_cons_zero]
            rw [ite_eq_right (by omega), hrd]
            dsimp only
            rw [hind_f, ite_eq_right Bool.false_ne_true]
            have hinOrd_f : (cfg.features.inOrder && !splitRingInOrderNextOk cfg.size s d) = false := by
              cases hio : cfg.features.inOrder
              · simp
              · unfold splitRingInOrderNextOk
                have hk0 := hinOrd hio 0 (by simp)
                simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hk0
                by_cases hlast : s + 1 = cfg.size <;> simp [hnext_t, hnext_d, hk0, hlast]
            rw [hinOrd_f, ite_eq_right Bool.false_ne_true]
            have hseg_ok : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true := by
              rw [hdl]
              by_cases hpos : reg.len > 0
              · rw [ite_eq_left hpos, hreg_eq]
                exact hram (reg, isW) List.mem_cons_self hpos
              · exact ite_eq_right hpos
            rw [hseg_ok]
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hraw_f : (seenWrite && !d.isWrite &&
                (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false := by
              rw [hisW_eq]
              cases hsw_b : seenWrite
              · simp
              · have hw_t : isW = true := hsw hsw_b (reg, isW) List.mem_cons_self
                simp [hw_t]
            rw [hraw_f, ite_eq_right Bool.false_ne_true]
            have htot_ok : ¬ (totalBytes + d.len.toNat > U32_MOD) := by
              rw [hdl]
              simp only [List.map_cons, List.sum_cons] at htot ⊢
              omega
            rw [ite_eq_right htot_ok, hnext_t, ite_eq_left rfl]
            rcases List.pairwise_cons.mp hord with ⟨hord_hd, hord_tl⟩
            have hih := ih (s2 :: tlSlots) fuel' (step + 1)
              (seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
              (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc)
              (if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc)
              (totalBytes + d.len.toNat)
              (by simp)
              (by simp only [List.length_cons] at hlen ⊢; omega)
              (by simp at hfuel; omega)
              (fun x hx => hbnd x (List.mem_cons_of_mem _ hx))
              (fun x hx => hfit x (List.mem_cons_of_mem _ hx))
              (fun p hp => hsub p (List.mem_cons_of_mem _ hp))
              (fun hio k hk => by
                have hk1 := hinOrd hio (k + 1) (by simp only [List.length_cons] at hk ⊢; omega)
                simpa using hk1)
              (fun x hx => hram x (List.mem_cons_of_mem _ hx))
              (fun hsw' x hx => by
                rcases Bool.or_eq_true_iff.mp hsw' with hsw0 | hw_now
                · exact hsw hsw0 x (List.mem_cons_of_mem _ hx)
                · have hisW_t : isW = true := by
                    rw [← hisW_eq]; exact (Bool.and_eq_true_iff.mp hw_now).1
                  exact hord_hd x hx hisW_t)
              hord_tl
              (by rw [hdl]; simp only [List.map_cons, List.sum_cons] at htot ⊢; omega)
            simp only [List.getElem_cons_zero] at hih
            rw [hnext_d, hih]
            congr 1
            rw [hisW_eq, hreg_eq, hdl]
            cases isW <;> by_cases hp : reg.len > 0 <;>
              simp [hp, List.filter_cons, List.map_cons, List.sum_cons, List.length_cons,
                    List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- **Genuine Split Driver → Device Direct Chain Acceptance (§2.7.5, §2.7.5.2, §2.7.13.1)**:
    Every direct Split chain constructed by `splitDrvBuildDirectChainAux` from valid Driver
    parameters is accepted by the Device's `chainSpecWithIndirect` across every `pol : QueuePolicy`. -/
@[oasis_helper] theorem splitDrvDirectChain_accepted
    (pol : QueuePolicy) (cfg : VqConfig) (ram : RamLayout)
    (slots : List Nat) (readable writable : List GuestRange)
    (hne : readable.length + writable.length > 0)
    (hlen : slots.length = readable.length + writable.length)
    (hfits : readable.length + writable.length ≤ cfg.size)
    (hsz : cfg.size ≤ MAX_QUEUE_SIZE)
    (hnd : slots.Nodup)
    (hbnd : ∀ s ∈ slots, s < cfg.size)
    (hinOrd : cfg.features.inOrder = true → ∀ k (hk : k + 1 < slots.length),
      slots[k + 1] = (if slots[k] + 1 = cfg.size then 0 else slots[k] + 1))
    (hram_r : ∀ r ∈ readable, r.len > 0 → ram.validRange r = true)
    (hram_w : ∀ w ∈ writable, w.len > 0 → ram.validRange w = true)
    (hfit_r : ∀ r ∈ readable, r.addr < U64_MOD ∧ r.len < U32_MOD)
    (hfit_w : ∀ w ∈ writable, w.addr < U64_MOD ∧ w.len < U32_MOD)
    (htot : (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum ≤
      U32_MOD) :
    let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
    let chainDescs := splitDrvBuildDirectChainAux slots segs
    chainSpecWithIndirect pol.chainPolicy cfg ram
      (oracleOfSplitList chainDescs) (oracleOfSplitList []) (slots[0]'(by omega)) =
      .ok {
        readable            := readable.filter (fun r => r.len > 0)
        writable            := writable.filter (fun w => w.len > 0)
        totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
        stepsVisited        := readable.length + writable.length
        indirectTableRange := none
      } := by
  intro segs chainDescs
  obtain ⟨hslen, hflt_r, hflt_w, hsum, hpai⟩ := taggedSegs_props readable writable
  change segs.length = _ at hslen
  have hfst : chainDescs.map Prod.fst = slots :=
    splitDrvBuildDirectChainAux_map_fst (hlen.trans hslen.symm)
  have hwalk := splitDrvBuildDirectChainAux_walk_accepted
    pol.chainPolicy cfg ram chainDescs (oracleOfSplitList [])
    slots segs cfg.size 0 false [] [] 0
    (by intro hnil; rw [hnil] at hslen; simp at hslen; omega)
    (hlen.trans hslen.symm)
    (by rw [hslen]; exact hfits)
    hsz
    hbnd
    (fun sg hsg => by
      rcases List.mem_append.mp hsg with hr | hw
      · rcases List.mem_map.mp hr with ⟨r, hr_m, rfl⟩; exact hfit_r r hr_m
      · rcases List.mem_map.mp hw with ⟨w, hw_m, rfl⟩; exact hfit_w w hw_m)
    (by rw [hfst]; exact hnd)
    (fun _ hp => hp)
    hinOrd
    (fun sg hsg hpos => by
      rcases List.mem_append.mp hsg with hr | hw
      · rcases List.mem_map.mp hr with ⟨r, hr_m, rfl⟩; exact hram_r r hr_m hpos
      · rcases List.mem_map.mp hw with ⟨w, hw_m, rfl⟩; exact hram_w w hw_m hpos)
    (fun h => False.elim (Bool.noConfusion h))
    hpai
    (by rw [Nat.zero_add, hsum]; exact htot)
  unfold chainSpecWithIndirect
  rw [hwalk, hflt_r, hflt_w, hsum, hslen]
  simp

@[oasis_helper] theorem splitDrvIndirectTable_walk_accepted
    (pol : ChainPolicy) (ram : RamLayout) (inOrder : Bool)
    (allIndDescs : List (Nat × SplitDesc))
    (segs : List (GuestRange × Bool))
    (idx fuel : Nat) (step : StepIdx) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat)
    (hne : segs ≠ [])
    (hfuel : segs.length ≤ fuel)
    (hbound : idx + segs.length ≤ U16_MOD)
    (hfit : ∀ sg ∈ segs, sg.1.addr < U64_MOD ∧ sg.1.len < U32_MOD)
    (hnd_all : (allIndDescs.map Prod.fst).Nodup)
    (hsub : ∀ p ∈ splitDrvBuildDirectChainAux ((List.range segs.length).map (· + idx)) segs,
      p ∈ allIndDescs)
    (hram : ∀ sg ∈ segs, sg.1.len > 0 → ram.validRange sg.1 = true)
    (hsw : seenWrite = true → ∀ sg ∈ segs, sg.2 = true)
    (hord : segs.Pairwise (fun a b => a.2 = true → b.2 = true))
    (htot : totalBytes + (segs.map (fun sg => sg.1.len)).sum ≤ U32_MOD) :
    walkSplitIndirectTable pol ram inOrder (idx + segs.length) (oracleOfSplitList allIndDescs)
      fuel step idx seenWrite readAcc writeAcc totalBytes =
      .ok {
        readable     := readAcc ++ (segs.filter (fun sg => !sg.2 && decide (sg.1.len > 0))).map Prod.fst
        writable     := writeAcc ++ (segs.filter (fun sg => sg.2 && decide (sg.1.len > 0))).map Prod.fst
        totalBytes   := totalBytes + (segs.map (fun sg => sg.1.len)).sum
        stepsVisited := step + segs.length
      } := by
  induction segs generalizing idx fuel step seenWrite readAcc writeAcc totalBytes with
  | nil => exact absurd rfl hne
  | cons sg restSegs ih =>
    rcases sg with ⟨reg, isW⟩
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      cases restSegs with
      | nil =>
        have hrng : (List.range 1).map (· + idx) = [idx] := by simp [List.range_succ]
        simp only [List.length_singleton, hrng] at hsub
        let d : SplitDesc := {
          addr := BitVec.ofNat 64 reg.addr, len := BitVec.ofNat 32 reg.len,
          flags := if isW then VIRTQ_DESC_F_WRITE else 0, next := 0 }
        have ⟨haddr_lt, hlen_lt⟩ := hfit (reg, isW) List.mem_cons_self
        have hda : d.addr.toNat = reg.addr :=
          Nat.mod_eq_of_lt haddr_lt
        have hdl : d.len.toNat = reg.len :=
          Nat.mod_eq_of_lt hlen_lt
        have hd_in : (idx, d) ∈ allIndDescs := hsub (idx, d) List.mem_cons_self
        have hrd := oracleOfSplitList_of_nodup_mem hnd_all hd_in step
        have hind_f : d.isIndirect = false := by
          dsimp only [d, SplitDesc.isIndirect]; cases isW <;> decide
        have hnext_f : d.hasNext = false := by
          dsimp only [d, SplitDesc.hasNext]; cases isW <;> decide
        have hisW_eq : d.isWrite = isW := by
          dsimp only [d, SplitDesc.isWrite]; cases isW <;> decide
        have hreg_eq : d.toRange = reg := by
          cases reg; simp only [SplitDesc.toRange, hda, hdl]
        unfold walkSplitIndirectTable
        simp only [List.length_singleton]
        rw [ite_eq_right (by omega), hrd]
        dsimp only
        rw [hind_f, ite_eq_right Bool.false_ne_true,
            hnext_f, Bool.and_false, Bool.false_and, ite_eq_right Bool.false_ne_true]
        have hseg_ok : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true := by
          rw [hdl]
          by_cases hpos : reg.len > 0
          · rw [ite_eq_left hpos, hreg_eq]; exact hram (reg, isW) List.mem_cons_self hpos
          · exact ite_eq_right hpos
        rw [hseg_ok]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hraw_f : (seenWrite && !d.isWrite &&
            (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false := by
          rw [hisW_eq]
          cases hsw_b : seenWrite
          · simp
          · have hw_t : isW = true := hsw hsw_b (reg, isW) List.mem_cons_self
            simp [hw_t]
        rw [hraw_f, ite_eq_right Bool.false_ne_true]
        have htot_ok : ¬ (totalBytes + d.len.toNat > U32_MOD) := by
          rw [hdl]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at htot ⊢
          omega
        rw [ite_eq_right htot_ok]
        congr 1
        rw [hisW_eq, hreg_eq, hdl]
        cases isW <;> by_cases hp : reg.len > 0 <;> simp [hp]
      | cons sg2 tlSegs =>
        have hrng_cons : (List.range (tlSegs.length + 2)).map (· + idx) =
            idx :: (idx + 1) :: (List.range tlSegs.length).map (· + (idx + 2)) := by
          rw [@List.range_succ_eq_map (tlSegs.length + 1),
              @List.range_succ_eq_map tlSegs.length]
          have h1 : Nat.succ 0 + idx = idx + 1 := by omega
          simp only [List.map_cons, List.map_map, Nat.zero_add, h1]
          congr 2
          apply List.map_congr_left
          intro x _; simp [Function.comp]; omega
        have hrng_tail : (idx + 1) :: (List.range tlSegs.length).map (· + (idx + 2)) =
            (List.range (tlSegs.length + 1)).map (· + (idx + 1)) := by
          rw [@List.range_succ_eq_map tlSegs.length]
          simp only [List.map_cons, List.map_map, Nat.zero_add]
          congr 1
          apply List.map_congr_left
          intro x _; simp [Function.comp]; omega
        have hlen2 : ((reg, isW) :: sg2 :: tlSegs).length = tlSegs.length + 2 := rfl
        rw [hlen2, hrng_cons] at hsub
        let d : SplitDesc := {
          addr := BitVec.ofNat 64 reg.addr, len := BitVec.ofNat 32 reg.len,
          flags := (if isW then VIRTQ_DESC_F_WRITE else 0) ||| VIRTQ_DESC_F_NEXT,
          next := BitVec.ofNat 16 (idx + 1) }
        have ⟨haddr_lt, hlen_lt⟩ := hfit (reg, isW) List.mem_cons_self
        have hda : d.addr.toNat = reg.addr :=
          Nat.mod_eq_of_lt haddr_lt
        have hdl : d.len.toNat = reg.len :=
          Nat.mod_eq_of_lt hlen_lt
        have hnext_d : d.next.toNat = idx + 1 := by
          dsimp only [d]; rw [BitVec.toNat_ofNat]
          exact Nat.mod_eq_of_lt (by rw [hlen2] at hbound; unfold U16_MOD at hbound; omega)
        have hd_in : (idx, d) ∈ allIndDescs := hsub (idx, d) List.mem_cons_self
        have hrd := oracleOfSplitList_of_nodup_mem hnd_all hd_in step
        have hind_f : d.isIndirect = false := by
          dsimp only [d, SplitDesc.isIndirect]; cases isW <;> decide
        have hnext_t : d.hasNext = true := by
          dsimp only [d, SplitDesc.hasNext]; cases isW <;> decide
        have hisW_eq : d.isWrite = isW := by
          dsimp only [d, SplitDesc.isWrite]; cases isW <;> decide
        have hreg_eq : d.toRange = reg := by
          cases reg; simp only [SplitDesc.toRange, hda, hdl]
        unfold walkSplitIndirectTable
        rw [hlen2, ite_eq_right (by omega), hrd]
        dsimp only
        rw [hind_f, ite_eq_right Bool.false_ne_true]
        have hinOrd_f : (inOrder && d.hasNext && decide (d.next.toNat != idx + 1)) = false := by
          simp [hnext_t, hnext_d]
        rw [hinOrd_f, ite_eq_right Bool.false_ne_true]
        have hseg_ok : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true := by
          rw [hdl]
          by_cases hpos : reg.len > 0
          · rw [ite_eq_left hpos, hreg_eq]; exact hram (reg, isW) List.mem_cons_self hpos
          · exact ite_eq_right hpos
        rw [hseg_ok]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hraw_f : (seenWrite && !d.isWrite &&
            (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false := by
          rw [hisW_eq]
          cases hsw_b : seenWrite
          · simp
          · have hw_t : isW = true := hsw hsw_b (reg, isW) List.mem_cons_self
            simp [hw_t]
        rw [hraw_f, ite_eq_right Bool.false_ne_true]
        have htot_ok : ¬ (totalBytes + d.len.toNat > U32_MOD) := by
          rw [hdl]
          simp only [List.map_cons, List.sum_cons] at htot ⊢
          omega
        rw [ite_eq_right htot_ok, hnext_t, ite_eq_left rfl]
        rcases List.pairwise_cons.mp hord with ⟨hord_hd, hord_tl⟩
        have htot_eq : idx + (tlSegs.length + 2) = (idx + 1) + (sg2 :: tlSegs).length := by
          simp; omega
        rw [htot_eq]
        have hih := ih (idx + 1) fuel' (step + 1)
          (seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
          (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc)
          (if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc)
          (totalBytes + d.len.toNat)
          (by simp)
          (by simp at hfuel; omega)
          (by rw [hlen2] at hbound; simp only [List.length_cons] at hbound ⊢; omega)
          (fun x hx => hfit x (List.mem_cons_of_mem _ hx))
          (fun p hp => by
            have hlen1 : (sg2 :: tlSegs).length = tlSegs.length + 1 := rfl
            rw [hlen1, ← hrng_tail] at hp
            exact hsub p (List.mem_cons_of_mem _ hp))
          (fun x hx => hram x (List.mem_cons_of_mem _ hx))
          (fun hsw' x hx => by
            rcases Bool.or_eq_true_iff.mp hsw' with hsw0 | hw_now
            · exact hsw hsw0 x (List.mem_cons_of_mem _ hx)
            · have hisW_t : isW = true := by
                rw [← hisW_eq]; exact (Bool.and_eq_true_iff.mp hw_now).1
              exact hord_hd x hx hisW_t)
          hord_tl
          (by rw [hdl]; simp only [List.map_cons, List.sum_cons] at htot ⊢; omega)
        rw [hnext_d, hih]
        congr 1
        rw [hisW_eq, hreg_eq, hdl]
        cases isW <;> by_cases hp : reg.len > 0 <;>
          simp [hp, List.filter_cons, List.map_cons, List.sum_cons, List.length_cons,
                List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- **Genuine Split Driver → Device 1-Level Indirect Chain Acceptance (§2.7.5.3.1, §2.7.5.3.2)**:
    Every 1-level `VIRTIO_F_INDIRECT_DESC` Split table constructed by `splitDrvPublishIndirect`
    is accepted by the Device's `chainSpecWithIndirect` across every `pol : QueuePolicy`. -/
@[oasis_helper] theorem splitDrvIndirectChain_accepted
    (pol : QueuePolicy) (cfg : VqConfig) (ram : RamLayout)
    (headSlot : Nat) (indTableAddr : Addr) (readable writable : List GuestRange)
    (hfeat : cfg.features.indirectDesc = true)
    (hhead_lt : headSlot < cfg.size)
    (hcnt_pos : readable.length + writable.length > 0)
    (hcnt_le : readable.length + writable.length ≤ cfg.size)
    (hsz : cfg.size ≤ MAX_QUEUE_SIZE)
    (hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true)
    (hram_r : ∀ r ∈ readable, r.len > 0 → ram.validRange r = true)
    (hram_w : ∀ w ∈ writable, w.len > 0 → ram.validRange w = true)
    (hfit_r : ∀ r ∈ readable, r.addr < U64_MOD ∧ r.len < U32_MOD)
    (hfit_w : ∀ w ∈ writable, w.addr < U64_MOD ∧ w.len < U32_MOD)
    (htot : (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum ≤
      U32_MOD) :
    let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
    let entryCount := segs.length
    let ptrDesc : SplitDesc := {
      addr := BitVec.ofNat 64 indTableAddr, len := BitVec.ofNat 32 (16 * entryCount),
      flags := VIRTQ_DESC_F_INDIRECT, next := 0 }
    let indDescs := splitDrvBuildDirectChainAux (List.range entryCount) segs
    chainSpecWithIndirect pol.chainPolicy cfg ram
      (oracleOfSplitList [(headSlot, ptrDesc)]) (oracleOfSplitList indDescs) headSlot =
      .ok {
        readable            := readable.filter (fun r => r.len > 0)
        writable            := writable.filter (fun w => w.len > 0)
        totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
        stepsVisited        := readable.length + writable.length
        indirectTableRange := some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩
      } := by
  intro segs entryCount ptrDesc indDescs
  obtain ⟨hslen, hflt_r, hflt_w, hsum, hpai⟩ := taggedSegs_props readable writable
  change entryCount = readable.length + writable.length at hslen
  have hptr_addr_lt : indTableAddr < U64_MOD := by
    have hcov := RamLayout.validRange_sound hind_ram
    have hwf := Strong.covers_wf_of_pos hcov (by dsimp; omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hcnt_pos)) hwf
  have hptr_len_lt : 16 * entryCount < U32_MOD := by
    unfold MAX_QUEUE_SIZE at hsz; unfold U32_MOD; omega
  have hpda : ptrDesc.addr.toNat = indTableAddr :=
    Nat.mod_eq_of_lt hptr_addr_lt
  have hpdl : ptrDesc.len.toNat = 16 * entryCount :=
    Nat.mod_eq_of_lt hptr_len_lt
  unfold chainSpecWithIndirect
  cases hszEq : cfg.size with
  | zero => rw [hszEq] at hhead_lt; omega
  | succ szPred =>
    unfold walkSplitChainWithIndirect
    dsimp +instances only [splitDescStride_eq]
    rw [← hszEq, ite_eq_right (by omega)]
    have hrd0 : oracleOfSplitList [(headSlot, ptrDesc)] 0 headSlot = some ptrDesc := by
      unfold oracleOfSplitList; simp [List.find?]
    rw [hrd0]; dsimp only
    have hind_t : ptrDesc.isIndirect = true := by
      dsimp only [ptrDesc, SplitDesc.isIndirect]; decide
    have hnext_f : ptrDesc.hasNext = false := by
      dsimp only [ptrDesc, SplitDesc.hasNext]; decide
    rw [hind_t, ite_eq_left rfl, hfeat]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [hnext_f, ite_eq_right Bool.false_ne_true]
    have hlen_bad : (ptrDesc.len.toNat == 0 || ptrDesc.len.toNat % 16 != 0) = false := by
      rw [hpdl, hslen]
      simp; omega
    rw [hlen_bad, ite_eq_right Bool.false_ne_true]
    have hptr_reg : ptrDesc.toRange = ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ := by
      simp only [SplitDesc.toRange, hpda, hpdl, hslen]
    rw [hptr_reg, hind_ram]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hdiv : ptrDesc.len.toNat / 16 = entryCount := by rw [hpdl]; omega
    have hmin : min cfg.size entryCount = entryCount := by
      rw [hslen]; exact Nat.min_eq_right hcnt_le
    rw [hdiv, hmin]
    have hrng0 : (List.range entryCount).map (· + 0) = List.range entryCount := by
      simp [Nat.add_zero]
    have hind_fst : indDescs.map Prod.fst = List.range entryCount :=
      splitDrvBuildDirectChainAux_map_fst (by simp [entryCount])
    have hwalk := splitDrvIndirectTable_walk_accepted
      pol.chainPolicy ram cfg.features.inOrder indDescs segs 0 entryCount 1 false [] [] 0
      (by intro hnil; have h0 : entryCount = 0 := by simp [entryCount, hnil]
          omega)
      (Nat.le_refl _)
      (by unfold MAX_QUEUE_SIZE at hsz; unfold U16_MOD; omega)
      (fun sg hsg => by
        rcases List.mem_append.mp hsg with hr | hw
        · rcases List.mem_map.mp hr with ⟨r, hr_m, rfl⟩; exact hfit_r r hr_m
        · rcases List.mem_map.mp hw with ⟨w, hw_m, rfl⟩; exact hfit_w w hw_m)
      (by rw [hind_fst]; exact List.nodup_range)
      (by rw [hrng0]; exact fun _ hp => hp)
      (fun sg hsg hpos => by
        rcases List.mem_append.mp hsg with hr | hw
        · rcases List.mem_map.mp hr with ⟨r, hr_m, rfl⟩; exact hram_r r hr_m hpos
        · rcases List.mem_map.mp hw with ⟨w, hw_m, rfl⟩; exact hram_w w hw_m hpos)
      (fun h => False.elim (Bool.noConfusion h))
      hpai
      (by rw [Nat.zero_add, hsum]; exact htot)
    simp only [Nat.zero_add] at hwalk
    dsimp only [entryCount] at hwalk ⊢
    rw [hwalk]
    dsimp only
    rw [hflt_r, hflt_w, hsum]
    have hslen' : segs.length = readable.length + writable.length := hslen
    rw [hslen']
    congr 1
    simp [Nat.add_comm]

@[oasis_helper] theorem splitDrvBufferPolicyOk_unpack
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    {active : List SplitDrvActiveReq} {descCount : Nat}
    {readable writable : List GuestRange} {indRegOpt : Option GuestRange}
    (h : splitDrvBufferPolicyOk pol ram cfg active descCount readable writable indRegOpt = true) :
    let effRead := readable.filter (fun r => r.len > 0)
    let effWrite := writable.filter (fun w => w.len > 0)
    let totalBytes := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
    let writableCap := (effWrite.map GuestRange.len).sum
    (∀ r ∈ readable, r.len > 0 → ram.validRange r = true) ∧
    (∀ w ∈ writable, w.len > 0 → ram.validRange w = true) ∧
    totalBytes ≤ U32_MOD ∧
    writableCap < U32_MOD ∧
    deviceChainLimitOk pol.maxChainDescriptors descCount = true ∧
    (pol.forbidBufferRingAliasing = true →
      allDisjointFrom (effRead ++ effWrite) cfg.splitDescArea = true ∧
      allDisjointFrom (effRead ++ effWrite) cfg.splitAvailArea = true ∧
      allDisjointFrom (effRead ++ effWrite) cfg.splitUsedArea = true ∧
      splitIndirectTableRingDisjoint cfg indRegOpt = true) ∧
    (pol.forbidBufferSelfAliasing = true →
      chainWritableNoSelfAlias effRead effWrite = true ∧
      indirectTableWritableDisjoint effWrite indRegOpt = true ∧
      splitDrvCrossActiveNoAlias active effRead effWrite indRegOpt = true) := by
  unfold splitDrvBufferPolicyOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨hr_all, hw_all⟩, _⟩, _⟩, htot⟩, hcap⟩, hlim⟩, hring⟩, hself⟩
  refine ⟨?_, ?_, htot, hcap, hlim, ?_, ?_⟩
  · intro r hr hpos
    exact List.all_eq_true.mp hr_all r (List.mem_filter.mpr ⟨hr, decide_eq_true hpos⟩)
  · intro w hw hpos
    exact List.all_eq_true.mp hw_all w (List.mem_filter.mpr ⟨hw, decide_eq_true hpos⟩)
  · intro hrb
    rw [hrb] at hring
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hring
    exact ⟨hring.1.1.1, hring.1.1.2, hring.1.2, hring.2⟩
  · intro hsb
    rw [hsb] at hself
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hself
    exact ⟨hself.1.1, hself.1.2, hself.2⟩

@[oasis_helper] theorem splitDrvBufferPolicyOk_descBounds
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    {active : List SplitDrvActiveReq} {descCount : Nat}
    {readable writable : List GuestRange} {indRegOpt : Option GuestRange}
    (h : splitDrvBufferPolicyOk pol ram cfg active descCount readable writable indRegOpt = true) :
    (∀ r ∈ readable, r.addr < U64_MOD ∧ r.len < U32_MOD) ∧
    (∀ w ∈ writable, w.addr < U64_MOD ∧ w.len < U32_MOD) := by
  unfold splitDrvBufferPolicyOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, hfit_r⟩, hfit_w⟩, _⟩, _⟩, _⟩, _⟩, _⟩
  exact ⟨hfit_r, hfit_w⟩

/-! ## 3. Closed-Loop Split specification Inductive Invariant (`SplitCoupledInv`) -/

/-- Ghost record for an unpopped Split request staged in `avail.ring[A .. P)`. -/
structure SplitUnpoppedEntry where
  req        : SplitDrvActiveReq
  vc         : ValidatedChain
  chainDescs : List (Nat × SplitDesc)
  indDescs   : List (Nat × SplitDesc)

/-- Pairwise buffer/indirect-table non-aliasing between an active request `r` and a candidate
    validated chain `vc` (`AMB-07`). -/
def splitPairNoAlias (r : SplitDrvActiveReq) (vc : ValidatedChain) : Prop :=
  vc.writable.all (fun w => allDisjointFrom (r.readable ++ r.writable) w) = true ∧
  r.writable.all (fun w =>
    allDisjointFrom (vc.readable ++ vc.writable) w &&
    indirectTableWritableDisjoint [w] vc.indirectTableRange) = true

@[oasis_helper] theorem splitDrvCrossActiveNoAlias_unpack {active : List SplitDrvActiveReq} {vc : ValidatedChain}
    (h : splitDrvCrossActiveNoAlias active vc.readable vc.writable vc.indirectTableRange = true) :
    indirectTableWritableDisjoint vc.readable vc.indirectTableRange = true ∧
    ∀ r ∈ active, splitPairNoAlias r vc := by
  unfold splitDrvCrossActiveNoAlias at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  intro r hr
  have hr' := List.all_eq_true.mp h2 r hr
  rcases Bool.and_eq_true_iff.mp hr' with ⟨hr1, hr2⟩
  refine ⟨?_, hr2⟩
  rw [List.all_eq_true]
  intro w hw
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr1 w hw)).1

@[oasis_helper] theorem splitCrossReqNoAlias_of_pairs
    {inFlightPairs : List (SplitDrvActiveReq × SplitInFlightReq)} {vc : ValidatedChain}
    (hind : indirectTableWritableDisjoint vc.readable vc.indirectTableRange = true)
    (hmatch : ∀ p ∈ inFlightPairs, p.1.readable = p.2.readable ∧ p.1.writable = p.2.writable)
    (hpairs : ∀ p ∈ inFlightPairs, splitPairNoAlias p.1 vc) :
    splitCrossReqNoAlias (inFlightPairs.map Prod.snd) vc = true := by
  unfold splitCrossReqNoAlias
  simp only [Bool.and_eq_true, hind, true_and, List.all_map, List.all_eq_true]
  intro p hp
  have ⟨hrd, hwr⟩ := hmatch p hp
  have ⟨hp1, hp2⟩ := hpairs p hp
  simp only [Function.comp_apply, Bool.and_eq_true, ← hrd, ← hwr]
  exact ⟨hp1, hp2⟩

/-- Witnessed 3-stage pipeline state `(completedPairs, inFlightPairs, unpopped)` underlying
    `SplitCoupledInv`. -/
structure SplitCoupledWitness (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld) where
  completedPairs : List (SplitDrvActiveReq × UsedElem)
  inFlightPairs  : List (SplitDrvActiveReq × SplitInFlightReq)
  unpopped       : List SplitUnpoppedEntry
  comp_len       : completedPairs.length = w.totalCompleted - w.totalConsumed
  inflight_eq    : w.dev.inFlight = inFlightPairs.map Prod.snd
  inflight_len   : inFlightPairs.length = w.totalPopped - w.totalCompleted
  unpopped_len   : unpopped.length = w.totalPublished - w.totalPopped
  inflight_match : ∀ p ∈ inFlightPairs,
    p.1.headIdx = p.2.headIdx ∧
    p.1.readable = p.2.readable ∧
    p.1.writable = p.2.writable ∧
    p.1.writableCap = p.2.writableCap
  all_nodup :
    (((completedPairs.map Prod.fst ++ inFlightPairs.map Prod.fst ++ unpopped.map (·.req)).map
      (fun r => r.headIdx.toNat))).Nodup
  active_nodup : (w.drv.activeReqs.map (fun r => r.headIdx.toNat)).Nodup
  active_len   :
    w.drv.activeReqs.length =
      (completedPairs.map Prod.fst ++ inFlightPairs.map Prod.fst ++ unpopped.map (·.req)).length
  active_mem   :
    ∀ r, r ∈ w.drv.activeReqs ↔
      r ∈ (completedPairs.map Prod.fst ++ inFlightPairs.map Prod.fst ++ unpopped.map (·.req))
  slots_free_disj :
    ∀ r ∈ w.drv.activeReqs, ∀ s ∈ r.slots, s ∉ w.drv.freeSlots
  slots_pairwise_disj :
    ∀ r₁ ∈ w.drv.activeReqs, ∀ r₂ ∈ w.drv.activeReqs, r₁ ≠ r₂ →
      ∀ s ∈ r₁.slots, s ∉ r₂.slots
  heads_ok :
    ∀ r ∈ w.drv.activeReqs,
      r.headIdx.toNat ∈ r.slots ∧
      r.slots.Nodup ∧
      (∀ s ∈ r.slots, s < w.dev.cfg.size) ∧
      r.writableCap < U32_MOD
  unpopped_ok :
    ∀ (j : Nat) (hj : j < unpopped.length),
      let e := unpopped[j]'hj
      w.ring.availRing[(w.totalPopped + j) % w.dev.cfg.size]? = some e.req.headIdx ∧
      e.chainDescs.map Prod.fst = e.req.slots ∧
      (∀ p ∈ e.chainDescs, w.ring.descTable[p.1]? = some p.2) ∧
      lookupIndTable w.ring.indTables e.req.headIdx.toNat = e.indDescs ∧
      chainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
        (oracleOfSplitList e.chainDescs) (oracleOfSplitList e.indDescs) e.req.headIdx.toNat = .ok e.vc ∧
      e.req.readable = e.vc.readable ∧
      e.req.writable = e.vc.writable ∧
      e.req.writableCap = (e.vc.writable.map GuestRange.len).sum ∧
      e.req.indirectTableRange = e.vc.indirectTableRange ∧
      deviceChainLimitOk pol.maxChainDescriptors e.vc.stepsVisited = true ∧
      (pol.forbidBufferRingAliasing = true →
        splitChainRingDisjoint w.dev.cfg e.vc = true ∧
        splitIndirectTableRingDisjoint w.dev.cfg e.vc.indirectTableRange = true) ∧
      (pol.forbidBufferSelfAliasing = true →
        chainWritableNoSelfAlias e.vc.readable e.vc.writable = true ∧
        indirectTableWritableDisjoint e.vc.writable e.vc.indirectTableRange = true ∧
        indirectTableWritableDisjoint e.vc.readable e.vc.indirectTableRange = true ∧
        (∀ (k : Nat) (hk : k < j), splitPairNoAlias (unpopped[k]'(Nat.lt_trans hk hj)).req e.vc) ∧
        (∀ p ∈ inFlightPairs, splitPairNoAlias p.1 e.vc))
  completed_ok :
    ∀ (j : Nat) (hj : j < completedPairs.length),
      let p := completedPairs[j]'hj
      w.ring.usedRing[(w.totalConsumed + j) % w.dev.cfg.size]? = some p.2 ∧
      p.2.id = p.1.headIdx.zeroExtend 32 ∧
      p.2.len.toNat ≤ p.1.writableCap

/-- Global closed-loop inductive invariant of the Split Virtqueue specification system. -/
structure SplitCoupledInv (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld) : Prop where
  cfg_eq           : w.drv.cfg = w.dev.cfg
  wf               : w.dev.cfg.splitWF ram = true
  desc_len         : w.ring.descTable.length = w.dev.cfg.size
  avail_len        : w.ring.availRing.length = w.dev.cfg.size
  used_len         : w.ring.usedRing.length = w.dev.cfg.size
  no_fault         : w.dev.needsReset = false ∧ w.dev.faultReason = none
  avail_flags_ok   : SplitDriverAvailFlagsOk w.dev.cfg.features w.ring.availFlags
  used_flags_ok    : SplitDeviceUsedFlagsOk w.dev.cfg.features w.ring.usedFlags
  free_nodup       : w.drv.freeSlots.Nodup
  free_bounds      : ∀ s ∈ w.drv.freeSlots, s < w.dev.cfg.size
  free_plus_active : w.drv.freeSlots.length +
                       (w.drv.activeReqs.map (fun r => r.slots.length)).sum = w.dev.cfg.size
  c_le_u           : w.totalConsumed ≤ w.totalCompleted
  u_le_a           : w.totalCompleted ≤ w.totalPopped
  a_le_p           : w.totalPopped ≤ w.totalPublished
  p_le_cap         : w.totalPublished ≤ w.totalConsumed + w.dev.cfg.size
  drv_avail_eq     : w.drv.availIdxShadow = BitVec.ofNat 16 w.totalPublished
  ring_avail_eq    : w.ring.availIdx = BitVec.ofNat 16 w.totalPublished
  dev_avail_eq     : w.dev.nextAvail = BitVec.ofNat 16 w.totalPopped
  dev_used_eq      : w.dev.nextUsed = BitVec.ofNat 16 w.totalCompleted
  ring_used_eq     : w.ring.usedIdx = BitVec.ofNat 16 w.totalCompleted
  drv_used_eq      : w.drv.lastSeenUsed = BitVec.ofNat 16 w.totalConsumed
  witness          : Nonempty (SplitCoupledWitness pol ram w)

/-- Initial Split Virtqueue world satisfies `SplitCoupledInv` for every `pol : QueuePolicy`. -/
@[oasis_helper] theorem initSplitCoupledWorld_inv (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (hwf : cfg.splitWF ram = true) :
    SplitCoupledInv pol ram (initSplitCoupledWorld cfg) := by
  refine {
    cfg_eq := rfl
    wf := hwf
    desc_len := by simp [initSplitCoupledWorld, initSplitSharedRing, initSplitDevState]
    avail_len := by simp [initSplitCoupledWorld, initSplitSharedRing, initSplitDevState]
    used_len := by simp [initSplitCoupledWorld, initSplitSharedRing, initSplitDevState]
    no_fault := ⟨rfl, rfl⟩
    avail_flags_ok := by
      unfold SplitDriverAvailFlagsOk initSplitCoupledWorld initSplitSharedRing initSplitDevState
      cases cfg.features.eventIdx <;> simp
    used_flags_ok := by
      unfold SplitDeviceUsedFlagsOk initSplitCoupledWorld initSplitSharedRing initSplitDevState
      cases cfg.features.eventIdx <;> simp
    free_nodup := List.nodup_range
    free_bounds := by
      intro s hs
      simpa [initSplitCoupledWorld, initSplitDriverState, initSplitDevState] using hs
    free_plus_active := by simp [initSplitCoupledWorld, initSplitDriverState, initSplitDevState]
    c_le_u := Nat.le_refl 0
    u_le_a := Nat.le_refl 0
    a_le_p := Nat.le_refl 0
    p_le_cap := Nat.zero_le _
    drv_avail_eq := rfl
    ring_avail_eq := rfl
    dev_avail_eq := rfl
    dev_used_eq := rfl
    ring_used_eq := rfl
    drv_used_eq := rfl
    witness := ⟨{
      completedPairs := []
      inFlightPairs := []
      unpopped := []
      comp_len := rfl
      inflight_eq := rfl
      inflight_len := rfl
      unpopped_len := rfl
      inflight_match := by intro p hp; cases hp
      all_nodup := List.nodup_nil
      active_nodup := List.nodup_nil
      active_len := rfl
      active_mem := by intro r; simp [initSplitCoupledWorld, initSplitDriverState]
      slots_free_disj := by intro r hr; cases hr
      slots_pairwise_disj := by intro r1 hr1; cases hr1
      heads_ok := by intro r hr; cases hr
      unpopped_ok := by intro j hj; cases hj
      completed_ok := by intro j hj; cases hj
    }⟩
  }

/-! ## 4. Split Driver Publish Completeness Theorems (§2.7.13.1, §2.7.5.3.1) -/

@[oasis_helper] theorem splitCoupled_activeReqs_lt_size_of_free_pos
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    (hinv : SplitCoupledInv pol ram w) (hfree_pos : 0 < w.drv.freeSlots.length) :
    w.drv.activeReqs.length < w.dev.cfg.size := by
  rcases hinv.witness with ⟨wit⟩
  have hact_le_sum : w.drv.activeReqs.length ≤
      (w.drv.activeReqs.map (fun r => r.slots.length)).sum := by
    apply sum_pos_length_le (fun r => r.slots.length) w.drv.activeReqs
    intro r hr
    obtain ⟨hin, _, _, _⟩ := wit.heads_ok r hr
    cases hs : r.slots with
    | nil => rw [hs] at hin; cases hin
    | cons _ _ => simp
  have hsum := hinv.free_plus_active
  omega

/-- **Split Driver Direct Publish Completeness (§2.7.13.1, §2.7.5.2)**:
    In any reachable `SplitCoupledInv` world `w`, every non-empty `(readable, writable)` request
    satisfying pure Driver-local `splitDrvBufferPolicyOk` with sufficient free descriptor slots
    succeeds (`some (ring', drv', req)`). -/
@[oasis_helper] theorem splitDrvPublishDirectBuffer_complete
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (readable writable : List GuestRange)
    (hinv : SplitCoupledInv pol ram w)
    (hne : 0 < readable.length + writable.length)
    (hfree : readable.length + writable.length ≤ w.drv.freeSlots.length)
    (hinOrd : w.drv.cfg.features.inOrder = true →
      ∃ s0 ∈ w.drv.freeSlots,
        ∀ s ∈ packedChainSlots w.drv.cfg.size s0 (readable.length + writable.length),
          s ∈ w.drv.freeSlots)
    (hbuf : splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable none = true) :
    ∃ ring' drv' req,
      splitDrvPublishDirectBuffer pol ram w.ring w.drv readable writable = some (ring', drv', req) ∧
      req.readable = readable.filter (fun r => r.len > 0) ∧
      req.writable = writable.filter (fun w => w.len > 0) := by
  have ⟨hsz_pos, _⟩ := splitWF_size_bounds hinv.wf
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  have hseg_len : segs.length = readable.length + writable.length := by simp [segs]
  have hfree_pos : 0 < w.drv.freeSlots.length := by omega
  have hact_lt : w.drv.activeReqs.length < w.dev.cfg.size :=
    splitCoupled_activeReqs_lt_size_of_free_pos hinv hfree_pos
  have hsum := hinv.free_plus_active
  have hneeded_le_sz : segs.length ≤ w.dev.cfg.size := by rw [hseg_len]; omega
  unfold splitDrvPublishDirectBuffer
  dsimp only
  have hg1_f : ¬ ((w.drv.cfg.size == 0 || decide (w.drv.cfg.size > MAX_QUEUE_SIZE) ||
      segs.length == 0 || decide (segs.length > w.drv.cfg.size) ||
      decide (w.drv.activeReqs.length ≥ w.drv.cfg.size)) = true) := by
    rw [hinv.cfg_eq, hseg_len]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    rw [hseg_len] at hneeded_le_sz
    omega
  rw [ite_eq_right hg1_f]
  have hbuf_f : ¬ ((!splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs segs.length
      readable writable none) = true) := by
    rw [hseg_len, hbuf]; decide
  cases hio : w.drv.cfg.features.inOrder
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hnot_lt : ¬ ((decide (w.drv.freeSlots.length < segs.length) ||
        !(w.drv.freeSlots.take segs.length).all (fun s => decide (s < w.drv.cfg.size))) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_false]
      intro h
      rcases h with hlt | ⟨s, hs, hge⟩
      · rw [hseg_len] at hlt; omega
      · have hs_lt : s < w.dev.cfg.size := hinv.free_bounds s (List.mem_of_mem_take hs)
        rw [hinv.cfg_eq] at hge
        exact hge hs_lt
    rw [ite_eq_right hnot_lt]
    cases htk : w.drv.freeSlots.take segs.length with
    | nil =>
      have htl := congrArg List.length htk
      rw [List.length_take] at htl
      simp only [List.length_nil] at htl
      rw [hseg_len] at htl; omega
    | cons headSlot tlSlots =>
      dsimp only
      rw [ite_eq_right hbuf_f]
      exact ⟨_, _, _, rfl, rfl, rfl⟩
  · simp only [↓reduceIte]
    obtain ⟨s0, hs0_in, hrun_in⟩ := hinOrd hio
    let p := fun x =>
      decide (x < w.drv.cfg.size) &&
      (packedChainSlots w.drv.cfg.size x segs.length).all (fun s => w.drv.freeSlots.contains s)
    have hp_s0 : p s0 = true := by
      dsimp only [p]
      rw [hinv.cfg_eq, hseg_len]
      have hs0_lt : s0 < w.dev.cfg.size := hinv.free_bounds s0 hs0_in
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.contains_iff_mem]
      refine ⟨hs0_lt, ?_⟩
      intro s hs; rw [← hinv.cfg_eq] at hs; exact hrun_in s hs
    have hisSome : (w.drv.freeSlots.find? p).isSome = true :=
      List.find?_isSome.mpr ⟨s0, hs0_in, hp_s0⟩
    cases hf : w.drv.freeSlots.find? p with
    | none => rw [hf] at hisSome; cases hisSome
    | some s1 =>
      dsimp only
      cases hpc : packedChainSlots w.drv.cfg.size s1 segs.length with
      | nil =>
        have htl := congrArg List.length hpc
        rw [hinv.cfg_eq, packedChainSlots_length hsz_pos, hseg_len] at htl
        change readable.length + writable.length = 0 at htl
        omega
      | cons headSlot tlSlots =>
        dsimp only
        rw [ite_eq_right hbuf_f]
        exact ⟨_, _, _, rfl, rfl, rfl⟩

private theorem splitDrvPublishDirectBuffer_rejects_oob_freeSlot :
    let cfg : VqConfig := { size := 8, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000 }
    let ram : RamLayout := { ranges := [⟨0x0, 0x100000⟩] }
    let ring := initSplitSharedRing cfg
    let drv : SplitDriverState := { initSplitDriverState cfg with freeSlots := [U16_MOD, 1] }
    splitDrvPublishDirectBuffer QueuePolicy.oasisStrict ram ring drv [⟨0x10000, 16⟩] [] = none := by
  decide

/-- **Split Driver 1-Level Indirect Publish Completeness (§2.7.5.3.1, §2.7.13.1)**:
    In any reachable `SplitCoupledInv` world `w` with `VIRTIO_F_INDIRECT_DESC` negotiated and at
    least one free direct descriptor slot, every valid `(indTableAddr, readable, writable)` request
    satisfying `splitDrvBufferPolicyOk` succeeds (`some (ring', drv', req)`). -/
@[oasis_helper] theorem splitDrvPublishIndirect_complete
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (indTableAddr : Addr) (readable writable : List GuestRange)
    (hinv : SplitCoupledInv pol ram w)
    (hfeat : w.drv.cfg.features.indirectDesc = true)
    (hfree : w.drv.freeSlots ≠ [])
    (hcnt_pos : 0 < readable.length + writable.length)
    (hcnt_le : readable.length + writable.length ≤ w.drv.cfg.size)
    (hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true)
    (hbuf : splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable
              (some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩) = true) :
    ∃ ring' drv' req,
      splitDrvPublishIndirect pol ram w.ring w.drv indTableAddr readable writable =
        some (ring', drv', req) ∧
      req.readable = readable.filter (fun r => r.len > 0) ∧
      req.writable = writable.filter (fun w => w.len > 0) ∧
      req.indirectTableRange = some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  cases hfl : w.drv.freeSlots with
  | nil => exact absurd hfl hfree
  | cons headSlot restFree =>
    have hfree_pos : 0 < w.drv.freeSlots.length := by rw [hfl]; simp
    have hact_lt : w.drv.activeReqs.length < w.dev.cfg.size :=
      splitCoupled_activeReqs_lt_size_of_free_pos hinv hfree_pos
    have hhead_in : headSlot ∈ w.drv.freeSlots := by rw [hfl]; exact List.mem_cons_self
    have hhead_lt : headSlot < w.drv.cfg.size := by
      rw [hinv.cfg_eq]; exact hinv.free_bounds headSlot hhead_in
    unfold splitDrvPublishIndirect
    dsimp +instances only [splitDescStride_eq]
    have hlen_eq : (readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))).length =
        readable.length + writable.length := by simp
    rw [hlen_eq]
    have hg1_f : ¬ ((!w.drv.cfg.features.indirectDesc || w.drv.cfg.size == 0 ||
        decide (w.drv.cfg.size > MAX_QUEUE_SIZE) ||
        (readable.length + writable.length == 0) ||
        decide (readable.length + writable.length > w.drv.cfg.size) ||
        decide (w.drv.activeReqs.length ≥ w.drv.cfg.size)) = true) := by
      rw [hfeat, hinv.cfg_eq]
      rw [hinv.cfg_eq] at hcnt_le
      simp only [Bool.or_eq_true, Bool.not_true, Bool.false_eq_true, false_or, beq_iff_eq, decide_eq_true_eq]
      omega
    rw [ite_eq_right hg1_f, hfl]
    dsimp only
    have hg2_f : ¬ ((decide (headSlot ≥ w.drv.cfg.size) ||
        w.drv.activeReqs.any (fun r => r.headIdx.toNat == headSlot)) = true) := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rintro (hge | hany)
      · omega
      · rcases List.any_eq_true.mp hany with ⟨r, hr, hbeq⟩
        have heq := beq_iff_eq.mp hbeq
        obtain ⟨hin_r, _, _, _⟩ := wit.heads_ok r hr
        rw [heq] at hin_r
        exact wit.slots_free_disj r hr headSlot hin_r hhead_in
    rw [ite_eq_right hg2_f]
    have hg3_f : ¬ ((!ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ ||
        !splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
          (readable.length + writable.length) readable writable
          (some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩)) = true) := by
      rw [hind_ram, hbuf]; decide
    rw [ite_eq_right hg3_f]
    exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

/-! ## 5. Step Preservation Lemmas for `SplitCoupledInv` -/

private theorem splitPublishCore_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {headSlot : Nat} {slots : List Nat}
    {chainDescs indDescs : List (Nat × SplitDesc)}
    {readable writable : List GuestRange} {indRegOpt : Option GuestRange}
    (hinv : SplitCoupledInv pol ram w)
    (hact_lt : w.drv.activeReqs.length < w.dev.cfg.size)
    (hhead_mem : headSlot ∈ slots)
    (hslots_nd : slots.Nodup)
    (hslots_free : ∀ s ∈ slots, s ∈ w.drv.freeSlots ∧ s < w.dev.cfg.size)
    (hcd_fst : chainDescs.map Prod.fst = slots)
    (hbuf : splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable indRegOpt = true)
    (hcs : chainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
             (oracleOfSplitList chainDescs) (oracleOfSplitList indDescs) headSlot =
             .ok {
               readable            := readable.filter (fun r => r.len > 0)
               writable            := writable.filter (fun w => w.len > 0)
               totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
               stepsVisited        := readable.length + writable.length
               indirectTableRange := indRegOpt
             }) :
    let effRead := readable.filter (fun r => r.len > 0)
    let effWrite := writable.filter (fun w => w.len > 0)
    let writableCap := (effWrite.map GuestRange.len).sum
    let headU16 := BitVec.ofNat 16 headSlot
    let availSlot := w.drv.availIdxShadow.toNat % w.drv.cfg.size
    let nextAvailIdx := w.drv.availIdxShadow + 1
    let ring' : SplitSharedRing := {
      w.ring with
      descTable := writeIndexedEntries w.ring.descTable chainDescs
      indTables := setIndTable w.ring.indTables headSlot indDescs
      availRing := w.ring.availRing.set availSlot headU16
      availIdx  := nextAvailIdx
    }
    let req0 : SplitDrvActiveReq := {
      headIdx             := headU16
      slots               := slots
      readable            := effRead
      writable            := effWrite
      writableCap         := writableCap
      indirectTableRange := indRegOpt
    }
    let drv' : SplitDriverState := {
      w.drv with
      availIdxShadow      := nextAvailIdx
      publishedSinceNotify := w.drv.publishedSinceNotify + 1
      freeSlots           := w.drv.freeSlots.filter (fun s => !slots.contains s)
      activeReqs          := w.drv.activeReqs ++ [req0]
    }
    SplitCoupledInv pol ram
      { w with ring := ring', drv := drv', totalPublished := w.totalPublished + 1 } := by
  intro effRead effWrite writableCap headU16 availSlot nextAvailIdx ring' req0 drv'
  rcases hinv.witness with ⟨wit⟩
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  obtain ⟨_, _, _, hcap_lt, hlim_ok, hring_ok, hself_ok⟩ := splitDrvBufferPolicyOk_unpack hbuf
  have hhead_lt : headSlot < w.dev.cfg.size := (hslots_free headSlot hhead_mem).2
  have hhead_u16 : headU16.toNat = headSlot := by
    dsimp only [headU16]; simp only [BitVec.toNat_ofNat]
    unfold MAX_QUEUE_SIZE at hsz_max; omega
  have hall_len : (wit.completedPairs.map Prod.fst ++ wit.inFlightPairs.map Prod.fst ++
      wit.unpopped.map (·.req)).length = w.totalPublished - w.totalConsumed := by
    simp only [List.length_append, List.length_map, wit.comp_len, wit.inflight_len, wit.unpopped_len]
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  have hp_lt_cap : w.totalPublished < w.totalConsumed + w.dev.cfg.size := by
    have hact_lt' := hact_lt
    rw [wit.active_len, hall_len] at hact_lt'; omega
  have hdisj_active : ∀ r ∈ w.drv.activeReqs, ∀ s ∈ slots, s ∉ r.slots := fun r hr s hs hsin =>
    wit.slots_free_disj r hr s hsin (hslots_free s hs).1
  have hhead_fresh : headSlot ∉ w.drv.activeReqs.map (fun r => r.headIdx.toNat) := by
    simp only [List.mem_map]
    rintro ⟨r, hr, hr_eq⟩
    obtain ⟨hr_in, _, _, _⟩ := wit.heads_ok r hr
    rw [hr_eq] at hr_in
    exact hdisj_active r hr headSlot hhead_mem hr_in
  let vc : ValidatedChain := {
    readable            := effRead
    writable            := effWrite
    totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
    stepsVisited        := readable.length + writable.length
    indirectTableRange := indRegOpt
  }
  let newEntry : SplitUnpoppedEntry := {
    req        := req0
    vc         := vc
    chainDescs := chainDescs
    indDescs   := indDescs
  }
  refine {
    cfg_eq := hinv.cfg_eq
    wf := hinv.wf
    desc_len := by dsimp only [ring']; simp [writeIndexedEntries_length, hinv.desc_len]
    avail_len := by dsimp only [ring']; simp [hinv.avail_len]
    used_len := hinv.used_len
    no_fault := hinv.no_fault
    avail_flags_ok := hinv.avail_flags_ok
    used_flags_ok := hinv.used_flags_ok
    free_nodup := hinv.free_nodup.filter _
    free_bounds := fun s hs => hinv.free_bounds s (List.mem_filter.mp hs).1
    free_plus_active := by
      dsimp only [drv', req0]
      simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
      have hfilt := length_filter_not_contains_add hinv.free_nodup hslots_nd
        (fun s hs => (hslots_free s hs).1)
      have hsum := hinv.free_plus_active
      omega
    c_le_u := hinv.c_le_u
    u_le_a := hinv.u_le_a
    a_le_p := by dsimp only; have := hinv.a_le_p; omega
    p_le_cap := by dsimp only; omega
    drv_avail_eq := by
      dsimp only [drv', nextAvailIdx]
      rw [hinv.drv_avail_eq]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    ring_avail_eq := by
      dsimp only [ring', nextAvailIdx]
      rw [hinv.drv_avail_eq]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    dev_avail_eq := hinv.dev_avail_eq
    dev_used_eq := hinv.dev_used_eq
    ring_used_eq := hinv.ring_used_eq
    drv_used_eq := hinv.drv_used_eq
    witness := ⟨{
      completedPairs := wit.completedPairs
      inFlightPairs := wit.inFlightPairs
      unpopped := wit.unpopped ++ [newEntry]
      comp_len := wit.comp_len
      inflight_eq := wit.inflight_eq
      inflight_len := wit.inflight_len
      unpopped_len := by
        dsimp only
        simp only [List.length_append, List.length_singleton, wit.unpopped_len]
        have := hinv.a_le_p; omega
      inflight_match := wit.inflight_match
      all_nodup := by
        have hall := wit.all_nodup
        simp only [List.map_append, List.map_singleton, ← List.append_assoc] at hall ⊢
        rw [List.nodup_append]
        refine ⟨hall, by simp [List.Nodup], ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        dsimp only [newEntry, req0] at hx
        rw [hhead_u16] at hx
        have ⟨r, hr, hrx⟩ : ∃ r ∈ (wit.completedPairs.map Prod.fst ++ wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req)),
            r.headIdx.toNat = headSlot := by
          simp only [List.mem_append] at hx ⊢
          rcases hx with (hx1 | hx2) | hx3
          · rcases List.mem_map.mp hx1 with ⟨r, hr, hrx⟩; exact ⟨r, Or.inl (Or.inl hr), hrx⟩
          · rcases List.mem_map.mp hx2 with ⟨r, hr, hrx⟩; exact ⟨r, Or.inl (Or.inr hr), hrx⟩
          · rcases List.mem_map.mp hx3 with ⟨r, hr, hrx⟩; exact ⟨r, Or.inr hr, hrx⟩
        have hr_act : r ∈ w.drv.activeReqs := (wit.active_mem r).mpr hr
        exact hhead_fresh (List.mem_map.mpr ⟨r, hr_act, hrx⟩)
      active_nodup := by
        dsimp only [drv', req0]
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨wit.active_nodup, by simp [List.Nodup], ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        rw [hhead_u16] at hx
        exact hhead_fresh hx
      active_len := by
        dsimp only [drv', newEntry]
        simp [wit.active_len, List.length_append]
        omega
      active_mem := by
        intro r
        dsimp only [drv', newEntry]
        simp only [List.mem_append, List.mem_singleton, List.map_append,
          List.map_singleton, ← List.append_assoc, wit.active_mem r, or_assoc]
      slots_free_disj := by
        dsimp only [drv', req0]
        intro r hr s hs hsin
        simp only [List.mem_filter, Bool.not_eq_true'] at hsin
        rcases List.mem_append.mp hr with hr_old | hr_new
        · exact wit.slots_free_disj r hr_old s hs hsin.1
        · simp only [List.mem_singleton] at hr_new
          subst hr_new
          have hcont : slots.contains s = true := List.contains_iff_mem.mpr hs
          rw [hcont] at hsin
          exact Bool.noConfusion hsin.2
      slots_pairwise_disj := by
        dsimp only [drv', req0]
        intro r1 hr1 r2 hr2 hne s hs1 hs2
        rcases List.mem_append.mp hr1 with hr1_old | hr1_new <;>
        rcases List.mem_append.mp hr2 with hr2_old | hr2_new
        · exact wit.slots_pairwise_disj r1 hr1_old r2 hr2_old hne s hs1 hs2
        · simp only [List.mem_singleton] at hr2_new
          subst hr2_new; exact hdisj_active r1 hr1_old s hs2 hs1
        · simp only [List.mem_singleton] at hr1_new
          subst hr1_new; exact hdisj_active r2 hr2_old s hs1 hs2
        · simp only [List.mem_singleton] at hr1_new hr2_new
          subst hr1_new; subst hr2_new; exact hne rfl
      heads_ok := by
        dsimp only [drv', req0]
        intro r hr
        rcases List.mem_append.mp hr with hr_old | hr_new
        · exact wit.heads_ok r hr_old
        · simp only [List.mem_singleton] at hr_new
          subst hr_new
          exact ⟨by rw [hhead_u16]; exact hhead_mem, hslots_nd,
            fun s hs => (hslots_free s hs).2, hcap_lt⟩
      unpopped_ok := by
        intro j hj
        dsimp only [ring', availSlot]
        simp only [List.length_append, List.length_singleton] at hj
        have havail_slot_eq : w.drv.availIdxShadow.toNat % w.drv.cfg.size =
            w.totalPublished % w.dev.cfg.size := by
          rw [hinv.cfg_eq, hinv.drv_avail_eq]
          simp only [BitVec.toNat_ofNat]
          exact splitWF_free_running_idx hinv.wf _
        by_cases hlt_u : j < wit.unpopped.length
        · rw [List.getElem_append_left hlt_u]
          have hold := wit.unpopped_ok j hlt_u
          dsimp only at hold ⊢
          rcases hold with ⟨ha_ring, hcd_slots, hcd_tbl, hind_tbl, hspec,
            hrd_eq, hwr_eq, hcap_eq, hireg_eq, hlim, hring_disj, hself_disj⟩
          have he_mem_all : (wit.unpopped[j]'hlt_u).req ∈
              (wit.completedPairs.map Prod.fst ++ wit.inFlightPairs.map Prod.fst ++
               wit.unpopped.map (·.req)) := by
            apply List.mem_append_right
            exact List.mem_map.mpr ⟨wit.unpopped[j]'hlt_u, List.getElem_mem hlt_u, rfl⟩
          have he_act : (wit.unpopped[j]'hlt_u).req ∈ w.drv.activeReqs :=
            (wit.active_mem _).mpr he_mem_all
          refine ⟨?_, hcd_slots, ?_, ?_, hspec, hrd_eq, hwr_eq, hcap_eq,
            hireg_eq, hlim, hring_disj, ?_⟩
          · rw [havail_slot_eq]
            have hne_mod : w.totalPublished % w.dev.cfg.size ≠
                (w.totalPopped + j) % w.dev.cfg.size := by
              apply Ne.symm
              apply mod_ne_of_lt_sub
              · rw [wit.unpopped_len] at hlt_u; omega
              · have := hinv.c_le_u; have := hinv.u_le_a; omega
            rw [List.getElem?_set_ne hne_mod]
            exact ha_ring
          · intro p hp
            have hp_in_e : p.1 ∈ (wit.unpopped[j]'hlt_u).req.slots := by
              rw [← hcd_slots]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
            have hp_not_slots : p.1 ∉ chainDescs.map Prod.fst := by
              rw [hcd_fst]; exact fun hs => hdisj_active _ he_act p.1 hs hp_in_e
            rw [writeIndexedEntries_getElem?_not_mem _ _ p.1 hp_not_slots]
            exact hcd_tbl p hp
          · have hne_head : headSlot ≠ (wit.unpopped[j]'hlt_u).req.headIdx.toNat := by
              intro heq_h
              obtain ⟨hin_s, _, _, _⟩ := wit.heads_ok _ he_act
              rw [← heq_h] at hin_s
              exact hdisj_active _ he_act headSlot hhead_mem hin_s
            rw [setIndTable_lookup_ne _ _ _ _ hne_head]
            exact hind_tbl
          · intro hself_pol
            obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hself_disj hself_pol
            refine ⟨hs1, hs2, hs3, ?_, hs5⟩
            intro k hk
            rw [List.getElem_append_left (Nat.lt_trans hk hlt_u)]
            exact hs4 k hk
        · have hjeq : j = wit.unpopped.length := by omega
          subst hjeq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem_singleton]
          dsimp only [newEntry, req0, vc]
          have hap_eq : w.totalPopped + wit.unpopped.length = w.totalPublished := by
            rw [wit.unpopped_len]; have := hinv.a_le_p; omega
          refine ⟨?_, hcd_fst, ?_, ?_, ?_, rfl, rfl, rfl, rfl, hlim_ok, ?_, ?_⟩
          · rw [havail_slot_eq, hap_eq]
            apply List.getElem?_set_self
            rw [hinv.avail_len]
            exact Nat.mod_lt _ hsz_pos
          · intro p hp
            apply writeIndexedEntries_getElem?_of_nodup w.ring.descTable
              chainDescs (by rw [hcd_fst]; exact hslots_nd)
            · intro q hq
              rw [hinv.desc_len]
              have hqin : q.1 ∈ slots := by rw [← hcd_fst]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
              exact (hslots_free q.1 hqin).2
            · exact hp
          · rw [hhead_u16, setIndTable_lookup_self]
          · rw [hhead_u16]; exact hcs
          · intro hring_pol
            obtain ⟨hd1, hd2, hd3, hd4⟩ := hring_ok hring_pol
            rw [hinv.cfg_eq] at hd1 hd2 hd3 hd4
            refine ⟨?_, hd4⟩
            unfold splitChainRingDisjoint
            dsimp only [effRead, effWrite]
            simp [hd1, hd2, hd3]
          · intro hself_pol
            obtain ⟨hs1, hs2, hcross⟩ := hself_ok hself_pol
            obtain ⟨hind_rd, hcross_all⟩ := splitDrvCrossActiveNoAlias_unpack (vc := vc) hcross
            refine ⟨hs1, hs2, hind_rd, ?_, ?_⟩
            · intro k hk
              rw [List.getElem_append_left hk]
              apply hcross_all
              apply (wit.active_mem _).mpr
              apply List.mem_append_right
              exact List.mem_map.mpr ⟨wit.unpopped[k]'hk, List.getElem_mem hk, rfl⟩
            · intro p hp
              apply hcross_all
              apply (wit.active_mem _).mpr
              apply List.mem_append_left
              apply List.mem_append_right
              exact List.mem_map.mpr ⟨p, hp, rfl⟩
      completed_ok := fun j hj => wit.completed_ok j hj
    }⟩
  }

private theorem splitPublishDirect_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {readable writable : List GuestRange}
    {ring' : SplitSharedRing} {drv' : SplitDriverState} {req : SplitDrvActiveReq}
    (hinv : SplitCoupledInv pol ram w)
    (hpub : splitDrvPublishDirectBuffer pol ram w.ring w.drv readable writable =
      some (ring', drv', req)) :
    SplitCoupledInv pol ram
      { w with ring := ring', drv := drv', totalPublished := w.totalPublished + 1 } := by
  have ⟨hsz_pos, _⟩ := splitWF_size_bounds hinv.wf
  unfold splitDrvPublishDirectBuffer at hpub
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  let needed := segs.length
  have hneed_eq : needed = readable.length + writable.length := by simp [needed, segs]
  dsimp only at hpub
  by_cases hg1 : (w.drv.cfg.size == 0 || decide (w.drv.cfg.size > MAX_QUEUE_SIZE) ||
      needed == 0 || decide (needed > w.drv.cfg.size) ||
      decide (w.drv.activeReqs.length ≥ w.drv.cfg.size)) = true
  · rw [ite_eq_left hg1] at hpub; cases hpub
  · rw [ite_eq_right hg1] at hpub
    have hact_lt : w.drv.activeReqs.length < w.dev.cfg.size := by
      rw [← hinv.cfg_eq]
      revert hg1; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    have hneed_pos : 0 < readable.length + writable.length := by
      rw [← hneed_eq]
      revert hg1; simp only [Bool.or_eq_true, beq_iff_eq]; omega
    have hneed_le : readable.length + writable.length ≤ w.dev.cfg.size := by
      rw [← hneed_eq, ← hinv.cfg_eq]
      revert hg1; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    let chosenSlotsOpt : Option (List Nat) :=
      if w.drv.cfg.features.inOrder then
        match w.drv.freeSlots.find? (fun s0 =>
          decide (s0 < w.drv.cfg.size) &&
          (packedChainSlots w.drv.cfg.size s0 needed).all (fun s => w.drv.freeSlots.contains s)) with
        | none => none
        | some s0 => some (packedChainSlots w.drv.cfg.size s0 needed)
      else if w.drv.freeSlots.length < needed ||
          !(w.drv.freeSlots.take needed).all (fun s => decide (s < w.drv.cfg.size)) then
        none
      else
        some (w.drv.freeSlots.take needed)
    change (match chosenSlotsOpt with | none => _ | some [] => _ | some (_ :: _) => _) = _ at hpub
    cases hopt : chosenSlotsOpt with
    | none => rw [hopt] at hpub; cases hpub
    | some slots =>
      rw [hopt] at hpub
      have ⟨hslots_len, hslots_nd, hslots_free, hslots_inOrd⟩ :
          slots.length = readable.length + writable.length ∧
          slots.Nodup ∧
          (∀ s ∈ slots, s ∈ w.drv.freeSlots ∧ s < w.dev.cfg.size) ∧
          (w.dev.cfg.features.inOrder = true → ∀ k (hk : k + 1 < slots.length),
            slots[k + 1] = (if slots[k] + 1 = w.dev.cfg.size then 0 else slots[k] + 1)) := by
        dsimp only [chosenSlotsOpt] at hopt
        rw [hinv.cfg_eq] at hopt
        by_cases hio : w.dev.cfg.features.inOrder = true
        · rw [ite_eq_left hio] at hopt
          cases hf : w.drv.freeSlots.find? _ with
          | none => rw [hf] at hopt; cases hopt
          | some s0 =>
            rw [hf] at hopt
            injection hopt with hs_eq
            subst hs_eq
            have hp_s0 := List.find?_some hf
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
              List.contains_iff_mem] at hp_s0
            refine ⟨by rw [packedChainSlots_length hsz_pos, hneed_eq],
              packedChainSlots_nodup hsz_pos (by rw [hneed_eq]; exact hneed_le), ?_,
              fun _ k hk => packedChainSlots_inOrder_step hsz_pos hk⟩
            intro s hs
            exact ⟨hp_s0.2 s hs, hinv.free_bounds s (hp_s0.2 s hs)⟩
        · rw [ite_eq_right hio] at hopt
          by_cases hlt_f : (decide (w.drv.freeSlots.length < needed) ||
              !(w.drv.freeSlots.take needed).all (fun s => decide (s < w.dev.cfg.size))) = true
          · rw [ite_eq_left hlt_f] at hopt; cases hopt
          · rw [ite_eq_right hlt_f] at hopt
            have hnot_lt : ¬ (w.drv.freeSlots.length < needed) := fun h => hlt_f (by simp [h])
            injection hopt with hs_eq
            subst hs_eq
            refine ⟨by rw [List.length_take, Nat.min_eq_left (by omega), hneed_eq],
              (List.take_sublist _ _).nodup hinv.free_nodup, ?_,
              fun h => absurd h hio⟩
            intro s hs
            have hsin : s ∈ w.drv.freeSlots := List.mem_of_mem_take hs
            exact ⟨hsin, hinv.free_bounds s hsin⟩
      cases hsl : slots with
      | nil => rw [hsl] at hpub; cases hpub
      | cons headSlot tlSlots =>
        rw [hsl] at hpub hslots_len hslots_nd hslots_free hslots_inOrd
        dsimp only at hpub
        by_cases hg4 : (!splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs needed
            readable writable none) = true
        · rw [ite_eq_left hg4] at hpub; cases hpub
        · rw [ite_eq_right hg4] at hpub
          injection hpub with hp1
          injection hp1 with hring' hp2
          injection hp2 with hdrv' hreq'
          subst hring'; subst hdrv'; subst hreq'
          have hbuf : splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable none = true := by
            rw [← hneed_eq]
            revert hg4
            cases splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs needed readable writable none <;> simp
          obtain ⟨hram_r, hram_w, htot, _, _, _, _⟩ := splitDrvBufferPolicyOk_unpack hbuf
          obtain ⟨hfit_r, hfit_w⟩ := splitDrvBufferPolicyOk_descBounds hbuf
          have hsz_le : w.dev.cfg.size ≤ MAX_QUEUE_SIZE := by
            rw [← hinv.cfg_eq]; revert hg1
            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          have hacc := splitDrvDirectChain_accepted pol w.dev.cfg ram (headSlot :: tlSlots)
            readable writable hneed_pos hslots_len hneed_le hsz_le hslots_nd
            (fun s hs => (hslots_free s hs).2) hslots_inOrd hram_r hram_w hfit_r hfit_w htot
          simp only [List.getElem_cons_zero] at hacc
          have hcd_fst : (splitDrvBuildDirectChainAux (headSlot :: tlSlots) segs).map Prod.fst =
              headSlot :: tlSlots :=
            splitDrvBuildDirectChainAux_map_fst (hslots_len.trans hneed_eq.symm)
          exact splitPublishCore_preserves_inv hinv hact_lt List.mem_cons_self
            hslots_nd hslots_free hcd_fst hbuf hacc

private theorem splitPublishIndirect_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {indTableAddr : Addr} {readable writable : List GuestRange}
    {ring' : SplitSharedRing} {drv' : SplitDriverState} {req : SplitDrvActiveReq}
    (hinv : SplitCoupledInv pol ram w)
    (hpub : splitDrvPublishIndirect pol ram w.ring w.drv indTableAddr readable writable =
      some (ring', drv', req)) :
    SplitCoupledInv pol ram
      { w with ring := ring', drv := drv', totalPublished := w.totalPublished + 1 } := by
  unfold splitDrvPublishIndirect at hpub
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  let entryCount := segs.length
  let indReg : GuestRange := ⟨indTableAddr, 16 * entryCount⟩
  have hent_eq : entryCount = readable.length + writable.length := by simp [entryCount, segs]
  dsimp +instances only [splitDescStride_eq] at hpub
  by_cases hg1 : (!w.drv.cfg.features.indirectDesc || w.drv.cfg.size == 0 ||
      decide (w.drv.cfg.size > MAX_QUEUE_SIZE) || entryCount == 0 ||
      decide (entryCount > w.drv.cfg.size) ||
      decide (w.drv.activeReqs.length ≥ w.drv.cfg.size)) = true
  · rw [ite_eq_left hg1] at hpub; cases hpub
  · rw [ite_eq_right hg1] at hpub
    cases hfl : w.drv.freeSlots with
    | nil => rw [hfl] at hpub; cases hpub
    | cons headSlot restFree =>
      rw [hfl] at hpub
      dsimp only at hpub
      by_cases hg2 : (decide (headSlot ≥ w.drv.cfg.size) ||
          w.drv.activeReqs.any (fun r => r.headIdx.toNat == headSlot)) = true
      · rw [ite_eq_left hg2] at hpub; cases hpub
      · rw [ite_eq_right hg2] at hpub
        by_cases hg3 : (!ram.validRange indReg ||
            !splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs entryCount
              readable writable (some indReg)) = true
        · rw [ite_eq_left hg3] at hpub; cases hpub
        · rw [ite_eq_right hg3] at hpub
          injection hpub with hp1
          injection hp1 with hring' hp2
          injection hp2 with hdrv' hreq'
          subst hring'; subst hdrv'; subst hreq'
          have hfeat : w.dev.cfg.features.indirectDesc = true := by
            rw [← hinv.cfg_eq]
            revert hg1; cases w.drv.cfg.features.indirectDesc <;> simp
          have hact_lt : w.drv.activeReqs.length < w.dev.cfg.size := by
            rw [← hinv.cfg_eq]; revert hg1; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          have hent_pos : 0 < readable.length + writable.length := by
            rw [← hent_eq]; revert hg1; simp only [Bool.or_eq_true, beq_iff_eq]; omega
          have hent_le : readable.length + writable.length ≤ w.dev.cfg.size := by
            rw [← hent_eq, ← hinv.cfg_eq]; revert hg1; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          have hhead_lt : headSlot < w.dev.cfg.size := by
            rw [← hinv.cfg_eq]; revert hg2; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          have hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true := by
            rw [← hent_eq]
            revert hg3; cases ram.validRange indReg <;> simp
          have hbuf : splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable
              (some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩) = true := by
            rw [← hent_eq]
            revert hg3
            cases ram.validRange indReg <;>
              cases splitDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs entryCount
                readable writable (some indReg) <;> simp
          obtain ⟨hram_r, hram_w, htot, _, _, _, _⟩ := splitDrvBufferPolicyOk_unpack hbuf
          obtain ⟨hfit_r, hfit_w⟩ := splitDrvBufferPolicyOk_descBounds hbuf
          have hsz_le : w.dev.cfg.size ≤ MAX_QUEUE_SIZE := by
            rw [← hinv.cfg_eq]; revert hg1
            simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
          have hacc := splitDrvIndirectChain_accepted pol w.dev.cfg ram headSlot indTableAddr
            readable writable hfeat hhead_lt hent_pos hent_le hsz_le hind_ram hram_r hram_w hfit_r hfit_w htot
          have hhead_in : headSlot ∈ w.drv.freeSlots := by rw [hfl]; exact List.mem_cons_self
          have hslots_free : ∀ s ∈ [headSlot], s ∈ w.drv.freeSlots ∧ s < w.dev.cfg.size := by
            intro s hs
            simp only [List.mem_singleton] at hs; subst hs
            exact ⟨hhead_in, hhead_lt⟩
          have hinv' := splitPublishCore_preserves_inv hinv hact_lt List.mem_cons_self
            (by simp [List.Nodup]) hslots_free rfl hbuf
            (by simpa [hent_eq] using hacc)
          have hfilt_eq : (headSlot :: restFree).filter (fun s => s != headSlot) =
              (headSlot :: restFree).filter (fun s => ![headSlot].contains s) := by
            apply List.filter_congr
            intro s _; by_cases h : s = headSlot <;> simp [h]
          rw [hfilt_eq]
          simpa [hfl, hent_eq] using hinv'

private theorem splitComplete_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {wit : SplitCoupledWitness pol ram w}
    {pair : SplitDrvActiveReq × SplitInFlightReq} {bytesWritten : Nat}
    (hinv : SplitCoupledInv pol ram w)
    (hp_mem : pair ∈ wit.inFlightPairs)
    (hinOrd : w.dev.cfg.features.inOrder = true → wit.inFlightPairs.head? = some pair)
    (hbw_cap : bytesWritten ≤ pair.2.writableCap)
    (hbw_u32 : bytesWritten < U32_MOD) :
    ∃ ring' dev',
      stepSplitDevice pol ram w.ring w.dev (.completeUsed pair.2.headIdx bytesWritten) =
        (ring', dev', .completed { id := pair.2.headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten } true) ∧
      ring'.usedRing[w.totalCompleted % w.dev.cfg.size]? =
        some { id := pair.2.headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten } ∧
      SplitCoupledInv pol ram
        { w with ring := ring', dev := dev', totalCompleted := w.totalCompleted + 1 } := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  have hinF_nodup : (w.dev.inFlight.map (fun r => r.headIdx.toNat)).Nodup := by
    rw [wit.inflight_eq, List.map_map]
    have hsub : (wit.inFlightPairs.map (Function.comp (fun r => r.headIdx.toNat) Prod.snd)) =
        (wit.inFlightPairs.map Prod.fst).map (fun r => r.headIdx.toNat) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      simp [Function.comp, (wit.inflight_match p hp).1]
    rw [hsub]
    have hall := wit.all_nodup
    simp only [List.map_append] at hall
    exact (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1
  have hp2_mem : pair.2 ∈ w.dev.inFlight := by
    rw [wit.inflight_eq]
    exact List.mem_map.mpr ⟨pair, hp_mem, rfl⟩
  have hfind_eq : w.dev.inFlight.find? (fun r => r.headIdx == pair.2.headIdx) = some pair.2 := by
    have hcongr : (fun r : SplitInFlightReq => r.headIdx == pair.2.headIdx) =
        (fun r : SplitInFlightReq => r.headIdx.toNat == pair.2.headIdx.toNat) := by
      funext r
      cases h1 : r.headIdx == pair.2.headIdx <;> cases h2 : r.headIdx.toNat == pair.2.headIdx.toNat
      · rfl
      · exfalso
        have heq := BitVec.eq_of_toNat_eq (beq_iff_eq.mp h2)
        exact Bool.false_ne_true (h1 ▸ beq_iff_eq.mpr heq)
      · exfalso
        have heq := congrArg BitVec.toNat (beq_iff_eq.mp h1)
        exact Bool.false_ne_true (h2 ▸ beq_iff_eq.mpr heq)
      · rfl
    rw [hcongr]
    exact find?_key_eq_some_of_mem (fun r => r.headIdx.toNat) hinF_nodup hp2_mem
  have hinOrd_chk : (w.dev.cfg.features.inOrder &&
      (w.dev.inFlight.head?.map SplitInFlightReq.headIdx != some pair.2.headIdx)) = false := by
    cases hio : w.dev.cfg.features.inOrder
    · simp
    · have hh := hinOrd hio
      rw [wit.inflight_eq]
      cases hps : wit.inFlightPairs with
      | nil => rw [hps] at hh; cases hh
      | cons first rest =>
        rw [hps] at hh
        injection hh with hfeq
        subst hfeq
        simp
  let elem : UsedElem := { id := pair.2.headIdx.zeroExtend 32, len := BitVec.ofNat 32 bytesWritten }
  let slot := w.dev.nextUsed.toNat % w.dev.cfg.size
  let dev' : SplitDevState := {
    w.dev with
    nextUsed := w.dev.nextUsed + 1
    completedSinceCheck := w.dev.completedSinceCheck + 1
    inFlight := w.dev.inFlight.erase pair.2
    usedRing := (slot, elem) :: w.dev.usedRing.filter (fun p => p.1 != slot)
  }
  let ring' : SplitSharedRing := {
    w.ring with
    usedRing := w.ring.usedRing.set slot elem
    usedIdx  := dev'.nextUsed
  }
  have hstep_eq : stepSplitQueue pol ram w.dev (.completeUsed pair.2.headIdx bytesWritten) =
      (dev', .completed elem true) := by
    unfold stepSplitQueue
    have hnr : (SplitQueueAction.completeUsed pair.2.headIdx bytesWritten != .resetQueue &&
        w.dev.needsReset) = false := by simp [hinv.no_fault.1]
    rw [ite_eq_right (by simp [hnr])]
    dsimp only
    rw [hfind_eq]
    dsimp only
    rw [ite_eq_right (by simp [hinOrd_chk]), ite_eq_right (by omega), ite_eq_right (by omega)]
  have hdev_eq : stepSplitDevice pol ram w.ring w.dev (.completeUsed pair.2.headIdx bytesWritten) =
      (ring', dev', .completed elem true) := by
    dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have hsz_b : (w.dev.cfg.size == 0) = false := by simp; omega
    rw [ite_eq_right (by simp [hsz_b]), hstep_eq]
    dsimp only
    rw [applySplitUsedCommit_emitSplitUsedCommit_eq]
  have hu_lt_a : w.totalCompleted < w.totalPopped := by
    have hpos : wit.inFlightPairs.length ≥ 1 := by
      cases hps : wit.inFlightPairs with
      | nil => rw [hps] at hp_mem; cases hp_mem
      | cons _ _ => simp
    rw [wit.inflight_len] at hpos; omega
  have hused_slot_eq : w.dev.nextUsed.toNat % w.dev.cfg.size =
      w.totalCompleted % w.dev.cfg.size := by
    rw [hinv.dev_used_eq]
    simp only [BitVec.toNat_ofNat]
    exact splitWF_free_running_idx hinv.wf _
  have hring_get : ring'.usedRing[w.totalCompleted % w.dev.cfg.size]? = some elem := by
    dsimp only [ring', slot]
    rw [hused_slot_eq]
    exact List.getElem?_set_self (by rw [hinv.used_len]; exact Nat.mod_lt _ hsz_pos)
  refine ⟨ring', dev', hdev_eq, hring_get, ?_⟩
  have hp_match := wit.inflight_match pair hp_mem
  have hinF1_nodup : (wit.inFlightPairs.map (fun p => p.1.headIdx.toNat)).Nodup := by
    have hall := wit.all_nodup
    simp only [List.map_append, List.map_map] at hall
    exact (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1
  refine {
    cfg_eq := hinv.cfg_eq
    wf := hinv.wf
    desc_len := hinv.desc_len
    avail_len := hinv.avail_len
    used_len := by dsimp only [ring', dev']; simp [hinv.used_len]
    no_fault := hinv.no_fault
    avail_flags_ok := hinv.avail_flags_ok
    used_flags_ok := hinv.used_flags_ok
    free_nodup := hinv.free_nodup
    free_bounds := hinv.free_bounds
    free_plus_active := hinv.free_plus_active
    c_le_u := by dsimp only; have := hinv.c_le_u; omega
    u_le_a := by dsimp only; omega
    a_le_p := hinv.a_le_p
    p_le_cap := hinv.p_le_cap
    drv_avail_eq := hinv.drv_avail_eq
    ring_avail_eq := hinv.ring_avail_eq
    dev_avail_eq := hinv.dev_avail_eq
    dev_used_eq := by
      dsimp only [dev']
      rw [hinv.dev_used_eq]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    ring_used_eq := by
      dsimp only [ring', dev']
      rw [hinv.dev_used_eq]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    drv_used_eq := hinv.drv_used_eq
    witness := ⟨{
      completedPairs := wit.completedPairs ++ [(pair.1, elem)]
      inFlightPairs := wit.inFlightPairs.erase pair
      unpopped := wit.unpopped
      comp_len := by
        dsimp only
        simp only [List.length_append, List.length_singleton, wit.comp_len]
        have := hinv.c_le_u; omega
      inflight_eq := by
        dsimp only [dev']
        rw [wit.inflight_eq]
        exact (map_snd_erase_of_nodup_pair
          (fun r => r.headIdx.toNat) (fun r => r.headIdx.toNat)
          (fun p hp => by rw [(wit.inflight_match p hp).1])
          hinF1_nodup hp_mem).symm
      inflight_len := by
        dsimp only
        rw [List.length_erase_of_mem hp_mem, wit.inflight_len]
        omega
      unpopped_len := wit.unpopped_len
      inflight_match := by
        intro p hp
        have hp' := (mem_erase_iff_of_nodup_key (fun q => q.1.headIdx.toNat) hinF1_nodup pair p).mp hp
        exact wit.inflight_match p hp'.1
      all_nodup := by
        have hall := wit.all_nodup
        simp only [List.map_append, List.map_singleton] at hall ⊢
        have hc_nd := (List.nodup_append.mp (List.nodup_append.mp hall).1).1
        have hu_nd := (List.nodup_append.mp hall).2.1
        have hci_disj := (List.nodup_append.mp (List.nodup_append.mp hall).1).2.2
        have hciu_disj := (List.nodup_append.mp hall).2.2
        have hp1_in_i : pair.1.headIdx.toNat ∈ (wit.inFlightPairs.map Prod.fst).map (fun r => r.headIdx.toNat) :=
          List.mem_map.mpr ⟨pair.1, List.mem_map.mpr ⟨pair, hp_mem, rfl⟩, rfl⟩
        have her_nd : (((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.headIdx.toNat)).Nodup := by
          rw [List.map_map]
          exact nodup_key_erase (fun q => q.1.headIdx.toNat) hinF1_nodup pair
        have her_sub : ∀ x ∈ ((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.headIdx.toNat),
            x ∈ (wit.inFlightPairs.map Prod.fst).map (fun r => r.headIdx.toNat) ∧ x ≠ pair.1.headIdx.toNat := by
          intro x hx
          simp only [List.mem_map] at hx
          rcases hx with ⟨r, ⟨q, hq_er, rfl⟩, rfl⟩
          have ⟨hq_in, hq_ne⟩ := (mem_erase_iff_of_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup pair q).mp hq_er
          refine ⟨List.mem_map.mpr ⟨q.1, List.mem_map.mpr ⟨q, hq_in, rfl⟩, rfl⟩, ?_⟩
          intro hkeq
          exact hq_ne (eq_of_mem_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup hq_in hp_mem hkeq)
        have h1 : ((wit.completedPairs.map Prod.fst).map (fun r => r.headIdx.toNat) ++ [pair.1.headIdx.toNat]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hc_nd, by simp [List.Nodup], ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy
          exact hci_disj _ hx _ hp1_in_i rfl
        have h2 : (((wit.completedPairs.map Prod.fst).map (fun r => r.headIdx.toNat) ++ [pair.1.headIdx.toNat]) ++
            ((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.headIdx.toNat)).Nodup := by
          rw [List.nodup_append]
          refine ⟨h1, her_nd, ?_⟩
          intro x hx y hy hxy
          subst hxy
          have ⟨hy_in, hy_ne⟩ := her_sub x hy
          rcases List.mem_append.mp hx with hx_c | hx_p
          · exact hci_disj x hx_c x hy_in rfl
          · simp only [List.mem_singleton] at hx_p
            exact hy_ne hx_p
        rw [List.nodup_append]
        refine ⟨h2, hu_nd, ?_⟩
        intro x hx y hy hxy
        subst hxy
        rcases List.mem_append.mp hx with hx_cp | hx_er
        · rcases List.mem_append.mp hx_cp with hx_c | hx_p
          · exact hciu_disj x (List.mem_append_left _ hx_c) x hy rfl
          · simp only [List.mem_singleton] at hx_p
            subst hx_p
            exact hciu_disj _ (List.mem_append_right _ hp1_in_i) _ hy rfl
        · have ⟨hx_in, _⟩ := her_sub x hx_er
          exact hciu_disj x (List.mem_append_right _ hx_in) x hy rfl
      active_nodup := wit.active_nodup
      active_len := by
        rw [wit.active_len]
        simp only [List.length_append, List.length_map, List.length_singleton,
          List.length_erase_of_mem hp_mem]
        have hpos : wit.inFlightPairs.length ≥ 1 := by
          cases hps : wit.inFlightPairs with
          | nil => rw [hps] at hp_mem; cases hp_mem
          | cons _ _ => simp
        omega
      active_mem := by
        intro r
        rw [wit.active_mem r]
        simp only [List.mem_append, List.map_append, List.map_singleton, List.mem_singleton]
        constructor
        · rintro ((hr_c | hr_i) | hr_u)
          · exact Or.inl (Or.inl (Or.inl hr_c))
          · by_cases hrp : r = pair.1
            · subst hrp; exact Or.inl (Or.inl (Or.inr rfl))
            · refine Or.inl (Or.inr ?_)
              simp only [List.mem_map] at hr_i ⊢
              rcases hr_i with ⟨q, hq_in, rfl⟩
              refine ⟨q, ?_, rfl⟩
              exact (mem_erase_iff_of_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup pair q).mpr
                ⟨hq_in, fun hqe => hrp (congrArg Prod.fst hqe)⟩
          · exact Or.inr hr_u
        · rintro (((hr_c | rfl) | hr_er) | hr_u)
          · exact Or.inl (Or.inl hr_c)
          · exact Or.inl (Or.inr (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩))
          · simp only [List.mem_map] at hr_er
            rcases hr_er with ⟨q, hq_er, rfl⟩
            have ⟨hq_in, _⟩ := (mem_erase_iff_of_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup pair q).mp hq_er
            exact Or.inl (Or.inr (List.mem_map.mpr ⟨q, hq_in, rfl⟩))
          · exact Or.inr hr_u
      slots_free_disj := wit.slots_free_disj
      slots_pairwise_disj := wit.slots_pairwise_disj
      heads_ok := wit.heads_ok
      unpopped_ok := by
        intro j hj
        have hold := wit.unpopped_ok j hj
        dsimp only at hold ⊢
        rcases hold with ⟨ha, hs, ht, hi, hsp, hrd, hwr, hcp, hir, hlm, hrdj, hsdj⟩
        refine ⟨ha, hs, ht, hi, hsp, hrd, hwr, hcp, hir, hlm, hrdj, ?_⟩
        intro hspol
        obtain ⟨h1, h2, h3, h4, h5⟩ := hsdj hspol
        refine ⟨h1, h2, h3, h4, ?_⟩
        intro q hq
        have ⟨hq_in, _⟩ := (mem_erase_iff_of_nodup_key (fun z => z.1.headIdx.toNat) hinF1_nodup pair q).mp hq
        exact h5 q hq_in
      completed_ok := by
        intro j hj
        dsimp only [ring', dev', slot]
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hlt_c : j < wit.completedPairs.length
        · rw [List.getElem_append_left hlt_c]
          have hold := wit.completed_ok j hlt_c
          dsimp only at hold ⊢
          refine ⟨?_, hold.2⟩
          rw [hused_slot_eq]
          have hne_mod : w.totalCompleted % w.dev.cfg.size ≠
              (w.totalConsumed + j) % w.dev.cfg.size := by
            apply Ne.symm
            apply mod_ne_of_lt_sub
            · rw [wit.comp_len] at hlt_c; omega
            · have := hinv.a_le_p; have := hinv.p_le_cap; omega
          rw [List.getElem?_set_ne hne_mod]
          exact hold.1
        · have hjeq : j = wit.completedPairs.length := by omega
          subst hjeq
          simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_singleton]
          have hcu_eq : w.totalConsumed + wit.completedPairs.length = w.totalCompleted := by
            rw [wit.comp_len]; have := hinv.c_le_u; omega
          refine ⟨?_, ?_, ?_⟩
          · rw [hused_slot_eq, hcu_eq]
            apply List.getElem?_set_self
            rw [hinv.used_len]
            exact Nat.mod_lt _ hsz_pos
          · dsimp only [elem]; rw [hp_match.1]
          · dsimp only [elem]
            simp only [BitVec.toNat_ofNat]
            have : bytesWritten % 4294967296 = bytesWritten := Nat.mod_eq_of_lt hbw_u32
            rw [this, hp_match.2.2.2]
            exact hbw_cap
    }⟩
  }

/-- **Single-Step Split Closed-Loop Invariant Preservation & Fault Freedom (§2.7)**:
    Every Driver or Device transition in `stepSplitCoupled` preserves `SplitCoupledInv` and never
    emits `.faultTriggered` or `.haltedNeedsReset`, for **every** `pol : QueuePolicy`. -/
@[oasis_helper] theorem stepSplitCoupled_preserves_inv_and_never_faults
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld) (act : SplitCoupledAction)
    (hinv : SplitCoupledInv pol ram w) :
    let (w', out) := stepSplitCoupled pol ram w act
    SplitCoupledInv pol ram w' ∧
    (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
    out ≠ .devStep .haltedNeedsReset ∧
    (∀ r, out ≠ .drvKickChecked true (some (.faultTriggered r))) ∧
    out ≠ .drvKickChecked true (some .haltedNeedsReset) := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  cases act with
  | drvPublishDirect readable writable =>
    dsimp only [stepSplitCoupled]
    cases h : splitDrvPublishDirectBuffer pol ram w.ring w.drv readable writable with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some val =>
      rcases val with ⟨ring', drv', req⟩
      refine ⟨splitPublishDirect_preserves_inv hinv h, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
  | drvPublishIndirect indTableAddr readable writable =>
    dsimp only [stepSplitCoupled]
    cases h : splitDrvPublishIndirect pol ram w.ring w.drv indTableAddr readable writable with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some val =>
      rcases val with ⟨ring', drv', req⟩
      refine ⟨splitPublishIndirect_preserves_inv hinv h, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
  | drvCheckAndKick forceSpurious =>
    dsimp only [stepSplitCoupled, splitDrvCheckAvailNotify, stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have hkick_eq : stepSplitQueue pol ram w.dev (.kick w.ring.availIdx) = (w.dev, .spuriousKick) := by
      unfold stepSplitQueue
      have hnr : (SplitQueueAction.kick w.ring.availIdx != .resetQueue && w.dev.needsReset) = false := by
        simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]
      dsimp only
      have hpend : (w.ring.availIdx - w.dev.nextAvail).toNat ≤ w.dev.cfg.size := by
        rw [hinv.ring_avail_eq, hinv.dev_avail_eq,
            mod16Sub_ofNat_eq_sub hinv.a_le_p (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega)]
        have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega
      have hcond : (pol.checkAvailIdxBounds &&
          decide ((w.ring.availIdx - w.dev.nextAvail).toNat > w.dev.cfg.size)) = false := by
        simp only [decide_eq_false (Nat.not_lt_of_le hpend), Bool.and_false]
      rw [ite_eq_right (by rw [hcond]; decide)]
    rcases hinv.witness with ⟨wit⟩
    by_cases hsend : (splitDrvStatefulShouldNotify w.drv w.ring.usedFlags w.ring.availEvent || forceSpurious) = true
    · simp only [hsend, ↓reduceIte, hkick_eq]
      refine ⟨{ hinv with witness := ⟨{ wit with
        active_nodup := wit.active_nodup
        active_len := wit.active_len
        active_mem := wit.active_mem
        slots_free_disj := wit.slots_free_disj
        slots_pairwise_disj := wit.slots_pairwise_disj
        heads_ok := wit.heads_ok }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
    · have hsend_f : (splitDrvStatefulShouldNotify w.drv w.ring.usedFlags w.ring.availEvent || forceSpurious) = false :=
        Bool.eq_false_iff.mpr hsend
      simp only [hsend_f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨{ hinv with witness := ⟨{ wit with
        active_nodup := wit.active_nodup
        active_len := wit.active_len
        active_mem := wit.active_mem
        slots_free_disj := wit.slots_free_disj
        slots_pairwise_disj := wit.slots_pairwise_disj
        heads_ok := wit.heads_ok }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
  | drvReceiveUsedNotify =>
    refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | drvConsumeUsed =>
    dsimp only [stepSplitCoupled]
    rcases hinv.witness with ⟨wit⟩
    have hpend_eq : (w.ring.usedIdx - w.drv.lastSeenUsed).toNat =
        w.totalCompleted - w.totalConsumed := by
      rw [hinv.ring_used_eq, hinv.drv_used_eq]
      exact mod16Sub_ofNat_eq_sub hinv.c_le_u
        (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap; omega)
    by_cases hcu : w.totalCompleted = w.totalConsumed
    · have hnone : splitDrvConsumeUsed w.ring w.drv = none := by
        unfold splitDrvConsumeUsed
        rw [hpend_eq, hcu, Nat.sub_self]
        simp
      rw [hnone]
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · have hc_lt_u : w.totalConsumed < w.totalCompleted := by have := hinv.c_le_u; omega
      cases hcp : wit.completedPairs with
      | nil =>
        have hlen0 := wit.comp_len
        rw [hcp] at hlen0; dsimp only [List.length] at hlen0; omega
      | cons firstComp restComp =>
        rcases firstComp with ⟨req0, elem0⟩
        have hc0 := wit.completed_ok 0 (by rw [hcp]; simp)
        simp only [hcp, List.getElem_cons_zero, Nat.add_zero] at hc0
        have hslot_eq : w.drv.lastSeenUsed.toNat % w.drv.cfg.size =
            w.totalConsumed % w.dev.cfg.size := by
          rw [hinv.cfg_eq, hinv.drv_used_eq]
          simp only [BitVec.toNat_ofNat]
          exact splitWF_free_running_idx hinv.wf _
        have hreq0_act : req0 ∈ w.drv.activeReqs := by
          apply (wit.active_mem req0).mpr
          rw [hcp]; simp
        obtain ⟨_, hreq0_snd, hreq0_sbnd, _⟩ := wit.heads_ok req0 hreq0_act
        have helem0_id : elem0.id.toNat = req0.headIdx.toNat := by
          rw [hc0.2.1]
          simp; omega
        have hfind_req0 : w.drv.activeReqs.find? (fun r => r.headIdx.toNat == elem0.id.toNat) = some req0 := by
          rw [helem0_id]
          exact find?_key_eq_some_of_mem (fun r => r.headIdx.toNat) wit.active_nodup hreq0_act
        have hcons_eq : splitDrvConsumeUsed w.ring w.drv =
            some ({ w.drv with
                    lastSeenUsed := w.drv.lastSeenUsed + 1
                    freeSlots := w.drv.freeSlots ++ req0.slots
                    activeReqs := w.drv.activeReqs.erase req0 }, elem0, req0) := by
          unfold splitDrvConsumeUsed
          have hcond_f : (w.drv.cfg.size == 0 ||
              (w.ring.usedIdx - w.drv.lastSeenUsed).toNat == 0) = false := by
            rw [hinv.cfg_eq, hpend_eq]
            simp; omega
          rw [ite_eq_right (by rw [hcond_f]; decide)]
          dsimp only
          rw [hslot_eq, hc0.1]
          dsimp only
          rw [hfind_req0]
        rw [hcons_eq]
        dsimp only
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine {
            cfg_eq := hinv.cfg_eq
            wf := hinv.wf
            desc_len := hinv.desc_len
            avail_len := hinv.avail_len
            used_len := hinv.used_len
            no_fault := hinv.no_fault
            avail_flags_ok := hinv.avail_flags_ok
            used_flags_ok := hinv.used_flags_ok
            free_nodup := by
              dsimp only
              rw [List.nodup_append]
              refine ⟨hinv.free_nodup, hreq0_snd, ?_⟩
              intro x hx y hy hxy
              subst hxy
              exact wit.slots_free_disj req0 hreq0_act x hy hx
            free_bounds := by
              dsimp only
              intro s hs
              rcases List.mem_append.mp hs with hfree | hreq0_s
              · exact hinv.free_bounds s hfree
              · exact hreq0_sbnd s hreq0_s
            free_plus_active := by
              dsimp only
              rw [List.length_append]
              have her := sum_erase_of_nodup_key
                (fun r : SplitDrvActiveReq => r.headIdx.toNat)
                (fun r : SplitDrvActiveReq => r.slots.length)
                wit.active_nodup hreq0_act
              have hsum := hinv.free_plus_active
              omega
            c_le_u := by dsimp only; omega
            u_le_a := hinv.u_le_a
            a_le_p := hinv.a_le_p
            p_le_cap := by dsimp only; have := hinv.p_le_cap; omega
            drv_avail_eq := hinv.drv_avail_eq
            ring_avail_eq := hinv.ring_avail_eq
            dev_avail_eq := hinv.dev_avail_eq
            dev_used_eq := hinv.dev_used_eq
            ring_used_eq := hinv.ring_used_eq
            drv_used_eq := by
              dsimp only
              rw [hinv.drv_used_eq]
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat]
            witness := ⟨{
              completedPairs := restComp
              inFlightPairs := wit.inFlightPairs
              unpopped := wit.unpopped
              comp_len := by
                dsimp only
                have hlen := wit.comp_len
                rw [hcp, List.length_cons] at hlen
                omega
              inflight_eq := wit.inflight_eq
              inflight_len := wit.inflight_len
              unpopped_len := wit.unpopped_len
              inflight_match := wit.inflight_match
              all_nodup := by
                have hall := wit.all_nodup
                rw [hcp] at hall
                simp only [List.map_cons, List.cons_append] at hall
                exact (List.nodup_cons.mp hall).2
              active_nodup := nodup_key_erase (fun r => r.headIdx.toNat) wit.active_nodup req0
              active_len := by
                dsimp only
                rw [List.length_erase_of_mem hreq0_act, wit.active_len, hcp]
                simp
              active_mem := by
                intro r
                dsimp only
                rw [mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat) wit.active_nodup req0 r,
                    wit.active_mem r, hcp]
                simp only [List.map_cons, List.cons_append, List.mem_cons]
                have hall := wit.all_nodup
                rw [hcp] at hall
                simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_map] at hall
                constructor
                · rintro ⟨(rfl | hr_tail), hne⟩
                  · exact absurd rfl hne
                  · exact hr_tail
                · intro hr_tail
                  refine ⟨Or.inr hr_tail, ?_⟩
                  intro hreq_eq
                  subst hreq_eq
                  exact hall.1 ⟨r, hr_tail, rfl⟩
              slots_free_disj := by
                dsimp only
                intro r hr s hs hsin
                have ⟨hr_old, hr_ne⟩ := (mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat)
                  wit.active_nodup req0 r).mp hr
                rcases List.mem_append.mp hsin with hfree | hreq0_s
                · exact wit.slots_free_disj r hr_old s hs hfree
                · exact wit.slots_pairwise_disj r hr_old req0 hreq0_act hr_ne s hs hreq0_s
              slots_pairwise_disj := by
                dsimp only
                intro r1 hr1 r2 hr2 hne
                have ⟨hr1_old, _⟩ := (mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat)
                  wit.active_nodup req0 r1).mp hr1
                have ⟨hr2_old, _⟩ := (mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat)
                  wit.active_nodup req0 r2).mp hr2
                exact wit.slots_pairwise_disj r1 hr1_old r2 hr2_old hne
              heads_ok := by
                dsimp only
                intro r hr
                have ⟨hr_old, _⟩ := (mem_erase_iff_of_nodup_key (fun q => q.headIdx.toNat)
                  wit.active_nodup req0 r).mp hr
                exact wit.heads_ok r hr_old
              unpopped_ok := wit.unpopped_ok
              completed_ok := by
                intro j hj
                dsimp only
                have hold := wit.completed_ok (j + 1) (by rw [hcp, List.length_cons]; omega)
                simp only [hcp, List.getElem_cons_succ] at hold
                have hadd_eq : w.totalConsumed + 1 + j = w.totalConsumed + (j + 1) := by omega
                rw [hadd_eq]
                exact hold
            }⟩
          }
        · intro _ hc; cases hc
        · intro hc; cases hc
        · intro _ hc; cases hc
        · intro hc; cases hc
  | drvSetUsedNotifyHints availFlags usedEvent =>
    dsimp only [stepSplitCoupled]
    cases h : splitDrvSetUsedNotifyHints w.ring w.drv availFlags usedEvent with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some ring' =>
      unfold splitDrvSetUsedNotifyHints at h
      by_cases hchk : (!splitDriverAvailFlagsCheck w.drv.cfg.features availFlags) = true
      · rw [ite_eq_left hchk] at h; cases h
      · rw [ite_eq_right hchk] at h
        injection h with hring'
        have hflags_ok : SplitDriverAvailFlagsOk w.dev.cfg.features availFlags := by
          rw [← hinv.cfg_eq, ← splitDriverAvailFlagsCheck_iff]
          revert hchk; cases splitDriverAvailFlagsCheck w.drv.cfg.features availFlags <;> simp
        rcases hinv.witness with ⟨wit⟩
        refine ⟨{ hinv with
          desc_len := by rw [← hring']; exact hinv.desc_len
          avail_len := by rw [← hring']; exact hinv.avail_len
          used_len := by rw [← hring']; exact hinv.used_len
          avail_flags_ok := by rw [← hring']; exact hflags_ok
          used_flags_ok := by rw [← hring']; exact hinv.used_flags_ok
          ring_avail_eq := by rw [← hring']; exact hinv.ring_avail_eq
          ring_used_eq := by rw [← hring']; exact hinv.ring_used_eq
          witness := ⟨{ wit with
            unpopped_ok := by intro j hj; rw [← hring']; exact wit.unpopped_ok j hj
            completed_ok := by intro j hj; rw [← hring']; exact wit.completed_ok j hj }⟩
        }, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devPopAvail =>
    dsimp only [stepSplitCoupled, stepSplitDevice, stepSplitDeviceWithCommitEvents]
    rcases hinv.witness with ⟨wit⟩
    have hpend_eq : (w.ring.availIdx - w.dev.nextAvail).toNat =
        w.totalPublished - w.totalPopped := by
      rw [hinv.ring_avail_eq, hinv.dev_avail_eq]
      exact mod16Sub_ofNat_eq_sub hinv.a_le_p
        (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega)
    have hpend_le : w.totalPublished - w.totalPopped ≤ w.dev.cfg.size := by
      have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega
    by_cases hap : w.totalPublished = w.totalPopped
    · have hp0 : ((w.ring.availIdx - w.dev.nextAvail).toNat == 0) = true := by
        rw [hpend_eq, hap, Nat.sub_self]; rfl
      rw [ite_eq_left hp0]
      have hstep0 : stepSplitQueue pol ram w.dev (.popAvail w.ring.availIdx 0 [] []) =
          (w.dev, .spuriousKick) := by
        unfold stepSplitQueue
        have hnr : (SplitQueueAction.popAvail w.ring.availIdx 0 [] [] != .resetQueue && w.dev.needsReset) = false := by
          simp [hinv.no_fault.1]
        rw [ite_eq_right (by rw [hnr]; decide)]
        dsimp only
        rw [hpend_eq, hap, Nat.sub_self]
        simp
      rw [hstep0]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simpa using hinv
      · intro _ hc; cases hc
      · intro hc; cases hc
      · intro _ hc; cases hc
      · intro hc; cases hc
    · have ha_lt_p : w.totalPopped < w.totalPublished := by have := hinv.a_le_p; omega
      have hp_nz : ((w.ring.availIdx - w.dev.nextAvail).toNat == 0) = false := by
        rw [hpend_eq]; simp; omega
      rw [ite_eq_right (by rw [hp_nz]; decide)]
      cases hunp : wit.unpopped with
      | nil =>
        have hlen0 := wit.unpopped_len
        rw [hunp] at hlen0; dsimp only [List.length] at hlen0; omega
      | cons e0 restU =>
        have he0 := wit.unpopped_ok 0 (by rw [hunp]; simp)
        simp only [hunp, List.getElem_cons_zero, Nat.add_zero] at he0
        rcases he0 with ⟨ha_ring, hcd_slots, hcd_tbl, hind_tbl, hspec,
          hrd_eq, hwr_eq, hcap_eq, hireg_eq, hlim, hring_disj, hself_disj⟩
        have hsz_b : (w.dev.cfg.size == 0) = false := by simp; omega
        have havail_slot_eq : w.dev.nextAvail.toNat % w.dev.cfg.size =
            w.totalPopped % w.dev.cfg.size := by
          rw [hinv.dev_avail_eq]
          simp only [BitVec.toNat_ofNat]
          exact splitWF_free_running_idx hinv.wf _
        rw [ite_eq_right (by simp [hsz_b]), havail_slot_eq, ha_ring]
        dsimp only [Option.getD]
        rw [hind_tbl]
        have he0_act : e0.req ∈ w.drv.activeReqs := by
          apply (wit.active_mem e0.req).mpr
          rw [hunp]; simp
        obtain ⟨he0_hin, _, he0_sbnd, _⟩ := wit.heads_ok e0.req he0_act
        have he0_head_lt : e0.req.headIdx.toNat < w.dev.cfg.size := he0_sbnd _ he0_hin
        have hinF_lt : w.dev.inFlight.length < w.dev.cfg.size := by
          rw [wit.inflight_eq, List.length_map, wit.inflight_len]
          have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega
        have he0_not_inF : (w.dev.inFlight.any (fun r => r.headIdx == e0.req.headIdx)) = false := by
          rw [Bool.eq_false_iff]
          intro hany
          rw [List.any_eq_true] at hany
          rcases hany with ⟨ireq, hireq_mem, hbeq_h⟩
          rw [wit.inflight_eq, List.mem_map] at hireq_mem
          rcases hireq_mem with ⟨p, hp_in, rfl⟩
          have heq_h : p.1.headIdx.toNat = e0.req.headIdx.toNat := by
            rw [(wit.inflight_match p hp_in).1, beq_iff_eq.mp hbeq_h]
          have hall := wit.all_nodup
          rw [hunp] at hall
          simp only [List.map_append, List.map_cons, List.nodup_append] at hall
          have hp_in_l : p.1.headIdx.toNat ∈
              ((wit.completedPairs.map Prod.fst).map (fun r => r.headIdx.toNat) ++
               (wit.inFlightPairs.map Prod.fst).map (fun r => r.headIdx.toNat)) :=
            List.mem_append_right _ (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp_in, rfl⟩, rfl⟩)
          exact hall.2.2 _ hp_in_l _ List.mem_cons_self heq_h
        have hspec_tbl : chainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
            (oracleOfSplitList (indexedDescs w.ring.descTable)) (oracleOfSplitList e0.indDescs)
            e0.req.headIdx.toNat = .ok e0.vc := by
          apply chainSpecWithIndirect_mono_ok _ _ _ _ _ _ _ _ _ hspec
          intro s idx d hrd1
          rw [oracleOfSplitList_indexedDescs]
          exact hcd_tbl (idx, d) (oracleOfSplitList_mem hrd1)
        let ireq0 : SplitInFlightReq := {
          headIdx := e0.req.headIdx
          readable := e0.vc.readable
          writable := e0.vc.writable
          writableCap := (e0.vc.writable.map GuestRange.len).sum
          stepsVisited := e0.vc.stepsVisited
        }
        have hpop_eq : stepSplitQueue pol ram w.dev
            (.popAvail w.ring.availIdx e0.req.headIdx (indexedDescs w.ring.descTable) e0.indDescs) =
            ({ w.dev with
               nextAvail := w.dev.nextAvail + 1
               inFlight := w.dev.inFlight ++ [ireq0] }, .popped ireq0) := by
          unfold stepSplitQueue
          have hnr : (SplitQueueAction.popAvail w.ring.availIdx e0.req.headIdx
              (indexedDescs w.ring.descTable) e0.indDescs != .resetQueue && w.dev.needsReset) = false := by
            simp [hinv.no_fault.1]
          rw [ite_eq_right (by simp [hnr])]
          dsimp only
          have hjump_f : (pol.checkAvailIdxBounds &&
              decide ((w.ring.availIdx - w.dev.nextAvail).toNat > w.dev.cfg.size)) = false := by
            rw [hpend_eq]; cases pol.checkAvailIdxBounds <;> simp <;> omega
          rw [ite_eq_right (by rw [hjump_f]; decide), ite_eq_right (by rw [hp_nz]; decide), ite_eq_right (by omega)]
          have hcap_f : (pol.forbidInFlightCollision && decide (w.dev.inFlight.length ≥ w.dev.cfg.size)) = false := by
            cases pol.forbidInFlightCollision <;> simp <;> omega
          rw [ite_eq_right (by simp [hcap_f])]
          have hdup_f : (pol.forbidInFlightCollision &&
              w.dev.inFlight.any (fun r => r.headIdx == e0.req.headIdx)) = false := by
            rw [he0_not_inF]; simp
          rw [ite_eq_right (by simp [hdup_f]), hspec_tbl]
          dsimp only
          rw [hlim]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hring_f : (pol.forbidBufferRingAliasing &&
              (!splitChainRingDisjoint w.dev.cfg e0.vc ||
               !splitIndirectTableRingDisjoint w.dev.cfg e0.vc.indirectTableRange)) = false := by
            cases hrb : pol.forbidBufferRingAliasing
            · simp
            · obtain ⟨hr1, hr2⟩ := hring_disj hrb
              simp [hr1, hr2]
          rw [ite_eq_right (by simp [hring_f])]
          have hself_f : (pol.forbidBufferSelfAliasing &&
              (!chainWritableNoSelfAlias e0.vc.readable e0.vc.writable ||
               !indirectTableWritableDisjoint e0.vc.writable e0.vc.indirectTableRange ||
               !splitCrossReqNoAlias w.dev.inFlight e0.vc)) = false := by
            cases hsb : pol.forbidBufferSelfAliasing
            · simp
            · obtain ⟨hs1, hs2, hs3, _, hs5⟩ := hself_disj hsb
              have hcross : splitCrossReqNoAlias w.dev.inFlight e0.vc = true := by
                rw [wit.inflight_eq]
                exact splitCrossReqNoAlias_of_pairs hs3
                  (fun p hp => ⟨(wit.inflight_match p hp).2.1, (wit.inflight_match p hp).2.2.1⟩)
                  hs5
              simp [hs1, hs2, hcross]
          rw [ite_eq_right (by simp [hself_f])]
        rw [hpop_eq]
        dsimp only
        have hall_eq :
            wit.completedPairs.map Prod.fst ++ (wit.inFlightPairs ++ [(e0.req, ireq0)]).map Prod.fst ++
              restU.map (·.req) =
            wit.completedPairs.map Prod.fst ++ wit.inFlightPairs.map Prod.fst ++
              wit.unpopped.map (·.req) := by
          rw [hunp]
          simp [List.append_assoc]
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine {
            cfg_eq := hinv.cfg_eq
            wf := hinv.wf
            desc_len := hinv.desc_len
            avail_len := hinv.avail_len
            used_len := hinv.used_len
            no_fault := hinv.no_fault
            avail_flags_ok := hinv.avail_flags_ok
            used_flags_ok := hinv.used_flags_ok
            free_nodup := hinv.free_nodup
            free_bounds := hinv.free_bounds
            free_plus_active := hinv.free_plus_active
            c_le_u := hinv.c_le_u
            u_le_a := by dsimp only; have := hinv.u_le_a; omega
            a_le_p := by dsimp only; omega
            p_le_cap := hinv.p_le_cap
            drv_avail_eq := hinv.drv_avail_eq
            ring_avail_eq := hinv.ring_avail_eq
            dev_avail_eq := by
              dsimp only
              rw [hinv.dev_avail_eq]
              apply BitVec.eq_of_toNat_eq
              simp [BitVec.toNat_add, BitVec.toNat_ofNat]
            dev_used_eq := hinv.dev_used_eq
            ring_used_eq := hinv.ring_used_eq
            drv_used_eq := hinv.drv_used_eq
            witness := ⟨{
              completedPairs := wit.completedPairs
              inFlightPairs := wit.inFlightPairs ++ [(e0.req, ireq0)]
              unpopped := restU
              comp_len := wit.comp_len
              inflight_eq := by
                dsimp only
                rw [wit.inflight_eq, List.map_append, List.map_singleton]
              inflight_len := by
                dsimp only
                simp only [List.length_append, List.length_singleton, wit.inflight_len]
                have := hinv.u_le_a; omega
              unpopped_len := by
                dsimp only
                have hlen := wit.unpopped_len
                rw [hunp, List.length_cons] at hlen
                omega
              inflight_match := by
                intro p hp
                rcases List.mem_append.mp hp with hp_old | hp_new
                · exact wit.inflight_match p hp_old
                · simp only [List.mem_singleton] at hp_new
                  subst hp_new
                  exact ⟨rfl, hrd_eq, hwr_eq, hcap_eq⟩
              all_nodup := by rw [hall_eq]; exact wit.all_nodup
              active_nodup := wit.active_nodup
              active_len := by rw [hall_eq]; exact wit.active_len
              active_mem := by intro r; rw [hall_eq]; exact wit.active_mem r
              slots_free_disj := wit.slots_free_disj
              slots_pairwise_disj := wit.slots_pairwise_disj
              heads_ok := wit.heads_ok
              unpopped_ok := by
                intro j hj
                dsimp only
                have hold := wit.unpopped_ok (j + 1) (by rw [hunp, List.length_cons]; omega)
                simp only [hunp, List.getElem_cons_succ] at hold
                rcases hold with ⟨ha, hs, ht, hi, hsp, hrd', hwr', hcp', hir', hlm', hrdj', hsdj'⟩
                have hadd_eq : w.totalPopped + 1 + j = w.totalPopped + (j + 1) := by omega
                rw [hadd_eq]
                refine ⟨ha, hs, ht, hi, hsp, hrd', hwr', hcp', hir', hlm', hrdj', ?_⟩
                intro hspol
                obtain ⟨h1, h2, h3, h4, h5⟩ := hsdj' hspol
                refine ⟨h1, h2, h3, ?_, ?_⟩
                · intro k hk
                  have hk1 := h4 (k + 1) (by omega)
                  simpa using hk1
                · intro p hp
                  rcases List.mem_append.mp hp with hp_old | hp_new
                  · exact h5 p hp_old
                  · simp only [List.mem_singleton] at hp_new
                    subst hp_new
                    have hk0 := h4 0 (by omega)
                    simpa using hk0
              completed_ok := wit.completed_ok
            }⟩
          }
        · intro _ hc; cases hc
        · intro hc; cases hc
        · intro _ hc; cases hc
        · intro hc; cases hc
  | devCompleteHead bytesWritten =>
    dsimp only [stepSplitCoupled]
    rcases hinv.witness with ⟨wit⟩
    cases hps : wit.inFlightPairs with
    | nil =>
      have hinF_nil : w.dev.inFlight = [] := by rw [wit.inflight_eq, hps]; rfl
      rw [hinF_nil]
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | cons first rest =>
      have hinF_cons : w.dev.inFlight = first.2 :: rest.map Prod.snd := by
        rw [wit.inflight_eq, hps]; rfl
      rw [hinF_cons]
      dsimp only
      have hfirst_act : first.1 ∈ w.drv.activeReqs := by
        apply (wit.active_mem first.1).mpr
        rw [hps]; simp
      obtain ⟨_, _, _, hcap_u32⟩ := wit.heads_ok first.1 hfirst_act
      have hmatch := wit.inflight_match first (by rw [hps]; simp)
      have hcapped_cap : min bytesWritten first.2.writableCap ≤ first.2.writableCap := Nat.min_le_right _ _
      have hcapped_u32 : min bytesWritten first.2.writableCap < U32_MOD := by
        rw [← hmatch.2.2.2] at hcapped_cap; omega
      rcases splitComplete_preserves_inv hinv (wit := wit)
        (pair := first) (bytesWritten := min bytesWritten first.2.writableCap)
        (by rw [hps]; simp) (fun _ => by rw [hps]; rfl) hcapped_cap hcapped_u32 with ⟨ring', dev', hdev, _, hinv'⟩
      rw [hdev]
      dsimp only
      refine ⟨hinv', ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devCompleteById headIdx bytesWritten =>
    dsimp only [stepSplitCoupled]
    rcases hinv.witness with ⟨wit⟩
    by_cases hio : w.dev.cfg.features.inOrder = true
    · rw [ite_eq_left hio]
      cases hps : wit.inFlightPairs with
      | nil =>
        have hinF_nil : w.dev.inFlight = [] := by rw [wit.inflight_eq, hps]; rfl
        rw [hinF_nil]
        refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
      | cons first rest =>
        have hinF_cons : w.dev.inFlight = first.2 :: rest.map Prod.snd := by
          rw [wit.inflight_eq, hps]; rfl
        rw [hinF_cons]
        dsimp only
        by_cases hcond : (first.2.headIdx == headIdx && decide (bytesWritten ≤ first.2.writableCap) &&
            decide (bytesWritten < U32_MOD)) = true
        · rw [ite_eq_left hcond]
          have hcond' := hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond'
          rcases hcond' with ⟨⟨rfl, hbw_cap⟩, hbw_u32⟩
          rcases splitComplete_preserves_inv hinv (wit := wit)
            (pair := first) (bytesWritten := bytesWritten)
            (by rw [hps]; simp) (fun _ => by rw [hps]; rfl) hbw_cap hbw_u32 with ⟨ring', dev', hdev, _, hinv'⟩
          rw [hdev]
          dsimp only
          refine ⟨hinv', ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
        · rw [ite_eq_right hcond]
          refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · rw [ite_eq_right hio]
      cases hf : w.dev.inFlight.find? (fun r => r.headIdx == headIdx) with
      | none =>
        refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
      | some ireq =>
        dsimp only
        by_cases hcond : (decide (bytesWritten ≤ ireq.writableCap) && decide (bytesWritten < U32_MOD)) = true
        · rw [ite_eq_left hcond]
          have hcond' := hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
          have hireq_mem : ireq ∈ w.dev.inFlight := List.mem_of_find?_eq_some hf
          have hbeq : (ireq.headIdx == headIdx) = true :=
            List.find?_some (p := fun r : SplitInFlightReq => r.headIdx == headIdx) hf
          have hhead_eq : ireq.headIdx = headIdx := beq_iff_eq.mp hbeq
          subst hhead_eq
          rw [wit.inflight_eq, List.mem_map] at hireq_mem
          rcases hireq_mem with ⟨pair, hp_mem, hp2_eq⟩
          subst hp2_eq
          rcases splitComplete_preserves_inv hinv (wit := wit)
            (pair := pair) (bytesWritten := bytesWritten)
            hp_mem (fun h => absurd h hio) hcond'.1 hcond'.2 with ⟨ring', dev', hdev, _, hinv'⟩
          rw [hdev]
          dsimp only
          refine ⟨hinv', ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
        · rw [ite_eq_right hcond]
          refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devCheckUsedNotify =>
    dsimp only [stepSplitCoupled, stepSplitDevice, stepSplitDeviceWithCommitEvents]
    have hchk_ok : splitDevCheckAvailFlagsOk w.ring.availFlags = true :=
      splitDevCheckAvailFlagsOk_of_driverOk hinv.avail_flags_ok
    have hstep_n : stepSplitQueue pol ram w.dev (.checkUsedNotify w.ring.availFlags w.ring.usedEvent) =
        ({ w.dev with lastCheckedUsed := w.dev.nextUsed, completedSinceCheck := 0 },
         .notified (splitStatefulShouldNotify w.dev w.ring.availFlags w.ring.usedEvent)) := by
      unfold stepSplitQueue
      have hnr : (SplitQueueAction.checkUsedNotify w.ring.availFlags w.ring.usedEvent != .resetQueue &&
          w.dev.needsReset) = false := by simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]
      dsimp only
      rw [hchk_ok]; simp
    rw [hstep_n]
    dsimp only
    rcases hinv.witness with ⟨wit⟩
    refine ⟨{ hinv with witness := ⟨{ wit with
      inflight_eq := wit.inflight_eq }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> intro hc <;> cases hc
  | devUpdateAvailEvent usedFlags availEvent =>
    dsimp only [stepSplitCoupled]
    by_cases hbad : (!splitDeviceUsedFlagsCheck w.dev.cfg.features usedFlags) = true
    · rw [ite_eq_left hbad]
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · rw [ite_eq_right hbad]
      have hok : splitDeviceUsedFlagsCheck w.dev.cfg.features usedFlags = true := by
        revert hbad; cases splitDeviceUsedFlagsCheck w.dev.cfg.features usedFlags <;> simp
      have hok_prop : SplitDeviceUsedFlagsOk w.dev.cfg.features usedFlags :=
        (splitDeviceUsedFlagsCheck_iff _ _).mp hok
      dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
      have hstep_u : stepSplitQueue pol ram w.dev (.updateAvailEvent usedFlags availEvent) =
          ({ w.dev with usedFlags := usedFlags, availEvent := availEvent }, .eventIdxUpdated) := by
        unfold stepSplitQueue
        have hnr : (SplitQueueAction.updateAvailEvent usedFlags availEvent != .resetQueue &&
            w.dev.needsReset) = false := by simp [hinv.no_fault.1]
        rw [ite_eq_right (by simp [hnr])]
        dsimp only
        rw [hok]; simp
      rw [hstep_u]
      dsimp only
      rcases hinv.witness with ⟨wit⟩
      refine ⟨{ hinv with
        desc_len := hinv.desc_len
        avail_len := hinv.avail_len
        used_len := hinv.used_len
        avail_flags_ok := hinv.avail_flags_ok
        used_flags_ok := hok_prop
        ring_avail_eq := hinv.ring_avail_eq
        ring_used_eq := hinv.ring_used_eq
        witness := ⟨{ wit with
          unpopped_ok := by intro j hj; exact wit.unpopped_ok j hj
          completed_ok := by intro j hj; exact wit.completed_ok j hj }⟩
      }, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | resetAll =>
    dsimp only [stepSplitCoupled]
    refine ⟨initSplitCoupledWorld_inv pol ram w.dev.cfg hinv.wf, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> intro hc <;> cases hc

/-! ## 6. Headline Multi-Step Split Compatibility, Round-Trip, & §2.7.14 Dekker Theorems -/

/-- **Headline Split Closed-Loop Compatibility & Multi-Lap Cursor Lockstep Theorem (§2.7)**:
    Starting from `initSplitCoupledWorld cfg` (`cfg.splitWF ram = true`), across **every**
    `pol : QueuePolicy` (including `QueuePolicy.oasisStrict`) and **every** finite trace `tr`
    of interleaved Driver and Device actions (`> 2^16` wraparounds, direct multi-descriptor chains,
    1-level `VIRTIO_F_INDIRECT_DESC`, out-of-order and `VIRTIO_F_IN_ORDER` completions,
    spurious/event-idx notifications):
    1. **Zero Spurious `DEVICE_NEEDS_RESET` (`needsReset = false`, `faultReason = none`)**:
       Every step outcome is fault-free, mathematically proving that `stepSplitQueue` imposes
       zero over-specification against any trace of the specification Split Driver.
    2. **Exact 4-Cursor Monotonic Lockstep (`0 ≤ C ≤ U ≤ A ≤ P ≤ C + cfg.size`)**:
       16-bit wrapping ring indices track unbounded monotonic progress with zero aliasing:
       `(availIdx - nextAvail).toNat = P - A` and `(usedIdx - lastSeenUsed).toNat = U - C`.
    3. **Exact Queue & Slot Conservation**:
       `dev.inFlight.length = A - U`, `drv.activeReqs.length = P - C`, and
       `drv.freeSlots.length + sum_active_slots = cfg.size`. -/
@[oasis_helper] theorem runSplitCoupledTrace_no_spurious_needsReset_and_cursor_sync
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (hwf : cfg.splitWF ram = true)
    (tr : List SplitCoupledAction) :
    let (wFinal, outs) := runSplitCoupledTrace pol ram (initSplitCoupledWorld cfg) tr
    SplitCoupledInv pol ram wFinal ∧
    wFinal.dev.needsReset = false ∧
    wFinal.dev.faultReason = none ∧
    wFinal.totalConsumed ≤ wFinal.totalCompleted ∧
    wFinal.totalCompleted ≤ wFinal.totalPopped ∧
    wFinal.totalPopped ≤ wFinal.totalPublished ∧
    wFinal.totalPublished ≤ wFinal.totalConsumed + cfg.size ∧
    (wFinal.ring.availIdx - wFinal.dev.nextAvail).toNat =
      wFinal.totalPublished - wFinal.totalPopped ∧
    (wFinal.ring.usedIdx - wFinal.drv.lastSeenUsed).toNat =
      wFinal.totalCompleted - wFinal.totalConsumed ∧
    wFinal.dev.inFlight.length = wFinal.totalPopped - wFinal.totalCompleted ∧
    wFinal.drv.activeReqs.length = wFinal.totalPublished - wFinal.totalConsumed ∧
    wFinal.drv.freeSlots.length +
      (wFinal.drv.activeReqs.map (fun r => r.slots.length)).sum = cfg.size ∧
    (∀ out ∈ outs,
      (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
      out ≠ .devStep .haltedNeedsReset ∧
      (∀ r, out ≠ .drvKickChecked true (some (.faultTriggered r))) ∧
      out ≠ .drvKickChecked true (some .haltedNeedsReset)) := by
  have htrace : ∀ (w0 : SplitCoupledWorld), SplitCoupledInv pol ram w0 →
      let (wf_st, outs) := runSplitCoupledTrace pol ram w0 tr
      SplitCoupledInv pol ram wf_st ∧
      wf_st.dev.cfg = w0.dev.cfg ∧
      (∀ out ∈ outs,
        (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
        out ≠ .devStep .haltedNeedsReset ∧
        (∀ r, out ≠ .drvKickChecked true (some (.faultTriggered r))) ∧
        out ≠ .drvKickChecked true (some .haltedNeedsReset)) := by
    induction tr with
    | nil =>
      intro w0 hw0
      exact ⟨hw0, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons act rest ih =>
      intro w0 hw0
      unfold runSplitCoupledTrace
      have hcfg1 := stepSplitCoupled_cfg pol ram w0 act
      have hstep1 := stepSplitCoupled_preserves_inv_and_never_faults pol ram w0 act hw0
      cases hs : stepSplitCoupled pol ram w0 act with
      | mk w1 out1 =>
        rw [hs] at hstep1 hcfg1
        dsimp only
        rcases hstep1 with ⟨hw1, hf1, hf2, hf3, hf4⟩
        have hih := ih w1 hw1
        cases hr : runSplitCoupledTrace pol ram w1 rest with
        | mk wf_st outs =>
          rw [hr] at hih
          dsimp only
          rcases hih with ⟨hwFinal, hcfgF, houts⟩
          refine ⟨hwFinal, hcfgF.trans hcfg1, ?_⟩
          intro o ho
          rcases List.mem_cons.mp ho with rfl | hrest
          · exact ⟨hf1, hf2, hf3, hf4⟩
          · exact houts o hrest
  have hres := htrace (initSplitCoupledWorld cfg) (initSplitCoupledWorld_inv pol ram cfg hwf)
  cases hrun : runSplitCoupledTrace pol ram (initSplitCoupledWorld cfg) tr with
  | mk wFinal outs =>
    rw [hrun] at hres
    dsimp only
    rcases hres with ⟨hinvF, hcfg_dev, houtsF⟩
    dsimp only [initSplitCoupledWorld, initSplitDevState] at hcfg_dev
    have ⟨_, hsz_max⟩ := splitWF_size_bounds hinvF.wf
    rcases hinvF.witness with ⟨witF⟩
    have hmod_avail : (wFinal.ring.availIdx - wFinal.dev.nextAvail).toNat =
        wFinal.totalPublished - wFinal.totalPopped := by
      rw [hinvF.ring_avail_eq, hinvF.dev_avail_eq]
      exact mod16Sub_ofNat_eq_sub hinvF.a_le_p
        (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; have := hinvF.c_le_u; have := hinvF.u_le_a; have := hinvF.p_le_cap; omega)
    have hmod_used : (wFinal.ring.usedIdx - wFinal.drv.lastSeenUsed).toNat =
        wFinal.totalCompleted - wFinal.totalConsumed := by
      rw [hinvF.ring_used_eq, hinvF.drv_used_eq]
      exact mod16Sub_ofNat_eq_sub hinvF.c_le_u
        (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; have := hinvF.u_le_a; have := hinvF.a_le_p; have := hinvF.p_le_cap; omega)
    have hinF_len : wFinal.dev.inFlight.length = wFinal.totalPopped - wFinal.totalCompleted := by
      rw [witF.inflight_eq, List.length_map, witF.inflight_len]
    have hact_len : wFinal.drv.activeReqs.length = wFinal.totalPublished - wFinal.totalConsumed := by
      rw [witF.active_len]
      simp only [List.length_append, List.length_map, witF.comp_len, witF.inflight_len, witF.unpopped_len]
      have := hinvF.c_le_u; have := hinvF.u_le_a; have := hinvF.a_le_p; omega
    refine ⟨hinvF, hinvF.no_fault.1, hinvF.no_fault.2, hinvF.c_le_u, hinvF.u_le_a,
      hinvF.a_le_p, ?_, hmod_avail, hmod_used, hinF_len, hact_len, ?_, houtsF⟩
    · rw [← hcfg_dev]; exact hinvF.p_le_cap
    · rw [← hcfg_dev]; exact hinvF.free_plus_active

/-- **Split Round-Trip Completion & Payload Prefix Conservation Theorem (§2.7.8.2, §2.7.8.3, §2.7.14)**:
    In any reachable `SplitCoupledInv` state with no prior unconsumed completions (`totalConsumed = totalCompleted`),
    when the Device completes the head in-flight request `req` with `bytesWritten ≤ req.writableCap`
    and writes `payload` (`payload.length = bytesWritten`) into a writable buffer of `writableBytes`
    (`payload ++ trailing`), an immediate Driver `drvConsumeUsed` step:
    1. Receives the exact `UsedElem { id := req.headIdx, len := bytesWritten }`,
    2. Extracts the exact `payload` via `splitDrvConsumeUsedBytes` (ignoring all trailing bytes), and
    3. Advances `totalConsumed = totalCompleted` while returning `req`'s descriptor slots to `freeSlots`. -/
@[oasis_helper] theorem splitCoupled_complete_then_consume_roundtrip
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (req : SplitInFlightReq) (restInFlight : List SplitInFlightReq)
    (payload trailing : List UInt8)
    (hinv : SplitCoupledInv pol ram w)
    (hidle_used : w.totalConsumed = w.totalCompleted)
    (hinFlight : w.dev.inFlight = req :: restInFlight)
    (hcap : payload.length ≤ req.writableCap) :
    let (w1, outComp) := stepSplitCoupled pol ram w (.devCompleteHead payload.length)
    let (w2, outCons) := stepSplitCoupled pol ram w1 .drvConsumeUsed
    let expectedElem : UsedElem := {
      id := req.headIdx.zeroExtend 32
      len := BitVec.ofNat 32 payload.length
    }
    outComp = .devStep (.completed expectedElem true) ∧
    outCons = .drvConsumed (some expectedElem) ∧
    splitDrvConsumeUsedBytes expectedElem (payload ++ trailing) = payload ∧
    w2.totalConsumed = w2.totalCompleted := by
  have ⟨hsz_pos, hsz_max⟩ := splitWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  cases hps : wit.inFlightPairs with
  | nil =>
    rw [wit.inflight_eq, hps] at hinFlight; cases hinFlight
  | cons first rest =>
    have hinF_eq : first.2 :: rest.map Prod.snd = req :: restInFlight := by
      have h := wit.inflight_eq
      rw [hinFlight, hps, List.map_cons] at h
      exact h.symm
    injection hinF_eq with hfirst2 _
    have hfirst_act : first.1 ∈ w.drv.activeReqs := by
      apply (wit.active_mem first.1).mpr; rw [hps]; simp
    obtain ⟨_, _, _, hcap_u32⟩ := wit.heads_ok first.1 hfirst_act
    have hmatch := wit.inflight_match first (by rw [hps]; simp)
    have hlen_u32 : payload.length < U32_MOD := by
      rw [hfirst2] at hmatch
      have := hmatch.2.2.2; omega
    have hmin_eq : min payload.length req.writableCap = payload.length :=
      Nat.min_eq_left hcap
    rcases splitComplete_preserves_inv hinv (wit := wit)
      (pair := first) (bytesWritten := payload.length)
      (by rw [hps]; simp) (fun _ => by rw [hps]; rfl)
      (by rw [hfirst2]; exact hcap) hlen_u32 with ⟨ring1, dev1, hdev1, hw1_ring_u, hinv1⟩
    have hstep1 : stepSplitCoupled pol ram w (.devCompleteHead payload.length) =
        ({ w with ring := ring1, dev := dev1, totalCompleted := w.totalCompleted + 1 },
         .devStep (.completed { id := req.headIdx.zeroExtend 32, len := BitVec.ofNat 32 payload.length } true)) := by
      dsimp only [stepSplitCoupled]
      rw [hinFlight]
      dsimp only
      rw [hmin_eq, ← hfirst2, hdev1]
    rw [hstep1]
    dsimp only
    have hw1_ring : ring1.usedRing[w.totalConsumed % w.dev.cfg.size]? =
        some { id := first.2.headIdx.zeroExtend 32, len := BitVec.ofNat 32 payload.length } := by
      rw [hidle_used]; exact hw1_ring_u
    have hw1_usedIdx : (ring1.usedIdx - w.drv.lastSeenUsed).toNat = 1 := by
      have hru := hinv1.ring_used_eq
      have hdu := hinv1.drv_used_eq
      dsimp only at hru hdu
      rw [hru, hdu, hidle_used, mod16Sub_ofNat_eq_sub (by omega) (by unfold U16_MOD; omega)]
      omega
    have hcons_eq : splitDrvConsumeUsed ring1 w.drv =
        some ({ w.drv with
                lastSeenUsed := w.drv.lastSeenUsed + 1
                freeSlots    := w.drv.freeSlots ++ first.1.slots
                activeReqs   := w.drv.activeReqs.erase first.1 },
              { id := first.2.headIdx.zeroExtend 32, len := BitVec.ofNat 32 payload.length },
              first.1) := by
      unfold splitDrvConsumeUsed
      have hcond_f : (w.drv.cfg.size == 0 ||
          (ring1.usedIdx - w.drv.lastSeenUsed).toNat == 0) = false := by
        rw [hinv.cfg_eq, hw1_usedIdx]; simp; omega
      rw [ite_eq_right (by rw [hcond_f]; decide)]
      dsimp only
      have hdrv_slot : w.drv.lastSeenUsed.toNat % w.drv.cfg.size =
          w.totalConsumed % w.dev.cfg.size := by
        rw [hinv.cfg_eq, hinv.drv_used_eq]
        simp only [BitVec.toNat_ofNat]
        exact splitWF_free_running_idx hinv.wf _
      rw [hdrv_slot, hw1_ring]
      dsimp only
      have hid_eq : (first.2.headIdx.zeroExtend 32).toNat = first.1.headIdx.toNat := by
        rw [← hmatch.1]
        simp; omega
      rw [hid_eq]
      have hf_act := find?_key_eq_some_of_mem (fun r => r.headIdx.toNat) wit.active_nodup hfirst_act
      rw [hf_act]
    dsimp only [stepSplitCoupled]
    rw [hcons_eq, hfirst2]
    dsimp only
    refine ⟨rfl, rfl, ?_, ?_⟩
    · unfold splitDrvConsumeUsedBytes
      simp only [BitVec.toNat_ofNat]
      have hmod : payload.length % 4294967296 = payload.length := Nat.mod_eq_of_lt hlen_u32
      rw [hmod]
      exact List.take_left
    · omega

/-- **Split §2.7.14 Drain-All-Used Completeness Theorem**:
    In any reachable `SplitCoupledInv` world `w` and any `fuel ≥ w.totalCompleted - w.totalConsumed`
    (in particular `fuel = w.drv.cfg.size`), `splitDrvDrainAllUsed fuel w.ring w.drv` drains all
    `w.totalCompleted - w.totalConsumed` pending Used Ring entries, synchronizes
    `drv'.lastSeenUsed = w.ring.usedIdx`, leaves `splitDrvConsumeUsed w.ring drv' = none`, and
    preserves `SplitCoupledInv` at `totalConsumed = w.totalCompleted`! -/
@[oasis_helper] theorem splitCoupled_drainAllUsed_drains_to_empty
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld} {fuel : Nat}
    (hinv : SplitCoupledInv pol ram w)
    (hfuel : w.totalCompleted - w.totalConsumed ≤ fuel) :
    let (drv', elems) := splitDrvDrainAllUsed fuel w.ring w.drv
    elems.length = w.totalCompleted - w.totalConsumed ∧
    drv'.cfg = w.drv.cfg ∧
    drv'.lastSeenUsed = w.ring.usedIdx ∧
    splitDrvConsumeUsed w.ring drv' = none ∧
    SplitCoupledInv pol ram { w with drv := drv', totalConsumed := w.totalCompleted } := by
  induction fuel generalizing w with
  | zero =>
    have hcu : w.totalCompleted = w.totalConsumed := by have := hinv.c_le_u; omega
    unfold splitDrvDrainAllUsed
    dsimp only
    have ⟨_, hsz_max⟩ := splitWF_size_bounds hinv.wf
    have hnone : splitDrvConsumeUsed w.ring w.drv = none := by
      unfold splitDrvConsumeUsed
      rw [hinv.ring_used_eq, hinv.drv_used_eq, hcu, mod16Sub_ofNat_eq_sub (Nat.le_refl _) (by unfold U16_MOD; omega)]
      simp
    refine ⟨by simp; omega, rfl, ?_, hnone, ?_⟩
    · rw [hinv.drv_used_eq, hinv.ring_used_eq, hcu]
    · have hw_eq : ({ w with drv := w.drv, totalConsumed := w.totalCompleted } : SplitCoupledWorld) = w := by
        cases w; dsimp only at hcu ⊢; subst hcu; rfl
      rw [hw_eq]; exact hinv
  | succ fuel' ih =>
    unfold splitDrvDrainAllUsed
    by_cases hcu : w.totalCompleted = w.totalConsumed
    · have hnone : splitDrvConsumeUsed w.ring w.drv = none := by
        unfold splitDrvConsumeUsed
        rw [hinv.ring_used_eq, hinv.drv_used_eq, hcu, mod16Sub_ofNat_eq_sub (Nat.le_refl _) (by unfold U16_MOD; omega)]
        simp
      rw [hnone]
      dsimp only
      refine ⟨by simp; omega, rfl, ?_, hnone, ?_⟩
      · rw [hinv.drv_used_eq, hinv.ring_used_eq, hcu]
      · have hw_eq : ({ w with drv := w.drv, totalConsumed := w.totalCompleted } : SplitCoupledWorld) = w := by
          cases w; dsimp only at hcu ⊢; subst hcu; rfl
        rw [hw_eq]; exact hinv
    · have hc_lt_u : w.totalConsumed < w.totalCompleted := by have := hinv.c_le_u; omega
      have hstep0 := stepSplitCoupled_preserves_inv_and_never_faults pol ram w .drvConsumeUsed hinv
      dsimp only [stepSplitCoupled] at hstep0
      have hstep := hstep0.1
      cases hcons : splitDrvConsumeUsed w.ring w.drv with
      | none =>
        exfalso
        have ⟨_, hsz_max⟩ := splitWF_size_bounds hinv.wf
        rcases hinv.witness with ⟨wit⟩
        cases hcp : wit.completedPairs with
        | nil =>
          have hl := wit.comp_len; rw [hcp] at hl; simp at hl; omega
        | cons fc rc =>
          rcases fc with ⟨req0, elem0⟩
          have hc0 := wit.completed_ok 0 (by rw [hcp]; simp)
          simp only [hcp, List.getElem_cons_zero, Nat.add_zero] at hc0
          have hpend_eq : (w.ring.usedIdx - w.drv.lastSeenUsed).toNat =
              w.totalCompleted - w.totalConsumed := by
            rw [hinv.ring_used_eq, hinv.drv_used_eq]
            exact mod16Sub_ofNat_eq_sub hinv.c_le_u
              (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_max; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap; omega)
          have hslot_eq : w.drv.lastSeenUsed.toNat % w.drv.cfg.size =
              w.totalConsumed % w.dev.cfg.size := by
            rw [hinv.cfg_eq, hinv.drv_used_eq]
            simp only [BitVec.toNat_ofNat]
            exact splitWF_free_running_idx hinv.wf _
          have hreq0_act : req0 ∈ w.drv.activeReqs := (wit.active_mem req0).mpr (by rw [hcp]; simp)
          obtain ⟨hin, _, hsbnd, _⟩ := wit.heads_ok req0 hreq0_act
          have hlt := hsbnd _ hin
          have helem0_id : elem0.id.toNat = req0.headIdx.toNat := by
            rw [hc0.2.1]; simp; omega
          have hfind := find?_key_eq_some_of_mem (fun r => r.headIdx.toNat) wit.active_nodup hreq0_act
          unfold splitDrvConsumeUsed at hcons
          have hcond_f : (w.drv.cfg.size == 0 ||
              (w.ring.usedIdx - w.drv.lastSeenUsed).toNat == 0) = false := by
            rw [hinv.cfg_eq, hpend_eq]; simp; omega
          rw [ite_eq_right (by rw [hcond_f]; decide)] at hcons
          dsimp only at hcons
          rw [hslot_eq, hc0.1] at hcons
          dsimp only at hcons
          rw [helem0_id, hfind] at hcons
          cases hcons
      | some val =>
        rcases val with ⟨drv1, elem1, req1⟩
        rw [hcons] at hstep
        have hih := ih hstep (by dsimp only; omega)
        dsimp only at hih ⊢
        cases hd : splitDrvDrainAllUsed fuel' w.ring drv1 with
        | mk drvFinal rest =>
          rw [hd] at hih
          dsimp only at hih ⊢
          rcases hih with ⟨hlen_r, hcfg_r, hseen_r, hnone_r, hinv_r⟩
          refine ⟨by simp [hlen_r]; omega, ?_, hseen_r, hnone_r, hinv_r⟩
          rw [hcfg_r, hstep.cfg_eq, ← hinv.cfg_eq]

/-- Predicate characterizing pure Device-side actions in `SplitCoupledAction`. -/
def isSplitDevAction : SplitCoupledAction → Bool
  | .devPopAvail | .devCompleteHead _ | .devCompleteById _ _
  | .devCheckUsedNotify | .devUpdateAvailEvent _ _ => true
  | _ => false

@[oasis_helper] theorem runSplitCoupledTrace_dev_preserves_drv
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (acts : List SplitCoupledAction) (hdev : ∀ a ∈ acts, isSplitDevAction a = true)
    (hinv : SplitCoupledInv pol ram w) :
    let w' := (runSplitCoupledTrace pol ram w acts).1
    SplitCoupledInv pol ram w' ∧
    w'.drv = w.drv ∧
    w'.totalConsumed = w.totalConsumed ∧
    w.totalCompleted ≤ w'.totalCompleted := by
  induction acts generalizing w with
  | nil => exact ⟨hinv, rfl, rfl, Nat.le_refl _⟩
  | cons a rest ih =>
    have ha := hdev a List.mem_cons_self
    have hstep0 := stepSplitCoupled_preserves_inv_and_never_faults pol ram w a hinv
    have hstep : SplitCoupledInv pol ram (stepSplitCoupled pol ram w a).1 := hstep0.1
    have ⟨hdrv1, hcons1, hcomp1⟩ :
        (stepSplitCoupled pol ram w a).1.drv = w.drv ∧
        (stepSplitCoupled pol ram w a).1.totalConsumed = w.totalConsumed ∧
        w.totalCompleted ≤ (stepSplitCoupled pol ram w a).1.totalCompleted := by
      cases a <;> simp [isSplitDevAction] at ha
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
      · dsimp only [stepSplitCoupled]
        cases w.dev.inFlight with
        | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
        | cons _ _ => exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
      · dsimp only [stepSplitCoupled]
        by_cases hio : w.dev.cfg.features.inOrder = true
        · simp only [hio, ↓reduceIte]
          cases w.dev.inFlight with
          | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
          | cons r _ =>
            dsimp only
            rename_i hid bw _
            by_cases hc : (r.headIdx == hid && decide (bw ≤ r.writableCap) && decide (bw < U32_MOD)) = true
            · rw [ite_eq_left hc]; exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
            · rw [ite_eq_right hc]; exact ⟨rfl, rfl, Nat.le_refl _⟩
        · have hiof := Bool.eq_false_iff.mpr hio
          simp only [hiof, Bool.false_eq_true, ↓reduceIte]
          cases w.dev.inFlight.find? _ with
          | none => exact ⟨rfl, rfl, Nat.le_refl _⟩
          | some r =>
            dsimp only
            rename_i hid bw
            by_cases hc : (decide (bw ≤ r.writableCap) && decide (bw < U32_MOD)) = true
            · rw [ite_eq_left hc]; exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
            · rw [ite_eq_right hc]; exact ⟨rfl, rfl, Nat.le_refl _⟩
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
      · dsimp only [stepSplitCoupled]
        split <;> exact ⟨rfl, rfl, Nat.le_refl _⟩
    unfold runSplitCoupledTrace
    cases hs : stepSplitCoupled pol ram w a with
    | mk w1 out1 =>
      rw [hs] at hstep hdrv1 hcons1 hcomp1
      dsimp only at hstep hdrv1 hcons1 hcomp1 ⊢
      obtain ⟨hinvF, hdrvF, hconsF, hcompF⟩ :=
        ih w1 (fun x hx => hdev x (List.mem_cons_of_mem _ hx)) hstep
      exact ⟨hinvF, hdrvF.trans hdrv1, hconsF.trans hcons1, Nat.le_trans hcomp1 hcompF⟩

/-- **Split §2.7.14 Dekker Disable-Drain-Enable-Recheck Completeness & Wakeup Theorem**:
    Starting from any reachable `SplitCoupledInv` world `w0`, suppose Phase 1 drains `w0.ring` while
    the Device concurrently executes **any** finite sequence of Device actions `raceActs`
    (completing `m ≥ 0` additional requests during the race window before notifications are
    re-enabled). Then `splitDrvDrainUsedWithRecheck w0.ring wRace.ring w0.drv`:
    1. Drains **both** the initial `w0.totalCompleted - w0.totalConsumed` entries and all `m`
       concurrent race-window entries (`elems.length = wRace.totalCompleted - w0.totalConsumed`),
    2. Synchronizes `drvFinal.lastSeenUsed = wRace.ring.usedIdx` (`splitDrvConsumeUsed finalRing drvFinal = none`),
    3. Re-arms `finalRing.availFlags = 0` and `finalRing.usedEvent = wRace.dev.nextUsed` while
       preserving `SplitCoupledInv`, and
    4. Guarantees that after the Device synchronizes `lastCheckedUsed` (via `.checkUsedNotify`),
       any subsequent `k > 0` completions fire `.notified true` with **zero** post-state assumptions! -/
@[oasis_helper] theorem splitCoupled_drainUsedWithRecheck_complete_and_wakeup
    (pol : QueuePolicy) (ram : RamLayout) (w0 : SplitCoupledWorld)
    (raceActs : List SplitCoupledAction)
    (hinv0 : SplitCoupledInv pol ram w0)
    (hrace_dev : ∀ a ∈ raceActs, isSplitDevAction a = true) :
    let (drv1, _) := splitDrvDrainAllUsed w0.drv.cfg.size w0.ring w0.drv
    let w1 : SplitCoupledWorld := { w0 with drv := drv1, totalConsumed := w0.totalCompleted }
    let wRace := (runSplitCoupledTrace pol ram w1 raceActs).1
    let (finalRing, drvFinal, elems) := splitDrvDrainUsedWithRecheck w0.ring wRace.ring w0.drv
    elems.length = wRace.totalCompleted - w0.totalConsumed ∧
    drvFinal.lastSeenUsed = wRace.ring.usedIdx ∧
    splitDrvConsumeUsed finalRing drvFinal = none ∧
    finalRing.availFlags = 0 ∧
    finalRing.usedEvent = wRace.dev.nextUsed ∧
    SplitCoupledInv pol ram
      { wRace with ring := finalRing, drv := drvFinal, totalConsumed := wRace.totalCompleted } ∧
    (∀ (devAfter : SplitDevState),
      let devSync := (stepSplitDevice pol ram finalRing wRace.dev .checkUsedNotify).2.1
      devAfter.needsReset = false →
      devAfter.lastCheckedUsed = devSync.lastCheckedUsed →
      devAfter.completedSinceCheck > 0 →
      devAfter.nextUsed = devAfter.lastCheckedUsed + BitVec.ofNat 16 devAfter.completedSinceCheck →
      (stepSplitDevice pol ram finalRing devAfter .checkUsedNotify).2.2 = .notified true) := by
  have hfuel1 : w0.totalCompleted - w0.totalConsumed ≤ w0.drv.cfg.size := by
    rw [hinv0.cfg_eq]
    have := hinv0.u_le_a; have := hinv0.a_le_p; have := hinv0.p_le_cap; omega
  have hdrain1 := splitCoupled_drainAllUsed_drains_to_empty hinv0 hfuel1
  cases hd1 : splitDrvDrainAllUsed w0.drv.cfg.size w0.ring w0.drv with
  | mk drv1 batch1 =>
    rw [hd1] at hdrain1
    dsimp only at hdrain1 ⊢
    rcases hdrain1 with ⟨hb1_len, hdrv1_cfg, hdrv1_seen, _, hinv1⟩
    let w1 : SplitCoupledWorld := { w0 with drv := drv1, totalConsumed := w0.totalCompleted }
    obtain ⟨hinvR, hdrvR, hconsR, hcompR⟩ :=
      runSplitCoupledTrace_dev_preserves_drv pol ram w1 raceActs hrace_dev hinv1
    let wRace := (runSplitCoupledTrace pol ram w1 raceActs).1
    change SplitCoupledInv pol ram wRace at hinvR
    change wRace.drv = drv1 at hdrvR
    change wRace.totalConsumed = w0.totalCompleted at hconsR
    change w0.totalCompleted ≤ wRace.totalCompleted at hcompR
    unfold splitDrvDrainUsedWithRecheck
    rw [hd1]
    dsimp only
    let reenabledRing : SplitSharedRing := {
      wRace.ring with
      availFlags := 0
      usedEvent  := drv1.lastSeenUsed
    }
    have hinv_reen : SplitCoupledInv pol ram { wRace with ring := reenabledRing } := by
      rcases hinvR.witness with ⟨witR⟩
      refine { hinvR with
        avail_flags_ok := by
          unfold SplitDriverAvailFlagsOk; dsimp only [reenabledRing]
          cases wRace.dev.cfg.features.eventIdx <;> simp
        witness := ⟨{ witR with
          unpopped_ok := fun j hj => witR.unpopped_ok j hj
          completed_ok := fun j hj => witR.completed_ok j hj }⟩
      }
    have ⟨_, hsz_maxR⟩ := splitWF_size_bounds hinvR.wf
    by_cases hrechk : (drv1.lastSeenUsed == reenabledRing.usedIdx) = true
    · rw [ite_eq_left hrechk]
      have heq_u16 : drv1.lastSeenUsed = wRace.ring.usedIdx := beq_iff_eq.mp hrechk
      have hno_race_comp : wRace.totalCompleted = w0.totalCompleted := by
        have hmod0 : (wRace.ring.usedIdx - wRace.drv.lastSeenUsed).toNat = 0 := by
          rw [hdrvR, ← heq_u16]; simp
        rw [hinvR.ring_used_eq, hinvR.drv_used_eq,
            mod16Sub_ofNat_eq_sub hinvR.c_le_u
              (by unfold U16_MOD; unfold MAX_QUEUE_SIZE at hsz_maxR; have := hinvR.u_le_a; have := hinvR.a_le_p; have := hinvR.p_le_cap; omega),
            hconsR] at hmod0
        omega
      have hnone_final : splitDrvConsumeUsed reenabledRing drv1 = none := by
        unfold splitDrvConsumeUsed
        dsimp only [reenabledRing]
        rw [← heq_u16]
        have hm0 : (drv1.lastSeenUsed - drv1.lastSeenUsed).toNat = 0 := by
          simp
        rw [hm0]; simp
      have hev_eq : drv1.lastSeenUsed = wRace.dev.nextUsed := by
        rw [heq_u16, hinvR.ring_used_eq, ← hinvR.dev_used_eq]
      have hinv_post : SplitCoupledInv pol ram
          { wRace with ring := reenabledRing, drv := drv1, totalConsumed := wRace.totalCompleted } := by
        have hsame : ({ wRace with ring := reenabledRing, drv := drv1, totalConsumed := wRace.totalCompleted } : SplitCoupledWorld) =
            { wRace with ring := reenabledRing } := by
          rw [← hdrvR, hno_race_comp, ← hconsR]
        rw [hsame]; exact hinv_reen
      refine ⟨by rw [hb1_len, hno_race_comp], heq_u16, hnone_final, rfl, hev_eq, hinv_post, ?_⟩
      intro devAfter hnr hlast_a hpos_a hnext_a
      let devSync := (stepSplitDevice pol ram reenabledRing wRace.dev .checkUsedNotify).2.1
      have hsync_step : devSync.lastCheckedUsed = wRace.dev.nextUsed := by
        dsimp only [devSync, stepSplitDevice, stepSplitDeviceWithCommitEvents]
        unfold stepSplitQueue
        have hnotReset : (SplitQueueAction.checkUsedNotify reenabledRing.availFlags reenabledRing.usedEvent != .resetQueue) = true := rfl
        have hok0 : splitDevCheckAvailFlagsOk reenabledRing.availFlags = true := rfl
        simp [hnotReset, hinvR.no_fault.1, hok0]
      exact splitDevCheckUsedNotify_armed_fires pol ram reenabledRing devAfter
        hnr (by rfl) hpos_a hnext_a (by
          cases devAfter.cfg.features.eventIdx
          · rfl
          · simp only [↓reduceIte]; dsimp only [reenabledRing]; rw [hev_eq, ← hsync_step, hlast_a])
    · rw [ite_eq_right hrechk]
      have hfuel2 : ({ wRace with ring := reenabledRing }).totalCompleted -
          ({ wRace with ring := reenabledRing }).totalConsumed ≤
          ({ wRace with ring := reenabledRing }).drv.cfg.size := by
        dsimp only
        rw [hinvR.cfg_eq]
        have := hinvR.u_le_a; have := hinvR.a_le_p; have := hinvR.p_le_cap; omega
      have hdrain2 := splitCoupled_drainAllUsed_drains_to_empty hinv_reen hfuel2
      dsimp only at hdrain2
      rw [hdrvR] at hdrain2
      cases hd2 : splitDrvDrainAllUsed drv1.cfg.size reenabledRing drv1 with
      | mk drv2 batch2 =>
        rw [hd2] at hdrain2
        dsimp only at hdrain2 ⊢
        rcases hdrain2 with ⟨hb2_len, _, hdrv2_seen, hnone2, hinv2⟩
        dsimp only [reenabledRing] at hdrv2_seen
        let finalRing : SplitSharedRing := {
          reenabledRing with
          availFlags := 0
          usedEvent  := drv2.lastSeenUsed
        }
        have hev2_eq : drv2.lastSeenUsed = wRace.dev.nextUsed := by
          rw [hdrv2_seen, hinvR.ring_used_eq, ← hinvR.dev_used_eq]
        have hnone_f : splitDrvConsumeUsed finalRing drv2 = none := by
          unfold splitDrvConsumeUsed at hnone2 ⊢
          exact hnone2
        have hinv_final : SplitCoupledInv pol ram
            { wRace with ring := finalRing, drv := drv2, totalConsumed := wRace.totalCompleted } := by
          rcases hinv2.witness with ⟨wit2⟩
          exact { hinv2 with
            avail_flags_ok := by
              unfold SplitDriverAvailFlagsOk; dsimp only [finalRing]
              cases wRace.dev.cfg.features.eventIdx <;> simp
            witness := ⟨{ wit2 with
              unpopped_ok := fun j hj => wit2.unpopped_ok j hj
              completed_ok := fun j hj => wit2.completed_ok j hj }⟩
          }
        refine ⟨?_, hdrv2_seen, hnone_f, rfl, hev2_eq, hinv_final, ?_⟩
        · rw [List.length_append, hb1_len, hb2_len, hconsR]
          dsimp only [wRace, w1] at hcompR ⊢
          have := hinv0.c_le_u; omega
        · intro devAfter hnr hlast_a hpos_a hnext_a
          let devSync := (stepSplitDevice pol ram finalRing wRace.dev .checkUsedNotify).2.1
          have hsync_step : devSync.lastCheckedUsed = wRace.dev.nextUsed := by
            dsimp only [devSync, stepSplitDevice, stepSplitDeviceWithCommitEvents]
            unfold stepSplitQueue
            have hnotReset : (SplitQueueAction.checkUsedNotify finalRing.availFlags finalRing.usedEvent != .resetQueue) = true := rfl
            have hok0 : splitDevCheckAvailFlagsOk finalRing.availFlags = true := rfl
            simp [hnotReset, hinvR.no_fault.1, hok0]
          exact splitDevCheckUsedNotify_armed_fires pol ram finalRing devAfter
            hnr (by rfl) hpos_a hnext_a (by
              cases devAfter.cfg.features.eventIdx
              · rfl
              · simp only [↓reduceIte]; dsimp only [finalRing]; rw [hev2_eq, ← hsync_step, hlast_a])

/-! ## 7. Constructive Closed-Loop Split Witness (Direct + Indirect + Out-of-Order + Reclamation) -/

/-- **Constructive Split Closed-Loop Witness (`QueuePolicy.oasisStrict`)**:
    Executes a closed-loop trace over `initSplitCoupledWorld` (`size = 4`, `EVENT_IDX` + `INDIRECT_DESC`)
    demonstrating:
    1. Driver publishing a 2-descriptor direct scatter-gather chain (1 readable + 1 writable),
    2. Driver publishing a 1-level `VIRTIO_F_INDIRECT_DESC` chain (1 readable + 1 writable indirect entries),
    3. Driver `EVENT_IDX` kick check firing `true` and Device handling `.kick`,
    4. Device popping both chains into `inFlight` and completing the **second** chain first
       (out-of-order completion!),
    5. Device `EVENT_IDX` notification check firing `.notified true`,
    6. Device completing the first chain, and Driver draining both `UsedElem`s in completion order,
       restoring all `4` descriptor slots to `drv.freeSlots` with `needsReset = false`! -/
@[oasis_helper] theorem witness_split_coupled_closed_loop_ooo_and_indirect :
    let cfg : VqConfig := {
      size := 4
      features := { eventIdx := true, indirectDesc := true }
      descAddr := 0x1000
      driverAreaAddr := 0x2000
      deviceAreaAddr := 0x3000
    }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let trace : List SplitCoupledAction := [
      -- 1. Supply 2-descriptor direct buffer (slots 0, 1; headIdx = 0)
      .drvPublishDirect [⟨0x10000, 64⟩] [⟨0x20000, 256⟩],
      -- 2. Supply 1-level indirect chain at free slot 2 (headIdx = 2, table at 0x50000)
      .drvPublishIndirect 0x50000 [⟨0x60000, 128⟩] [⟨0x70000, 64⟩],
      -- 3. Check & send kick (fires true because avail_event = 0 was crossed!)
      .drvCheckAndKick false,
      -- 4. Device pops both requests (head 0, then head 2)
      .devPopAvail,
      .devPopAvail,
      -- 5. Device completes head 2 FIRST (out of order, 48 bytes written) & notifies driver
      .devCompleteById 2 48,
      .devCheckUsedNotify,
      -- 6. Device completes head 0 SECOND (120 bytes written)
      .devCompleteById 0 120,
      -- 7. Driver consumes both used entries (receiving head 2 first, then head 0!)
      .drvConsumeUsed,
      .drvConsumeUsed,
      -- 8. Queue reset (`resetAll`) followed by a fresh post-reset round-trip!
      .resetAll,
      .drvPublishDirect [⟨0x80000, 32⟩] [⟨0x90000, 64⟩],
      .devPopAvail,
      .devCompleteHead 64,
      .drvConsumeUsed
    ]
    let (wFinal, outs) := runSplitCoupledTrace QueuePolicy.oasisStrict ram (initSplitCoupledWorld cfg) trace
    cfg.splitWF ram = true ∧
    wFinal.dev.needsReset = false ∧
    wFinal.totalPublished = 1 ∧
    wFinal.totalPopped = 1 ∧
    wFinal.totalCompleted = 1 ∧
    wFinal.totalConsumed = 1 ∧
    wFinal.drv.activeReqs = [] ∧
    wFinal.drv.freeSlots.length = 4 ∧
    outs = [
      .drvPublished 0,
      .drvPublished 2,
      .drvKickChecked true (some .spuriousKick),
      .devStep (.popped { headIdx := 0, readable := [⟨0x10000, 64⟩], writable := [⟨0x20000, 256⟩], writableCap := 256, stepsVisited := 2 }),
      .devStep (.popped { headIdx := 2, readable := [⟨0x60000, 128⟩], writable := [⟨0x70000, 64⟩], writableCap := 64, stepsVisited := 2 }),
      .devStep (.completed { id := 2, len := 48 } true),
      .devStep (.notified true),
      .devStep (.completed { id := 0, len := 120 } true),
      .drvConsumed (some { id := 2, len := 48 }),
      .drvConsumed (some { id := 0, len := 120 }),
      .resetDone,
      .drvPublished 0,
      .devStep (.popped { headIdx := 0, readable := [⟨0x80000, 32⟩], writable := [⟨0x90000, 64⟩], writableCap := 64, stepsVisited := 2 }),
      .devStep (.completed { id := 0, len := 64 } true),
      .drvConsumed (some { id := 0, len := 64 })
    ] := by
  decide

private theorem mod16Sub_self_zero (a : BitVec 16) : (a - a).toNat = 0 := by
  simp

private theorem mod16Sub_succ_one (a : BitVec 16) : ((a + 1) - a).toNat = 1 := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]
  rfl

/-- §2.7.6.1 (`split.avail.monotonic_idx`): Every successful execution of
    `splitDrvPublishDirectBuffer` under `SplitCoupledInv` satisfies `SplitAvailMonotonicStep`
    (monotonic forward 16-bit `avail.idx` progression within queue capacity). -/
@[oasis_helper] theorem splitDrvPublishDirectBuffer_monotonic_avail
    {pol : QueuePolicy} {ram : RamLayout} {w : SplitCoupledWorld}
    {readable writable : List GuestRange}
    {ring' : SplitSharedRing} {drv' : SplitDriverState} {req : SplitDrvActiveReq}
    (hinv : SplitCoupledInv pol ram w)
    (hpub : splitDrvPublishDirectBuffer pol ram w.ring w.drv readable writable =
      some (ring', drv', req)) :
    SplitAvailMonotonicStep w.dev.cfg.size w.dev.inFlight.length
      w.drv.availIdxShadow drv'.availIdxShadow := by
  have ⟨_, hsz_max⟩ := splitWF_size_bounds hinv.wf
  have hinv' := splitPublishDirect_preserves_inv hinv hpub
  have hadv : drv'.availIdxShadow = w.drv.availIdxShadow + 1 := by
    rw [hinv'.drv_avail_eq, hinv.drv_avail_eq]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat]
  unfold SplitAvailMonotonicStep
  rw [hadv, mod16Sub_succ_one]
  rcases hinv.witness with ⟨wit⟩
  have hlen : w.dev.inFlight.length = w.totalPopped - w.totalCompleted := by
    rw [wit.inflight_eq, List.length_map, wit.inflight_len]
  have hcap' : w.totalPublished + 1 ≤ w.totalConsumed + w.dev.cfg.size := hinv'.p_le_cap
  have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p
  exact ⟨hsz_max, by omega⟩

/-- §2.7.6.1 (`split.avail.monotonic_idx`): Every non-reset transition of `stepSplitCoupled`
    under `SplitCoupledInv` satisfies `SplitAvailMonotonicStep` on `(w.drv.availIdxShadow,
    w'.drv.availIdxShadow)`. -/
@[model_check "split.avail.monotonic_idx", oasis_helper]
theorem stepSplitCoupled_monotonic_avail
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (act : SplitCoupledAction)
    (hinv : SplitCoupledInv pol ram w) (hnotReset : act ≠ .resetAll) :
    let (w', _) := stepSplitCoupled pol ram w act
    SplitAvailMonotonicStep w'.dev.cfg.size w.dev.inFlight.length
      w.drv.availIdxShadow w'.drv.availIdxShadow := by
  have ⟨_, hsz_max⟩ := splitWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  have hlen : w.dev.inFlight.length = w.totalPopped - w.totalCompleted := by
    rw [wit.inflight_eq, List.length_map, wit.inflight_len]
  have hzero : ∀ k, k ≤ w.dev.cfg.size → SplitAvailMonotonicStep w.dev.cfg.size k
      w.drv.availIdxShadow w.drv.availIdxShadow := by
    intro k hk
    unfold SplitAvailMonotonicStep
    rw [mod16Sub_self_zero]
    exact ⟨hsz_max, by omega⟩
  have hbase : SplitAvailMonotonicStep w.dev.cfg.size w.dev.inFlight.length
      w.drv.availIdxShadow w.drv.availIdxShadow := by
    apply hzero
    rw [hlen]
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap
    omega
  cases act with
  | resetAll => exact absurd rfl hnotReset
  | drvPublishDirect readable writable =>
    dsimp only [stepSplitCoupled]
    cases hpub : splitDrvPublishDirectBuffer pol ram w.ring w.drv readable writable with
    | none => exact hbase
    | some triple =>
      rcases triple with ⟨ring', drv', req⟩
      exact splitDrvPublishDirectBuffer_monotonic_avail hinv hpub
  | drvPublishIndirect indTableAddr readable writable =>
    dsimp only [stepSplitCoupled]
    cases hpub : splitDrvPublishIndirect pol ram w.ring w.drv indTableAddr readable writable with
    | none => exact hbase
    | some triple =>
      rcases triple with ⟨ring', drv', req⟩
      have hinv' := splitPublishIndirect_preserves_inv hinv hpub
      have hadv : drv'.availIdxShadow = w.drv.availIdxShadow + 1 := by
        rw [hinv'.drv_avail_eq, hinv.drv_avail_eq]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      dsimp only
      unfold SplitAvailMonotonicStep
      rw [hadv, mod16Sub_succ_one]
      have hcap' : w.totalPublished + 1 ≤ w.totalConsumed + w.dev.cfg.size := hinv'.p_le_cap
      have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p
      exact ⟨hsz_max, by omega⟩
  | drvCheckAndKick forceSpurious =>
    dsimp only [stepSplitCoupled]
    split
    · have hcfg : (stepSplitDevice pol ram w.ring w.dev .kick).2.1.cfg = w.dev.cfg :=
        stepSplitDevice_cfg pol ram w.ring w.dev .kick
      dsimp only
      rw [hcfg]
      exact hbase
    · exact hbase
  | drvReceiveUsedNotify => exact hbase
  | drvConsumeUsed =>
    dsimp only [stepSplitCoupled]
    cases hc : splitDrvConsumeUsed w.ring w.drv with
    | none => exact hbase
    | some triple =>
      rcases triple with ⟨drv', elem, req⟩
      have hadv : drv'.availIdxShadow = w.drv.availIdxShadow := by
        unfold splitDrvConsumeUsed at hc
        split at hc
        · cases hc
        · dsimp only at hc
          split at hc
          · cases hc
          · split at hc
            · cases hc
            · simp only [Option.some.injEq, Prod.mk.injEq] at hc
              rw [← hc.1]
      dsimp only
      rw [hadv]
      exact hbase
  | drvSetUsedNotifyHints availFlags usedEvent =>
    dsimp only [stepSplitCoupled]
    cases splitDrvSetUsedNotifyHints w.ring w.drv availFlags usedEvent <;> exact hbase
  | devPopAvail =>
    dsimp only [stepSplitCoupled]
    have hcfg : (stepSplitDevice pol ram w.ring w.dev .popAvail).2.1.cfg = w.dev.cfg :=
      stepSplitDevice_cfg pol ram w.ring w.dev .popAvail
    simpa [hcfg] using hbase
  | devCompleteHead bytesWritten =>
    dsimp only [stepSplitCoupled]
    cases hinf : w.dev.inFlight with
    | nil => exact hzero 0 (Nat.zero_le _)
    | cons req rest =>
      have hcfg : (stepSplitDevice pol ram w.ring w.dev
          (.completeUsed req.headIdx (min bytesWritten req.writableCap))).2.1.cfg = w.dev.cfg :=
        stepSplitDevice_cfg pol ram w.ring w.dev _
      have hk : rest.length + 1 ≤ w.dev.cfg.size := by
        have h1 : (req :: rest).length = w.dev.inFlight.length := by rw [← hinf]
        rw [← List.length_cons, h1, hlen]
        have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap
        omega
      dsimp only
      rw [hcfg]
      exact hzero (rest.length + 1) hk
  | devCompleteById headIdx bytesWritten =>
    dsimp only [stepSplitCoupled]
    by_cases hio : w.dev.cfg.features.inOrder = true
    · rw [ite_eq_left hio]
      cases hinf : w.dev.inFlight with
      | nil => exact hzero 0 (Nat.zero_le _)
      | cons req rest =>
        have hk : rest.length + 1 ≤ w.dev.cfg.size := by
          have h1 : (req :: rest).length = w.dev.inFlight.length := by rw [← hinf]
          rw [← List.length_cons, h1, hlen]
          have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap
          omega
        dsimp only
        by_cases hcond :
            (req.headIdx == headIdx && decide (bytesWritten ≤ req.writableCap) &&
              decide (bytesWritten < U32_MOD)) = true
        · rw [ite_eq_left hcond]
          have hcfg : (stepSplitDevice pol ram w.ring w.dev
              (.completeUsed headIdx bytesWritten)).2.1.cfg = w.dev.cfg :=
            stepSplitDevice_cfg pol ram w.ring w.dev _
          dsimp only
          rw [hcfg]
          exact hzero (rest.length + 1) hk
        · rw [ite_eq_right hcond]
          exact hzero (rest.length + 1) hk
    · rw [ite_eq_right hio]
      cases w.dev.inFlight.find? (fun r => r.headIdx == headIdx) with
      | none => exact hbase
      | some req =>
        dsimp only
        by_cases hcond :
            (decide (bytesWritten ≤ req.writableCap) && decide (bytesWritten < U32_MOD)) = true
        · rw [ite_eq_left hcond]
          have hcfg : (stepSplitDevice pol ram w.ring w.dev
              (.completeUsed headIdx bytesWritten)).2.1.cfg = w.dev.cfg :=
            stepSplitDevice_cfg pol ram w.ring w.dev _
          dsimp only
          rw [hcfg]
          exact hbase
        · rw [ite_eq_right hcond]
          exact hbase
  | devCheckUsedNotify =>
    dsimp only [stepSplitCoupled]
    have hcfg : (stepSplitDevice pol ram w.ring w.dev .checkUsedNotify).2.1.cfg = w.dev.cfg :=
      stepSplitDevice_cfg pol ram w.ring w.dev .checkUsedNotify
    simpa [hcfg] using hbase
  | devUpdateAvailEvent usedFlags availEvent =>
    dsimp only [stepSplitCoupled]
    by_cases hbad : (!splitDeviceUsedFlagsCheck w.dev.cfg.features usedFlags) = true
    · rw [ite_eq_left hbad]
      exact hbase
    · rw [ite_eq_right hbad]
      have hcfg : (stepSplitDevice pol ram w.ring w.dev
          (.updateAvailEvent usedFlags availEvent)).2.1.cfg = w.dev.cfg :=
        stepSplitDevice_cfg pol ram w.ring w.dev _
      dsimp only
      rw [hcfg]
      exact hbase

/-- §2.7.6.1 (`split.avail.monotonic_idx`): No non-reset transition of `stepSplitCoupled`
    decrements the observable `ring.availIdx` modulo `2^16` (the modular advance stays within
    remaining queue capacity). -/
@[oasis "split.avail.monotonic_idx" obligation]
theorem stepSplitCoupled_avail_not_decremented
    (pol : QueuePolicy) (ram : RamLayout) (w : SplitCoupledWorld)
    (act : SplitCoupledAction)
    (hcap : w.drv.activeReqs.length ≤ w.drv.cfg.size)
    (hshadow : w.ring.availIdx = w.drv.availIdxShadow)
    (hnotReset : act ≠ .resetAll) :
    let (w', _) := stepSplitCoupled pol ram w act
    w.drv.activeReqs.length + (w'.ring.availIdx - w.ring.availIdx).toNat ≤
      w.drv.cfg.size := by
  have hzero :
      w.drv.activeReqs.length + (w.ring.availIdx - w.ring.availIdx).toNat ≤
        w.drv.cfg.size := by
    rw [mod16Sub_self_zero]; omega
  cases act with
  | resetAll => exact absurd rfl hnotReset
  | drvPublishDirect readable writable =>
    dsimp only [stepSplitCoupled]
    cases hpub : splitDrvPublishDirectBuffer pol ram w.ring w.drv readable writable with
    | none => exact hzero
    | some triple =>
      rcases triple with ⟨ring', drv', req⟩
      dsimp only
      unfold splitDrvPublishDirectBuffer at hpub
      dsimp only at hpub
      split at hpub
      · cases hpub
      · rename_i hguard
        have hlt : w.drv.activeReqs.length < w.drv.cfg.size := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
          omega
        split at hpub
        · cases hpub
        · cases hpub
        · split at hpub
          · cases hpub
          · simp only [Option.some.injEq, Prod.mk.injEq] at hpub
            have hr' : ring'.availIdx = w.ring.availIdx + 1 := by
              rw [← hpub.1, hshadow]
            rw [hr', mod16Sub_succ_one]
            omega
  | drvPublishIndirect indTableAddr readable writable =>
    dsimp only [stepSplitCoupled]
    cases hpub : splitDrvPublishIndirect pol ram w.ring w.drv indTableAddr readable writable with
    | none => exact hzero
    | some triple =>
      rcases triple with ⟨ring', drv', req⟩
      dsimp only
      unfold splitDrvPublishIndirect at hpub
      dsimp only at hpub
      split at hpub
      · cases hpub
      · rename_i hguard
        have hlt : w.drv.activeReqs.length < w.drv.cfg.size := by
          simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hguard
          omega
        split at hpub
        · cases hpub
        · split at hpub
          · cases hpub
          · split at hpub
            · cases hpub
            · simp only [Option.some.injEq, Prod.mk.injEq] at hpub
              have hr' : ring'.availIdx = w.ring.availIdx + 1 := by
                rw [← hpub.1, hshadow]
              rw [hr', mod16Sub_succ_one]
              omega
  | drvCheckAndKick forceSpurious =>
    dsimp only [stepSplitCoupled]
    split
    · dsimp only
      have hkeep := (stepSplitDevice_preserves_driverAndDescArea pol ram w.ring w.dev .kick).2.2.2.1
      rw [hkeep]
      exact hzero
    · exact hzero
  | drvReceiveUsedNotify => exact hzero
  | drvConsumeUsed =>
    dsimp only [stepSplitCoupled]
    cases splitDrvConsumeUsed w.ring w.drv <;> exact hzero
  | drvSetUsedNotifyHints availFlags usedEvent =>
    dsimp only [stepSplitCoupled]
    cases hh : splitDrvSetUsedNotifyHints w.ring w.drv availFlags usedEvent with
    | none => exact hzero
    | some ring' =>
      dsimp only
      unfold splitDrvSetUsedNotifyHints at hh
      split at hh
      · cases hh
      · injection hh with hr'
        rw [← hr']
        exact hzero
  | devPopAvail =>
    dsimp only [stepSplitCoupled]
    have hkeep := (stepSplitDevice_preserves_driverAndDescArea pol ram w.ring w.dev .popAvail).2.2.2.1
    rw [hkeep]
    exact hzero
  | devCompleteHead bytesWritten =>
    dsimp only [stepSplitCoupled]
    cases w.dev.inFlight with
    | nil => exact hzero
    | cons req rest =>
      dsimp only
      have hkeep := (stepSplitDevice_preserves_driverAndDescArea pol ram w.ring w.dev
        (.completeUsed req.headIdx (min bytesWritten req.writableCap))).2.2.2.1
      rw [hkeep]
      exact hzero
  | devCompleteById headIdx bytesWritten =>
    dsimp only [stepSplitCoupled]
    split
    · cases w.dev.inFlight with
      | nil => exact hzero
      | cons req rest =>
        dsimp only
        split
        · have hkeep := (stepSplitDevice_preserves_driverAndDescArea pol ram w.ring w.dev
            (.completeUsed headIdx bytesWritten)).2.2.2.1
          rw [hkeep]
          exact hzero
        · exact hzero
    · cases w.dev.inFlight.find? (fun r => r.headIdx == headIdx) with
      | none => exact hzero
      | some req =>
        dsimp only
        split
        · have hkeep := (stepSplitDevice_preserves_driverAndDescArea pol ram w.ring w.dev
            (.completeUsed headIdx bytesWritten)).2.2.2.1
          rw [hkeep]
          exact hzero
        · exact hzero
  | devCheckUsedNotify =>
    dsimp only [stepSplitCoupled]
    have hkeep := (stepSplitDevice_preserves_driverAndDescArea pol ram w.ring w.dev
      .checkUsedNotify).2.2.2.1
    rw [hkeep]
    exact hzero
  | devUpdateAvailEvent usedFlags availEvent =>
    dsimp only [stepSplitCoupled]
    split
    · exact hzero
    · have hkeep := (stepSplitDevice_preserves_driverAndDescArea pol ram w.ring w.dev
        (.updateAvailEvent usedFlags availEvent)).2.2.2.1
      rw [hkeep]
      exact hzero

end LeanVirtio.Strong

namespace LeanVirtio

open LeanVirtio.Strong

/-! ## 8. Byte-Coupled Concurrent Split Driver Invariant & Completeness Theorems (§2.7) -/

@[oasis_helper] theorem readBytesAt_writeSpan_eq (mem : GuestByteMem) (base : Nat)
    (vals : List UInt8) :
    readBytesAt (writeSpan mem base vals) base vals.length = vals := by
  apply List.ext_getElem
  · simp [readBytesAt]
  · intro i hi1 hi2
    simp only [readBytesAt, List.length_map, List.length_range] at hi1
    simp only [readBytesAt, List.getElem_map, List.getElem_range, writeSpan]
    have hIn : base ≤ base + i ∧ base + i < base + vals.length := by omega
    simp [hIn]

@[oasis_helper] theorem readBytesAt_writeSpan_disjoint (mem : GuestByteMem)
    (base addr len : Nat) (vals : List UInt8)
    (hDisj : GuestRange.disjoint ⟨base, vals.length⟩ ⟨addr, len⟩) :
    readBytesAt (writeSpan mem base vals) addr len =
      readBytesAt mem addr len := by
  apply List.ext_getElem
  · simp [readBytesAt]
  · intro i hi1 hi2
    simp only [readBytesAt, List.length_map, List.length_range] at hi1
    simp only [readBytesAt, List.getElem_map, List.getElem_range, writeSpan]
    have hOut : ¬ (base ≤ addr + i ∧ addr + i < base + vals.length) := by
      rcases hDisj with h0 | h0 | hL | hR <;> dsimp only at * <;> omega
    simp [hOut]

@[oasis_helper] theorem readU16At_writeSpan_eq (mem : GuestByteMem) (base : Nat) (v : BitVec 16) :
    readU16At (writeSpan mem base (encodeLE16 v)) base = v := by
  have h := readBytesAt_writeSpan_eq mem base (encodeLE16 v)
  simp only [readBytesAt, encodeLE16, List.length_cons, List.length_nil, List.range_succ,
    List.range_zero, List.map_nil, List.map_cons, List.nil_append, List.cons_append,
    Nat.add_zero, List.cons.injEq, and_true] at h
  unfold readU16At encodeLE16
  rw [h.1, h.2]
  exact decodeLE16_encodeLE16 v

@[oasis_helper] theorem readU16At_writeSpan_disjoint (mem : GuestByteMem)
    (base addr : Nat) (vals : List UInt8)
    (hDisj : GuestRange.disjoint ⟨base, vals.length⟩ ⟨addr, 2⟩) :
    readU16At (writeSpan mem base vals) addr = readU16At mem addr := by
  have hR := readBytesAt_writeSpan_disjoint mem base addr 2 vals hDisj
  simp only [readBytesAt, List.range_succ, List.range_zero,
    List.map_nil, List.map_cons, List.nil_append, List.cons_append,
    Nat.add_zero, List.cons.injEq, and_true] at hR
  unfold readU16At
  rw [hR.1, hR.2]

@[oasis_helper] theorem readSplitDescAt_writeSpan_disjoint (mem : GuestByteMem)
    (base table idx : Nat) (vals : List UInt8)
    (hDisj : GuestRange.disjoint ⟨base, vals.length⟩ ⟨table + 16 * idx, 16⟩) :
    readSplitDescAt (writeSpan mem base vals) table idx =
      readSplitDescAt mem table idx := by
  unfold readSplitDescAt
  dsimp only [splitDescStride_eq]
  rw [readBytesAt_writeSpan_disjoint mem base (table + 16 * idx) 16 vals hDisj]

@[oasis_helper] theorem readSplitDescAt_writeSpan_eq (mem : GuestByteMem)
    (table idx : Nat) (d : SplitDesc) :
    readSplitDescAt
      (writeSpan mem (table + 16 * idx) (encodeSplitDescLE d)) table idx = some d := by
  have hLen : (encodeSplitDescLE d).length = 16 := rfl
  unfold readSplitDescAt
  dsimp only [splitDescStride_eq]
  have hRead := readBytesAt_writeSpan_eq mem (table + 16 * idx) (encodeSplitDescLE d)
  rw [hLen] at hRead
  rw [hRead]
  exact decodeSplitDescLE_encodeSplitDescLE d

@[oasis_helper] theorem disjoint_of_containsRange {super1 super2 sub1 sub2 : GuestRange}
    (hDisj : super1.disjoint super2)
    (h1 : super1.containsRange sub1)
    (h2 : super2.containsRange sub2) :
    sub1.disjoint sub2 := by
  rcases h1 with h1z | ⟨h1l, h1r⟩
  · exact Or.inl h1z
  · rcases h2 with h2z | ⟨h2l, h2r⟩
    · exact Or.inr (Or.inl h2z)
    · rcases hDisj with hs1z | hs2z | hs12 | hs21
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega

-- Independently pin the wire addresses for arbitrary queue sizes and slot indices.
private theorem splitRingABI (cfg : VqConfig) :
    availFlagsAddr cfg = cfg.availRingAddr ∧
    availIdxAddr cfg = cfg.availRingAddr + 2 ∧
    usedIdxAddr cfg = cfg.usedRingAddr + 2 ∧
    (∀ (slot : Nat), availSlotAddr cfg slot = cfg.availRingAddr + 4 + 2 * slot) ∧
    (∀ (slot : Nat), usedElemAddr cfg slot = cfg.usedRingAddr + 4 + 8 * slot) ∧
    usedEventAddr cfg = cfg.availRingAddr + 4 + 2 * cfg.size ∧
    availEventAddr cfg = cfg.usedRingAddr + 4 + 8 * cfg.size :=
  ⟨rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, rfl, rfl⟩

private example :
    let cfg : VqConfig :=
      { size := 4, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000 }
    availSlotAddr cfg 0 = 0x2004 ∧ availSlotAddr cfg 3 = 0x200a ∧ usedEventAddr cfg = 0x200c ∧
    usedElemAddr cfg 0 = 0x3004 ∧ usedElemAddr cfg 3 = 0x301c ∧ availEventAddr cfg = 0x3024 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

@[oasis_helper] theorem splitDescEntry_within (cfg : VqConfig) {idx : Nat}
    (hIdx : idx < cfg.size) :
    cfg.splitDescArea.containsRange ⟨cfg.descTableAddr + 16 * idx, 16⟩ := by
  unfold GuestRange.containsRange VqConfig.splitDescArea VqConfig.splitDescTableBytes
    VqConfig.descTableAddr
  right
  dsimp only [splitDescStride_eq]
  exact ⟨by omega, by omega⟩

private theorem splitAvailRingBytes_eq (cfg : VqConfig) :
    cfg.splitAvailRingBytes = 6 + 2 * cfg.size := rfl

@[oasis_helper] theorem availFlags_within (cfg : VqConfig) :
    cfg.splitAvailArea.containsRange ⟨availFlagsAddr cfg, 2⟩ := by
  simp only [GuestRange.containsRange, VqConfig.splitAvailArea,
    splitAvailRingBytes_eq, splitRingABI, VqConfig.availRingAddr]
  right
  exact ⟨by omega, by omega⟩

@[oasis_helper] theorem availIdx_within (cfg : VqConfig) :
    cfg.splitAvailArea.containsRange ⟨availIdxAddr cfg, 2⟩ := by
  simp only [GuestRange.containsRange, VqConfig.splitAvailArea,
    splitAvailRingBytes_eq, splitRingABI, VqConfig.availRingAddr]
  right
  exact ⟨by omega, by omega⟩

@[oasis_helper] theorem availSlot_within (cfg : VqConfig) {slot : Nat}
    (hSlot : slot < cfg.size) :
    cfg.splitAvailArea.containsRange ⟨availSlotAddr cfg slot, 2⟩ := by
  simp only [GuestRange.containsRange, VqConfig.splitAvailArea,
    splitAvailRingBytes_eq, splitRingABI, VqConfig.availRingAddr]
  right
  exact ⟨by omega, by omega⟩

@[oasis_helper] theorem usedEvent_within (cfg : VqConfig) :
    cfg.splitAvailArea.containsRange ⟨usedEventAddr cfg, 2⟩ := by
  simp only [GuestRange.containsRange, VqConfig.splitAvailArea,
    splitAvailRingBytes_eq, splitRingABI, VqConfig.availRingAddr]
  right
  exact ⟨by omega, by omega⟩

@[oasis_helper] theorem disjointChainSlots_symm {a b : ActiveChain}
    (h : DisjointChainSlots a b) : DisjointChainSlots b a := by
  intro p hp hInA
  rw [List.mem_map] at hInA
  rcases hInA with ⟨q, hq, hEq⟩
  exact h q hq (hEq ▸ List.mem_map_of_mem hp)

@[oasis_helper] theorem DriverWorld.Inv.heads_perm {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld}
    (hInv : w.Inv ram cfg) :
    (w.drv.activeReqs.map (·.headIdx)).Perm (w.allActive.map (·.headIdx)) := by
  have hMap := hInv.activeReqs_perm.map (·.headIdx)
  rw [List.map_map] at hMap
  exact hMap

/-- Update only `avail.flags` when `splitDriverAvailFlagsCheck` holds, leaving `used_event` at
    `w.ring.usedEvent`. -/
@[oasis_helper] theorem DriverStep.updateAvailFlags {ram : RamLayout}
    {w : DriverWorld} (flags : BitVec 16)
    (hFlagsOk : splitDriverAvailFlagsCheck w.drv.cfg.features flags = true) :
    DriverStep ram w
      { w with
        mem := writeSpan
          (writeSpan w.mem (availFlagsAddr w.drv.cfg) (encodeLE16 flags))
          (usedEventAddr w.drv.cfg) (encodeLE16 w.ring.usedEvent)
        ring := { w.ring with availFlags := flags } } :=
  DriverStep.updateHints flags w.ring.usedEvent (by
    simp [splitDrvSetUsedNotifyHints, hFlagsOk])

/-- Update only `used_event` when `splitDriverAvailFlagsCheck` already holds for
    `w.ring.availFlags`. -/
@[oasis_helper] theorem DriverStep.updateUsedEvent {ram : RamLayout}
    {w : DriverWorld} (usedEvent : BitVec 16)
    (hFlagsOk : splitDriverAvailFlagsCheck w.drv.cfg.features w.ring.availFlags = true) :
    DriverStep ram w
      { w with
        mem := writeSpan
          (writeSpan w.mem (availFlagsAddr w.drv.cfg) (encodeLE16 w.ring.availFlags))
          (usedEventAddr w.drv.cfg) (encodeLE16 usedEvent)
        ring := { w.ring with usedEvent := usedEvent } } :=
  DriverStep.updateHints w.ring.availFlags usedEvent (by
    simp [splitDrvSetUsedNotifyHints, hFlagsOk])

@[oasis_helper] theorem splitWF_size_pow2_bounds {cfg : VqConfig} {ram : RamLayout}
    (h : cfg.splitWF ram = true) :
    0 < cfg.size ∧ cfg.size ≤ MAX_QUEUE_SIZE ∧
      isPowerOfTwo cfg.size = true := by
  simp only [VqConfig.splitWF, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hMax, hPow⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩ := h
  exact ⟨((isPowerOfTwo_eq_true_iff cfg.size).mp hPow).1, hMax, hPow⟩

private theorem mod16Sub_succ_left (a b : BitVec 16)
    (hLt : (a - b).toNat < 65535) :
    ((a + 1) - b).toNat =
      (a - b).toNat + 1 := by
  simp at *
  omega

/-- §2.7.10.1: The driver initializes the used ring's flags to zero at allocation. -/
@[oasis "split.notify.drv_used_ring_flags_init" obligation,
  oasis "split.notify.drv_used_ring_flags_init" refinement]
theorem DriverWorld.init_usedFlags (mem : GuestByteMem) (cfg : VqConfig) :
    readU16At (DriverWorld.init mem cfg).mem cfg.usedRingAddr = 0 :=
  readU16At_writeSpan_eq mem cfg.usedRingAddr 0

@[oasis_helper] theorem DriverWorld.init_inv {mem : GuestByteMem} {ram : RamLayout}
    {cfg : VqConfig}
    (hWf : cfg.splitWF ram = true) (hDisj : AreasDisjoint cfg)
    (hAvIdx : readU16At mem (availIdxAddr cfg) = 0)
    (hAvFlags : readU16At mem (availFlagsAddr cfg) = 0)
    (hUsedEv : readU16At mem (usedEventAddr cfg) = 0) :
    (DriverWorld.init mem cfg).Inv ram cfg := by
  have hFlags : cfg.splitUsedArea.containsRange ⟨cfg.usedRingAddr, 2⟩ := by
    refine Or.inr ⟨Nat.le_refl _, ?_⟩
    change cfg.usedRingAddr + 2 ≤ cfg.usedRingAddr + (6 + 8 * cfg.size)
    omega
  have hAvail {addr : Nat} (h : cfg.splitAvailArea.containsRange ⟨addr, 2⟩) :
      readU16At (DriverWorld.init mem cfg).mem addr = readU16At mem addr :=
    readU16At_writeSpan_disjoint mem cfg.usedRingAddr addr (encodeLE16 0)
      (disjoint_of_containsRange (GuestRange.disjoint_symm hDisj.2.2) hFlags h)
  exact {
    cfg_eq := rfl
    wf := hWf
    disjoint := hDisj
    cap := Nat.zero_le _
    pairwise_disjoint := List.Pairwise.nil
    nodup_heads := List.nodup_nil
    activeReqs_perm := List.Perm.refl []
    freeSlots_nodup := by
      simpa [DriverWorld.init, initSplitDriverState] using List.nodup_range
    freeSlots_bounds := fun s hs => by
      simpa [DriverWorld.init, initSplitDriverState] using hs
    freeSlots_disjoint := fun _ h => by simp [DriverWorld.allActive, DriverWorld.init] at h
    availFlags_ok := by
      simp [DriverWorld.init, initSplitSharedRing, splitDriverAvailFlagsCheck]
    ring_availIdx_eq := rfl
    ring_descTable_len := by
      simp [DriverWorld.init, initSplitSharedRing]
    ring_availRing_len := by
      simp [DriverWorld.init, initSplitSharedRing]
    usedRing_len := by
      simp [DriverWorld.init, initSplitSharedRing]
    usedIdx_eq := by
      simp [DriverWorld.init, initSplitSharedRing, initSplitDriverState]
    usedSlots_ok := fun _ hj => by simp [DriverWorld.init] at hj
    unpopped_len := by simp [DriverWorld.init, initSplitDriverState]
    availIdx_eq := (hAvail (availIdx_within cfg)).trans hAvIdx
    availFlags_eq := (hAvail (availFlags_within cfg)).trans hAvFlags
    usedEvent_eq := (hAvail (usedEvent_within cfg)).trans hUsedEv
    slots_ok := fun _ hj => by simp [DriverWorld.init] at hj
    chains_trace := fun _ h => by simp [DriverWorld.allActive, DriverWorld.init] at h
    chains_oasis := fun _ h => by simp [DriverWorld.allActive, DriverWorld.init] at h }

@[oasis_helper] theorem allActive_length_sum (w : DriverWorld) :
    w.allActive.length = w.unpopped.length + w.inFlight.length + w.completed.length := by
  simp [DriverWorld.allActive, List.length_append, Nat.add_assoc]

@[oasis_helper] theorem mem_allActive_of_unpopped {w : DriverWorld} {ac : ActiveChain}
    (h : ac ∈ w.unpopped) : ac ∈ w.allActive :=
  List.mem_append_left _ (List.mem_append_left _ h)

@[oasis_helper] theorem mem_allActive_of_inFlight {w : DriverWorld} {ac : ActiveChain}
    (h : ac ∈ w.inFlight) : ac ∈ w.allActive :=
  List.mem_append_left _ (List.mem_append_right _ h)

@[oasis_helper] theorem mem_allActive_of_completed {w : DriverWorld} {ac : ActiveChain}
    (h : ac ∈ w.completed) : ac ∈ w.allActive :=
  List.mem_append_right _ h

private theorem availSlot_tail {ram : RamLayout} {cfg : VqConfig} {w : DriverWorld}
    (hInv : w.Inv ram cfg) :
    (w.devNextAvail.toNat + w.unpopped.length) % cfg.size = w.drv.availIdxShadow.toNat % cfg.size := by
  rw [hInv.unpopped_len, ← splitWF_free_running_idx hInv.wf (_ + _), ← BitVec.toNat_add,
    BitVec.add_comm, BitVec.sub_add_cancel]

private theorem availSlot_ne_unpopped {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld}
    (hInv : w.Inv ram cfg) (hCap : w.allActive.length < cfg.size) :
    ∀ j < w.unpopped.length,
      w.drv.availIdxShadow.toNat % cfg.size ≠ (w.devNextAvail.toNat + j) % cfg.size := by
  have ⟨hSizePos, _, _⟩ := splitWF_size_pow2_bounds hInv.wf
  have hSlotEqTail := availSlot_tail hInv
  intro j hj
  rw [← hSlotEqTail]
  have hUnpLtSize : w.unpopped.length < cfg.size := by
    have hSub : w.unpopped.length ≤ w.allActive.length := by rw [allActive_length_sum]; omega
    omega
  have hEqSum : w.devNextAvail.toNat + w.unpopped.length =
      (w.devNextAvail.toNat + j) + (w.unpopped.length - j) := by omega
  rw [hEqSum]
  let baseIdx := w.devNextAvail.toNat + j
  let diff := w.unpopped.length - j
  change (baseIdx + diff) % cfg.size ≠ baseIdx % cfg.size
  intro hEq
  have h1 := Nat.div_add_mod baseIdx cfg.size
  have h2 := Nat.div_add_mod (baseIdx + diff) cfg.size
  rw [hEq] at h2
  have hMulLt : cfg.size * (baseIdx / cfg.size) < cfg.size * ((baseIdx + diff) / cfg.size) := by
    omega
  have hQ : baseIdx / cfg.size + 1 ≤ (baseIdx + diff) / cfg.size :=
    Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hSizePos).mp hMulLt)
  have hLe : cfg.size * (baseIdx / cfg.size + 1) ≤ cfg.size * ((baseIdx + diff) / cfg.size) :=
    Nat.mul_le_mul_left cfg.size hQ
  rw [Nat.mul_add, Nat.mul_one] at hLe
  omega

private theorem find?_headIdx_of_nodup {rs : List SplitDrvActiveReq}
    {req : SplitDrvActiveReq}
    (hNodup : (rs.map (·.headIdx)).Nodup) (hMem : req ∈ rs) :
    rs.find? (fun r => r.headIdx == req.headIdx) = some req := by
  induction rs with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hNodup
    rcases List.mem_cons.mp hMem with rfl | hTl
    · simp [List.find?]
    · have hNe : (hd.headIdx == req.headIdx) = false := by
        rw [beq_eq_false_iff_ne]
        intro hEq
        exact hNodup.1 ⟨req, hTl, hEq.symm⟩
      simp [List.find?, hNe, ih hNodup.2 hTl]

@[oasis_helper] theorem splitDrvConsumeUsed_of_inv_nil {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld}
    (hInv : w.Inv ram cfg) (hNil : w.completed = []) :
    splitDrvConsumeUsed w.ring w.drv = none := by
  have hUsedEq : w.ring.usedIdx = w.drv.lastSeenUsed := by
    simpa [hNil] using hInv.usedIdx_eq
  have hMod0 : (w.ring.usedIdx - w.drv.lastSeenUsed).toNat = 0 := by
    rw [hUsedEq]
    simp only [BitVec.toNat_sub]
    omega
  simp [splitDrvConsumeUsed, hMod0]

@[oasis_helper] theorem splitDrvConsumeUsed_of_inv_cons {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld}
    {ac : ActiveChain} {rest : List ActiveChain}
    (hInv : w.Inv ram cfg) (hComp : w.completed = ac :: rest) :
    ∃ elem : UsedElem,
      elem.id = ac.headIdx.zeroExtend 32 ∧
      splitDrvConsumeUsed w.ring w.drv =
        some ({ w.drv with
                lastSeenUsed := w.drv.lastSeenUsed + 1
                freeSlots := w.drv.freeSlots ++ ac.trace.map Prod.fst
                activeReqs := w.drv.activeReqs.erase ac.toDrvActiveReq },
              elem,
              ac.toDrvActiveReq) := by
  have ⟨hSizePos, hMaxSize, _⟩ := splitWF_size_pow2_bounds hInv.wf
  have hU16Max : MAX_QUEUE_SIZE = 32768 := rfl
  have hCap := hInv.cap
  rw [allActive_length_sum, hComp] at hCap
  simp only [List.length_cons] at hCap
  have hSizeNe : (w.drv.cfg.size == 0) = false := by
    rw [hInv.cfg_eq, beq_eq_false_iff_ne]
    omega
  have hModNe : ((w.ring.usedIdx - w.drv.lastSeenUsed).toNat == 0) = false := by
    rw [beq_eq_false_iff_ne, hInv.usedIdx_eq, hComp]
    simp only [BitVec.toNat_sub]
    have hL : w.drv.lastSeenUsed.toNat < 65536 := w.drv.lastSeenUsed.isLt
    simp only [List.length_cons, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rcases hInv.usedSlots_ok 0 (by simp [hComp]) with ⟨elem, hSlotGet, hElemId⟩
  simp only [Nat.add_zero, hComp, List.getElem_cons_zero] at hSlotGet hElemId
  have hElemNat : elem.id.toNat = ac.headIdx.toNat := by
    rw [hElemId]
    simp; omega
  have hPredEq : (fun r : SplitDrvActiveReq => r.headIdx.toNat == elem.id.toNat) =
      (fun r => r.headIdx == ac.headIdx) := by
    funext r
    rw [hElemNat]
    apply Bool.eq_iff_iff.mpr
    simp [beq_iff_eq, ← BitVec.toNat_inj]
  have hAcMem : ac.toDrvActiveReq ∈ w.drv.activeReqs := by
    apply hInv.activeReqs_perm.symm.subset
    exact List.mem_map_of_mem (mem_allActive_of_completed (by simp [hComp]))
  have hNodupReqs : (w.drv.activeReqs.map (·.headIdx)).Nodup :=
    hInv.heads_perm.nodup_iff.mpr hInv.nodup_heads
  have hFind : w.drv.activeReqs.find? (fun r => r.headIdx == ac.headIdx) =
      some ac.toDrvActiveReq :=
    find?_headIdx_of_nodup hNodupReqs hAcMem
  refine ⟨elem, hElemId, ?_⟩
  unfold splitDrvConsumeUsed
  rw [hSizeNe, hModNe]
  simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte, hInv.cfg_eq, hSlotGet,
    hPredEq, hFind, ActiveChain.toDrvActiveReq_slots]

/-- Every single `DriverStep` preserves `DriverWorld.Inv`. -/
@[oasis_helper] theorem DriverStep.preserves_inv {ram : RamLayout} {cfg : VqConfig}
    {w w' : DriverWorld}
    (hInv : w.Inv ram cfg) (hStep : DriverStep ram w w') :
    w'.Inv ram cfg := by
  have hCfgEq := hInv.cfg_eq
  have ⟨hSizePos, hMaxSize, _⟩ := splitWF_size_pow2_bounds hInv.wf
  cases hStep with
  | stageDesc idx d hIdx hNotAct =>
    rw [hCfgEq] at hIdx
    have hDescIn := splitDescEntry_within cfg hIdx
    have hDA := hInv.disjoint.1
    have hAvFlags := disjoint_of_containsRange hDA hDescIn (availFlags_within cfg)
    have hAvIdx := disjoint_of_containsRange hDA hDescIn (availIdx_within cfg)
    have hUsedEv := disjoint_of_containsRange hDA hDescIn (usedEvent_within cfg)
    have hLen : (encodeSplitDescLE d).length = 16 := rfl
    have hAvailIdx' : readU16At (writeSpan w.mem (cfg.descTableAddr + 16 * idx)
        (encodeSplitDescLE d)) (availIdxAddr cfg) = w.drv.availIdxShadow := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen]; exact hAvIdx)]
      exact hInv.availIdx_eq
    have hAvailFlags' : readU16At (writeSpan w.mem (cfg.descTableAddr + 16 * idx)
        (encodeSplitDescLE d)) (availFlagsAddr cfg) = w.ring.availFlags := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen]; exact hAvFlags)]
      exact hInv.availFlags_eq
    have hUsedEv' : readU16At (writeSpan w.mem (cfg.descTableAddr + 16 * idx)
        (encodeSplitDescLE d)) (usedEventAddr cfg) = w.ring.usedEvent := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen]; exact hUsedEv)]
      exact hInv.usedEvent_eq
    have hSlots' : ∀ (j : Nat) (hj : j < w.unpopped.length),
        readU16At (writeSpan w.mem (cfg.descTableAddr + 16 * idx)
          (encodeSplitDescLE d))
          (availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size)) =
          (w.unpopped[j]'hj).headIdx := by
      intro j hj
      have hSlotMod : (w.devNextAvail.toNat + j) % cfg.size < cfg.size := Nat.mod_lt _ hSizePos
      have hSlotIn := availSlot_within cfg hSlotMod
      have hAvSlot := disjoint_of_containsRange hDA hDescIn hSlotIn
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen]; exact hAvSlot)]
      exact hInv.slots_ok j hj
    have hChains' : ∀ ac ∈ w.allActive,
        SplitChainTrace cfg
          (fun _ i => readSplitDescAt
            (writeSpan w.mem (cfg.descTableAddr + 16 * idx) (encodeSplitDescLE d))
            cfg.descTableAddr i)
          ac.headIdx.toNat ac.trace := by
      intro ac hac
      have hTr := hInv.chains_trace ac hac
      exact SplitChainTrace.mk hTr.head_eq hTr.inBounds
        (fun k hk => by
          have hNotMem : (ac.trace[k]'hk).1 ≠ idx := by
            intro hEq
            apply hNotAct ac hac
            rw [← hEq]
            exact List.mem_map_of_mem (List.getElem_mem hk)
          have hDisjIdx : GuestRange.disjoint
              ⟨cfg.descTableAddr + 16 * idx, (encodeSplitDescLE d).length⟩
              ⟨cfg.descTableAddr + 16 * (ac.trace[k]'hk).1, 16⟩ := by
            rw [hLen]
            by_cases hLt : (ac.trace[k]'hk).1 < idx
            · right; right; right; dsimp only; omega
            · right; right; left; dsimp only; omega
          rw [readSplitDescAt_writeSpan_disjoint _ _ _ _ _ hDisjIdx]
          exact hTr.fetched k hk)
        hTr.linked hTr.last hTr.length_le
    exact
      { cfg_eq := hInv.cfg_eq
        wf := hInv.wf
        disjoint := hInv.disjoint
        cap := hInv.cap
        pairwise_disjoint := hInv.pairwise_disjoint
        nodup_heads := hInv.nodup_heads
        activeReqs_perm := hInv.activeReqs_perm
        freeSlots_nodup := hInv.freeSlots_nodup
        freeSlots_bounds := hInv.freeSlots_bounds
        freeSlots_disjoint := hInv.freeSlots_disjoint
        availFlags_ok := hInv.availFlags_ok
        ring_availIdx_eq := hInv.ring_availIdx_eq
        ring_descTable_len := by simp [List.length_set, hInv.ring_descTable_len]
        ring_availRing_len := hInv.ring_availRing_len
        usedRing_len := hInv.usedRing_len
        usedIdx_eq := hInv.usedIdx_eq
        usedSlots_ok := hInv.usedSlots_ok
        unpopped_len := hInv.unpopped_len
        availIdx_eq := by simpa [hCfgEq, splitDescStride_eq] using hAvailIdx'
        availFlags_eq := by simpa [hCfgEq, splitDescStride_eq] using hAvailFlags'
        usedEvent_eq := by simpa [hCfgEq, splitDescStride_eq] using hUsedEv'
        slots_ok := by simpa [hCfgEq, splitDescStride_eq] using hSlots'
        chains_trace := by simpa [DriverWorld.allActive, hCfgEq, splitDescStride_eq] using hChains'
        chains_oasis := hInv.chains_oasis }
  | stageAvailSlot headIdx hActLt =>
    have hCapLt : w.allActive.length < cfg.size := by
      have hPermLen := hInv.activeReqs_perm.length_eq
      rw [List.length_map] at hPermLen
      rw [hCfgEq, hPermLen] at hActLt
      exact hActLt
    let slot := w.drv.availIdxShadow.toNat % cfg.size
    have hSlot : slot < cfg.size := Nat.mod_lt _ hSizePos
    have hNotLive := availSlot_ne_unpopped hInv hCapLt
    have hSlotIn := availSlot_within cfg hSlot
    have hDA := hInv.disjoint.1
    have hLen : (encodeLE16 headIdx).length = 2 := by
      rfl
    have hAvIdxDisj : GuestRange.disjoint
        ⟨availSlotAddr cfg slot, 2⟩ ⟨availIdxAddr cfg, 2⟩ := by
      simp only [splitRingABI]
      right; right; right; dsimp only; omega
    have hAvFlagsDisj : GuestRange.disjoint
        ⟨availSlotAddr cfg slot, 2⟩ ⟨availFlagsAddr cfg, 2⟩ := by
      simp only [splitRingABI]
      right; right; right; dsimp only; omega
    have hUsedEvDisj : GuestRange.disjoint
        ⟨availSlotAddr cfg slot, 2⟩ ⟨usedEventAddr cfg, 2⟩ := by
      simp only [splitRingABI]
      right; right; left; dsimp only; omega
    have hAvailIdx' : readU16At (writeSpan w.mem (availSlotAddr cfg slot)
        (encodeLE16 headIdx)) (availIdxAddr cfg) =
        w.drv.availIdxShadow := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen]; exact hAvIdxDisj)]
      exact hInv.availIdx_eq
    have hAvailFlags' : readU16At (writeSpan w.mem (availSlotAddr cfg slot)
        (encodeLE16 headIdx)) (availFlagsAddr cfg) =
        w.ring.availFlags := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen]; exact hAvFlagsDisj)]
      exact hInv.availFlags_eq
    have hUsedEv' : readU16At (writeSpan w.mem (availSlotAddr cfg slot)
        (encodeLE16 headIdx)) (usedEventAddr cfg) =
        w.ring.usedEvent := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen]; exact hUsedEvDisj)]
      exact hInv.usedEvent_eq
    have hSlots' : ∀ (j : Nat) (hj : j < w.unpopped.length),
        readU16At (writeSpan w.mem (availSlotAddr cfg slot)
          (encodeLE16 headIdx))
          (availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size)) =
          (w.unpopped[j]'hj).headIdx := by
      intro j hj
      have hNe : slot ≠ (w.devNextAvail.toNat + j) % cfg.size := hNotLive j hj
      have hDisjSlot : GuestRange.disjoint
           ⟨availSlotAddr cfg slot, (encodeLE16 headIdx).length⟩
           ⟨availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size), 2⟩ := by
        rw [hLen]
        simp only [splitRingABI]
        rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
        · right; right; left; dsimp only; omega
        · right; right; right; dsimp only; omega
      rw [readU16At_writeSpan_disjoint _ _ _ _ hDisjSlot]
      exact hInv.slots_ok j hj
    have hChains' : ∀ ac ∈ w.allActive,
        SplitChainTrace cfg
          (fun _ i => readSplitDescAt
            (writeSpan w.mem (availSlotAddr cfg slot) (encodeLE16 headIdx))
            cfg.descTableAddr i)
          ac.headIdx.toNat ac.trace := by
      intro ac hac
      have hTr := hInv.chains_trace ac hac
      exact SplitChainTrace.mk hTr.head_eq hTr.inBounds
        (fun k hk => by
          have hIdxLt := hTr.inBounds _ (List.getElem_mem hk)
          have hDescIn := splitDescEntry_within cfg hIdxLt
          have hDisjDesc := disjoint_of_containsRange (GuestRange.disjoint_symm hDA)
            hSlotIn hDescIn
          rw [readSplitDescAt_writeSpan_disjoint _ _ _ _ _ (by rw [hLen]; exact hDisjDesc)]
          exact hTr.fetched k hk)
        hTr.linked hTr.last hTr.length_le
    exact
      { cfg_eq := hInv.cfg_eq
        wf := hInv.wf
        disjoint := hInv.disjoint
        cap := hInv.cap
        pairwise_disjoint := hInv.pairwise_disjoint
        nodup_heads := hInv.nodup_heads
        activeReqs_perm := hInv.activeReqs_perm
        freeSlots_nodup := hInv.freeSlots_nodup
        freeSlots_bounds := hInv.freeSlots_bounds
        freeSlots_disjoint := hInv.freeSlots_disjoint
        availFlags_ok := hInv.availFlags_ok
        ring_availIdx_eq := hInv.ring_availIdx_eq
        ring_descTable_len := hInv.ring_descTable_len
        ring_availRing_len := by simp [List.length_set, hInv.ring_availRing_len]
        usedRing_len := hInv.usedRing_len
        usedIdx_eq := hInv.usedIdx_eq
        usedSlots_ok := hInv.usedSlots_ok
        unpopped_len := hInv.unpopped_len
        availIdx_eq := by simpa [slot, hCfgEq] using hAvailIdx'
        availFlags_eq := by simpa [slot, hCfgEq] using hAvailFlags'
        usedEvent_eq := by simpa [slot, hCfgEq] using hUsedEv'
        slots_ok := by simpa [slot, hCfgEq] using hSlots'
        chains_trace := by simpa [DriverWorld.allActive, slot, hCfgEq] using hChains'
        chains_oasis := hInv.chains_oasis }
  | publishAvail ac hCap hFresh hDisjAll hSlotEq hTrace hOasis =>
    rw [hCfgEq] at hCap hSlotEq hTrace
    have hAllAct' : (w.unpopped ++ [ac] ++ w.inFlight ++ w.completed).Perm
        (ac :: w.allActive) := by
      simp only [DriverWorld.allActive]
      simp [List.append_assoc]
    have hCap' : (w.unpopped ++ [ac] ++ w.inFlight ++ w.completed).length ≤ cfg.size := by
      have hL := hInv.cap
      simp only [DriverWorld.allActive, List.length_append, List.length_singleton] at hL hCap ⊢
      omega
    have hPairwise' : (w.unpopped ++ [ac] ++ w.inFlight ++ w.completed).Pairwise
        DisjointChainSlots :=
      (hAllAct'.pairwise_iff fun {_ _} h => disjointChainSlots_symm h).mpr
        (List.pairwise_cons.mpr ⟨hDisjAll, hInv.pairwise_disjoint⟩)
    have hNodup' : ((w.unpopped ++ [ac] ++ w.inFlight ++ w.completed).map (·.headIdx)).Nodup := by
      have hPermMap := hAllAct'.map (·.headIdx)
      rw [hPermMap.nodup_iff]
      exact List.nodup_cons.mpr ⟨hFresh, hInv.nodup_heads⟩
    have hReqsPerm' : (w.drv.activeReqs ++ [ac.toDrvActiveReq]).Perm
        ((w.unpopped ++ [ac] ++ w.inFlight ++ w.completed).map ActiveChain.toDrvActiveReq) := by
      have hP1 : (w.drv.activeReqs ++ [ac.toDrvActiveReq]).Perm
          (ac.toDrvActiveReq :: w.allActive.map ActiveChain.toDrvActiveReq) :=
        (List.perm_append_singleton ac.toDrvActiveReq w.drv.activeReqs).trans
          (List.Perm.cons ac.toDrvActiveReq hInv.activeReqs_perm)
      exact hP1.trans (hAllAct'.map ActiveChain.toDrvActiveReq).symm
    have hUnpoppedLen' : (w.unpopped ++ [ac]).length =
        ((w.drv.availIdxShadow + 1) - w.devNextAvail).toNat := by
      have hUnpLe : w.unpopped.length ≤ w.allActive.length := by
        rw [allActive_length_sum]; omega
      have hU16Max : MAX_QUEUE_SIZE = 32768 := rfl
      have hSubLt : (w.drv.availIdxShadow - w.devNextAvail).toNat < 65535 := by
        rw [← hInv.unpopped_len]
        have := hInv.cap
        omega
      rw [mod16Sub_succ_left _ _ hSubLt, ← hInv.unpopped_len]
      simp
    have hLen2 : (encodeLE16 (w.drv.availIdxShadow + 1)).length = 2 := by
      rfl
    have hAvailIdx' : readU16At (writeSpan w.mem (availIdxAddr cfg)
        (encodeLE16 (w.drv.availIdxShadow + 1))) (availIdxAddr cfg) =
        (w.drv.availIdxShadow + 1) := by
      rw [readU16At_writeSpan_eq]
    have hAvFlagsDisj : GuestRange.disjoint
        ⟨availIdxAddr cfg, 2⟩ ⟨availFlagsAddr cfg, 2⟩ := by
      simp only [splitRingABI]
      right; right; right; dsimp only; omega
    have hUsedEvDisj : GuestRange.disjoint
        ⟨availIdxAddr cfg, 2⟩ ⟨usedEventAddr cfg, 2⟩ := by
      simp only [splitRingABI]
      right; right; left; dsimp only; omega
    have hAvailFlags' : readU16At (writeSpan w.mem (availIdxAddr cfg)
        (encodeLE16 (w.drv.availIdxShadow + 1))) (availFlagsAddr cfg) =
        w.ring.availFlags := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen2]; exact hAvFlagsDisj)]
      exact hInv.availFlags_eq
    have hUsedEv' : readU16At (writeSpan w.mem (availIdxAddr cfg)
        (encodeLE16 (w.drv.availIdxShadow + 1))) (usedEventAddr cfg) =
        w.ring.usedEvent := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLen2]; exact hUsedEvDisj)]
      exact hInv.usedEvent_eq
    have hSlots' : ∀ (j : Nat) (hj : j < (w.unpopped ++ [ac]).length),
        readU16At (writeSpan w.mem (availIdxAddr cfg)
          (encodeLE16 (w.drv.availIdxShadow + 1)))
          (availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size)) =
          ((w.unpopped ++ [ac])[j]'hj).headIdx := by
      intro j hj
      have hDisjSlot : GuestRange.disjoint
          ⟨availIdxAddr cfg, (encodeLE16 (w.drv.availIdxShadow + 1)).length⟩
          ⟨availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size), 2⟩ := by
        rw [hLen2]
        simp only [splitRingABI]
        right; right; left; dsimp only; omega
      rw [readU16At_writeSpan_disjoint _ _ _ _ hDisjSlot]
      rw [List.length_append, List.length_singleton] at hj
      by_cases hjLt : j < w.unpopped.length
      · rw [List.getElem_append_left hjLt]
        exact hInv.slots_ok j hjLt
      · have hjEq : j = w.unpopped.length := by omega
        subst hjEq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        rw [availSlot_tail hInv]
        exact hSlotEq
    have hChains' : ∀ ac' ∈ (w.unpopped ++ [ac] ++ w.inFlight ++ w.completed),
        SplitChainTrace cfg
          (fun _ i => readSplitDescAt
            (writeSpan w.mem (availIdxAddr cfg)
              (encodeLE16 (w.drv.availIdxShadow + 1)))
            cfg.descTableAddr i)
          ac'.headIdx.toNat ac'.trace := by
      intro ac' hac'
      have hTr : SplitChainTrace cfg
          (fun _ i => readSplitDescAt w.mem cfg.descTableAddr i)
          ac'.headIdx.toNat ac'.trace := by
        rcases List.mem_cons.mp (hAllAct'.subset hac') with rfl | hOld
        · exact hTrace
        · exact hInv.chains_trace ac' hOld
      exact SplitChainTrace.mk hTr.head_eq hTr.inBounds
        (fun k hk => by
          have hDescIn := splitDescEntry_within cfg (hTr.inBounds _ (List.getElem_mem hk))
          have hDisjDesc := disjoint_of_containsRange (GuestRange.disjoint_symm hInv.disjoint.1)
            (availIdx_within cfg) hDescIn
          rw [readSplitDescAt_writeSpan_disjoint _ _ _ _ _ (by rw [hLen2]; exact hDisjDesc)]
          exact hTr.fetched k hk)
        hTr.linked hTr.last hTr.length_le
    exact
      { cfg_eq := hInv.cfg_eq
        wf := hInv.wf
        disjoint := hInv.disjoint
        cap := hCap'
        pairwise_disjoint := by simpa [DriverWorld.allActive] using hPairwise'
        nodup_heads := hNodup'
        activeReqs_perm := by simpa [DriverWorld.allActive] using hReqsPerm'
        freeSlots_nodup := hInv.freeSlots_nodup.filter _
        freeSlots_bounds := fun s hs => hInv.freeSlots_bounds s (List.mem_filter.mp hs).1
        freeSlots_disjoint := fun ac' hac' p hp hMemFilt => by
          simp only [DriverWorld.allActive] at hac'
          rw [List.mem_filter] at hMemFilt
          rcases List.mem_cons.mp (hAllAct'.subset hac') with rfl | hOld
          · have hInMap : p.1 ∈ ac'.trace.map Prod.fst := List.mem_map_of_mem hp
            simp [hInMap] at hMemFilt
          · exact hInv.freeSlots_disjoint ac' hOld p hp hMemFilt.1
        availFlags_ok := hInv.availFlags_ok
        ring_availIdx_eq := rfl
        ring_descTable_len := hInv.ring_descTable_len
        ring_availRing_len := hInv.ring_availRing_len
        usedRing_len := hInv.usedRing_len
        usedIdx_eq := hInv.usedIdx_eq
        usedSlots_ok := hInv.usedSlots_ok
        unpopped_len := hUnpoppedLen'
        availIdx_eq := by simpa [hCfgEq] using hAvailIdx'
        availFlags_eq := by simpa [hCfgEq] using hAvailFlags'
        usedEvent_eq := by simpa [hCfgEq] using hUsedEv'
        slots_ok := by simpa [hCfgEq] using hSlots'
        chains_trace := by simpa [DriverWorld.allActive, hCfgEq] using hChains'
        chains_oasis := fun ac' hac' => by
          rcases List.mem_cons.mp (hAllAct'.subset hac') with rfl | hOld
          · exact hOasis
          · exact hInv.chains_oasis ac' hOld }
  | consumeUsed hComp hCons =>
    rename_i ac rest drv' elem
    rcases splitDrvConsumeUsed_of_inv_cons hInv hComp with ⟨elem0, _, hCons0⟩
    rw [hCons0] at hCons
    have hDrv' : drv' =
        { w.drv with
          lastSeenUsed := w.drv.lastSeenUsed + 1
          freeSlots := w.drv.freeSlots ++ ac.trace.map Prod.fst
          activeReqs := w.drv.activeReqs.erase ac.toDrvActiveReq } :=
      (Prod.mk.inj (Option.some.inj hCons)).1.symm
    subst hDrv'
    have hAcMemAll : ac ∈ w.allActive :=
      mem_allActive_of_completed (by simp [hComp])
    have hTrAc := hInv.chains_trace ac hAcMemAll
    have hAcSlotsNodup : (ac.trace.map Prod.fst).Nodup :=
      SplitChainAux.nodup_of_static
        (tbl := fun idx => readSplitDescAt w.mem cfg.descTableAddr idx)
        (fun k hk => hTrAc.fetched k hk) hTrAc.linked hTrAc.last
    have hAllActSub : (w.unpopped ++ w.inFlight ++ rest).Sublist w.allActive := by
      simp only [DriverWorld.allActive, hComp]
      exact List.Sublist.append_left (List.Sublist.cons _ (List.Sublist.refl _)) _
    have hAllActPerm : w.allActive.Perm (ac :: (w.unpopped ++ w.inFlight ++ rest)) := by
      simp only [DriverWorld.allActive, hComp]
      have h1 : (w.unpopped ++ (w.inFlight ++ ac :: rest)).Perm
          (w.unpopped ++ ac :: (w.inFlight ++ rest)) :=
        List.Perm.append_left _ List.perm_middle
      simpa [List.append_assoc] using h1.trans List.perm_middle
    have hPairCons : (ac :: (w.unpopped ++ w.inFlight ++ rest)).Pairwise DisjointChainSlots :=
      (hAllActPerm.pairwise_iff fun {_ _} h => disjointChainSlots_symm h).mp hInv.pairwise_disjoint
    have hNodup' : ((w.unpopped ++ w.inFlight ++ rest).map (·.headIdx)).Nodup :=
      (hAllActSub.map (·.headIdx)).nodup hInv.nodup_heads
    have hReqsPerm' : (w.drv.activeReqs.erase ac.toDrvActiveReq).Perm
        ((w.unpopped ++ w.inFlight ++ rest).map ActiveChain.toDrvActiveReq) := by
      have hPermErase :=
        (hInv.activeReqs_perm.trans (hAllActPerm.map ActiveChain.toDrvActiveReq)).erase
          ac.toDrvActiveReq
      simpa using hPermErase
    have hFreeNodup' : (w.drv.freeSlots ++ ac.trace.map Prod.fst).Nodup := by
      rw [List.nodup_append]
      refine ⟨hInv.freeSlots_nodup, hAcSlotsNodup, fun s hsFree s' hsAc hEq => ?_⟩
      subst hEq
      rw [List.mem_map] at hsAc
      rcases hsAc with ⟨p, hp, rfl⟩
      exact hInv.freeSlots_disjoint ac hAcMemAll p hp hsFree
    have hUsedIdx' : w.ring.usedIdx =
        (w.drv.lastSeenUsed + 1) + BitVec.ofNat 16 rest.length := by
      rw [hInv.usedIdx_eq, hComp]
      rw [List.length_cons, Nat.add_comm rest.length, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    have hUsedSlots' : ∀ (j : Nat) (hj : j < rest.length),
        ∃ elem : UsedElem,
          w.ring.usedRing[((w.drv.lastSeenUsed + 1).toNat + j) % cfg.size]? = some elem ∧
          elem.id = (rest[j]'hj).headIdx.zeroExtend 32 := by
      intro j hj
      have hOld := hInv.usedSlots_ok (j + 1) (by rw [hComp]; simp; omega)
      have hSlotEq : ((w.drv.lastSeenUsed + 1).toNat + j) % cfg.size =
          (w.drv.lastSeenUsed.toNat + (j + 1)) % cfg.size := by
        have hSucc : (w.drv.lastSeenUsed + 1).toNat = (w.drv.lastSeenUsed.toNat + 1) % 65536 := by
          simp [BitVec.toNat_add]
        rw [hSucc]
        have hF1 := splitWF_free_running_idx hInv.wf
          ((w.drv.lastSeenUsed.toNat + 1) % 65536 + j)
        have hF2 := splitWF_free_running_idx hInv.wf
          (w.drv.lastSeenUsed.toNat + (j + 1))
        have hModEq : ((w.drv.lastSeenUsed.toNat + 1) % 65536 + j) % 65536 =
            (w.drv.lastSeenUsed.toNat + (j + 1)) % 65536 := by omega
        rw [← hF1, hModEq, hF2]
      rw [hSlotEq]
      simpa [hComp] using hOld
    exact
      { cfg_eq := hInv.cfg_eq
        wf := hInv.wf
        disjoint := hInv.disjoint
        cap := Nat.le_trans hAllActSub.length_le hInv.cap
        pairwise_disjoint := hInv.pairwise_disjoint.sublist hAllActSub
        nodup_heads := hNodup'
        activeReqs_perm := hReqsPerm'
        freeSlots_nodup := hFreeNodup'
        freeSlots_bounds := fun s hs => by
          rcases List.mem_append.mp hs with hsFree | hsAc
          · exact hInv.freeSlots_bounds s hsFree
          · rw [List.mem_map] at hsAc
            rcases hsAc with ⟨p, hp, rfl⟩
            exact hTrAc.inBounds p hp
        freeSlots_disjoint := fun x hx p hp hsMem => by
          rcases List.mem_append.mp hsMem with hsFree | hsAc
          · exact hInv.freeSlots_disjoint x (hAllActSub.subset hx) p hp hsFree
          · have hDisjAcX := (List.pairwise_cons.mp hPairCons).1 x hx
            exact disjointChainSlots_symm hDisjAcX p hp hsAc
        availFlags_ok := hInv.availFlags_ok
        ring_availIdx_eq := hInv.ring_availIdx_eq
        ring_descTable_len := hInv.ring_descTable_len
        ring_availRing_len := hInv.ring_availRing_len
        usedRing_len := hInv.usedRing_len
        usedIdx_eq := hUsedIdx'
        usedSlots_ok := hUsedSlots'
        unpopped_len := hInv.unpopped_len
        availIdx_eq := hInv.availIdx_eq
        availFlags_eq := hInv.availFlags_eq
        usedEvent_eq := hInv.usedEvent_eq
        slots_ok := hInv.slots_ok
        chains_trace := fun x hx => hInv.chains_trace x (hAllActSub.subset hx)
        chains_oasis := fun x hx => hInv.chains_oasis x (hAllActSub.subset hx) }
  | updateHints flags usedEvent hSet =>
    rename_i ring'
    unfold splitDrvSetUsedNotifyHints at hSet
    split at hSet
    · cases hSet
    · rename_i hNot
      have hFlagsOk : splitDriverAvailFlagsCheck cfg.features flags = true := by
        rw [← hCfgEq]
        revert hNot
        cases splitDriverAvailFlagsCheck w.drv.cfg.features flags <;> decide
      have hRing' : ring' = { w.ring with availFlags := flags, usedEvent := usedEvent } :=
        (Option.some.inj hSet).symm
      subst hRing'
      have hLenFlags : (encodeLE16 flags).length = 2 := by
        rfl
      have hLenEv : (encodeLE16 usedEvent).length = 2 := by
        rfl
      have hAvFlagsEvDisj : GuestRange.disjoint
          ⟨availFlagsAddr cfg, 2⟩ ⟨usedEventAddr cfg, 2⟩ := by
        simp only [splitRingABI]
        right; right; left; dsimp only; omega
      have hEvAvIdxDisj : GuestRange.disjoint
          ⟨usedEventAddr cfg, 2⟩ ⟨availIdxAddr cfg, 2⟩ := by
        simp only [splitRingABI]
        right; right; right; dsimp only; omega
      have hFlagsAvIdxDisj : GuestRange.disjoint
          ⟨availFlagsAddr cfg, 2⟩ ⟨availIdxAddr cfg, 2⟩ := by
        simp only [splitRingABI]
        right; right; left; dsimp only; omega
      have hAvailIdx' : readU16At
          (writeSpan (writeSpan w.mem (availFlagsAddr cfg) (encodeLE16 flags))
            (usedEventAddr cfg) (encodeLE16 usedEvent))
          (availIdxAddr cfg) = w.drv.availIdxShadow := by
        rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLenEv]; exact hEvAvIdxDisj)]
        rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLenFlags]; exact hFlagsAvIdxDisj)]
        exact hInv.availIdx_eq
      have hAvailFlags' : readU16At
          (writeSpan (writeSpan w.mem (availFlagsAddr cfg) (encodeLE16 flags))
            (usedEventAddr cfg) (encodeLE16 usedEvent))
          (availFlagsAddr cfg) = flags := by
        rw [readU16At_writeSpan_disjoint _ _ _ _
          (by rw [hLenEv]; exact GuestRange.disjoint_symm hAvFlagsEvDisj)]
        rw [readU16At_writeSpan_eq]
      have hUsedEv' : readU16At
          (writeSpan (writeSpan w.mem (availFlagsAddr cfg) (encodeLE16 flags))
            (usedEventAddr cfg) (encodeLE16 usedEvent))
          (usedEventAddr cfg) = usedEvent := by
        rw [readU16At_writeSpan_eq]
      have hSlots' : ∀ (j : Nat) (hj : j < w.unpopped.length),
          readU16At
            (writeSpan (writeSpan w.mem (availFlagsAddr cfg) (encodeLE16 flags))
              (usedEventAddr cfg) (encodeLE16 usedEvent))
            (availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size)) =
            (w.unpopped[j]'hj).headIdx := by
        intro j hj
        have hEvSlotDisj : GuestRange.disjoint
            ⟨usedEventAddr cfg, 2⟩
            ⟨availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size), 2⟩ := by
          have hLt := Nat.mod_lt (w.devNextAvail.toNat + j) hSizePos
          simp only [splitRingABI]
          right; right; right; dsimp only; omega
        have hFlagsSlotDisj : GuestRange.disjoint
            ⟨availFlagsAddr cfg, 2⟩
            ⟨availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size), 2⟩ := by
          simp only [splitRingABI]
          right; right; left; dsimp only; omega
        rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLenEv]; exact hEvSlotDisj)]
        rw [readU16At_writeSpan_disjoint _ _ _ _ (by rw [hLenFlags]; exact hFlagsSlotDisj)]
        exact hInv.slots_ok j hj
      have hChains' : ∀ ac ∈ w.allActive,
          SplitChainTrace cfg
            (fun _ i => readSplitDescAt
              (writeSpan (writeSpan w.mem (availFlagsAddr cfg) (encodeLE16 flags))
                (usedEventAddr cfg) (encodeLE16 usedEvent))
              cfg.descTableAddr i)
            ac.headIdx.toNat ac.trace := by
        intro ac hac
        have hTr := hInv.chains_trace ac hac
        exact SplitChainTrace.mk hTr.head_eq hTr.inBounds
          (fun k hk => by
            have hDescIn := splitDescEntry_within cfg (hTr.inBounds _ (List.getElem_mem hk))
            have hEvDesc := disjoint_of_containsRange
              (GuestRange.disjoint_symm hInv.disjoint.1) (usedEvent_within cfg) hDescIn
            have hFlagsDesc := disjoint_of_containsRange
              (GuestRange.disjoint_symm hInv.disjoint.1) (availFlags_within cfg) hDescIn
            rw [readSplitDescAt_writeSpan_disjoint _ _ _ _ _ (by rw [hLenEv]; exact hEvDesc)]
            rw [readSplitDescAt_writeSpan_disjoint _ _ _ _ _ (by rw [hLenFlags]; exact hFlagsDesc)]
            exact hTr.fetched k hk)
          hTr.linked hTr.last hTr.length_le
      exact
        { cfg_eq := hInv.cfg_eq
          wf := hInv.wf
          disjoint := hInv.disjoint
          cap := hInv.cap
          pairwise_disjoint := hInv.pairwise_disjoint
          nodup_heads := hInv.nodup_heads
          activeReqs_perm := hInv.activeReqs_perm
          freeSlots_nodup := hInv.freeSlots_nodup
          freeSlots_bounds := hInv.freeSlots_bounds
          freeSlots_disjoint := hInv.freeSlots_disjoint
          availFlags_ok := hFlagsOk
          ring_availIdx_eq := hInv.ring_availIdx_eq
          ring_descTable_len := hInv.ring_descTable_len
          ring_availRing_len := hInv.ring_availRing_len
          usedRing_len := hInv.usedRing_len
          usedIdx_eq := hInv.usedIdx_eq
          usedSlots_ok := hInv.usedSlots_ok
          unpopped_len := hInv.unpopped_len
          availIdx_eq := by simpa [hCfgEq] using hAvailIdx'
          availFlags_eq := by simpa [hCfgEq] using hAvailFlags'
          usedEvent_eq := by simpa [hCfgEq] using hUsedEv'
          slots_ok := by simpa [hCfgEq] using hSlots'
          chains_trace := by simpa [DriverWorld.allActive, hCfgEq] using hChains'
          chains_oasis := hInv.chains_oasis }
  | checkAvailNotify =>
    unfold splitDrvCheckAvailNotify
    dsimp only
    exact
      { cfg_eq := hInv.cfg_eq
        wf := hInv.wf
        disjoint := hInv.disjoint
        cap := hInv.cap
        pairwise_disjoint := hInv.pairwise_disjoint
        nodup_heads := hInv.nodup_heads
        activeReqs_perm := hInv.activeReqs_perm
        freeSlots_nodup := hInv.freeSlots_nodup
        freeSlots_bounds := hInv.freeSlots_bounds
        freeSlots_disjoint := hInv.freeSlots_disjoint
        availFlags_ok := hInv.availFlags_ok
        ring_availIdx_eq := hInv.ring_availIdx_eq
        ring_descTable_len := hInv.ring_descTable_len
        ring_availRing_len := hInv.ring_availRing_len
        usedRing_len := hInv.usedRing_len
        usedIdx_eq := hInv.usedIdx_eq
        usedSlots_ok := hInv.usedSlots_ok
        unpopped_len := hInv.unpopped_len
        availIdx_eq := hInv.availIdx_eq
        availFlags_eq := hInv.availFlags_eq
        usedEvent_eq := hInv.usedEvent_eq
        slots_ok := hInv.slots_ok
        chains_trace := hInv.chains_trace
        chains_oasis := hInv.chains_oasis }
  | stageBuffer addr bytes hDisjDesc hDisjAvail _hDisjUsed =>
    rw [hCfgEq] at hDisjDesc hDisjAvail
    have hAvIdxDisj : GuestRange.disjoint
        ⟨addr, bytes.length⟩ ⟨availIdxAddr cfg, 2⟩ :=
      GuestRange.disjoint_symm
        (disjoint_of_containsRange (GuestRange.disjoint_symm hDisjAvail)
          (availIdx_within cfg) (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
    have hAvFlagsDisj : GuestRange.disjoint
        ⟨addr, bytes.length⟩ ⟨availFlagsAddr cfg, 2⟩ :=
      GuestRange.disjoint_symm
        (disjoint_of_containsRange (GuestRange.disjoint_symm hDisjAvail)
          (availFlags_within cfg) (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
    have hUsedEvDisj : GuestRange.disjoint
        ⟨addr, bytes.length⟩ ⟨usedEventAddr cfg, 2⟩ :=
      GuestRange.disjoint_symm
        (disjoint_of_containsRange (GuestRange.disjoint_symm hDisjAvail)
          (usedEvent_within cfg) (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
    have hAvailIdx' : readU16At (writeSpan w.mem addr bytes) (availIdxAddr cfg) =
        w.drv.availIdxShadow := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ hAvIdxDisj]
      exact hInv.availIdx_eq
    have hAvailFlags' : readU16At (writeSpan w.mem addr bytes) (availFlagsAddr cfg) =
        w.ring.availFlags := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ hAvFlagsDisj]
      exact hInv.availFlags_eq
    have hUsedEv' : readU16At (writeSpan w.mem addr bytes) (usedEventAddr cfg) =
        w.ring.usedEvent := by
      rw [readU16At_writeSpan_disjoint _ _ _ _ hUsedEvDisj]
      exact hInv.usedEvent_eq
    have hSlots' : ∀ (j : Nat) (hj : j < w.unpopped.length),
        readU16At (writeSpan w.mem addr bytes)
          (availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size)) =
          (w.unpopped[j]'hj).headIdx := by
      intro j hj
      have hSlotMod : (w.devNextAvail.toNat + j) % cfg.size < cfg.size := Nat.mod_lt _ hSizePos
      have hSlotDisj : GuestRange.disjoint
          ⟨addr, bytes.length⟩
          ⟨availSlotAddr cfg ((w.devNextAvail.toNat + j) % cfg.size), 2⟩ :=
        GuestRange.disjoint_symm
          (disjoint_of_containsRange (GuestRange.disjoint_symm hDisjAvail)
            (availSlot_within cfg hSlotMod) (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
      rw [readU16At_writeSpan_disjoint _ _ _ _ hSlotDisj]
      exact hInv.slots_ok j hj
    have hChains' : ∀ ac ∈ w.allActive,
        SplitChainTrace cfg
          (fun _ i => readSplitDescAt (writeSpan w.mem addr bytes) cfg.descTableAddr i)
          ac.headIdx.toNat ac.trace := by
      intro ac hac
      have hTr := hInv.chains_trace ac hac
      exact SplitChainTrace.mk hTr.head_eq hTr.inBounds
        (fun k hk => by
          have hDescIn := splitDescEntry_within cfg (hTr.inBounds _ (List.getElem_mem hk))
          have hDescDisj : GuestRange.disjoint
              ⟨addr, bytes.length⟩
              ⟨cfg.descTableAddr + 16 * (ac.trace[k]'hk).1, 16⟩ :=
            GuestRange.disjoint_symm
              (disjoint_of_containsRange (GuestRange.disjoint_symm hDisjDesc)
                hDescIn (Or.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
          rw [readSplitDescAt_writeSpan_disjoint _ _ _ _ _ hDescDisj]
          exact hTr.fetched k hk)
        hTr.linked hTr.last hTr.length_le
    exact
      { cfg_eq := hInv.cfg_eq
        wf := hInv.wf
        disjoint := hInv.disjoint
        cap := hInv.cap
        pairwise_disjoint := hInv.pairwise_disjoint
        nodup_heads := hInv.nodup_heads
        activeReqs_perm := hInv.activeReqs_perm
        freeSlots_nodup := hInv.freeSlots_nodup
        freeSlots_bounds := hInv.freeSlots_bounds
        freeSlots_disjoint := hInv.freeSlots_disjoint
        availFlags_ok := hInv.availFlags_ok
        ring_availIdx_eq := hInv.ring_availIdx_eq
        ring_descTable_len := hInv.ring_descTable_len
        ring_availRing_len := hInv.ring_availRing_len
        usedRing_len := hInv.usedRing_len
        usedIdx_eq := hInv.usedIdx_eq
        usedSlots_ok := hInv.usedSlots_ok
        unpopped_len := hInv.unpopped_len
        availIdx_eq := by simpa [hCfgEq] using hAvailIdx'
        availFlags_eq := by simpa [hCfgEq] using hAvailFlags'
        usedEvent_eq := by simpa [hCfgEq] using hUsedEv'
        slots_ok := by simpa [hCfgEq] using hSlots'
        chains_trace := by simpa [DriverWorld.allActive, hCfgEq] using hChains'
        chains_oasis := hInv.chains_oasis }

/-- Any finite `DriverStar` sequence preserves `DriverWorld.Inv`. -/
@[oasis_helper] theorem DriverStar.preserves_inv {ram : RamLayout} {cfg : VqConfig}
    {w w' : DriverWorld}
    (hInv : w.Inv ram cfg) (hStar : DriverStar ram w w') :
    w'.Inv ram cfg := by
  induction hStar with
  | refl => exact hInv
  | tail _ hStep ih => exact DriverStep.preserves_inv ih hStep

/-- The publication count tracks the free-running index since the last notification check,
    including across 16-bit wraparound. -/
private theorem DriverStar.notify_idx_eq {ram : RamLayout} {cfg : VqConfig}
    {mem : GuestByteMem} {w : DriverWorld}
    (steps : DriverStar ram (DriverWorld.init mem cfg) w) :
    w.drv.availIdxShadow = w.drv.lastNotifiedAvail + BitVec.ofNat 16 w.drv.publishedSinceNotify := by
  induction steps with
  | refl => rfl
  | tail _ step ih =>
    cases step with
    | publishAvail =>
      dsimp only
      rw [ih, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    | checkAvailNotify => exact (BitVec.add_zero _).symm
    | consumeUsed _ h =>
      dsimp only [splitDrvConsumeUsed] at h
      repeat' first | contradiction | split at h
      have hDrv := (Prod.mk.inj (Option.some.inj h)).1.symm
      subst hDrv
      exact ih
    | _ => exact ih

/-- Every `DriverStep` satisfies §2.7.6.1 `SplitAvailMonotonicStep` (no decrement / un-expose). -/
@[oasis_helper] theorem DriverStep.avail_monotonic {ram : RamLayout} {cfg : VqConfig}
    {w w' : DriverWorld}
    (hInv : w.Inv ram cfg) (hStep : DriverStep ram w w') :
    SplitAvailMonotonicStep cfg.size w.inFlight.length
      w.drv.availIdxShadow w'.drv.availIdxShadow := by
  have ⟨_, hMaxSize, _⟩ := splitWF_size_pow2_bounds hInv.wf
  have hU16Max : MAX_QUEUE_SIZE = 32768 := rfl
  have hU16Mod : U16_MOD = 65536 := rfl
  have hInfLe : w.inFlight.length ≤ cfg.size := by
    have := hInv.cap
    simp only [allActive_length_sum] at this
    omega
  have hZero : (w.drv.availIdxShadow - w.drv.availIdxShadow).toNat = 0 := by
    simp only [BitVec.toNat_sub]
    have := w.drv.availIdxShadow.isLt
    omega
  cases hStep with
  | publishAvail ac hCap _ _ _ _ _ =>
    rw [hInv.cfg_eq] at hCap
    have hInfLt : w.inFlight.length < cfg.size := by
      simp only [allActive_length_sum] at hCap
      omega
    have hMod1 :
        ((w.drv.availIdxShadow + 1) - w.drv.availIdxShadow).toNat = 1 := by
      rw [mod16Sub_succ_left _ _ (by omega), hZero]
    exact ⟨hMaxSize, by dsimp only; rw [hMod1]; omega⟩
  | consumeUsed hComp hCons =>
    rcases splitDrvConsumeUsed_of_inv_cons hInv hComp with ⟨_, _, hCons0⟩
    rw [hCons0] at hCons
    have hDrv' := (Prod.mk.inj (Option.some.inj hCons)).1.symm
    subst hDrv'
    exact ⟨hMaxSize, by dsimp only; rw [hZero]; omega⟩
  | checkAvailNotify =>
    have hEq : (splitDrvCheckAvailNotify w.ring w.drv).1.availIdxShadow =
        w.drv.availIdxShadow := rfl
    exact ⟨hMaxSize, by dsimp only; rw [hEq, hZero]; omega⟩
  | stageDesc _ _ _ _
  | stageAvailSlot _ _
  | updateHints _ _ _
  | stageBuffer _ _ _ _ _ =>
    exact ⟨hMaxSize, by dsimp only; rw [hZero]; omega⟩

@[oasis_helper] theorem DriverStar.preserves_devNextAvail {ram : RamLayout}
    {w w' : DriverWorld}
    (hStar : DriverStar ram w w') :
    w'.devNextAvail = w.devNextAvail := by
  induction hStar with
  | refl => rfl
  | tail _ hStep ih => cases hStep <;> exact ih

@[oasis_helper] theorem DriverStar.preserves_inFlight {ram : RamLayout}
    {w w' : DriverWorld}
    (hStar : DriverStar ram w w') :
    w'.inFlight = w.inFlight := by
  induction hStar with
  | refl => rfl
  | tail _ hStep ih => cases hStep <;> exact ih

/-- Throughout any `DriverStar` run (without a device pop), `unpopped` only grows by
    appending newly exposed chains at the tail. -/
@[oasis_helper] theorem DriverStar.unpopped_prefix {ram : RamLayout}
    {w w' : DriverWorld}
    (hStar : DriverStar ram w w') :
    ∃ extra, w'.unpopped = w.unpopped ++ extra := by
  induction hStar with
  | refl => exact ⟨[], by simp⟩
  | tail _ hStep ih =>
    rcases ih with ⟨extra, hEq⟩
    cases hStep with
    | publishAvail ac _ _ _ _ _ _ => exact ⟨extra ++ [ac], by simp [hEq]⟩
    | stageDesc _ _ _ _
    | stageAvailSlot _ _
    | consumeUsed _ _
    | updateHints _ _ _
    | checkAvailNotify
    | stageBuffer _ _ _ _ _ => exact ⟨extra, hEq⟩

/-- Every `DriverStar` burst preserves §2.7.6.1 `SplitAvailMonotonicStep` between its start and end
    states (the driver never un-exposes buffers across arbitrary interleaved driver transitions). -/
@[oasis_helper] theorem DriverStar.avail_monotonic {ram : RamLayout} {cfg : VqConfig}
    {w w' : DriverWorld}
    (hInv : w.Inv ram cfg) (hStar : DriverStar ram w w') :
    SplitAvailMonotonicStep cfg.size w.inFlight.length
      w.drv.availIdxShadow w'.drv.availIdxShadow := by
  have hInv' := DriverStar.preserves_inv hInv hStar
  have ⟨_, hMaxSize, _⟩ := splitWF_size_pow2_bounds hInv.wf
  have hU16Max : MAX_QUEUE_SIZE = 32768 := rfl
  have hU16Mod : U16_MOD = 65536 := rfl
  rcases DriverStar.unpopped_prefix hStar with ⟨extra, hExtra⟩
  have hInF' := DriverStar.preserves_inFlight hStar
  have hDev' := DriverStar.preserves_devNextAvail hStar
  have hLen0 : (w.drv.availIdxShadow - w.devNextAvail).toNat =
      w.unpopped.length :=
    hInv.unpopped_len.symm
  have hLen1 : (w'.drv.availIdxShadow - w.devNextAvail).toNat =
      w.unpopped.length + extra.length := by
    rw [← hDev', ← hInv'.unpopped_len, hExtra, List.length_append]
  have hAll1 := hInv'.cap
  rw [allActive_length_sum, hInF', hExtra, List.length_append] at hAll1
  have hAdd : (w'.drv.availIdxShadow - w.devNextAvail).toNat =
      (w.drv.availIdxShadow - w.devNextAvail).toNat +
      (w'.drv.availIdxShadow - w.drv.availIdxShadow).toNat := by
    clear hLen1 hAll1 hExtra hDev' hInF' hInv'
    induction hStar with
    | refl =>
      have hZero :
          (w.drv.availIdxShadow - w.drv.availIdxShadow).toNat = 0 := by
        simp only [BitVec.toNat_sub]
        have := w.drv.availIdxShadow.isLt
        omega
      rw [hZero, Nat.add_zero]
    | tail hMid hStep ih =>
      rename_i w1 w2
      have hInv1 := DriverStar.preserves_inv hInv hMid
      have hInv2 := DriverStep.preserves_inv hInv1 hStep
      have hDev1 := DriverStar.preserves_devNextAvail hMid
      have hM1Lt :
          (w1.drv.availIdxShadow - w.drv.availIdxShadow).toNat ≤ 32768 := by
        have hU0 :
            (w.drv.availIdxShadow - w.devNextAvail).toNat ≤ 32768 := by
          rw [hLen0]
          have := hInv.cap
          simp only [allActive_length_sum] at this
          omega
        have hU1 :
            (w1.drv.availIdxShadow - w.devNextAvail).toNat ≤ 32768 := by
          rw [← hDev1, ← hInv1.unpopped_len]
          have := hInv1.cap
          simp only [allActive_length_sum] at this
          omega
        omega
      cases hStep with
      | publishAvail ac _ _ _ _ _ _ =>
        have hMidUnp :
            (w1.drv.availIdxShadow - w.devNextAvail).toNat ≤ 32767 := by
          rw [← hDev1, ← hInv1.unpopped_len]
          have hC := hInv2.cap
          simp only [DriverWorld.allActive, List.length_append, List.length_singleton] at hC
          omega
        have hLeft : ((w1.drv.availIdxShadow + 1) - w.devNextAvail).toNat =
            (w1.drv.availIdxShadow - w.devNextAvail).toNat + 1 :=
          mod16Sub_succ_left w1.drv.availIdxShadow w.devNextAvail (by omega)
        have hRight :
            ((w1.drv.availIdxShadow + 1) - w.drv.availIdxShadow).toNat =
            (w1.drv.availIdxShadow - w.drv.availIdxShadow).toNat + 1 :=
          mod16Sub_succ_left w1.drv.availIdxShadow w.drv.availIdxShadow (by omega)
        dsimp only
        rw [hLeft, hRight, ih]
        omega
      | consumeUsed hComp hCons =>
        rcases splitDrvConsumeUsed_of_inv_cons hInv1 hComp with ⟨_, _, hCons0⟩
        rw [hCons0] at hCons
        have hDrv' := (Prod.mk.inj (Option.some.inj hCons)).1.symm
        subst hDrv'
        exact ih
      | checkAvailNotify =>
        have hEq : (splitDrvCheckAvailNotify w1.ring w1.drv).1.availIdxShadow =
            w1.drv.availIdxShadow := rfl
        dsimp only
        rw [hEq]
        exact ih
      | stageDesc _ _ _ _
      | stageAvailSlot _ _
      | updateHints _ _ _
      | stageBuffer _ _ _ _ _ =>
        exact ih
  refine ⟨hMaxSize, ?_⟩
  rw [hLen0, hLen1] at hAdd
  omega

private theorem writeUsedEntries_length (size : Nat) (usedRing : List UsedElem)
    (startIdx : Nat) (cs : List (ActiveChain × BitVec 32)) :
    (writeUsedEntries size usedRing startIdx cs).length = usedRing.length := by
  induction cs generalizing usedRing startIdx with
  | nil => rfl
  | cons entry rest ih =>
    simp [writeUsedEntries, ih]

private theorem writeUsedEntries_getElem?_unchanged (size : Nat)
    (usedRing : List UsedElem) (startIdx : Nat) (cs : List (ActiveChain × BitVec 32)) (slot : Nat)
    (hNe : ∀ k < cs.length, slot ≠ (startIdx + k) % size) :
    (writeUsedEntries size usedRing startIdx cs)[slot]? = usedRing[slot]? := by
  induction cs generalizing usedRing startIdx with
  | nil => rfl
  | cons entry rest ih =>
    simp only [writeUsedEntries]
    rw [ih _ (startIdx + 1) (fun k hk => by
      have := hNe (k + 1) (by simp; omega)
      have hEq : startIdx + 1 + k = startIdx + (k + 1) := by omega
      rwa [hEq])]
    have hNe0 : startIdx % size ≠ slot := by
      have := hNe 0 (by simp)
      simpa using Ne.symm this
    exact List.getElem?_set_ne hNe0

private theorem writeUsedEntries_getElem?_written {size : Nat}
    (usedRing : List UsedElem) (startIdx : Nat) (cs : List (ActiveChain × BitVec 32))
    (hSizePos : 0 < size) (hRingLen : usedRing.length = size) (hCsLe : cs.length ≤ size)
    (k : Nat) (hk : k < cs.length) :
    (writeUsedEntries size usedRing startIdx cs)[(startIdx + k) % size]? =
      some { id := (cs[k]'hk).1.headIdx.zeroExtend 32, len := (cs[k]'hk).2 } := by
  induction cs generalizing usedRing startIdx k with
  | nil => cases hk
  | cons entry rest ih =>
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      unfold writeUsedEntries
      rw [writeUsedEntries_getElem?_unchanged]
      · apply List.getElem?_set_self
        rw [hRingLen]
        exact Nat.mod_lt _ hSizePos
      · intro j hj
        simp only [List.length_cons] at hCsLe
        have hEqSum : startIdx + 1 + j = startIdx + (j + 1) := by omega
        rw [hEqSum]
        let d := j + 1
        intro hModEq
        have h1 := Nat.div_add_mod startIdx size
        have h2 := Nat.div_add_mod (startIdx + d) size
        rw [← hModEq] at h2
        have hMulLt : size * (startIdx / size) < size * ((startIdx + d) / size) := by omega
        have hQ : startIdx / size + 1 ≤ (startIdx + d) / size :=
          Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hSizePos).mp hMulLt)
        have hLe : size * (startIdx / size + 1) ≤ size * ((startIdx + d) / size) :=
          Nat.mul_le_mul_left size hQ
        rw [Nat.mul_add, Nat.mul_one] at hLe
        omega
    | succ k' =>
      simp only [List.getElem_cons_succ]
      unfold writeUsedEntries
      have hShift : startIdx + (k' + 1) = (startIdx + 1) + k' := by omega
      rw [hShift]
      exact ih _ (startIdx + 1) (by simp [List.length_set, hRingLen])
        (by simp only [List.length_cons] at hCsLe; omega) k'
        (by simp only [List.length_cons] at hk; omega)

private theorem filter_range_append_perm (n : Nat) (positions : List Nat)
    (hNodup : positions.Nodup) (hBound : ∀ p ∈ positions, p < n) :
    ((List.range n).filter (fun i => !positions.contains i) ++ positions).Perm (List.range n) := by
  have hNodupFilt : ((List.range n).filter (fun i => !positions.contains i)).Nodup :=
    List.nodup_range.filter _
  have hDisj : ∀ a ∈ (List.range n).filter (fun i => !positions.contains i), a ∉ positions := by
    intro a ha
    rw [List.mem_filter] at ha
    simpa using ha.2
  have hNodupL : ((List.range n).filter (fun i => !positions.contains i) ++ positions).Nodup :=
    List.nodup_append.mpr ⟨hNodupFilt, hNodup, fun a ha b hb hEq => hDisj a ha (hEq ▸ hb)⟩
  rw [List.perm_ext_iff_of_nodup hNodupL List.nodup_range]
  intro a
  simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro (⟨hLt, _⟩ | hp)
    · exact hLt
    · exact hBound a hp
  · intro hLt
    by_cases hp : a ∈ positions <;> simp [hLt, hp]

private theorem filterMap_congr_mem {α β : Type _} {f g : α → Option β} {xs : List α}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons a t ih =>
    simp only [List.filterMap]
    rw [h a List.mem_cons_self]
    cases g a with
    | none => exact ih fun b hb => h b (List.mem_cons_of_mem a hb)
    | some y => exact congrArg (y :: ·) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

private theorem list_reverseRecOn {α : Type _} {motive : List α → Prop}
    (xs : List α) (nil : motive [])
    (append_singleton : ∀ xs x, motive xs → motive (xs ++ [x])) : motive xs := by
  have h : ∀ l : List α, motive l.reverse := fun l => by
    induction l with
    | nil => exact nil
    | cons x tl ih => simpa using append_singleton tl.reverse x ih
  simpa using h xs.reverse

private theorem range_filterMap_getElem? {α : Type _} (xs : List α) :
    (List.range xs.length).filterMap (fun i => xs[i]?) = xs := by
  induction xs using list_reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
    have hLeft : (List.range xs.length).filterMap (fun i => (xs ++ [x])[i]?) =
        (List.range xs.length).filterMap (fun i => xs[i]?) :=
      filterMap_congr_mem fun i hi => List.getElem?_append_left (List.mem_range.mp hi)
    rw [hLeft, ih]
    simp

private theorem dropPositions_eq_filterMap {α : Type _} (xs : List α) (positions : List Nat) :
    dropPositions xs positions =
      ((List.range xs.length).filter (fun i => !positions.contains i)).filterMap (fun i => xs[i]?) := by
  induction xs using list_reverseRecOn with
  | nil => simp [dropPositions]
  | append_singleton xs x ih =>
    unfold dropPositions at ih ⊢
    rw [List.zipIdx_append, List.length_append, List.length_singleton, List.range_succ]
    simp only [List.zipIdx_singleton, Nat.zero_add, List.filter_append, List.map_append,
      List.filterMap_append]
    have hLeft : ((List.range xs.length).filter (fun i => !positions.contains i)).filterMap
        (fun i => (xs ++ [x])[i]?) =
        ((List.range xs.length).filter (fun i => !positions.contains i)).filterMap (fun i => xs[i]?) :=
      filterMap_congr_mem fun i hi =>
        List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp hi).1)
    rw [ih, hLeft]
    congr 1
    by_cases hC : xs.length ∈ positions <;> simp [hC]

@[oasis_helper] theorem dropPositions_map {α β : Type _} (f : α → β) (xs : List α) (positions : List Nat) :
    (dropPositions xs positions).map f = dropPositions (xs.map f) positions := by
  induction xs using list_reverseRecOn with
  | nil => simp [dropPositions]
  | append_singleton xs x ih =>
    unfold dropPositions at ih ⊢
    simp only [List.map_append, List.map_singleton, List.zipIdx_append, List.zipIdx_singleton,
      Nat.zero_add, List.length_map, List.filter_append]
    rw [ih]
    congr 1
    by_cases hC : xs.length ∈ positions <;> simp [hC]

@[oasis_helper] theorem drop_append_takeByPositions_perm {α : Type _} (xs : List α) (positions : List Nat)
    (hNodup : positions.Nodup) (hBound : ∀ p ∈ positions, p < xs.length) :
    (dropPositions xs positions ++ takeByPositions xs positions).Perm xs := by
  rw [dropPositions_eq_filterMap, takeByPositions, ← List.filterMap_append]
  have hP := (filter_range_append_perm xs.length positions hNodup hBound).filterMap (fun i => xs[i]?)
  rwa [range_filterMap_getElem?] at hP

private theorem mod16Sub_succ_right (a b : BitVec 16)
    (hPos : 0 < (a - b).toNat) :
    (a - (b + 1)).toNat =
      (a - b).toNat - 1 := by
  simp at *
  omega

/-- Device-side `DriverWorld.devPop` preserves `DriverWorld.Inv`. -/
@[oasis_helper] theorem DriverWorld.devPop_inv {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld}
    (hInv : w.Inv ram cfg) :
    w.devPop.Inv ram cfg := by
  cases hUnp : w.unpopped with
  | nil =>
    simpa [DriverWorld.devPop, hUnp] using hInv
  | cons ac rest =>
    have hCfgEq := hInv.cfg_eq
    have ⟨hSizePos, _, _⟩ := splitWF_size_pow2_bounds hInv.wf
    have hAllActPerm : (rest ++ (w.inFlight ++ [ac]) ++ w.completed).Perm w.allActive := by
      simp only [DriverWorld.allActive, hUnp, List.cons_append, List.append_assoc]
      have h1 : (rest ++ (w.inFlight ++ ac :: w.completed)).Perm
          (rest ++ (ac :: (w.inFlight ++ w.completed))) :=
        List.Perm.append_left _ List.perm_middle
      simpa [List.append_assoc] using h1.trans List.perm_middle
    have hPos : 0 < (w.drv.availIdxShadow - w.devNextAvail).toNat := by
      rw [← hInv.unpopped_len, hUnp]
      simp
    have hUnpLen' : rest.length =
        (w.drv.availIdxShadow - (w.devNextAvail + 1)).toNat := by
      rw [mod16Sub_succ_right _ _ hPos, ← hInv.unpopped_len, hUnp]
      simp
    have hSlots' : ∀ (j : Nat) (hj : j < rest.length),
        readU16At w.mem (availSlotAddr cfg (((w.devNextAvail + 1).toNat + j) % cfg.size)) =
          (rest[j]'hj).headIdx := by
      intro j hj
      have hOld := hInv.slots_ok (j + 1) (by rw [hUnp]; simp; omega)
      have hSlotEq : ((w.devNextAvail + 1).toNat + j) % cfg.size =
          (w.devNextAvail.toNat + (j + 1)) % cfg.size := by
        have hSucc : (w.devNextAvail + 1).toNat = (w.devNextAvail.toNat + 1) % 65536 := by
          simp [BitVec.toNat_add]
        rw [hSucc]
        have hF1 := splitWF_free_running_idx hInv.wf
          ((w.devNextAvail.toNat + 1) % 65536 + j)
        have hF2 := splitWF_free_running_idx hInv.wf
          (w.devNextAvail.toNat + (j + 1))
        have hModEq : ((w.devNextAvail.toNat + 1) % 65536 + j) % 65536 =
            (w.devNextAvail.toNat + (j + 1)) % 65536 := by omega
        rw [← hF1, hModEq, hF2]
      rw [hSlotEq]
      simpa [hUnp, hCfgEq] using hOld
    have hCap' : (rest ++ (w.inFlight ++ [ac]) ++ w.completed).length ≤ cfg.size := by
      rw [hAllActPerm.length_eq]
      exact hInv.cap
    have hPairwise' : (rest ++ (w.inFlight ++ [ac]) ++ w.completed).Pairwise
        DisjointChainSlots :=
      (hAllActPerm.pairwise_iff fun {_ _} h => disjointChainSlots_symm h).mpr
        hInv.pairwise_disjoint
    have hNodup' : ((rest ++ (w.inFlight ++ [ac]) ++ w.completed).map (·.headIdx)).Nodup := by
      rw [(hAllActPerm.map (·.headIdx)).nodup_iff]
      exact hInv.nodup_heads
    have hReqs' : w.drv.activeReqs.Perm
        ((rest ++ (w.inFlight ++ [ac]) ++ w.completed).map ActiveChain.toDrvActiveReq) :=
      hInv.activeReqs_perm.trans (hAllActPerm.symm.map _)
    simp only [DriverWorld.devPop, hUnp]
    exact
      { cfg_eq := hInv.cfg_eq
        wf := hInv.wf
        disjoint := hInv.disjoint
        cap := by simpa [DriverWorld.allActive] using hCap'
        pairwise_disjoint := by simpa [DriverWorld.allActive] using hPairwise'
        nodup_heads := by simpa [DriverWorld.allActive] using hNodup'
        activeReqs_perm := by simpa [DriverWorld.allActive] using hReqs'
        freeSlots_nodup := hInv.freeSlots_nodup
        freeSlots_bounds := hInv.freeSlots_bounds
        freeSlots_disjoint := fun x hx => by
          simp only [DriverWorld.allActive] at hx
          exact hInv.freeSlots_disjoint x (hAllActPerm.subset hx)
        availFlags_ok := hInv.availFlags_ok
        ring_availIdx_eq := hInv.ring_availIdx_eq
        ring_descTable_len := hInv.ring_descTable_len
        ring_availRing_len := hInv.ring_availRing_len
        usedRing_len := hInv.usedRing_len
        usedIdx_eq := hInv.usedIdx_eq
        usedSlots_ok := hInv.usedSlots_ok
        unpopped_len := hUnpLen'
        availIdx_eq := hInv.availIdx_eq
        availFlags_eq := hInv.availFlags_eq
        usedEvent_eq := hInv.usedEvent_eq
        slots_ok := hSlots'
        chains_trace := fun x hx => by
          simp only [DriverWorld.allActive] at hx
          exact hInv.chains_trace x (hAllActPerm.subset hx)
        chains_oasis := fun x hx => by
          simp only [DriverWorld.allActive] at hx
          exact hInv.chains_oasis x (hAllActPerm.subset hx) }

private theorem filterMap_pair_map_fst {α : Type _} (xs : List α)
    (completions : List (Nat × BitVec 32)) :
    (completions.filterMap (fun (p, len) => xs[p]?.map (·, len))).map Prod.fst =
      takeByPositions xs (completions.map Prod.fst) := by
  unfold takeByPositions
  induction completions with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨p, len⟩
    cases h : xs[p]? <;> simp [List.filterMap, h, ih]

/-- Device-side batch completion (`DriverWorld.devComplete`) preserves `DriverWorld.Inv`. -/
@[oasis_helper] theorem DriverWorld.devComplete_inv {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld}
    {completions : List (Nat × BitVec 32)}
    (hInv : w.Inv ram cfg)
    (hNodup : (completions.map Prod.fst).Nodup)
    (hBound : ∀ p ∈ completions, p.1 < w.inFlight.length) :
    (w.devComplete completions).Inv ram cfg := by
  have ⟨hSizePos, _, _⟩ := splitWF_size_pow2_bounds hInv.wf
  let positions := completions.map Prod.fst
  have hBoundPos : ∀ i ∈ positions, i < w.inFlight.length := by
    simp only [positions, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩
    exact hBound p hp
  let takenWithLen := completions.filterMap (fun (p, len) => w.inFlight[p]?.map (·, len))
  let taken := takenWithLen.map Prod.fst
  have hTakenEq : taken = takeByPositions w.inFlight positions :=
    filterMap_pair_map_fst w.inFlight completions
  have hPermInF : (dropPositions w.inFlight positions ++ taken).Perm w.inFlight := by
    rw [hTakenEq]
    exact drop_append_takeByPositions_perm w.inFlight positions hNodup hBoundPos
  have hAllActPerm : (w.devComplete completions).allActive.Perm w.allActive := by
    simp only [DriverWorld.devComplete, DriverWorld.allActive, List.append_assoc]
    apply List.Perm.append_left
    have hMid : (dropPositions w.inFlight positions ++
        (w.completed ++ taken)).Perm
        (dropPositions w.inFlight positions ++
        (taken ++ w.completed)) :=
      List.Perm.append_left _ List.perm_append_comm
    exact hMid.trans (by
      rw [← List.append_assoc]
      exact hPermInF.append_right w.completed)
  let startIdx := w.drv.lastSeenUsed.toNat + w.completed.length
  have hCompTakenLe : w.completed.length + taken.length ≤ cfg.size := by
    have hCap := hInv.cap
    rw [← hAllActPerm.length_eq, allActive_length_sum] at hCap
    dsimp only [DriverWorld.devComplete, taken, takenWithLen] at hCap ⊢
    rw [List.length_append] at hCap
    omega
  have hUsedIdx' : w.ring.usedIdx + BitVec.ofNat 16 taken.length =
       w.drv.lastSeenUsed + BitVec.ofNat 16 (w.completed ++ taken).length := by
    rw [hInv.usedIdx_eq, List.length_append]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hUsedSlots' : ∀ (j : Nat) (hj : j < (w.completed ++ taken).length),
      ∃ elem : UsedElem,
        (writeUsedEntries w.drv.cfg.size w.ring.usedRing startIdx takenWithLen)[
          (w.drv.lastSeenUsed.toNat + j) % cfg.size]? = some elem ∧
        elem.id = ((w.completed ++ taken)[j]'hj).headIdx.zeroExtend 32 := by
    intro j hj
    rw [hInv.cfg_eq]
    rw [List.length_append] at hj
    by_cases hjLt : j < w.completed.length
    · rw [List.getElem_append_left hjLt]
      rw [writeUsedEntries_getElem?_unchanged]
      · exact hInv.usedSlots_ok j hjLt
      · intro k hk
        have hkTaken : k < taken.length := by simpa [taken] using hk
        have hEqSum : startIdx + k =
            (w.drv.lastSeenUsed.toNat + j) + (w.completed.length + k - j) := by
          dsimp only [startIdx]; omega
        rw [hEqSum]
        let baseIdx := w.drv.lastSeenUsed.toNat + j
        let diff := w.completed.length + k - j
        change baseIdx % cfg.size ≠ (baseIdx + diff) % cfg.size
        intro hEq
        have h1 := Nat.div_add_mod baseIdx cfg.size
        have h2 := Nat.div_add_mod (baseIdx + diff) cfg.size
        rw [← hEq] at h2
        have hMulLt : cfg.size * (baseIdx / cfg.size) <
            cfg.size * ((baseIdx + diff) / cfg.size) := by omega
        have hQ : baseIdx / cfg.size + 1 ≤ (baseIdx + diff) / cfg.size :=
          Nat.succ_le_of_lt ((Nat.mul_lt_mul_left hSizePos).mp hMulLt)
        have hLe : cfg.size * (baseIdx / cfg.size + 1) ≤
            cfg.size * ((baseIdx + diff) / cfg.size) :=
          Nat.mul_le_mul_left cfg.size hQ
        rw [Nat.mul_add, Nat.mul_one] at hLe
        omega
    · have hjGe : w.completed.length ≤ j := Nat.le_of_not_lt hjLt
      have hkLt : j - w.completed.length < taken.length := by omega
      have hkTwl : j - w.completed.length < takenWithLen.length := by
        simpa [taken] using hkLt
      have hCompLe : takenWithLen.length ≤ cfg.size := by
        dsimp only [taken] at hCompTakenLe
        rw [List.length_map] at hCompTakenLe
        omega
      rw [List.getElem_append_right hjGe]
      have hIdxEq : w.drv.lastSeenUsed.toNat + j = startIdx + (j - w.completed.length) := by
        dsimp only [startIdx]; omega
      rw [hIdxEq]
      refine ⟨{ id := (takenWithLen[j - w.completed.length]'hkTwl).1.headIdx.zeroExtend 32,
                len := (takenWithLen[j - w.completed.length]'hkTwl).2 },
        writeUsedEntries_getElem?_written w.ring.usedRing startIdx takenWithLen hSizePos
          hInv.usedRing_len hCompLe (j - w.completed.length) hkTwl, ?_⟩
      simp [taken]
  exact
    { cfg_eq := hInv.cfg_eq
      wf := hInv.wf
      disjoint := hInv.disjoint
      cap := by rw [hAllActPerm.length_eq]; exact hInv.cap
      pairwise_disjoint :=
        (hAllActPerm.pairwise_iff fun {_ _} h => disjointChainSlots_symm h).mpr
          hInv.pairwise_disjoint
      nodup_heads := by rw [(hAllActPerm.map (·.headIdx)).nodup_iff]; exact hInv.nodup_heads
      activeReqs_perm := hInv.activeReqs_perm.trans (hAllActPerm.symm.map _)
      freeSlots_nodup := hInv.freeSlots_nodup
      freeSlots_bounds := hInv.freeSlots_bounds
      freeSlots_disjoint := fun x hx => hInv.freeSlots_disjoint x (hAllActPerm.subset hx)
      availFlags_ok := hInv.availFlags_ok
      ring_availIdx_eq := hInv.ring_availIdx_eq
      ring_descTable_len := hInv.ring_descTable_len
      ring_availRing_len := hInv.ring_availRing_len
      usedRing_len := by
        dsimp only [DriverWorld.devComplete]
        rw [writeUsedEntries_length, hInv.usedRing_len]
      usedIdx_eq := hUsedIdx'
      usedSlots_ok := hUsedSlots'
      unpopped_len := hInv.unpopped_len
      availIdx_eq := hInv.availIdx_eq
      availFlags_eq := hInv.availFlags_eq
      usedEvent_eq := hInv.usedEvent_eq
      slots_ok := hInv.slots_ok
      chains_trace := fun x hx => hInv.chains_trace x (hAllActPerm.subset hx)
      chains_oasis := fun x hx => hInv.chains_oasis x (hAllActPerm.subset hx) }

private theorem stageDescs_star {ram : RamLayout} {cfg : VqConfig}
    (entries : List (Nat × SplitDesc)) (w : DriverWorld)
    (hCfg : w.drv.cfg = cfg)
    (hNodup : (entries.map Prod.fst).Nodup)
    (hInBounds : ∀ p ∈ entries, p.1 < cfg.size)
    (hDisjAct : ∀ old ∈ w.allActive, ∀ p ∈ entries, p.1 ∉ old.trace.map Prod.fst) :
    ∃ w',
      DriverStar ram w w' ∧
      w'.ring = { w.ring with descTable := writeIndexedEntries w.ring.descTable entries } ∧
      w'.drv = w.drv ∧ w'.unpopped = w.unpopped ∧ w'.inFlight = w.inFlight ∧
      w'.completed = w.completed ∧ w'.devNextAvail = w.devNextAvail ∧
      (∀ p ∈ entries, readSplitDescAt w'.mem cfg.descTableAddr p.1 = some p.2) ∧
      (∀ idx, idx ∉ entries.map Prod.fst →
        readSplitDescAt w'.mem cfg.descTableAddr idx =
          readSplitDescAt w.mem cfg.descTableAddr idx) := by
  induction entries generalizing w with
  | nil =>
    exact ⟨w, .refl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | cons hd tl ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    rcases hNodup with ⟨hHdNotTl, hTlNodup⟩
    have hHdIn : hd.1 < w.drv.cfg.size := hCfg ▸ hInBounds hd List.mem_cons_self
    have hStep1 : DriverStep ram w
        { w with
          mem := writeSpan w.mem (w.drv.cfg.descTableAddr + 16 * hd.1)
            (encodeSplitDescLE hd.2)
          ring := { w.ring with descTable := w.ring.descTable.set hd.1 hd.2 } } :=
      DriverStep.stageDesc hd.1 hd.2 hHdIn
        (fun old hold => hDisjAct old hold hd List.mem_cons_self)
    let w1 : DriverWorld :=
      { w with
        mem := writeSpan w.mem (w.drv.cfg.descTableAddr + 16 * hd.1)
          (encodeSplitDescLE hd.2)
        ring := { w.ring with descTable := w.ring.descTable.set hd.1 hd.2 } }
    have hAll1 : w1.allActive = w.allActive := rfl
    rcases ih w1 hCfg hTlNodup
      (fun p hp => hInBounds p (List.mem_cons_of_mem _ hp))
      (fun old hold p hp => hDisjAct old (hAll1 ▸ hold) p (List.mem_cons_of_mem _ hp)) with
      ⟨w', hStarTl, hRing', hDrv', hUnp', hInF', hComp', hDev', hReadTl, hFrameTl⟩
    refine ⟨w', DriverStar.head hStep1 hStarTl,
      by simpa [w1, writeIndexedEntries] using hRing',
      hDrv', hUnp', hInF', hComp', hDev', ?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hpTl
      · rw [hFrameTl p.1 hHdNotTl]
        simpa [w1, hCfg] using
          readSplitDescAt_writeSpan_eq w.mem cfg.descTableAddr p.1 p.2
      · exact hReadTl p hpTl
    · intro idx hIdxNot
      simp only [List.map_cons, List.mem_cons, not_or] at hIdxNot
      rw [hFrameTl idx hIdxNot.2]
      have hLen : (encodeSplitDescLE hd.2).length = 16 :=
        encodeSplitDescLE_length hd.2
      have hDisjIdx : GuestRange.disjoint
          ⟨cfg.descTableAddr + 16 * hd.1, (encodeSplitDescLE hd.2).length⟩
          ⟨cfg.descTableAddr + 16 * idx, 16⟩ := by
        rw [hLen]
        rcases Nat.lt_or_gt_of_ne (Ne.symm hIdxNot.1) with hLt | hGt
        · right; right; left; dsimp only; omega
        · right; right; right; dsimp only; omega
      simpa [w1, hCfg] using
        readSplitDescAt_writeSpan_disjoint w.mem (cfg.descTableAddr + 16 * hd.1)
          cfg.descTableAddr idx (encodeSplitDescLE hd.2) hDisjIdx

/-- **Multi-Descriptor Chain Publication Completeness**: from any `DriverWorld` `w` satisfying
    `w.Inv ram cfg` with remaining capacity (`w.allActive.length < cfg.size`), **every**
    valid descriptor chain `ac` (of any length `1 ≤ ac.trace.length ≤ cfg.size`, at any 16-bit
    `availIdxShadow` including across the `65535 → 0` wraparound boundary, serialized in any byte
    memory `mSpec` on descriptor indices disjoint from `w.allActive`) is constructively staged and
    published by `DriverStar` (`stageDesc`* → `stageAvailSlot` → `publishAvail`), producing the
    exact `(ring', drv')` state update of `splitDrvPublishDirectBuffer`. -/
@[oasis_helper] theorem DriverStar.publish_chain_complete
    {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld} {mSpec : GuestByteMem} {ac : ActiveChain}
    (hInv : w.Inv ram cfg)
    (hCap : w.allActive.length < cfg.size)
    (hTrace : SplitChainTrace cfg
      (fun _ idx => readSplitDescAt mSpec cfg.descTableAddr idx)
      ac.headIdx.toNat ac.trace)
    (hOasis : SplitChainAccepted (ChainPolicy.oasis true) ram
      (ac.trace.map Prod.snd))
    (hDisjAct : ∀ old ∈ w.allActive, ∀ p ∈ ac.trace, p.1 ∉ old.trace.map Prod.fst) :
    ∃ w',
      DriverStar ram w w' ∧
      w'.Inv ram cfg ∧
      w'.unpopped = w.unpopped ++ [ac] ∧
      w'.drv.availIdxShadow = w.drv.availIdxShadow + 1 ∧
      w'.ring.availFlags = w.ring.availFlags ∧
      w'.ring.usedEvent = w.ring.usedEvent ∧
      w'.drv.lastSeenUsed = w.drv.lastSeenUsed ∧
      w'.drv.activeReqs = w.drv.activeReqs ++ [ac.toDrvActiveReq] ∧
      w'.inFlight = w.inFlight ∧
      w'.completed = w.completed ∧
      w'.devNextAvail = w.devNextAvail := by
  have ⟨hSizePos, hMaxSize, _⟩ := splitWF_size_pow2_bounds hInv.wf
  have hNodup : (ac.trace.map Prod.fst).Nodup :=
    SplitChainAux.nodup_of_static
      (tbl := fun idx => readSplitDescAt mSpec cfg.descTableAddr idx)
      (fun k hk => hTrace.fetched k hk) hTrace.linked hTrace.last
  rcases stageDescs_star (ram := ram) ac.trace w hInv.cfg_eq
      hNodup hTrace.inBounds hDisjAct with
    ⟨w1, hStar1, hRing1, hDrv1, hUnp1, hInF1, hComp1, hDev1, hRead1, _⟩
  have hInv1 : w1.Inv ram cfg := DriverStar.preserves_inv hInv hStar1
  have hAll1 : w1.allActive = w.allActive := by
    simp [DriverWorld.allActive, hUnp1, hInF1, hComp1]
  have hActLt1 : w1.drv.activeReqs.length < w1.drv.cfg.size := by
    have hPermLen := hInv1.activeReqs_perm.length_eq
    rw [List.length_map, hAll1] at hPermLen
    rw [hPermLen, hInv1.cfg_eq]
    exact hCap
  let slot := w1.drv.availIdxShadow.toNat % w1.drv.cfg.size
  have hStep2 : DriverStep ram w1
      { w1 with
        mem := writeSpan w1.mem (availSlotAddr w1.drv.cfg slot)
          (encodeLE16 ac.headIdx)
        ring := { w1.ring with availRing := w1.ring.availRing.set slot ac.headIdx } } :=
    DriverStep.stageAvailSlot ac.headIdx hActLt1
  let w2 : DriverWorld :=
    { w1 with
      mem := writeSpan w1.mem (availSlotAddr w1.drv.cfg slot)
        (encodeLE16 ac.headIdx)
      ring := { w1.ring with availRing := w1.ring.availRing.set slot ac.headIdx } }
  have hAll2 : w2.allActive = w.allActive := hAll1
  have hCap2 : w2.allActive.length < w2.drv.cfg.size := by
    rw [hAll2, hDrv1, hInv.cfg_eq]
    exact hCap
  have hFresh2 : ac.headIdx ∉ w2.allActive.map (·.headIdx) := by
    rw [hAll2, List.mem_map]
    rintro ⟨old, hold, hHeadEq⟩
    have hOldTr := hInv.chains_trace old hold
    cases hOldList : old.trace with
    | nil =>
      have := hOldTr.head_eq
      simp [hOldList] at this
    | cons oldHd oldTl =>
      have hOldFst : oldHd.1 = old.headIdx.toNat := by
        have := hOldTr.head_eq
        simpa [hOldList] using this
      cases hAcList : ac.trace with
      | nil =>
        have := hTrace.head_eq
        simp [hAcList] at this
      | cons acHd acTl =>
        have hAcFst : acHd.1 = ac.headIdx.toNat := by
          have := hTrace.head_eq
          simpa [hAcList] using this
        apply hDisjAct old hold acHd (by simp [hAcList])
        rw [hOldList, List.map_cons, List.mem_cons]
        left
        rw [hAcFst, ← hHeadEq, hOldFst]
  have hDisj2 : ∀ old ∈ w2.allActive, DisjointChainSlots ac old := by
    rw [hAll2]
    exact hDisjAct
  have hSlotRead2 :
      readU16At w2.mem
        (availSlotAddr w2.drv.cfg (w2.drv.availIdxShadow.toNat % w2.drv.cfg.size)) =
        ac.headIdx := by
    dsimp only [w2, slot]
    rw [readU16At_writeSpan_eq]
  have hTrace2 : SplitChainTrace w2.drv.cfg
      (fun _ idx => readSplitDescAt w2.mem w2.drv.cfg.descTableAddr idx)
      ac.headIdx.toNat ac.trace := by
    have hCfg2 : w2.drv.cfg = cfg := by simp [w2, hInv1.cfg_eq]
    rw [hCfg2]
    refine SplitChainTrace.mk hTrace.head_eq hTrace.inBounds (fun k hk => ?_)
      hTrace.linked hTrace.last hTrace.length_le
    have hp := List.getElem_mem hk
    have hIdxLt : (ac.trace[k]'hk).1 < cfg.size := hTrace.inBounds _ hp
    have hSlotIn := availSlot_within cfg (Nat.mod_lt w1.drv.availIdxShadow.toNat hSizePos)
    have hDescIn := splitDescEntry_within cfg hIdxLt
    have hDisjDesc := disjoint_of_containsRange
      (GuestRange.disjoint_symm hInv.disjoint.1) hSlotIn hDescIn
    have hLen2 : (encodeLE16 ac.headIdx).length = 2 :=
      encodeLE16_length _
    dsimp only [w2, slot]
    rw [hInv1.cfg_eq,
      readSplitDescAt_writeSpan_disjoint _ _ _ _ _ (by rw [hLen2]; exact hDisjDesc)]
    exact hRead1 _ hp
  have hStep3 := DriverStep.publishAvail (ram := ram) ac
    hCap2 hFresh2 hDisj2 hSlotRead2 hTrace2 hOasis
  have hStar := DriverStar.tail (DriverStar.tail hStar1 hStep2) hStep3
  exact ⟨_, hStar, DriverStar.preserves_inv hInv hStar,
    by simp [w2, hUnp1], by simp [w2, hDrv1], by simp [w2, hRing1],
    by simp [w2, hRing1], by simp [w2, hDrv1], by simp [w2, hDrv1],
    by simp [w2, hInF1], by simp [w2, hComp1], by simp [w2, hDev1]⟩

/-- **Batch Multi-Chain Publication Completeness**: iterates `DriverStar.publish_chain_complete`
    across any list `acs` of pairwise-disjoint valid chains within remaining queue capacity. -/
@[oasis_helper] theorem DriverStar.publish_chains_complete
    {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld} {mSpec : GuestByteMem}
    (acs : List ActiveChain)
    (hInv : w.Inv ram cfg)
    (hCap : w.allActive.length + acs.length ≤ cfg.size)
    (hPairwise : (w.allActive ++ acs).Pairwise DisjointChainSlots)
    (hTraces : ∀ ac ∈ acs, SplitChainTrace cfg
      (fun _ idx => readSplitDescAt mSpec cfg.descTableAddr idx)
      ac.headIdx.toNat ac.trace)
    (hOasis : ∀ ac ∈ acs, SplitChainAccepted (ChainPolicy.oasis true) ram
      (ac.trace.map Prod.snd)) :
    ∃ w',
      DriverStar ram w w' ∧
      w'.Inv ram cfg ∧
      w'.unpopped = w.unpopped ++ acs ∧
      w'.drv.availIdxShadow = w.drv.availIdxShadow + BitVec.ofNat 16 acs.length ∧
      w'.ring.availFlags = w.ring.availFlags ∧
      w'.ring.usedEvent = w.ring.usedEvent ∧
      w'.drv.lastSeenUsed = w.drv.lastSeenUsed ∧
      w'.drv.activeReqs = w.drv.activeReqs ++ acs.map ActiveChain.toDrvActiveReq ∧
      w'.inFlight = w.inFlight ∧
      w'.completed = w.completed ∧
      w'.devNextAvail = w.devNextAvail := by
  induction acs generalizing w with
  | nil =>
    refine ⟨w, .refl, hInv, by simp, ?_, rfl, rfl, rfl, by simp, rfl, rfl, rfl⟩
    apply BitVec.eq_of_toNat_eq
    simp
  | cons ac rest ih =>
    have hCap1 : w.allActive.length < cfg.size := by simp at hCap; omega
    have hDisjAct : ∀ old ∈ w.allActive, ∀ p ∈ ac.trace, p.1 ∉ old.trace.map Prod.fst := by
      rw [List.pairwise_append] at hPairwise
      intro old hold
      exact disjointChainSlots_symm (hPairwise.2.2 old hold ac List.mem_cons_self)
    rcases DriverStar.publish_chain_complete hInv hCap1
      (hTraces ac List.mem_cons_self)
      (hOasis ac List.mem_cons_self)
      hDisjAct with
      ⟨w1, hStar1, hInv1, hUnp1, hAv1, hFl1, hEv1, hLc1, hAct1, hInF1, hComp1, hDev1⟩
    have hPerm : (w1.allActive ++ rest).Perm (w.allActive ++ ac :: rest) := by
      simp only [DriverWorld.allActive, hUnp1, hInF1, hComp1, List.append_assoc]
      apply List.Perm.append_left
      have hMid : ([ac] ++ (w.inFlight ++ (w.completed ++ rest))).Perm
          (w.inFlight ++ (w.completed ++ ac :: rest)) := by
        simpa [List.append_assoc] using
          (List.perm_middle (l₁ := w.inFlight ++ w.completed) (a := ac) (l₂ := rest)).symm
      exact hMid
    have hPairwise1 : (w1.allActive ++ rest).Pairwise DisjointChainSlots :=
      (hPerm.pairwise_iff fun {_ _} h => disjointChainSlots_symm h).mpr hPairwise
    have hCapRest : w1.allActive.length + rest.length ≤ cfg.size := by
      have hEqLen := hPerm.length_eq
      simp only [List.length_append, List.length_cons] at hEqLen hCap ⊢
      omega
    rcases ih hInv1 hCapRest hPairwise1
      (fun x hx => hTraces x (List.mem_cons_of_mem _ hx))
      (fun x hx => hOasis x (List.mem_cons_of_mem _ hx)) with
      ⟨w', hStar2, hInv', hUnp', hAv', hFl', hEv', hLc', hAct', hInF', hComp', hDev'⟩
    refine ⟨w', DriverStar.trans hStar1 hStar2, hInv',
      by simp [hUnp', hUnp1], ?_, hFl'.trans hFl1, hEv'.trans hEv1,
      hLc'.trans hLc1, by simp [hAct', hAct1, List.append_assoc],
      hInF'.trans hInF1, hComp'.trans hComp1, hDev'.trans hDev1⟩
    rw [hAv', hAv1]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, Nat.add_assoc, Nat.add_comm 1 rest.length]

/-- **Used-Ring Reclamation (`splitDrvDrainAllUsed`)**:
    draining `w.completed` via `DriverStep.consumeUsed` reaches `w'` via `DriverStar` with
    `w'.completed = []`, executes `splitDrvDrainAllUsed w.completed.length w.ring w.drv`
    to completion (`splitDrvConsumeUsed w.ring w'.drv = none`), advances `w.drv.lastSeenUsed`
    to `w.drv.lastSeenUsed + BitVec.ofNat 16 w.completed.length` (with modular delta
    `w.completed.length`), and leaves `w' = w` when `devUsedIdx = w.drv.lastSeenUsed` (§2.7.8). -/
@[oasis_helper] theorem DriverStar.consumeUsed_complete
    {ram : RamLayout} {cfg : VqConfig}
    {w : DriverWorld}
    (hInv : w.Inv ram cfg) :
    let devUsedIdx := w.drv.lastSeenUsed + BitVec.ofNat 16 w.completed.length
    ∃ w',
      DriverStar ram w w' ∧
      w'.Inv ram cfg ∧
      w'.completed = [] ∧
      w'.unpopped = w.unpopped ∧
      w'.inFlight = w.inFlight ∧
      w'.devNextAvail = w.devNextAvail ∧
      w'.mem = w.mem ∧
      w'.drv.availIdxShadow = w.drv.availIdxShadow ∧
      w'.ring.availFlags = w.ring.availFlags ∧
      w'.ring.usedEvent = w.ring.usedEvent ∧
      (∃ elems,
        splitDrvDrainAllUsed w.completed.length w.ring w.drv = (w'.drv, elems) ∧
        splitDrvConsumeUsed w.ring w'.drv = none) ∧
      w'.drv.cfg = w.drv.cfg ∧
      w'.drv.lastSeenUsed = devUsedIdx ∧
      (devUsedIdx - w.drv.lastSeenUsed).toNat = w.completed.length ∧
      (devUsedIdx = w.drv.lastSeenUsed → w' = w ∧ w.completed.length = 0) := by
  have ⟨_, hMaxSize, _⟩ := splitWF_size_pow2_bounds hInv.wf
  have hCompLe : w.completed.length ≤ 32768 := by
    have hCap := hInv.cap
    have hU16Max : MAX_QUEUE_SIZE = 32768 := rfl
    rw [allActive_length_sum] at hCap
    omega
  have hDrain : ∀ (cs : List ActiveChain) (wCur : DriverWorld),
      wCur.Inv ram cfg →
      wCur.completed = cs →
      ∃ w' elems,
        DriverStar ram wCur w' ∧
        w'.Inv ram cfg ∧
        w'.completed = [] ∧ w'.unpopped = wCur.unpopped ∧ w'.inFlight = wCur.inFlight ∧
        w'.devNextAvail = wCur.devNextAvail ∧ w'.mem = wCur.mem ∧ w'.ring = wCur.ring ∧
        w'.drv.cfg = wCur.drv.cfg ∧ w'.drv.availIdxShadow = wCur.drv.availIdxShadow ∧
        w'.drv.lastSeenUsed = wCur.drv.lastSeenUsed + BitVec.ofNat 16 cs.length ∧
        splitDrvDrainAllUsed cs.length wCur.ring wCur.drv = (w'.drv, elems) ∧
        (cs = [] → w' = wCur) := by
    intro cs
    induction cs with
    | nil =>
      intro wCur hInvCur hEq
      refine ⟨wCur, [], .refl, hInvCur, hEq, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl,
        fun _ => rfl⟩
      apply BitVec.eq_of_toNat_eq
      simp
    | cons ac rest ih =>
      intro wCur hInvCur hEq
      rcases splitDrvConsumeUsed_of_inv_cons hInvCur hEq with ⟨elem, _, hCons⟩
      have hStep := DriverStep.consumeUsed (ram := ram) hEq hCons
      have hInvNext := DriverStep.preserves_inv hInvCur hStep
      let wNext : DriverWorld :=
        { wCur with
          drv := { wCur.drv with
            lastSeenUsed := wCur.drv.lastSeenUsed + 1
            freeSlots := wCur.drv.freeSlots ++ ac.trace.map Prod.fst
            activeReqs := wCur.drv.activeReqs.erase ac.toDrvActiveReq }
          completed := rest }
      rcases ih wNext hInvNext rfl with
        ⟨w', elemsRest, hStar, hInv', hComp', hUnp', hInF', hDev', hMem', hRing',
          hCfg', hAv', hLc', hDrainRest, _⟩
      refine ⟨w', elem :: elemsRest,
        DriverStar.head hStep hStar, hInv',
        hComp', hUnp', hInF', hDev', hMem', hRing', hCfg', hAv', ?_, ?_,
        fun h => by cases h⟩
      · rw [hLc']
        dsimp only [wNext]
        rw [List.length_cons, Nat.add_comm rest.length, BitVec.ofNat_add, BitVec.add_assoc]
        rfl
      · simp only [List.length_cons, splitDrvDrainAllUsed, hCons]
        dsimp only [wNext] at hDrainRest
        rw [hDrainRest]
  rcases hDrain w.completed w hInv rfl with
    ⟨w', elems, hStar, hInv', hComp', hUnp', hInF', hDev', hMem', hRing',
      hCfg', hAv', hLc', hDrainEq, hEmptyEq⟩
  have hNone : splitDrvConsumeUsed w.ring w'.drv = none := by
    rw [← hRing']
    exact splitDrvConsumeUsed_of_inv_nil hInv' hComp'
  let devUsedIdx := w.drv.lastSeenUsed + BitVec.ofNat 16 w.completed.length
  have hModEq : (devUsedIdx - w.drv.lastSeenUsed).toNat =
      w.completed.length := by
    unfold devUsedIdx
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hNoop : devUsedIdx = w.drv.lastSeenUsed → w' = w ∧ w.completed.length = 0 := by
    intro hEq
    have hZero : w.completed.length = 0 := by
      rw [← hModEq, hEq, BitVec.sub_self]; rfl
    exact ⟨hEmptyEq (List.eq_nil_of_length_eq_zero hZero), hZero⟩
  exact ⟨w', hStar, hInv', hComp', hUnp', hInF', hDev', hMem',
    hAv', by rw [hRing'], by rw [hRing'], ⟨elems, hDrainEq, hNone⟩,
    hCfg', hLc', hModEq, hNoop⟩

end LeanVirtio
