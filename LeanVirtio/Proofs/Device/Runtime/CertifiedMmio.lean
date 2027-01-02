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
# Universal `DeviceCertified` MMIO Execution Proofs (§2.2, §2.4, §2.5, §3.1.1, §3.4, §4.2, §5)
-/

module

public import LeanVirtio.Proofs.Device.Runtime.Mmio
import LeanVirtio.Proofs.Lifecycle
import LeanVirtio.Proofs.Transport.Mmio.Inv
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-- Full certified MMIO runtime invariant combining static config validity, transport-bridged
    invariant (`MmioDeviceInv`), declarative device invariant (`C.Inv`), profile-constrained
    protocol reachability (`ProtocolReachable`), and post-`FEATURES_OK` `C.FeaturesLockedInv`. -/
@[expose] def DeviceMmioInv {Cfg St : Type} {d : DeviceSpec Cfg St}
    (C : DeviceContract d) (cfg : Cfg) (mmioCfg : MmioDeviceConfig)
    (ds : MmioDeviceState St) : Prop :=
  d.mmioConfigValid cfg mmioCfg = true ∧
  MmioDeviceInv d.profile mmioCfg ds ∧
  C.Inv cfg ds.devState ∧
  ProtocolReachable d C cfg ds.devState ∧
  (ds.bridged.transport.featuresLocked = true →
    C.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures ds.devState)

private theorem deviceSpec_mmioConfigValid_parts {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig}
    (hValid : d.mmioConfigValid cfg mmioCfg = true) :
    d.profile.mmioConfigValid mmioCfg = true ∧
    C.ConfigValid cfg ∧
    C.TransportConfigCompat cfg mmioCfg.offeredFeatures mmioCfg.queueMaxSizes mmioCfg.configSpaceSize := by
  unfold DeviceSpec.mmioConfigValid at hValid
  simp only [Bool.and_eq_true] at hValid
  exact ⟨hValid.1.2, (hCert.configValid_iff cfg).mp hValid.1.1,
    (hCert.transportConfigCompat_iff cfg _ _ _).mp hValid.2⟩

@[oasis_helper] theorem initMmioDeviceState_certified_inv {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hValid : d.mmioConfigValid cfg mmioCfg = true) :
    DeviceMmioInv C cfg mmioCfg (initMmioDeviceState (d.protocol cfg) mmioCfg mem) := by
  rcases deviceSpec_mmioConfigValid_parts hCert hValid with ⟨hProf, hCfg, _⟩
  refine ⟨hValid, initMmioDeviceState_inv d.profile (d.protocol cfg) mmioCfg mem hProf,
    hCert.init_inv cfg hCfg, ProtocolReachable.init, ?_⟩
  intro hLocked
  unfold initMmioDeviceState at hLocked
  dsimp only at hLocked
  split at hLocked <;> simp [initMmioBridgedState, initMmioState] at hLocked

private theorem stepMmioDeviceCompleteSplit_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig} (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (qIdx : Nat) (headIdx : BitVec 16) :
    DeviceMmioInv C cfg mmioCfg (stepMmioDeviceCompleteSplit (d.protocol cfg) mmioCfg pol ds qIdx headIdx).1 := by
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hValid).2.1
  have hDevInv' := stepMmioDeviceCompleteSplit_preserves_inv d.profile (d.protocol cfg) mmioCfg pol hDevInv qIdx headIdx
  have hKeep : DeviceMmioInv C cfg mmioCfg ds := ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hSameDev : ∀ b',
      MmioDeviceInv d.profile mmioCfg { ds with bridged := b' } →
      b'.transport.featuresLocked = ds.bridged.transport.featuresLocked →
      b'.transport.driverFeatures = ds.bridged.transport.driverFeatures →
      DeviceMmioInv C cfg mmioCfg { ds with bridged := b' } := by
    intro b' hDI hFL hDF
    exact ⟨hValid, hDI, hCInv, hReach, fun hL => by rw [hDF]; exact hFLInv (by simpa [hFL] using hL)⟩
  unfold stepMmioDeviceCompleteSplit at hDevInv' ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDevInv' ⊢
    exact hKeep
  | some q =>
    simp only [hQ] at hDevInv' ⊢
    split
    · exact hKeep
    · rename_i hCan
      simp only [hCan] at hDevInv'
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hKeep
      | some aq =>
        simp only [hAq] at hDevInv' ⊢
        cases aq with
        | packed _ => exact hKeep
        | split st =>
          dsimp only at hDevInv' ⊢
          split
          · exact hKeep
          · rename_i hNr
            simp only [hNr] at hDevInv'
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hDevInv' ⊢
              have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
              cases hOut : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ =>
                simp only [hOut] at hDevInv' ⊢
                cases sp <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
              | _ =>
                simp only [hOut] at hDevInv' ⊢
                exact hSameDev _ hDevInv' hEq.1 hEq.2
            | some req =>
              simp only [hReq] at hDevInv' ⊢
              split
              · rename_i hOrd
                simp only [hOrd, ↓reduceIte] at hDevInv'
                have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
                cases hOut : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ =>
                  simp only [hOut] at hDevInv' ⊢
                  cases sp <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
                | _ =>
                  simp only [hOut] at hDevInv' ⊢
                  exact hSameDev _ hDevInv' hEq.1 hEq.2
              · rename_i hOrd
                simp only [hOrd] at hDevInv'
                let r : ChainRequest := ⟨ds.mem, qIdx, req.readable, req.writable⟩
                have hAllowed := hCert.refines cfg ds.devState r hCfg hCInv
                have hPres := hCert.preserves cfg ds.devState r _ hCfg hCInv hAllowed
                have hReachStep := ProtocolReachable.step hReach r
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => exact hKeep
                | faulted devState' mem' reason =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := latchMmioDeviceFault_features_unchanged mmioCfg ds.bridged qIdx
                  have hOut : r.run (d.protocol cfg) ds.devState = .faulted devState' mem' reason := hEx
                  rw [hOut] at hPres hReachStep
                  exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                    fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                | completed devState' mem' usedLen =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))
                  have hOut : r.run (d.protocol cfg) ds.devState = .completed devState' mem' usedLen := hEx
                  rw [hOut] at hPres hReachStep
                  cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))).2 with
                  | splitStep sp _ _ _ =>
                    simp only [hOp] at hDevInv' ⊢
                    cases sp with
                    | completed _ _ =>
                      exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                        fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                    | _ => exact hSameDev _ hDevInv' hEq.1 hEq.2
                  | _ =>
                    simp only [hOp] at hDevInv' ⊢
                    exact hSameDev _ hDevInv' hEq.1 hEq.2

private theorem stepMmioDeviceCompletePacked_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig} (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    DeviceMmioInv C cfg mmioCfg (stepMmioDeviceCompletePacked (d.protocol cfg) mmioCfg pol ds qIdx bufferId).1 := by
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hValid).2.1
  have hDevInv' := stepMmioDeviceCompletePacked_preserves_inv d.profile (d.protocol cfg) mmioCfg pol hDevInv qIdx bufferId
  have hKeep : DeviceMmioInv C cfg mmioCfg ds := ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hSameDev : ∀ b',
      MmioDeviceInv d.profile mmioCfg { ds with bridged := b' } →
      b'.transport.featuresLocked = ds.bridged.transport.featuresLocked →
      b'.transport.driverFeatures = ds.bridged.transport.driverFeatures →
      DeviceMmioInv C cfg mmioCfg { ds with bridged := b' } := by
    intro b' hDI hFL hDF
    exact ⟨hValid, hDI, hCInv, hReach, fun hL => by rw [hDF]; exact hFLInv (by simpa [hFL] using hL)⟩
  unfold stepMmioDeviceCompletePacked at hDevInv' ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQ] at hDevInv' ⊢
    exact hKeep
  | some q =>
    simp only [hQ] at hDevInv' ⊢
    split
    · exact hKeep
    · rename_i hCan
      simp only [hCan] at hDevInv'
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact hKeep
      | some aq =>
        simp only [hAq] at hDevInv' ⊢
        cases aq with
        | split _ => exact hKeep
        | packed st =>
          dsimp only at hDevInv' ⊢
          split
          · exact hKeep
          · rename_i hNr
            simp only [hNr] at hDevInv'
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hDevInv' ⊢
              have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
              cases hOut : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ =>
                simp only [hOut] at hDevInv' ⊢
                cases pk <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
              | _ =>
                simp only [hOut] at hDevInv' ⊢
                exact hSameDev _ hDevInv' hEq.1 hEq.2
            | some req =>
              simp only [hReq] at hDevInv' ⊢
              split
              · rename_i hOrd
                simp only [hOrd, ↓reduceIte] at hDevInv'
                have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
                cases hOut : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ =>
                  simp only [hOut] at hDevInv' ⊢
                  cases pk <;> exact hSameDev _ hDevInv' hEq.1 hEq.2
                | _ =>
                  simp only [hOut] at hDevInv' ⊢
                  exact hSameDev _ hDevInv' hEq.1 hEq.2
              · rename_i hOrd
                simp only [hOrd] at hDevInv'
                let r : ChainRequest := ⟨ds.mem, qIdx, req.readable, req.writable⟩
                have hAllowed := hCert.refines cfg ds.devState r hCfg hCInv
                have hPres := hCert.preserves cfg ds.devState r _ hCfg hCInv hAllowed
                have hReachStep := ProtocolReachable.step hReach r
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => exact hKeep
                | faulted devState' mem' reason =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := latchMmioDeviceFault_features_unchanged mmioCfg ds.bridged qIdx
                  have hOut : r.run (d.protocol cfg) ds.devState = .faulted devState' mem' reason := hEx
                  rw [hOut] at hPres hReachStep
                  exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                    fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                | completed devState' mem' usedLen =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))
                  have hOut : r.run (d.protocol cfg) ds.devState = .completed devState' mem' usedLen := hEx
                  rw [hOut] at hPres hReachStep
                  cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))).2 with
                  | packedStep pk _ _ _ =>
                    simp only [hOp] at hDevInv' ⊢
                    cases pk with
                    | completed _ _ _ =>
                      exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                        fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                    | _ => exact hSameDev _ hDevInv' hEq.1 hEq.2
                  | _ =>
                    simp only [hOp] at hDevInv' ⊢
                    exact hSameDev _ hDevInv' hEq.1 hEq.2

private theorem stepMmioDeviceQueue_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig} (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (qAct : DeviceQueueAction) :
    DeviceMmioInv C cfg mmioCfg (stepMmioDeviceQueue (d.protocol cfg) mmioCfg pol ds qAct).1 := by
  have hPopS : ∀ {s : MmioDeviceState St}, DeviceMmioInv C cfg mmioCfg s →
      ∀ qIdx aIdx aHead dD iD,
      DeviceMmioInv C cfg mmioCfg (stepMmioDevicePopSplit mmioCfg pol s qIdx aIdx aHead dD iD).1 := by
    intro s hs qIdx aIdx aHead dD iD
    have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))
    exact ⟨hs.1, stepMmioDevicePopSplit_preserves_inv d.profile mmioCfg pol hs.2.1 qIdx aIdx aHead dD iD,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepMmioDevicePopSplit] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hNotS : ∀ {s : MmioDeviceState St}, DeviceMmioInv C cfg mmioCfg s →
      ∀ qIdx aF uE,
      DeviceMmioInv C cfg mmioCfg (stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aF uE).1 := by
    intro s hs qIdx aF uE
    have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.split (.checkUsedNotify aF uE))
    exact ⟨hs.1, stepMmioDeviceCheckSplitNotify_preserves_inv d.profile mmioCfg pol hs.2.1 qIdx aF uE,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepMmioDeviceCheckSplitNotify] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hPopP : ∀ {s : MmioDeviceState St}, DeviceMmioInv C cfg mmioCfg s →
      ∀ qIdx dD iD,
      DeviceMmioInv C cfg mmioCfg (stepMmioDevicePopPacked mmioCfg pol s qIdx dD iD).1 := by
    intro s hs qIdx dD iD
    have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.popAvail dD iD))
    exact ⟨hs.1, stepMmioDevicePopPacked_preserves_inv d.profile mmioCfg pol hs.2.1 qIdx dD iD,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepMmioDevicePopPacked] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hNotP : ∀ {s : MmioDeviceState St}, DeviceMmioInv C cfg mmioCfg s →
      ∀ qIdx m eO,
      DeviceMmioInv C cfg mmioCfg (stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx m eO).1 := by
    intro s hs qIdx m eO
    have hEq := stepMmioBridgedQueueOp_features_unchanged mmioCfg pol s.bridged qIdx (.packed (.checkUsedNotify m eO))
    exact ⟨hs.1, stepMmioDeviceCheckPackedNotify_preserves_inv d.profile mmioCfg pol hs.2.1 qIdx m eO,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepMmioDeviceCheckPackedNotify] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  cases qAct with
  | popSplit qIdx aIdx aHead dD iD =>
    simp only [stepMmioDeviceQueue]; split
    · exact hInv
    · exact hPopS hInv qIdx aIdx aHead dD iD
  | completeSplit qIdx headIdx =>
    exact stepMmioDeviceCompleteSplit_preserves_certified_inv hCert pol hInv qIdx headIdx
  | checkSplitNotify qIdx aF uE =>
    exact hNotS hInv qIdx aF uE
  | serveSplit qIdx aIdx aHead dD iD aF uE =>
    simp only [stepMmioDeviceQueue]; split
    · exact hInv
    · have h1 := hPopS hInv qIdx aIdx aHead dD iD
      exact serveSplit_step_prop
        (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD)
        (fun req => stepMmioDeviceCompleteSplit (d.protocol cfg) mmioCfg pol
          (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD).1 qIdx req.headIdx)
        (fun s => stepMmioDeviceCheckSplitNotify mmioCfg pol s qIdx aF uE)
        h1
        (fun req _ => stepMmioDeviceCompleteSplit_preserves_certified_inv hCert pol h1 qIdx req.headIdx)
        (fun req _ _ _ _ => hNotS (stepMmioDeviceCompleteSplit_preserves_certified_inv hCert pol h1 qIdx req.headIdx) qIdx aF uE)
  | popPacked qIdx dD iD =>
    simp only [stepMmioDeviceQueue]; split
    · exact hInv
    · exact hPopP hInv qIdx dD iD
  | completePacked qIdx bufferId =>
    exact stepMmioDeviceCompletePacked_preserves_certified_inv hCert pol hInv qIdx bufferId
  | checkPackedNotify qIdx m eO =>
    exact hNotP hInv qIdx m eO
  | servePacked qIdx dD iD m eO =>
    simp only [stepMmioDeviceQueue]; split
    · exact hInv
    · have h1 := hPopP hInv qIdx dD iD
      exact servePacked_step_prop
        (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD)
        (fun req => stepMmioDeviceCompletePacked (d.protocol cfg) mmioCfg pol
          (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD).1 qIdx req.bufferId)
        (fun s => stepMmioDeviceCheckPackedNotify mmioCfg pol s qIdx m eO)
        h1
        (fun req _ => stepMmioDeviceCompletePacked_preserves_certified_inv hCert pol h1 qIdx req.bufferId)
        (fun req _ _ _ _ _ => hNotP (stepMmioDeviceCompletePacked_preserves_certified_inv hCert pol h1 qIdx req.bufferId) qIdx m eO)

private theorem stepMmioBridged_featuresOk_non_ok_unchanged
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (memAvailIdx : Option (BitVec 16))
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    {val : Nat} (hMod : val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat)
    (hNotOk : ∀ t', (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).2.1 ≠ .ok t') :
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.featuresLocked =
      bs.transport.featuresLocked ∧
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.driverFeatures =
      bs.transport.driverFeatures := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ 112) := by decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hNotQ : isMmioQueueConfigOffset (mmioOffset .status) = false := by decide
  have hNotReady : (mmioOffset .status == mmioOffset .queueReady) = false := by decide
  have hNotNotif : (mmioOffset .status == mmioOffset .queueNotify) = false := by decide
  have hFokBit : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
  have hBv : (BitVec.ofNat 32 val).toNat = STATUS_INIT_FEATURES_OK.toNat := by
    simpa [BitVec.toNat_ofNat, U32_MOD] using hMod
  cases hB : (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
      driverAcceptedFeaturesValid .mmio cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps) with
  | false =>
    unfold stepMmioBridged stepMmio stepMmioWrite
    simp [hPhF, mmioRegisterABI, hBv, hSt, hB, hRej]
  | true =>
    have hStep : stepMmio cfg bs.transport (.driver (.writeReg (mmioOffset .status) 4 val)) =
        .ok { bs.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := bs.transport.activated || statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK
          suspendTransition := .none } := by
      unfold stepMmio stepMmioWrite
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI, hBv, hSt, hB]
      rw [hAdv]
      simp [hFokBit]
    unfold stepMmioBridged at hNotOk
    rw [hStep] at hNotOk
    simp only [hMod, hNe0, hNotReady, hNotNotif, hNotQ, Bool.false_eq_true,
      Bool.and_false, Bool.false_and, ↓reduceIte] at hNotOk
    exact False.elim (hNotOk _ rfl)

private theorem stepMmioBridged_featuresOk_ok_df
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (bs : MmioBridgedState) (memAvailIdx : Option (BitVec 16))
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    {val : Nat} (hMod : val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat)
    {t' : MmioState}
    (hOk : (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).2.1 = .ok t') :
    (stepMmioBridged cfg pol bs (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.driverFeatures =
      bs.transport.driverFeatures := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ 112) := by decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hNotQ : isMmioQueueConfigOffset (mmioOffset .status) = false := by decide
  have hNotReady : (mmioOffset .status == mmioOffset .queueReady) = false := by decide
  have hNotNotif : (mmioOffset .status == mmioOffset .queueNotify) = false := by decide
  have hFokBit : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
  have hBv : (BitVec.ofNat 32 val).toNat = STATUS_INIT_FEATURES_OK.toNat := by
    simpa [BitVec.toNat_ofNat, U32_MOD] using hMod
  cases hB : (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
      driverAcceptedFeaturesValid .mmio cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps) with
  | false =>
    unfold stepMmioBridged stepMmio stepMmioWrite at hOk
    simp [hPhF, mmioRegisterABI, hBv, hSt, hB, hRej] at hOk
  | true =>
    have hStep : stepMmio cfg bs.transport (.driver (.writeReg (mmioOffset .status) 4 val)) =
        .ok { bs.transport with
          status := STATUS_INIT_FEATURES_OK
          featuresLocked := true
          activated := bs.transport.activated || statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK
          suspendTransition := .none } := by
      unfold stepMmio stepMmioWrite
      simp only [hPhF, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI, hBv, hSt, hB]
      rw [hAdv]
      simp [hFokBit]
    unfold stepMmioBridged
    rw [hStep]
    simp [hMod, hNe0, hNotReady, hNotNotif, hNotQ]

@[oasis_helper] theorem stepMmioDevice_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {mmioCfg : MmioDeviceConfig} (pol : QueuePolicy)
    {ds : MmioDeviceState St} (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (act : MmioDeviceAction) :
    DeviceMmioInv C cfg mmioCfg (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds act).1 := by
  have hDevInv' := stepMmioDevice_preserves_inv d.profile (d.protocol cfg) mmioCfg pol hInv.2.1 act
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hValid).2.1
  have hTInv := hDevInv.2.1.1
  cases act with
  | queue qAct =>
    exact stepMmioDeviceQueue_preserves_certified_inv hCert pol ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩ qAct
  | transport tAct memAvailIdx =>
    refine ⟨hValid, hDevInv', ?_, ?_, ?_⟩
    all_goals
      unfold stepMmioDevice
      rcases tAct with op | op <;> cases op
      case device.updateConfig offset newBytes =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · first | exact hCInv | exact hReach | exact hFLInv
        · cases (stepMmioBridged mmioCfg pol ds.bridged (.device (.updateConfig offset newBytes)) memAvailIdx).2.1 <;>
          first
          | exact hCInv
          | exact hReach
          | exact stepMmioBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              mmioCfg pol ds.bridged (.device (.updateConfig offset newBytes)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
      case device.completeQueueReset qIdx =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hQR := hCert.queueReset_preserves cfg qIdx ds.devState hCfg hCInv
        cases hTOut : (stepMmioBridged mmioCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx).2.1
        all_goals
          first
          | exact hQR.1
          | exact hCInv
          | exact ProtocolReachable.queueReset hReach qIdx
          | exact hReach
          | exact stepMmioBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ((d.protocol cfg).onEvent (.queueReset qIdx) ds.devState))
              mmioCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx hTInv
              (fun hL => hQR.2 _ (hFLInv hL)) (fun _ _ _ h => by cases h)
          | exact stepMmioBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              mmioCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
      case driver.writeReg offset width val =>
        dsimp only
        by_cases hCfgOff : mmioRegisterLayout.size ≤ offset
        · simp only [hCfgOff, ↓reduceIte]
          cases hCW : (d.protocol cfg).onEvent (.configWrite mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
              ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
              (offset - mmioRegisterLayout.size) width val) ds.devState with
          | delegateTransport =>
            have hNotStatus : (offset == mmioOffset .status) = false := by
              apply beq_false_of_ne; simp only [mmioRegisterABI] at *; omega
            have hNotQ : isMmioQueueConfigOffset offset = false := by
              unfold isMmioQueueConfigOffset
              simp only [mmioRegisterABI] at *
              have hGt : offset ≥ 256 := hCfgOff
              simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
              repeat (first | constructor | omega)
            simp only [hNotStatus, Bool.false_and, Bool.and_false]
            cases hTOut : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).2.1
            all_goals
              dsimp only
              try simp only [hNotStatus, hNotQ, Bool.false_and]
              try simp only [↓reduceIte]
              first
              | exact hCInv
              | exact hReach
              | exact stepMmioBridged_preserves_features_locked_prop
                  (fun df => C.FeaturesLockedInv cfg df ds.devState)
                  mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx hTInv hFLInv
                  (fun o w v hAct _ hO _ _ _ => by cases hAct; rw [hO] at hNotStatus; simp at hNotStatus)
          | handled dev' newBytes? =>
            dsimp only
            cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) with
            | true =>
              simp only [↓reduceIte]
              first | exact hCInv | exact hReach | exact hFLInv
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hG : (!d.profile.hasConfigSpace ||
                  !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) with
              | true =>
                simp only [↓reduceIte]
                first | exact hCInv | exact hReach | exact hFLInv
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte]
                have hHas : d.profile.hasConfigSpace = true := by
                  cases hH : d.profile.hasConfigSpace <;> simp [hH] at hG ⊢
                have hAcc : ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width = true := by
                  cases hA : ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width <;> simp [hA] at hG ⊢
                cases newBytes? with
                | none =>
                  cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND with
                  | true =>
                    simp only [↓reduceIte]
                    first | exact hCInv | exact hReach | exact hFLInv
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hSound := hCert.onConfigWrite_sound cfg _ _ _ _ _ _ _ _ _ _ hCfg hCInv hHas hAcc hS hCW
                    first
                    | exact hSound.1
                    | exact ProtocolReachable.configWrite hReach hHas hAcc hS hCW
                    | (intro hL; exact hSound.2.1 (hFLInv hL))
                | some newBytes =>
                  cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND with
                  | true =>
                    simp only [↓reduceIte]
                    first | exact hCInv | exact hReach | exact hFLInv
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    cases hLen : (newBytes.length != ds.bridged.transport.configSpace.deviceConfig.length) with
                    | true =>
                      simp only [↓reduceIte]
                      first | exact hCInv | exact hReach | exact hFLInv
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hSound := hCert.onConfigWrite_sound cfg _ _ _ _ _ _ _ _ _ _ hCfg hCInv hHas hAcc hS hCW
                      first
                      | exact hSound.1
                      | exact ProtocolReachable.configWrite hReach hHas hAcc hS hCW
                      | (intro hL; exact hSound.2.1 (hFLInv hL))
          | rejectReadOnly =>
            dsimp only
            cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (!d.profile.hasConfigSpace ||
                  !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;>
                first | exact hCInv | exact hReach | exact hFLInv
            · simp only [↓reduceIte]
              first | exact hCInv | exact hReach | exact hFLInv
          | rejectNotAllowed =>
            dsimp only
            cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              cases (!d.profile.hasConfigSpace ||
                  !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;>
                first | exact hCInv | exact hReach | exact hFLInv
            · simp only [↓reduceIte]
              first | exact hCInv | exact hReach | exact hFLInv
        · simp only [hCfgOff, Bool.false_eq_true, ↓reduceIte]
          split
          · first | exact hCInv | exact hReach | exact hFLInv
          · rename_i hNotBlocked
            dsimp only
            cases hTOut : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx).2.1 with
            | ok tOutState =>
              dsimp only
              by_cases hRst : (offset == mmioOffset .status && width == 4 && val % U32_MOD == 0) = true
              · simp only [hRst, ↓reduceIte]
                have hResetEq : offset = mmioOffset .status ∧ width = 4 ∧ val % U32_MOD = 0 := by
                  simp only [Bool.and_eq_true, beq_iff_eq] at hRst; exact ⟨hRst.1.1, hRst.1.2, hRst.2⟩
                rcases hResetEq with ⟨rfl, rfl, hMod0⟩
                have hBrRst : (stepMmioBridged mmioCfg pol ds.bridged (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.featuresLocked = false := by
                  unfold stepMmioBridged stepMmio stepMmioWrite at hTOut ⊢
                  by_cases hPh : mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER
                  · simp [hPh] at hTOut
                  · have hNotC : ¬ (mmioRegisterLayout.size ≤ 112) := by decide
                    have hBv0 : (BitVec.ofNat 32 val).toNat = 0 := by
                      simpa [BitVec.toNat_ofNat, U32_MOD] using hMod0
                    have hV : ∀ b1 b2, validateStatusWrite ds.bridged.transport.status 0 b1 b2 = .reset :=
                      fun b1 b2 => by unfold validateStatusWrite; simp
                    simp [hPh, mmioRegisterABI, hMod0, hBv0, hV, resetMmioState, initMmioState]
                first
                | exact (hCert.reset_sound cfg ds.devState hCfg hCInv).1
                | exact ProtocolReachable.reset hReach
                | (intro hL; split at hL <;> simp [hBrRst] at hL)
              · simp only [Bool.eq_false_iff.mpr hRst, Bool.false_eq_true, ↓reduceIte]
                by_cases hFok : (offset == mmioOffset .status && width == 4 &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    val % U32_MOD == STATUS_INIT_FEATURES_OK.toNat) = true
                · simp only [hFok, ↓reduceIte]
                  have hFokEq : offset = mmioOffset .status ∧ width = 4 ∧
                      ds.bridged.transport.status = STATUS_INIT_DRIVER ∧ val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat := by
                    simp only [Bool.and_eq_true, beq_iff_eq] at hFok
                    exact ⟨hFok.1.1.1, hFok.1.1.2, hFok.1.2, hFok.2⟩
                  rcases hFokEq with ⟨rfl, rfl, hStDrv, hModF⟩
                  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
                    intro hEq
                    unfold stepMmioBridged stepMmio stepMmioWrite at hTOut
                    simp [hEq] at hTOut
                  have hPhNe : (mmioCfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDevNe
                  have hAccValid : d.profile.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures
                      ds.bridged.transport.driverFeatures mmioCfg.featureDeps false = true := by
                    simp only [hPhNe, hStDrv, hModF, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hNotBlocked
                    cases hP : (d.profile.offeredFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps false &&
                        d.profile.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures
                          ds.bridged.transport.driverFeatures mmioCfg.featureDeps false) with
                    | false => exact False.elim (hNotBlocked hP)
                    | true =>
                      exact ((Bool.and_eq_true _ _).mp hP).2
                  have hDfEq := stepMmioBridged_featuresOk_ok_df mmioCfg pol ds.bridged memAvailIdx hDevNe hStDrv hModF hTOut
                  have hLockValid : d.profile.lockFeaturesValid .mmio
                      (stepMmioBridged mmioCfg pol ds.bridged
                        (.driver (.writeReg (mmioOffset .status) 4 val)) memAvailIdx).1.transport.driverFeatures = true := by
                    rw [hDfEq]
                    exact DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid hAccValid
                  have hLockSound := hCert.lock_sound cfg .mmio _ ds.devState hCfg hCInv hLockValid
                  first
                  | exact hLockSound.1
                  | exact ProtocolReachable.lock hReach .mmio _ hLockValid
                  | (intro _
                     split
                     · split <;> exact hLockSound.2
                     · exact hLockSound.2)
                · simp only [Bool.eq_false_iff.mpr hFok, Bool.false_eq_true, ↓reduceIte]
                  have hNoMask : (offset == mmioOffset .status && width == 4 &&
                      ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                      !ds.bridged.transport.featuresLocked &&
                      val % U32_MOD == STATUS_INIT_FEATURES_OK.toNat) = false := by
                    cases h1 : (offset == mmioOffset .status) <;> cases h2 : (width == 4) <;>
                      cases h3 : (ds.bridged.transport.status == STATUS_INIT_DRIVER) <;>
                      cases h4 : (val % U32_MOD == STATUS_INIT_FEATURES_OK.toNat) <;> simp_all
                  try simp only [hNoMask, Bool.false_eq_true, ↓reduceIte]
                  have hQR := hCert.queueReset_preserves cfg ds.bridged.transport.queueSelect.toNat ds.devState hCfg hCInv
                  split
                  · first
                    | exact hQR.1
                    | exact ProtocolReachable.queueReset hReach ds.bridged.transport.queueSelect.toNat
                    | exact stepMmioBridged_preserves_features_locked_prop
                        (fun df => C.FeaturesLockedInv cfg df
                          ((d.protocol cfg).onEvent (.queueReset ds.bridged.transport.queueSelect.toNat) ds.devState))
                        mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx hTInv
                        (fun hL => hQR.2 _ (hFLInv hL))
                        (fun o w v hAct _ hO hW hS hM => by
                          cases hAct; subst hO hW
                          exact False.elim (hFok (by simp [hS, hM])))
                  · first
                    | exact hCInv
                    | exact hReach
                    | exact stepMmioBridged_preserves_features_locked_prop
                        (fun df => C.FeaturesLockedInv cfg df ds.devState)
                        mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx hTInv hFLInv
                        (fun o w v hAct _ hO hW hS hM => by
                          cases hAct; subst hO hW
                          exact False.elim (hFok (by simp [hS, hM])))
            | readOk _ _ | featuresRejected _ | rejected _ _ =>
              first
              | exact hCInv
              | exact hReach
              | (by_cases hFok : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER ∧
                    offset = mmioOffset .status ∧ width = 4 ∧
                    ds.bridged.transport.status = STATUS_INIT_DRIVER ∧
                    val % U32_MOD = STATUS_INIT_FEATURES_OK.toNat
                 · rcases hFok with ⟨hDevNe, rfl, rfl, hStDrv, hModF⟩
                   have hEq := stepMmioBridged_featuresOk_non_ok_unchanged mmioCfg pol ds.bridged memAvailIdx
                     hDevNe hStDrv hModF (fun t' hEq => by rw [hTOut] at hEq; cases hEq)
                   intro hL; rw [hEq.2]; exact hFLInv (by simpa [hEq.1] using hL)
                 · exact stepMmioBridged_preserves_features_locked_prop
                     (fun df => C.FeaturesLockedInv cfg df ds.devState)
                     mmioCfg pol ds.bridged (.driver (.writeReg offset width val)) memAvailIdx hTInv hFLInv
                     (fun o w v hAct hDev hO hW hS hM => by
                       cases hAct; exact False.elim (hFok ⟨hDev, hO, hW, hS, hM⟩)))
      case driver.readReg _ _ | device.signalUsed _ | device.signalNeedsReset
        | device.completeSuspend _ | device.completeResume _ =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases (stepMmioBridged mmioCfg pol ds.bridged _ memAvailIdx).2.1 <;>
        first
        | exact hCInv
        | exact hReach
        | (apply stepMmioBridged_preserves_features_locked_prop
            (fun df => C.FeaturesLockedInv cfg df ds.devState)
            mmioCfg pol ds.bridged _ memAvailIdx hTInv hFLInv
           intro _ _ _ h; cases h)

/-- **Universal MMIO Certified Trace Invariant (§4.2, §5)**:
    any finite trace starting from a certified `DeviceMmioInv` state preserves `DeviceMmioInv`
    (`MmioDeviceInv`, `C.Inv`, `ProtocolReachable`, and post-`FEATURES_OK` `C.FeaturesLockedInv`). -/
@[oasis_helper] theorem T_device_mmio_trace_preserves_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (acts : List MmioDeviceAction)
    (hInv : DeviceMmioInv C cfg mmioCfg ds) :
    DeviceMmioInv C cfg mmioCfg (runMmioDeviceTrace d.profile (d.protocol cfg) mmioCfg pol ds acts).1 := by
  unfold runMmioDeviceTrace
  suffices ∀ (acc : List MmioDeviceStepResult) (cur : MmioDeviceState St),
      DeviceMmioInv C cfg mmioCfg cur →
      DeviceMmioInv C cfg mmioCfg (acts.foldl (fun (cur, acc) act =>
        let (cur', res) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol cur act
        (cur', acc ++ [res])) (cur, acc)).1 from this [] ds hInv
  induction acts with
  | nil => intro acc cur h; exact h
  | cons a rest ih =>
    intro acc cur h
    exact ih _ _ (stepMmioDevice_preserves_certified_inv hCert pol h a)

/-- **Universal MMIO Multi-Step Guest RAM Spatial Confinement (§2.7, §2.8, §4.2, §5)**:
    every finite trace of a certified MMIO device leaves all guest physical addresses outside
    `mmioCfg.ram` completely unmodified. -/
@[oasis_helper] theorem T_device_mmio_trace_writes_confined_to_ram {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (acts : List MmioDeviceAction)
    (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (addr : Nat) (hOut : ¬ mmioCfg.ram.ContainsAddr addr) :
    (runMmioDeviceTrace d.profile (d.protocol cfg) mmioCfg pol ds acts).1.mem addr = ds.mem addr := by
  unfold runMmioDeviceTrace
  suffices ∀ (acc : List MmioDeviceStepResult) (cur : MmioDeviceState St),
      DeviceMmioInv C cfg mmioCfg cur →
      (acts.foldl (fun (cur, acc) act =>
        let (cur', res) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol cur act
        (cur', acc ++ [res])) (cur, acc)).1.mem addr = cur.mem addr from this [] ds hInv
  induction acts with
  | nil => intro acc cur _; rfl
  | cons a rest ih =>
    intro acc cur h
    have hNext := stepMmioDevice_preserves_certified_inv hCert pol h a
    have hStep := T_mmioDevice_step_writes_confined_to_ram d.profile (d.protocol cfg) mmioCfg pol cur a h.2.1 addr hOut
    exact (ih _ _ hNext).trans hStep

private theorem stepMmioDeviceCompleteSplit_deferred_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16)
    (hDef : (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).2 = .deferred) :
    (stepMmioDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 = ds ∧
    proto.canStart ds.devState qIdx = false := by
  unfold stepMmioDeviceCompleteSplit at hDef ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none => simp [hQ] at hDef
  | some q =>
    simp only [hQ] at hDef ⊢
    split at hDef
    · cases hDef
    · rename_i hCan
      simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hDef
      | some aq =>
        simp only [hAq] at hDef ⊢
        cases aq with
        | packed _ => simp at hDef
        | split st =>
          dsimp only at hDef ⊢
          split at hDef
          · cases hDef
          · rename_i hNr
            simp only [hNr]
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hDef
              cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
              | _ => simp only [hOp] at hDef; cases hDef
            | some req =>
              simp only [hReq] at hDef ⊢
              split at hDef
              · cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
                | _ => simp only [hOp] at hDef; cases hDef
              · rename_i hOrd
                simp only [hOrd]
                cases hEx : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ =>
                  exact ⟨rfl, (execDeviceProtocolChain_deferred_inv proto ds.devState _ ds.mem _ qIdx req.readable req.writable hEx).2.2⟩
                | faulted _ _ _ => simp [hEx] at hDef
                | completed _ _ usedLen =>
                  simp only [hEx] at hDef
                  cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))).2 with
                  | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
                  | _ => simp only [hOp] at hDef; cases hDef

private theorem stepMmioDeviceCompletePacked_deferred_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hDef : (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).2 = .deferred) :
    (stepMmioDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 = ds ∧
    proto.canStart ds.devState qIdx = false := by
  unfold stepMmioDeviceCompletePacked at hDef ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none => simp [hQ] at hDef
  | some q =>
    simp only [hQ] at hDef ⊢
    split at hDef
    · cases hDef
    · rename_i hCan
      simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hDef
      | some aq =>
        simp only [hAq] at hDef ⊢
        cases aq with
        | split _ => simp at hDef
        | packed st =>
          dsimp only at hDef ⊢
          split at hDef
          · cases hDef
          · rename_i hNr
            simp only [hNr]
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hDef
              cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
              | _ => simp only [hOp] at hDef; cases hDef
            | some req =>
              simp only [hReq] at hDef ⊢
              split at hDef
              · cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
                | _ => simp only [hOp] at hDef; cases hDef
              · rename_i hOrd
                simp only [hOrd]
                cases hEx : execDeviceProtocolChain proto ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ =>
                  exact ⟨rfl, (execDeviceProtocolChain_deferred_inv proto ds.devState _ ds.mem _ qIdx req.readable req.writable hEx).2.2⟩
                | faulted _ _ _ => simp [hEx] at hDef
                | completed _ _ usedLen =>
                  simp only [hEx] at hDef
                  cases hOp : (stepMmioBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))).2 with
                  | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
                  | _ => simp only [hOp] at hDef; cases hDef

private theorem stepMmioDevicePopSplit_popped_ready {σ : Type}
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (qIdx : Nat) (aIdx aHead : BitVec 16) (dD iD : List (Nat × SplitDesc))
    (req : SplitInFlightReq)
    (hPop : (stepMmioDevicePopSplit cfg pol ds qIdx aIdx aHead dD iD).2 = .poppedSplit req) :
    isMmioQueueReadyForPop ds qIdx false = true := by
  unfold stepMmioDevicePopSplit stepMmioBridgedQueueOp at hPop
  unfold isMmioQueueReadyForPop
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQs] at hPop
    repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
  | some q =>
    simp only [hQs, Bool.false_eq_true, ↓reduceIte] at hPop ⊢
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q (.split (.popAvail aIdx aHead dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [hCan, Bool.not_false, ↓reduceIte] at hPop
      repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.split (.popAvail 0 0 [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
      | some aq =>
        cases aq with
        | packed _ => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
        | split st =>
          simp only [hCan, hAq, Bool.not_false, Bool.true_and] at hPop ⊢
          cases hNr : st.needsReset with
          | false => rfl
          | true =>
            have hHalt : stepSplitQueue pol cfg.ram st (.popAvail aIdx aHead dD iD) = (st, .haltedNeedsReset) := by
              unfold stepSplitQueue; simp [hNr]
            simp [hHalt, classifyPopBridgeOutcome] at hPop

private theorem stepMmioDevicePopPacked_popped_ready {σ : Type}
    (cfg : MmioDeviceConfig) (pol : QueuePolicy) (ds : MmioDeviceState σ)
    (qIdx : Nat) (dD iD : List (Nat × PackedDesc))
    (req : PackedInFlightReq)
    (hPop : (stepMmioDevicePopPacked cfg pol ds qIdx dD iD).2 = .poppedPacked req) :
    isMmioQueueReadyForPop ds qIdx true = true := by
  unfold stepMmioDevicePopPacked stepMmioBridgedQueueOp at hPop
  unfold isMmioQueueReadyForPop
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none =>
    simp only [hQs] at hPop
    repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
  | some q =>
    simp only [hQs, ↓reduceIte] at hPop ⊢
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q (.packed (.popAvail dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [hCan, Bool.not_false, ↓reduceIte] at hPop
      repeat (first | split at hPop | simp [classifyPopBridgeOutcome] at hPop)
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q (.packed (.popAvail [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
      | some aq =>
        cases aq with
        | split _ => simp [hCan, hAq, classifyPopBridgeOutcome] at hPop
        | packed st =>
          simp only [hCan, hAq] at hPop ⊢
          cases hNr : st.needsReset with
          | false => rfl
          | true =>
            have hHalt : stepPackedQueue pol cfg.ram st (.popAvail dD iD) = (st, .haltedNeedsReset) := by
              unfold stepPackedQueue; simp [hNr]
            simp [hHalt, classifyPopBridgeOutcome] at hPop

/-- **Universal MMIO Deferral No-Op Theorem (§2.7, §2.8, §4.2, §5)**:
    whenever any MMIO step yields `.queueStep .deferred`, the entire `MmioDeviceState`
    (`bridged`, `mem`, and `devState`) is completely unchanged. -/
@[oasis_helper] theorem T_device_mmio_step_deferred_preserves_all {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (act : MmioDeviceAction)
    (hDef : (stepMmioDevice profile proto mmioCfg pol ds act).2 = .queueStep .deferred) :
    (stepMmioDevice profile proto mmioCfg pol ds act).1 = ds := by
  cases act with
  | transport tAct memAvailIdx =>
    exfalso
    simp only [stepMmioDevice] at hDef
    rcases tAct with op | op <;> cases op
    case driver.writeReg offset width val =>
      dsimp only at hDef
      by_cases hCfgOff : mmioRegisterLayout.size ≤ offset
      · simp only [hCfgOff, ↓reduceIte] at hDef
        cases hCW : proto.onEvent (.configWrite mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
            (offset - mmioRegisterLayout.size) width val) ds.devState with
        | delegateTransport =>
          simp only [hCW, Bool.false_eq_true, ↓reduceIte] at hDef
          split at hDef <;> cases hDef
        | handled _ newBytes? =>
          simp only [hCW] at hDef
          cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
            simp only [hPh, Bool.false_eq_true, ↓reduceIte] at hDef
          · cases hG : (!profile.hasConfigSpace ||
                !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp only [hG, Bool.false_eq_true, ↓reduceIte] at hDef
            · cases newBytes? with
              | none =>
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
                  simp [hS] at hDef
              | some bs =>
                cases hS : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND <;>
                  simp only [hS, Bool.false_eq_true, ↓reduceIte] at hDef
                · cases hL : (bs.length != ds.bridged.transport.configSpace.deviceConfig.length) <;>
                    simp [hL] at hDef
                · cases hDef
            · cases hDef
          · cases hDef
        | rejectReadOnly | rejectNotAllowed =>
          simp only [hCW] at hDef
          cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
            simp only [hPh, Bool.false_eq_true, ↓reduceIte] at hDef
          · cases hG : (!profile.hasConfigSpace ||
                !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
              simp [hG] at hDef
          · cases hDef
      · simp only [hCfgOff, Bool.false_eq_true, ↓reduceIte] at hDef
        split at hDef <;> cases hDef
    case device.updateConfig offset newBytes =>
      dsimp only at hDef; split at hDef <;> cases hDef
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hDef; cases hDef
  | queue qAct =>
    simp only [stepMmioDevice] at hDef ⊢
    cases qAct with
    | popSplit qIdx aIdx aHead dD iD =>
      simp only [stepMmioDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · exact absurd (MmioDeviceStepResult.queueStep.inj hDef) (classifyPopBridgeOutcome_ne_deferred _)
    | completeSplit qIdx headIdx =>
      exact (stepMmioDeviceCompleteSplit_deferred_eq proto mmioCfg pol ds qIdx headIdx
        (MmioDeviceStepResult.queueStep.inj hDef)).1
    | checkSplitNotify qIdx aF uE =>
      exact absurd (MmioDeviceStepResult.queueStep.inj hDef) (classifyNotifyBridgeOutcome_ne_deferred _)
    | serveSplit qIdx aIdx aHead dD iD aF uE =>
      simp only [stepMmioDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · rename_i hNotDef
        rcases hPop : stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD with ⟨ds1, popOut⟩
        simp only [hPop] at hDef
        cases popOut with
        | poppedSplit req =>
          rcases hComp : stepMmioDeviceCompleteSplit proto mmioCfg pol ds1 qIdx req.headIdx with ⟨ds2, compOut⟩
          simp only [hComp] at hDef
          cases compOut with
          | completedSplit elem usedLen =>
            rcases hN : stepMmioDeviceCheckSplitNotify mmioCfg pol ds2 qIdx aF uE with ⟨ds3, notifOut⟩
            simp only [hN] at hDef
            cases notifOut <;> cases hDef
          | deferred =>
            have hComp2 : (stepMmioDeviceCompleteSplit proto mmioCfg pol ds1 qIdx req.headIdx).2 = .deferred := by
              rw [hComp]
            have hCanFalse := (stepMmioDeviceCompleteSplit_deferred_eq proto mmioCfg pol ds1 qIdx req.headIdx hComp2).2
            have hDs1Eq : ds1 = (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD).1 := by
              rw [hPop]
            rw [hDs1Eq] at hCanFalse
            simp only [stepMmioDevicePopSplit] at hCanFalse
            have hPop2 : (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD).2 = .poppedSplit req := by
              rw [hPop]
            have hReady := stepMmioDevicePopSplit_popped_ready mmioCfg pol ds qIdx aIdx aHead dD iD req hPop2
            exact False.elim (hNotDef (by simp [hReady, hCanFalse]))
          | _ => cases hDef
        | deferred =>
          have hPop2 : (stepMmioDevicePopSplit mmioCfg pol ds qIdx aIdx aHead dD iD).2 = .deferred := by
            rw [hPop]
          exact False.elim (classifyPopBridgeOutcome_ne_deferred _ hPop2)
        | _ => cases hDef
    | popPacked qIdx dD iD =>
      simp only [stepMmioDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · exact absurd (MmioDeviceStepResult.queueStep.inj hDef) (classifyPopBridgeOutcome_ne_deferred _)
    | completePacked qIdx bufferId =>
      exact (stepMmioDeviceCompletePacked_deferred_eq proto mmioCfg pol ds qIdx bufferId
        (MmioDeviceStepResult.queueStep.inj hDef)).1
    | checkPackedNotify qIdx m eO =>
      exact absurd (MmioDeviceStepResult.queueStep.inj hDef) (classifyNotifyBridgeOutcome_ne_deferred _)
    | servePacked qIdx dD iD m eO =>
      simp only [stepMmioDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · rename_i hNotDef
        rcases hPop : stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD with ⟨ds1, popOut⟩
        simp only [hPop] at hDef
        cases popOut with
        | poppedPacked req =>
          rcases hComp : stepMmioDeviceCompletePacked proto mmioCfg pol ds1 qIdx req.bufferId with ⟨ds2, compOut⟩
          simp only [hComp] at hDef
          cases compOut with
          | completedPacked bid written usedIdx =>
            rcases hN : stepMmioDeviceCheckPackedNotify mmioCfg pol ds2 qIdx m eO with ⟨ds3, notifOut⟩
            simp only [hN] at hDef
            cases notifOut <;> cases hDef
          | deferred =>
            have hComp2 : (stepMmioDeviceCompletePacked proto mmioCfg pol ds1 qIdx req.bufferId).2 = .deferred := by
              rw [hComp]
            have hCanFalse := (stepMmioDeviceCompletePacked_deferred_eq proto mmioCfg pol ds1 qIdx req.bufferId hComp2).2
            have hDs1Eq : ds1 = (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD).1 := by
              rw [hPop]
            rw [hDs1Eq] at hCanFalse
            simp only [stepMmioDevicePopPacked] at hCanFalse
            have hPop2 : (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD).2 = .poppedPacked req := by
              rw [hPop]
            have hReady := stepMmioDevicePopPacked_popped_ready mmioCfg pol ds qIdx dD iD req hPop2
            exact False.elim (hNotDef (by simp [hReady, hCanFalse]))
          | _ => cases hDef
        | deferred =>
          have hPop2 : (stepMmioDevicePopPacked mmioCfg pol ds qIdx dD iD).2 = .deferred := by
            rw [hPop]
          exact False.elim (classifyPopBridgeOutcome_ne_deferred _ hPop2)
        | _ => cases hDef

/-- **Universal MMIO Split Completion Contract Refinement (§2.7.8, §4.2, §5)**. -/
@[oasis_helper] theorem T_device_mmio_completeSplit_allowed {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat) (headIdx : BitVec 16)
    (hInv : DeviceMmioInv C cfg mmioCfg ds)
    {elem : UsedElem} {usedLen : Nat}
    (hComp : (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.queue (.completeSplit qIdx headIdx))).2 =
      .queueStep (.completedSplit elem usedLen)) :
    let (ds', _) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.queue (.completeSplit qIdx headIdx))
    ∃ req : SplitInFlightReq,
      lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx = some req ∧
      C.Allowed cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩
        (.completed ds'.devState ds'.mem usedLen) ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hInv.1).2.1
  have hCInv := hInv.2.2.1
  simp only [stepMmioDevice, stepMmioDeviceQueue] at hComp ⊢
  have hC : (stepMmioDeviceCompleteSplit (d.protocol cfg) mmioCfg pol ds qIdx headIdx).2 =
      .completedSplit elem usedLen := MmioDeviceStepResult.queueStep.inj hComp
  unfold stepMmioDeviceCompleteSplit at hC ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hQ] at hC; cases hC
  | some q =>
    simp only [hQ] at hC ⊢
    split at hC
    · cases hC
    · rename_i hCan; simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hC
      | some aq =>
        simp only [hAq] at hC ⊢
        cases aq with
        | packed _ => simp at hC
        | split st =>
          dsimp only at hC ⊢
          split at hC
          · cases hC
          · rename_i hNr; simp only [hNr]
            cases hReq : lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx with
            | none =>
              simp only [hReq] at hC
              cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ => simp only [hOp] at hC; cases sp <;> cases hC
              | _ => simp only [hOp] at hC; cases hC
            | some req =>
              simp only [hReq] at hC ⊢
              split at hC
              · cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ => simp only [hOp] at hC; cases sp <;> cases hC
                | _ => simp only [hOp] at hC; cases hC
              · rename_i hOrd; simp only [hOrd]
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => simp [hEx] at hC
                | faulted _ _ _ => simp [hEx] at hC
                | completed devState' mem' uLen =>
                  simp only [hEx] at hC ⊢
                  cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.split (.completeUsed headIdx uLen))).2 with
                  | splitStep sp _ _ _ =>
                    cases sp with
                    | completed e' _ =>
                      simp only [hOp] at hC ⊢
                      cases hC
                      refine ⟨req, rfl, ?_, ?_⟩
                      · have hA := hCert.refines cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩ hCfg hCInv
                        simpa [ChainRequest.run, hEx] using hA
                      · exact (execDeviceProtocolChain_writes_confined (d.protocol cfg)
                          ds.devState devState' ds.mem mem' qIdx req.readable req.writable usedLen hEx).1
                    | _ => simp [hOp] at hC
                  | _ => simp [hOp] at hC

/-- **Universal MMIO Packed Completion Contract Refinement (§2.8.4, §4.2, §5)**. -/
@[oasis_helper] theorem T_device_mmio_completePacked_allowed {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat) (bufferId : Nat)
    (hInv : DeviceMmioInv C cfg mmioCfg ds)
    {bid usedLen : Nat} {usedIdx : PackedIndex}
    (hComp : (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.queue (.completePacked qIdx bufferId))).2 =
      .queueStep (.completedPacked bid usedLen usedIdx)) :
    let (ds', _) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.queue (.completePacked qIdx bufferId))
    ∃ req : PackedInFlightReq,
      lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId = some req ∧
      C.Allowed cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩
        (.completed ds'.devState ds'.mem usedLen) ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  have hCfg := (deviceSpec_mmioConfigValid_parts hCert hInv.1).2.1
  have hCInv := hInv.2.2.1
  simp only [stepMmioDevice, stepMmioDeviceQueue] at hComp ⊢
  have hC : (stepMmioDeviceCompletePacked (d.protocol cfg) mmioCfg pol ds qIdx bufferId).2 =
      .completedPacked bid usedLen usedIdx := MmioDeviceStepResult.queueStep.inj hComp
  unfold stepMmioDeviceCompletePacked at hC ⊢
  cases hQ : ds.bridged.transport.queues[qIdx]? with
  | none => simp only [hQ] at hC; cases hC
  | some q =>
    simp only [hQ] at hC ⊢
    split at hC
    · cases hC
    · rename_i hCan; simp only [hCan]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => simp [hAq] at hC
      | some aq =>
        simp only [hAq] at hC ⊢
        cases aq with
        | split _ => simp at hC
        | packed st =>
          dsimp only at hC ⊢
          split at hC
          · cases hC
          · rename_i hNr; simp only [hNr]
            cases hReq : lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId with
            | none =>
              simp only [hReq] at hC
              cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ => simp only [hOp] at hC; cases pk <;> cases hC
              | _ => simp only [hOp] at hC; cases hC
            | some req =>
              simp only [hReq] at hC ⊢
              split at hC
              · cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ => simp only [hOp] at hC; cases pk <;> cases hC
                | _ => simp only [hOp] at hC; cases hC
              · rename_i hOrd; simp only [hOrd]
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => simp [hEx] at hC
                | faulted _ _ _ => simp [hEx] at hC
                | completed devState' mem' uLen =>
                  simp only [hEx] at hC ⊢
                  cases hOp : (stepMmioBridgedQueueOp mmioCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId uLen))).2 with
                  | packedStep pk _ _ _ =>
                    cases pk with
                    | completed b' w' u' =>
                      simp only [hOp] at hC ⊢
                      cases hC
                      have hW : usedLen = uLen := by
                        have hCanU : canStepBridgedQueue ds.bridged.transport.status q
                            (.packed (.completeUsed bufferId uLen)) ds.bridged.transport.suspendTransition = true := by
                          have hCanT : canStepBridgedQueue ds.bridged.transport.status q
                              (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition = true := by
                            cases hC0 : canStepBridgedQueue ds.bridged.transport.status q
                                (.packed (.completeUsed bufferId 0)) ds.bridged.transport.suspendTransition <;> simp_all
                          simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCanT
                        unfold stepMmioBridgedQueueOp at hOp
                        simp only [hQ, hCanU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAq] at hOp
                        unfold stepPackedQueue at hOp
                        simp only [hNr] at hOp
                        cases hF : st.inFlight.find? (fun r => r.bufferId == bufferId) with
                        | none => simp [hF] at hOp
                        | some r =>
                          simp only [hF] at hOp
                          split at hOp
                          · cases hOp
                          · split at hOp
                            · cases hOp
                            · split at hOp
                              · cases hOp
                              · cases hOp; rfl
                      subst hW
                      refine ⟨req, rfl, ?_, ?_⟩
                      · have hA := hCert.refines cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩ hCfg hCInv
                        simpa [ChainRequest.run, hEx] using hA
                      · exact (execDeviceProtocolChain_writes_confined (d.protocol cfg)
                          ds.devState devState' ds.mem mem' qIdx req.readable req.writable usedLen hEx).1
                    | _ => simp [hOp] at hC
                  | _ => simp [hOp] at hC

/-- **Universal MMIO Full Reset Soundness (§2.4, §2.5, §4.2.2.1)**:
    writing `0` to MMIO `Status` wipes all active queues, restores `initConfigBytes` of
    exact length `mmioCfg.configSpaceSize`, invokes `.reset`, preserves `C.Inv`, and preserves `mem`. -/
@[oasis_helper] theorem T_device_mmio_reset_sound {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat)
    (hInv : DeviceMmioInv C cfg mmioCfg ds) :
    let (ds', _) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.transport (.driver (.writeReg (mmioOffset .status) 4 0)))
    ds'.bridged.transport.status = 0 ∧
    ds'.bridged.activeQueues = [] ∧
    activeQueueInFlightCount ds'.bridged.activeQueues qIdx = 0 ∧
    ds'.bridged.transport.configSpace.deviceConfig = (d.protocol cfg).initConfigBytes mmioCfg.configSpaceSize ∧
    ds'.bridged.transport.configSpace.deviceConfig.length = mmioCfg.configSpaceSize ∧
    ds'.devState = (d.protocol cfg).onEvent .reset ds.devState ∧
    C.Inv cfg ds'.devState ∧
    ds'.mem = ds.mem := by
  rcases deviceSpec_mmioConfigValid_parts hCert hInv.1 with ⟨hProf, hCfg, _⟩
  have hProfProp := (DeviceProfile.mmioConfigValid_iff d.profile mmioCfg).mp hProf
  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
    intro hEq
    apply hProfProp.valid_device_id
    rw [← hProfProp.device_id_match, hEq]
    rfl
  have hBase := T_mmioDevice_reset_wipes_queues_and_resets_dev d.profile (d.protocol cfg) mmioCfg pol ds qIdx hDevNe
  have hBytes : (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.transport (.driver (.writeReg (mmioOffset .status) 4 0)))).1.bridged.transport.configSpace.deviceConfig =
      (d.protocol cfg).initConfigBytes mmioCfg.configSpaceSize := by
    have hT := (T_mmio_reset_complete mmioCfg ds.bridged.transport hDevNe).1
    have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
    have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
    unfold stepMmioDevice stepMmioBridged
    simp only [hNotCfg, hT, hNe, Nat.zero_mod, beq_self_eq_true,
      Bool.and_self, Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    split
    · rename_i hEq; exact (beq_iff_eq.mp hEq).symm
    · rfl
  have hLen := hCert.initConfigBytes_length cfg mmioCfg.configSpaceSize hCfg
    hProfProp.config_min_size hProfProp.no_extra_config
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBytes, (congrArg List.length hBytes).trans hLen,
    hBase.2.2.2.1, by rw [hBase.2.2.2.1]; exact (hCert.reset_sound cfg ds.devState hCfg hInv.2.2.1).1,
    hBase.2.2.2.2⟩

/-- **Universal MMIO Per-Queue Reset Isolation (§2.6.1, §4.2.2.1)**. -/
@[oasis_helper] theorem T_device_mmio_ring_reset_isolates_siblings {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (_hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let (ds', _) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.transport (.device (.completeQueueReset qIdx)))
    lookupActiveQueue ds'.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount ds'.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue ds'.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    ds'.devState = (d.protocol cfg).onEvent (.queueReset qIdx) ds.devState ∧
    ds'.mem = ds.mem :=
  T_mmioDevice_ring_reset_wipes_inflight_and_isolates_siblings d.profile (d.protocol cfg) mmioCfg pol ds qIdx hCanRst hq hRst

/-- **Universal MMIO Pre-`DRIVER_OK` / Non-Live Queue Gating (§2.1, §3.1.1, §4.2)**. -/
@[oasis_helper] theorem T_device_mmio_pre_driver_ok_blocked {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (_hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNotDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let (ds', outcome) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds (.queue qAct)
    ds'.bridged = ds.bridged ∧ ds'.mem = ds.mem ∧ ds'.devState = ds.devState ∧
    outcome = .queueStep .rejected :=
  T_mmioDevice_pre_driver_ok_blocked_and_mem_unchanged d.profile (d.protocol cfg) mmioCfg pol ds qAct hNotLive hNotDrain

/-- **Universal MMIO Suspended Config-Write Rejection (§3.4.1, §4.2)**:
    while `VIRTIO_STATUS_SUSPEND` is set, EVERY driver write to MMIO device-specific configuration
    space (`offset ≥ mmioRegisterLayout.size`) is rejected and leaves `ds` completely unchanged. -/
@[oasis_helper] theorem T_device_mmio_config_write_suspended_rejected {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState σ) (offset width val : Nat)
    (hCfgOff : mmioRegisterLayout.size ≤ offset)
    (hSusp : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true) :
    let (ds', outcome) := stepMmioDevice profile proto mmioCfg pol ds
      (.transport (.driver (.writeReg offset width val)))
    ds' = ds ∧
    ∃ err, outcome = .transportStep (.rejected err ds.bridged.transport) none := by
  have hCant : canWriteConfigSpace ds.bridged.transport.status = false := by
    unfold canWriteConfigSpace; simp [hSusp]
  dsimp only
  unfold stepMmioDevice
  simp only [hCfgOff, ↓reduceIte]
  cases hCW : proto.onEvent (.configWrite mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures
      ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig
      (offset - mmioRegisterLayout.size) width val) ds.devState with
  | delegateTransport =>
    have hNotStatus : (offset == mmioOffset .status) = false := by
      apply beq_false_of_ne; simp only [mmioRegisterABI] at *; omega
    cases hPh : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
      simp [hNotStatus, stepMmioBridged, stepMmio, stepMmioWrite, hCfgOff, hCant, hPh]
  | handled _ newBytes? =>
    cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases (!profile.hasConfigSpace ||
          !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · cases newBytes? <;> simp [hSusp]
      · simp
    · simp
  | rejectReadOnly =>
    cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases (!profile.hasConfigSpace ||
          !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
        simp
    · simp
  | rejectNotAllowed =>
    cases (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases (!profile.hasConfigSpace ||
          !ds.bridged.transport.configSpace.accessValid (offset - mmioRegisterLayout.size) width) <;>
        simp
    · simp

/-- **Universal MMIO `FEATURES_OK` Lock & Least-Privilege Queue Narrowing (§2.2, §3.1.1, §4.2, §5)**. -/
@[oasis_helper] theorem T_device_mmio_features_ok_locks_and_narrows {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) (pol : QueuePolicy)
    (ds : MmioDeviceState St)
    (hInv : DeviceMmioInv C cfg mmioCfg ds)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hUnl : ds.bridged.transport.featuresLocked = false)
    (hPO : d.profile.offeredFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps false = true)
    (hPA : d.profile.acceptedFeaturesValid .mmio mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures mmioCfg.featureDeps false = true)
    (hTO : deviceOfferedFeaturesValid .mmio mmioCfg.offeredFeatures mmioCfg.featureDeps = true)
    (hTA : driverAcceptedFeaturesValid .mmio mmioCfg.offeredFeatures ds.bridged.transport.driverFeatures mmioCfg.featureDeps = true) :
    let (ds', _) := stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))
    ds'.bridged.transport.featuresLocked = true ∧
    ds'.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
    ds'.devState = (d.protocol cfg).onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState ∧
    C.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures ds'.devState ∧
    ds'.bridged.transport.queues =
      applyQueueFeatureMask ((d.protocol cfg).queueAllowedAfterFeatures ds.bridged.transport.driverFeatures)
        ds.bridged.transport.queues ∧
    ds'.mem = ds.mem := by
  rcases deviceSpec_mmioConfigValid_parts hCert hInv.1 with ⟨hProf, hCfg, _⟩
  have hProfProp := (DeviceProfile.mmioConfigValid_iff d.profile mmioCfg).mp hProf
  have hDevNe : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER := by
    intro hEq
    apply hProfProp.valid_device_id
    rw [← hProfProp.device_id_match, hEq]
    rfl
  have hBase := (T_mmioDevice_features_ok_onFeaturesLocked d.profile (d.protocol cfg) mmioCfg pol ds hDevNe hSt).1
    hPO hPA hTO hTA
  have hLockValid := DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid hPA
  have hFL := (hCert.lock_sound cfg .mmio ds.bridged.transport.driverFeatures ds.devState hCfg hInv.2.2.1 hLockValid).2
  have hMod : STATUS_INIT_FEATURES_OK.toNat % U32_MOD = STATUS_INIT_FEATURES_OK.toNat := by decide
  have hBv : (BitVec.ofNat 32 STATUS_INIT_FEATURES_OK.toNat).toNat = STATUS_INIT_FEATURES_OK.toNat := by decide
  have hPres := stepMmioBridged_featuresOk_preserves_queues mmioCfg pol ds.bridged none hSt hMod
  have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDevNe
  have hPhNe : (mmioCfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hDevNe
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hNotCfg : ¬ (mmioRegisterLayout.size ≤ mmioOffset .status) := by decide
  have hNotCfg112 : ¬ (mmioRegisterLayout.size ≤ 112) := by decide
  have hNotQ : isMmioQueueConfigOffset (mmioOffset .status) = false := by decide
  have hNotReady : (mmioOffset .status == mmioOffset .queueReady) = false := by decide
  have hNotNotif : (mmioOffset .status == mmioOffset .queueNotify) = false := by decide
  have hFokBit : statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_FEATURES_OK = true := by decide
  have hStep : stepMmio mmioCfg ds.bridged.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) =
      .ok { ds.bridged.transport with
        status := STATUS_INIT_FEATURES_OK
        featuresLocked := true
        activated := ds.bridged.transport.activated || statusHasBit STATUS_INIT_FEATURES_OK VIRTIO_STATUS_DRIVER_OK
        suspendTransition := .none } := by
    unfold stepMmio stepMmioWrite
    simp only [hPhF, Bool.false_eq_true, ↓reduceIte, mmioRegisterABI, hBv, hSt, hTO, hTA, Bool.and_self]
    rw [hAdv]
    simp [hFokBit]
  have hBrOk : ∃ t', (stepMmioBridged mmioCfg pol ds.bridged
      (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) none).2.1 = .ok t' ∧
      (stepMmioBridged mmioCfg pol ds.bridged
        (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)) none).1.transport.driverFeatures =
        ds.bridged.transport.driverFeatures := by
    unfold stepMmioBridged
    rw [hStep]
    simp [hMod, hNe0, hNotReady, hNotNotif, hNotQ]
  have hQueues : (stepMmioDevice d.profile (d.protocol cfg) mmioCfg pol ds
      (.transport (.driver (.writeReg (mmioOffset .status) 4 STATUS_INIT_FEATURES_OK.toNat)))).1.bridged.transport.queues =
      applyQueueFeatureMask ((d.protocol cfg).queueAllowedAfterFeatures ds.bridged.transport.driverFeatures)
        ds.bridged.transport.queues := by
    rcases hBrOk with ⟨t', hOk, hDF⟩
    unfold stepMmioDevice
    simp only [hNotCfg, hPhNe, hSt, hUnl, hMod, hPO, hPA, hNe0, beq_self_eq_true,
      Bool.and_self, Bool.not_true, Bool.not_false, Bool.false_eq_true,
      Bool.and_false, ↓reduceIte, hOk, hDF, hPres.1]
    split
    · rename_i hEq; dsimp only; rw [hPres.1]; exact (beq_iff_eq.mp hEq).symm
    · rfl
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, by rw [hBase.2.2.1]; exact hFL, hQueues, hBase.2.2.2⟩

end LeanVirtio.Device
