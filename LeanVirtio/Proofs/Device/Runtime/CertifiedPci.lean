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
# Universal `DeviceCertified` PCI Execution & Admin Queue Admission Proofs (§2.2, §2.4, §2.5, §3.1.1, §3.4, §4.1, §5)
-/

module

public import LeanVirtio.Proofs.Device.Runtime.Pci
import LeanVirtio.Proofs.Lifecycle
import LeanVirtio.Proofs.Transport.Pci.Inv
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-- Full certified PCI runtime invariant combining static config validity, transport-bridged
    invariant (`PciDeviceInv`), declarative device invariant (`C.Inv`), profile-constrained
    protocol reachability (`ProtocolReachable`), and post-`FEATURES_OK` `C.FeaturesLockedInv`. -/
@[expose] def DevicePciInv {Cfg St : Type} {d : DeviceSpec Cfg St}
    (C : DeviceContract d) (cfg : Cfg) (pciCfg : PciDeviceConfig)
    (ds : PciDeviceState St) : Prop :=
  d.pciConfigValid cfg pciCfg = true ∧
  PciDeviceInv d.profile pciCfg ds ∧
  C.Inv cfg ds.devState ∧
  ProtocolReachable d C cfg ds.devState ∧
  (ds.bridged.transport.featuresLocked = true →
    C.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures ds.devState)

private theorem deviceSpec_pciConfigValid_parts {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig}
    (hValid : d.pciConfigValid cfg pciCfg = true) :
    d.profile.pciConfigValid pciCfg = true ∧
    C.ConfigValid cfg ∧
    C.TransportConfigCompat cfg pciCfg.offeredFeatures pciCfg.queueMaxSizes pciCfg.configSpaceSize := by
  unfold DeviceSpec.pciConfigValid at hValid
  simp only [Bool.and_eq_true] at hValid
  exact ⟨hValid.1.2, (hCert.configValid_iff cfg).mp hValid.1.1,
    (hCert.transportConfigCompat_iff cfg _ _ _).mp hValid.2⟩

@[oasis_helper] theorem initPciDeviceState_certified_inv {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (mem : ByteMem := fun _ => 0)
    (hValid : d.pciConfigValid cfg pciCfg = true) :
    DevicePciInv C cfg pciCfg (initPciDeviceState (d.protocol cfg) pciCfg mem) := by
  rcases deviceSpec_pciConfigValid_parts hCert hValid with ⟨hProf, hCfg, _⟩
  refine ⟨hValid, initPciDeviceState_inv d.profile (d.protocol cfg) pciCfg mem hProf,
    hCert.init_inv cfg hCfg, ProtocolReachable.init, ?_⟩
  intro hLocked
  unfold initPciDeviceState at hLocked
  dsimp only at hLocked
  split at hLocked <;> simp [initPciBridgedState, initPciState] at hLocked

private theorem stepPciDeviceCompleteSplit_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : DevicePciInv C cfg pciCfg ds)
    (qIdx : Nat) (headIdx : BitVec 16) :
    DevicePciInv C cfg pciCfg (stepPciDeviceCompleteSplit (d.protocol cfg) pciCfg pol ds qIdx headIdx).1 := by
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hValid).2.1
  have hDevInv' := stepPciDeviceCompleteSplit_preserves_inv d.profile (d.protocol cfg) pciCfg pol hDevInv qIdx headIdx
  have hKeep : DevicePciInv C cfg pciCfg ds := ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hSameDev : ∀ b',
      PciDeviceInv d.profile pciCfg { ds with bridged := b' } →
      b'.transport.featuresLocked = ds.bridged.transport.featuresLocked →
      b'.transport.driverFeatures = ds.bridged.transport.driverFeatures →
      DevicePciInv C cfg pciCfg { ds with bridged := b' } := by
    intro b' hDI hFL hDF
    exact ⟨hValid, hDI, hCInv, hReach, fun hL => by rw [hDF]; exact hFLInv (by simpa [hFL] using hL)⟩
  unfold stepPciDeviceCompleteSplit at hDevInv' ⊢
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
              have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
              cases hOut : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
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
                have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))
                cases hOut : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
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
                  have hEq := latchPciDeviceFault_features_unchanged pciCfg ds.bridged qIdx
                  have hOut : r.run (d.protocol cfg) ds.devState = .faulted devState' mem' reason := hEx
                  rw [hOut] at hPres hReachStep
                  exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                    fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                | completed devState' mem' usedLen =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))
                  have hOut : r.run (d.protocol cfg) ds.devState = .completed devState' mem' usedLen := hEx
                  rw [hOut] at hPres hReachStep
                  cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))).2 with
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

private theorem stepPciDeviceCompletePacked_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : DevicePciInv C cfg pciCfg ds)
    (qIdx : Nat) (bufferId : Nat) :
    DevicePciInv C cfg pciCfg (stepPciDeviceCompletePacked (d.protocol cfg) pciCfg pol ds qIdx bufferId).1 := by
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hValid).2.1
  have hDevInv' := stepPciDeviceCompletePacked_preserves_inv d.profile (d.protocol cfg) pciCfg pol hDevInv qIdx bufferId
  have hKeep : DevicePciInv C cfg pciCfg ds := ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hSameDev : ∀ b',
      PciDeviceInv d.profile pciCfg { ds with bridged := b' } →
      b'.transport.featuresLocked = ds.bridged.transport.featuresLocked →
      b'.transport.driverFeatures = ds.bridged.transport.driverFeatures →
      DevicePciInv C cfg pciCfg { ds with bridged := b' } := by
    intro b' hDI hFL hDF
    exact ⟨hValid, hDI, hCInv, hReach, fun hL => by rw [hDF]; exact hFLInv (by simpa [hFL] using hL)⟩
  unfold stepPciDeviceCompletePacked at hDevInv' ⊢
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
              have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
              cases hOut : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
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
                have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))
                cases hOut : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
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
                  have hEq := latchPciDeviceFault_features_unchanged pciCfg ds.bridged qIdx
                  have hOut : r.run (d.protocol cfg) ds.devState = .faulted devState' mem' reason := hEx
                  rw [hOut] at hPres hReachStep
                  exact ⟨hValid, hDevInv', hPres.1, hReachStep,
                    fun hL => by rw [hEq.2]; exact hPres.2 _ (hFLInv (by simpa [hEq.1] using hL))⟩
                | completed devState' mem' usedLen =>
                  simp only [hEx] at hDevInv' ⊢
                  have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))
                  have hOut : r.run (d.protocol cfg) ds.devState = .completed devState' mem' usedLen := hEx
                  rw [hOut] at hPres hReachStep
                  cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))).2 with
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

private theorem stepPciDeviceQueue_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : DevicePciInv C cfg pciCfg ds)
    (qAct : DeviceQueueAction) :
    DevicePciInv C cfg pciCfg (stepPciDeviceQueue (d.protocol cfg) pciCfg pol ds qAct).1 := by
  have hPopS : ∀ {s : PciDeviceState St}, DevicePciInv C cfg pciCfg s →
      ∀ qIdx aIdx aHead dD iD,
      DevicePciInv C cfg pciCfg (stepPciDevicePopSplit pciCfg pol s qIdx aIdx aHead dD iD).1 := by
    intro s hs qIdx aIdx aHead dD iD
    unfold stepPciDevicePopSplit
    cases hQs : s.bridged.transport.queues[qIdx]? with
    | none => exact hs
    | some _ =>
      have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))
      have hDI := stepPciDevicePopSplit_preserves_inv d.profile pciCfg pol hs.2.1 qIdx aIdx aHead dD iD
      have hDI' : PciDeviceInv d.profile pciCfg
          { s with bridged := (stepPciBridgedQueueOp pciCfg pol s.bridged qIdx (.split (.popAvail aIdx aHead dD iD))).1 } := by
        simpa [stepPciDevicePopSplit, hQs] using hDI
      exact ⟨hs.1, hDI', hs.2.2.1, hs.2.2.2.1, fun hL => by
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hNotS : ∀ {s : PciDeviceState St}, DevicePciInv C cfg pciCfg s →
      ∀ qIdx aF uE,
      DevicePciInv C cfg pciCfg (stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aF uE).1 := by
    intro s hs qIdx aF uE
    have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.split (.checkUsedNotify aF uE))
    exact ⟨hs.1, stepPciDeviceCheckSplitNotify_preserves_inv d.profile pciCfg pol hs.2.1 qIdx aF uE,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepPciDeviceCheckSplitNotify] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hPopP : ∀ {s : PciDeviceState St}, DevicePciInv C cfg pciCfg s →
      ∀ qIdx dD iD,
      DevicePciInv C cfg pciCfg (stepPciDevicePopPacked pciCfg pol s qIdx dD iD).1 := by
    intro s hs qIdx dD iD
    unfold stepPciDevicePopPacked
    cases hQs : s.bridged.transport.queues[qIdx]? with
    | none => exact hs
    | some _ =>
      have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.popAvail dD iD))
      have hDI := stepPciDevicePopPacked_preserves_inv d.profile pciCfg pol hs.2.1 qIdx dD iD
      have hDI' : PciDeviceInv d.profile pciCfg
          { s with bridged := (stepPciBridgedQueueOp pciCfg pol s.bridged qIdx (.packed (.popAvail dD iD))).1 } := by
        simpa [stepPciDevicePopPacked, hQs] using hDI
      exact ⟨hs.1, hDI', hs.2.2.1, hs.2.2.2.1, fun hL => by
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  have hNotP : ∀ {s : PciDeviceState St}, DevicePciInv C cfg pciCfg s →
      ∀ qIdx m eO,
      DevicePciInv C cfg pciCfg (stepPciDeviceCheckPackedNotify pciCfg pol s qIdx m eO).1 := by
    intro s hs qIdx m eO
    have hEq := stepPciBridgedQueueOp_features_unchanged pciCfg pol s.bridged qIdx (.packed (.checkUsedNotify m eO))
    exact ⟨hs.1, stepPciDeviceCheckPackedNotify_preserves_inv d.profile pciCfg pol hs.2.1 qIdx m eO,
      hs.2.2.1, hs.2.2.2.1, fun hL => by
        simp only [stepPciDeviceCheckPackedNotify] at hL ⊢
        rw [hEq.2]; exact hs.2.2.2.2 (by simpa [hEq.1] using hL)⟩
  cases qAct with
  | popSplit qIdx aIdx aHead dD iD =>
    simp only [stepPciDeviceQueue]; split
    · exact hInv
    · exact hPopS hInv qIdx aIdx aHead dD iD
  | completeSplit qIdx headIdx =>
    exact stepPciDeviceCompleteSplit_preserves_certified_inv hCert pol hInv qIdx headIdx
  | checkSplitNotify qIdx aF uE =>
    exact hNotS hInv qIdx aF uE
  | serveSplit qIdx aIdx aHead dD iD aF uE =>
    simp only [stepPciDeviceQueue]; split
    · exact hInv
    · have h1 := hPopS hInv qIdx aIdx aHead dD iD
      exact serveSplit_step_prop
        (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD)
        (fun req => stepPciDeviceCompleteSplit (d.protocol cfg) pciCfg pol
          (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).1 qIdx req.headIdx)
        (fun s => stepPciDeviceCheckSplitNotify pciCfg pol s qIdx aF uE)
        h1
        (fun req _ => stepPciDeviceCompleteSplit_preserves_certified_inv hCert pol h1 qIdx req.headIdx)
        (fun req _ _ _ _ => hNotS (stepPciDeviceCompleteSplit_preserves_certified_inv hCert pol h1 qIdx req.headIdx) qIdx aF uE)
  | popPacked qIdx dD iD =>
    simp only [stepPciDeviceQueue]; split
    · exact hInv
    · exact hPopP hInv qIdx dD iD
  | completePacked qIdx bufferId =>
    exact stepPciDeviceCompletePacked_preserves_certified_inv hCert pol hInv qIdx bufferId
  | checkPackedNotify qIdx m eO =>
    exact hNotP hInv qIdx m eO
  | servePacked qIdx dD iD m eO =>
    simp only [stepPciDeviceQueue]; split
    · exact hInv
    · have h1 := hPopP hInv qIdx dD iD
      exact servePacked_step_prop
        (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD)
        (fun req => stepPciDeviceCompletePacked (d.protocol cfg) pciCfg pol
          (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).1 qIdx req.bufferId)
        (fun s => stepPciDeviceCheckPackedNotify pciCfg pol s qIdx m eO)
        h1
        (fun req _ => stepPciDeviceCompletePacked_preserves_certified_inv hCert pol h1 qIdx req.bufferId)
        (fun req _ _ _ _ _ => hNotP (stepPciDeviceCompletePacked_preserves_certified_inv hCert pol h1 qIdx req.bufferId) qIdx m eO)

private theorem stepPciBridged_featuresOk_non_ok_unchanged
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (memAvailIdx : Option (BitVec 16))
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    (hNotOk : ∀ t', (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).2.1 ≠ .ok t') :
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.featuresLocked =
      bs.transport.featuresLocked ∧
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.driverFeatures =
      bs.transport.driverFeatures := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  unfold stepPciBridged stepPci stepPciWriteCommon at hNotOk ⊢
  simp only [pciCommonRegisterABI, hSt] at hNotOk ⊢
  cases hB : (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap) with
  | false =>
    simp [hRej]
  | true =>
    simp only [hB, hAdv, hNe0, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at hNotOk
    exact False.elim (hNotOk _ rfl)

private theorem stepPciBridged_featuresOk_ok_df
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (bs : PciBridgedState) (memAvailIdx : Option (BitVec 16))
    (hSt : bs.transport.status = STATUS_INIT_DRIVER)
    {t' : PciState}
    (hOk : (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).2.1 = .ok t') :
    (stepPciBridged cfg pol bs (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.driverFeatures =
      bs.transport.driverFeatures := by
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hRej : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false b2 =
      .featuresOkRejected STATUS_INIT_DRIVER := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  unfold stepPciBridged stepPci stepPciWriteCommon at hOk ⊢
  simp only [pciCommonAccess, pciCommonRegisterABI, hSt] at hOk ⊢
  cases hB : (deviceOfferedFeaturesValid .pci cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
      driverAcceptedFeaturesValid .pci cfg.offeredFeatures bs.transport.driverFeatures cfg.featureDeps cfg.sriovCap) with
  | false => simp [hB, hRej] at hOk
  | true => simp [hAdv, hNe0]

@[oasis_helper] theorem stepPciDevice_preserves_certified_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    {cfg : Cfg} {pciCfg : PciDeviceConfig} (pol : QueuePolicy)
    {ds : PciDeviceState St} (hInv : DevicePciInv C cfg pciCfg ds)
    (act : PciDeviceAction) :
    DevicePciInv C cfg pciCfg (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds act).1 := by
  have hDevInv' := stepPciDevice_preserves_inv d.profile (d.protocol cfg) pciCfg pol hInv.2.1 act
  rcases hInv with ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hValid).2.1
  have hTInv := hDevInv.2.1.1
  cases act with
  | queue qAct =>
    exact stepPciDeviceQueue_preserves_certified_inv hCert pol ⟨hValid, hDevInv, hCInv, hReach, hFLInv⟩ qAct
  | transport tAct memAvailIdx =>
    refine ⟨hValid, hDevInv', ?_, ?_, ?_⟩
    all_goals
      unfold stepPciDevice
      rcases tAct with op | op <;> cases op
      case driver.writeDeviceConfig offset width val =>
        dsimp only
        cases hCW : (d.protocol cfg).onEvent (.configWrite pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
            ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
        | delegateTransport =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          cases (stepPciBridged pciCfg pol ds.bridged (.driver (.writeDeviceConfig offset width val)) memAvailIdx).2.1 <;>
          first
          | exact hCInv
          | exact hReach
          | exact stepPciBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              pciCfg pol ds.bridged (.driver (.writeDeviceConfig offset width val)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
        | handled dev' newBytes? =>
          dsimp only
          cases hG : (!d.profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) with
          | true =>
            simp only [↓reduceIte]
            first | exact hCInv | exact hReach | exact hFLInv
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hHas : d.profile.hasConfigSpace = true := by
              cases hH : d.profile.hasConfigSpace <;> simp [hH] at hG ⊢
            have hAcc : ds.bridged.transport.configSpace.accessValid offset width = true := by
              cases hA : ds.bridged.transport.configSpace.accessValid offset width <;> simp [hA] at hG ⊢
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
          cases (!d.profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;>
            first | exact hCInv | exact hReach | exact hFLInv
        | rejectNotAllowed =>
          dsimp only
          cases (!d.profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
            simp only [Bool.false_eq_true, ↓reduceIte] <;>
            first | exact hCInv | exact hReach | exact hFLInv
      case device.updateConfig offset newBytes =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · first | exact hCInv | exact hReach | exact hFLInv
        · cases (stepPciBridged pciCfg pol ds.bridged (.device (.updateConfig offset newBytes)) memAvailIdx).2.1 <;>
          first
          | exact hCInv
          | exact hReach
          | exact stepPciBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              pciCfg pol ds.bridged (.device (.updateConfig offset newBytes)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
      case device.completeQueueReset qIdx =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hQR := hCert.queueReset_preserves cfg qIdx ds.devState hCfg hCInv
        cases hTOut : (stepPciBridged pciCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx).2.1
        all_goals
          first
          | exact hQR.1
          | exact hCInv
          | exact ProtocolReachable.queueReset hReach qIdx
          | exact hReach
          | exact stepPciBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ((d.protocol cfg).onEvent (.queueReset qIdx) ds.devState))
              pciCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx hTInv
              (fun hL => hQR.2 _ (hFLInv hL)) (fun _ _ _ h => by cases h)
          | exact stepPciBridged_preserves_features_locked_prop
              (fun df => C.FeaturesLockedInv cfg df ds.devState)
              pciCfg pol ds.bridged (.device (.completeQueueReset qIdx)) memAvailIdx hTInv hFLInv
              (fun _ _ _ h => by cases h)
      case driver.writeCommon offset width val =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · first | exact hCInv | exact hReach | exact hFLInv
        · rename_i hNotBlocked
          dsimp only
          cases hTOut : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx).2.1 with
          | ok tOutState =>
            dsimp only
            by_cases hRst : ((offset, width) == pciCommonAccess .deviceStatus && val == 0) = true
            · simp only [hRst, ↓reduceIte]
              have hResetEq : offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧ val = 0 := by
                simp only [Bool.and_eq_true, beq_iff_eq, pciCommonAccess, Prod.mk.injEq] at hRst; exact ⟨hRst.1.1, hRst.1.2, hRst.2⟩
              rcases hResetEq with ⟨rfl, rfl, rfl⟩
              have hStepRst := (T_pci_reset_complete pciCfg ds.bridged.transport).1
              have hBrRst : (stepPciBridged pciCfg pol ds.bridged (.driver (.writeCommonField .deviceStatus 0)) memAvailIdx).1.transport.featuresLocked = false := by
                simp [pciCommonAccess, stepPciBridged, hStepRst, resetPciState, initPciState]
              first
              | exact (hCert.reset_sound cfg ds.devState hCfg hCInv).1
              | exact ProtocolReachable.reset hReach
              | (intro hL; split at hL <;> simp [hBrRst] at hL)
            · simp only [Bool.eq_false_iff.mpr hRst, Bool.false_eq_true, ↓reduceIte]
              by_cases hFok : ((offset, width) == pciCommonAccess .deviceStatus &&
                  ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                  val == STATUS_INIT_FEATURES_OK.toNat) = true
              · simp only [hFok, ↓reduceIte]
                have hFokEq : offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧
                    ds.bridged.transport.status = STATUS_INIT_DRIVER ∧ val = STATUS_INIT_FEATURES_OK.toNat := by
                  simp only [Bool.and_eq_true, beq_iff_eq, pciCommonAccess, Prod.mk.injEq] at hFok
                  exact ⟨hFok.1.1.1, hFok.1.1.2, hFok.1.2, hFok.2⟩
                rcases hFokEq with ⟨rfl, rfl, hStDrv, rfl⟩
                have hAccValid : d.profile.acceptedFeaturesValid .pci pciCfg.offeredFeatures
                    ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true := by
                  simp only [pciCommonAccess, hStDrv, beq_self_eq_true, Bool.true_and, Bool.not_eq_true'] at hNotBlocked
                  cases hP : (d.profile.offeredFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap &&
                      d.profile.acceptedFeaturesValid .pci pciCfg.offeredFeatures
                        ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap) with
                  | false => exact False.elim (hNotBlocked hP)
                  | true =>
                    exact ((Bool.and_eq_true _ _).mp hP).2
                have hDfEq := stepPciBridged_featuresOk_ok_df pciCfg pol ds.bridged memAvailIdx hStDrv hTOut
                have hLockValid : d.profile.lockFeaturesValid .pci
                    (stepPciBridged pciCfg pol ds.bridged
                      (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) memAvailIdx).1.transport.driverFeatures = true := by
                  rw [hDfEq]
                  exact DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid hAccValid
                have hLockSound := hCert.lock_sound cfg .pci _ ds.devState hCfg hCInv hLockValid
                first
                | exact hLockSound.1
                | exact ProtocolReachable.lock hReach .pci _ hLockValid
                | (intro _
                   split
                   · split <;> exact hLockSound.2
                   · exact hLockSound.2)
              · simp only [Bool.eq_false_iff.mpr hFok, Bool.false_eq_true, ↓reduceIte]
                have hNoMask : ((offset, width) == pciCommonAccess .deviceStatus &&
                    ds.bridged.transport.status == STATUS_INIT_DRIVER &&
                    !ds.bridged.transport.featuresLocked &&
                    val == STATUS_INIT_FEATURES_OK.toNat) = false := by
                  cases h1 : ((offset, width) == pciCommonAccess .deviceStatus) <;>
                    cases h3 : (ds.bridged.transport.status == STATUS_INIT_DRIVER) <;>
                    cases h4 : (val == STATUS_INIT_FEATURES_OK.toNat) <;> simp_all
                try simp only [hNoMask, Bool.false_eq_true, ↓reduceIte]
                first
                | exact hCInv
                | exact hReach
                | exact stepPciBridged_preserves_features_locked_prop
                    (fun df => C.FeaturesLockedInv cfg df ds.devState)
                    pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx hTInv hFLInv
                    (fun o w v hAct hO hW hS hV => by
                      cases hAct; subst hO hW hV
                      exact False.elim (hFok (by simp [pciCommonAccess, hS])))
          | readOk _ _ | featuresRejected _ | rejected _ _ =>
            first
            | exact hCInv
            | exact hReach
            | (by_cases hFok : offset = pciCommonOffset .deviceStatus ∧ width = pciAccessWidth .deviceStatus ∧
                  ds.bridged.transport.status = STATUS_INIT_DRIVER ∧ val = STATUS_INIT_FEATURES_OK.toNat
               · rcases hFok with ⟨rfl, rfl, hStDrv, rfl⟩
                 have hEq := stepPciBridged_featuresOk_non_ok_unchanged pciCfg pol ds.bridged memAvailIdx hStDrv
                   (fun t' hEq => by rw [hTOut] at hEq; cases hEq)
                 intro hL; rw [hEq.2]; exact hFLInv (by simpa [hEq.1] using hL)
               · exact stepPciBridged_preserves_features_locked_prop
                   (fun df => C.FeaturesLockedInv cfg df ds.devState)
                   pciCfg pol ds.bridged (.driver (.writeCommon offset width val)) memAvailIdx hTInv hFLInv
                   (fun o w v hAct hO hW hS hV => by
                     cases hAct; exact False.elim (hFok ⟨hO, hW, hS, hV⟩)))
      case driver.readCommon _ _ | driver.readIsr | driver.notifyQueue _ _ | driver.readDeviceConfig _ _
        | device.signalUsed _ | device.signalNeedsReset | device.completeSuspend _ | device.completeResume _ =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases (stepPciBridged pciCfg pol ds.bridged _ memAvailIdx).2.1 <;>
        first
        | exact hCInv
        | exact hReach
        | (apply stepPciBridged_preserves_features_locked_prop
            (fun df => C.FeaturesLockedInv cfg df ds.devState)
            pciCfg pol ds.bridged _ memAvailIdx hTInv hFLInv
           intro _ _ _ h; cases h)

/-- **Universal PCI Certified Trace Invariant (§4.1, §5)**:
    any finite trace starting from a certified `DevicePciInv` state preserves `DevicePciInv`
    (`PciDeviceInv`, `C.Inv`, `ProtocolReachable`, and post-`FEATURES_OK` `C.FeaturesLockedInv`). -/
@[oasis_helper] theorem T_device_pci_trace_preserves_inv {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (acts : List PciDeviceAction)
    (hInv : DevicePciInv C cfg pciCfg ds) :
    DevicePciInv C cfg pciCfg (runPciDeviceTrace d.profile (d.protocol cfg) pciCfg pol ds acts).1 := by
  unfold runPciDeviceTrace
  suffices ∀ (acc : List PciDeviceStepResult) (cur : PciDeviceState St),
      DevicePciInv C cfg pciCfg cur →
      DevicePciInv C cfg pciCfg (acts.foldl (fun (cur, acc) act =>
        let (cur', res) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol cur act
        (cur', acc ++ [res])) (cur, acc)).1 from this [] ds hInv
  induction acts with
  | nil => intro acc cur h; exact h
  | cons a rest ih =>
    intro acc cur h
    exact ih _ _ (stepPciDevice_preserves_certified_inv hCert pol h a)

/-- **Universal PCI Multi-Step Guest RAM Spatial Confinement (§2.7, §2.8, §4.1, §5)**:
    every finite trace of a certified PCI device leaves all guest physical addresses outside
    `pciCfg.ram` completely unmodified. -/
@[oasis_helper] theorem T_device_pci_trace_writes_confined_to_ram {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (acts : List PciDeviceAction)
    (hInv : DevicePciInv C cfg pciCfg ds)
    (addr : Nat) (hOut : ¬ pciCfg.ram.ContainsAddr addr) :
    (runPciDeviceTrace d.profile (d.protocol cfg) pciCfg pol ds acts).1.mem addr = ds.mem addr := by
  unfold runPciDeviceTrace
  suffices ∀ (acc : List PciDeviceStepResult) (cur : PciDeviceState St),
      DevicePciInv C cfg pciCfg cur →
      (acts.foldl (fun (cur, acc) act =>
        let (cur', res) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol cur act
        (cur', acc ++ [res])) (cur, acc)).1.mem addr = cur.mem addr from this [] ds hInv
  induction acts with
  | nil => intro acc cur _; rfl
  | cons a rest ih =>
    intro acc cur h
    have hNext := stepPciDevice_preserves_certified_inv hCert pol h a
    have hStep := T_pciDevice_step_writes_confined_to_ram d.profile (d.protocol cfg) pciCfg pol cur a h.2.1 addr hOut
    exact (ih _ _ hNext).trans hStep

private theorem stepPciDeviceCompleteSplit_deferred_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (headIdx : BitVec 16)
    (hDef : (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).2 = .deferred) :
    (stepPciDeviceCompleteSplit proto cfg pol ds qIdx headIdx).1 = ds ∧
    proto.canStart ds.devState qIdx = false := by
  unfold stepPciDeviceCompleteSplit at hDef ⊢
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
              cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
              | _ => simp only [hOp] at hDef; cases hDef
            | some req =>
              simp only [hReq] at hDef ⊢
              split at hDef
              · cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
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
                  cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.split (.completeUsed headIdx usedLen))).2 with
                  | splitStep sp _ _ _ => simp only [hOp] at hDef; cases sp <;> cases hDef
                  | _ => simp only [hOp] at hDef; cases hDef

private theorem stepPciDeviceCompletePacked_deferred_eq {σ : Type}
    (proto : DeviceProtocol σ) (cfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat) (bufferId : Nat)
    (hDef : (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).2 = .deferred) :
    (stepPciDeviceCompletePacked proto cfg pol ds qIdx bufferId).1 = ds ∧
    proto.canStart ds.devState qIdx = false := by
  unfold stepPciDeviceCompletePacked at hDef ⊢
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
              cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
              | _ => simp only [hOp] at hDef; cases hDef
            | some req =>
              simp only [hReq] at hDef ⊢
              split at hDef
              · cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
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
                  cases hOp : (stepPciBridgedQueueOp cfg pol ds.bridged qIdx (.packed (.completeUsed bufferId usedLen))).2 with
                  | packedStep pk _ _ _ => simp only [hOp] at hDef; cases pk <;> cases hDef
                  | _ => simp only [hOp] at hDef; cases hDef

private theorem stepPciDevicePopSplit_popped_ready {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (aIdx aHead : BitVec 16) (dD iD : List (Nat × SplitDesc))
    (req : SplitInFlightReq)
    (hPop : (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dD iD).2 = .poppedSplit req) :
    isPciQueueReadyForPop ds qIdx false = true := by
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none => simp [stepPciDevicePopSplit, hQs] at hPop
  | some q =>
    unfold stepPciDevicePopSplit at hPop
    simp only [hQs, stepPciBridgedQueueOp, lookupPciQueue?_of_queues cfg _ hQs] at hPop
    unfold isPciQueueReadyForPop
    simp only [hQs, Bool.false_eq_true, ↓reduceIte]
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

private theorem stepPciDevicePopPacked_popped_ready {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (dD iD : List (Nat × PackedDesc))
    (req : PackedInFlightReq)
    (hPop : (stepPciDevicePopPacked cfg pol ds qIdx dD iD).2 = .poppedPacked req) :
    isPciQueueReadyForPop ds qIdx true = true := by
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none => simp [stepPciDevicePopPacked, hQs] at hPop
  | some q =>
    unfold stepPciDevicePopPacked at hPop
    simp only [hQs, stepPciBridgedQueueOp, lookupPciQueue?_of_queues cfg _ hQs] at hPop
    unfold isPciQueueReadyForPop
    simp only [hQs, ↓reduceIte]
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

private theorem stepPciDevicePopSplit_ne_deferred {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (aIdx aHead : BitVec 16) (dD iD : List (Nat × SplitDesc)) :
    (stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dD iD).2 ≠ .deferred := by
  unfold stepPciDevicePopSplit
  cases ds.bridged.transport.queues[qIdx]? with
  | none => exact fun h => nomatch h
  | some _ => exact classifyPopBridgeOutcome_ne_deferred _

private theorem stepPciDevicePopPacked_ne_deferred {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (dD iD : List (Nat × PackedDesc)) :
    (stepPciDevicePopPacked cfg pol ds qIdx dD iD).2 ≠ .deferred := by
  unfold stepPciDevicePopPacked
  cases ds.bridged.transport.queues[qIdx]? with
  | none => exact fun h => nomatch h
  | some _ => exact classifyPopBridgeOutcome_ne_deferred _

/-- **Universal PCI Deferral No-Op Theorem (§2.7, §2.8, §4.1, §5)**:
    whenever any PCI step yields `.queueStep .deferred`, the entire `PciDeviceState`
    (`bridged`, `mem`, and `devState`) is completely unchanged (no descriptor consumed, no
    guest RAM written, no device state mutated). -/
@[oasis_helper] theorem T_device_pci_step_deferred_preserves_all {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (act : PciDeviceAction)
    (hDef : (stepPciDevice profile proto pciCfg pol ds act).2 = .queueStep .deferred) :
    (stepPciDevice profile proto pciCfg pol ds act).1 = ds := by
  cases act with
  | transport tAct memAvailIdx =>
    exfalso
    simp only [stepPciDevice] at hDef
    rcases tAct with op | op <;> cases op
    case driver.writeDeviceConfig offset width val =>
      cases hCW : proto.onEvent (.configWrite pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
          ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
      | delegateTransport =>
        simp [hCW] at hDef
      | handled _ newBytes? =>
        simp only [hCW] at hDef
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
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
      | rejectReadOnly | rejectNotAllowed =>
        simp only [hCW] at hDef
        cases hG : (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
          simp [hG] at hDef
    case device.updateConfig offset newBytes =>
      dsimp only at hDef; split at hDef <;> cases hDef
    case driver.writeCommon offset width val =>
      dsimp only at hDef
      split at hDef
      · cases hDef
      · split at hDef
        · cases hDef
        · cases hDef
    all_goals
      simp only [Bool.false_eq_true, ↓reduceIte] at hDef; cases hDef
  | queue qAct =>
    simp only [stepPciDevice] at hDef ⊢
    cases qAct with
    | popSplit qIdx aIdx aHead dD iD =>
      simp only [stepPciDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · exact absurd (PciDeviceStepResult.queueStep.inj hDef) (stepPciDevicePopSplit_ne_deferred _ _ _ _ _ _ _ _)
    | completeSplit qIdx headIdx =>
      exact (stepPciDeviceCompleteSplit_deferred_eq proto pciCfg pol ds qIdx headIdx
        (PciDeviceStepResult.queueStep.inj hDef)).1
    | checkSplitNotify qIdx aF uE =>
      exact absurd (PciDeviceStepResult.queueStep.inj hDef) (classifyNotifyBridgeOutcome_ne_deferred _)
    | serveSplit qIdx aIdx aHead dD iD aF uE =>
      simp only [stepPciDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · rename_i hNotDef
        rcases hPop : stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD with ⟨ds1, popOut⟩
        simp only [hPop] at hDef
        cases popOut with
        | poppedSplit req =>
          rcases hComp : stepPciDeviceCompleteSplit proto pciCfg pol ds1 qIdx req.headIdx with ⟨ds2, compOut⟩
          simp only [hComp] at hDef
          cases compOut with
          | completedSplit elem usedLen =>
            rcases hN : stepPciDeviceCheckSplitNotify pciCfg pol ds2 qIdx aF uE with ⟨ds3, notifOut⟩
            simp only [hN] at hDef
            cases notifOut <;> cases hDef
          | deferred =>
            have hComp2 : (stepPciDeviceCompleteSplit proto pciCfg pol ds1 qIdx req.headIdx).2 = .deferred := by
              rw [hComp]
            have hCanFalse := (stepPciDeviceCompleteSplit_deferred_eq proto pciCfg pol ds1 qIdx req.headIdx hComp2).2
            have hDs1Eq : ds1 = (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).1 := by
              rw [hPop]
            rw [hDs1Eq] at hCanFalse
            have hPop2 : (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).2 = .poppedSplit req := by
              rw [hPop]
            have hDevEq : (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).1.devState = ds.devState := by
              unfold stepPciDevicePopSplit
              cases ds.bridged.transport.queues[qIdx]? <;> rfl
            rw [hDevEq] at hCanFalse
            have hReady := stepPciDevicePopSplit_popped_ready pciCfg pol ds qIdx aIdx aHead dD iD req hPop2
            exact False.elim (hNotDef (by simp [hReady, hCanFalse]))
          | _ => cases hDef
        | deferred =>
          have hPop2 : (stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD).2 = .deferred := by
            rw [hPop]
          exact False.elim (stepPciDevicePopSplit_ne_deferred _ _ _ _ _ _ _ _ hPop2)
        | _ => cases hDef
    | popPacked qIdx dD iD =>
      simp only [stepPciDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · exact absurd (PciDeviceStepResult.queueStep.inj hDef) (stepPciDevicePopPacked_ne_deferred _ _ _ _ _ _)
    | completePacked qIdx bufferId =>
      exact (stepPciDeviceCompletePacked_deferred_eq proto pciCfg pol ds qIdx bufferId
        (PciDeviceStepResult.queueStep.inj hDef)).1
    | checkPackedNotify qIdx m eO =>
      exact absurd (PciDeviceStepResult.queueStep.inj hDef) (classifyNotifyBridgeOutcome_ne_deferred _)
    | servePacked qIdx dD iD m eO =>
      simp only [stepPciDeviceQueue] at hDef ⊢
      split at hDef
      · rename_i h; simp [h]
      · rename_i hNotDef
        rcases hPop : stepPciDevicePopPacked pciCfg pol ds qIdx dD iD with ⟨ds1, popOut⟩
        simp only [hPop] at hDef
        cases popOut with
        | poppedPacked req =>
          rcases hComp : stepPciDeviceCompletePacked proto pciCfg pol ds1 qIdx req.bufferId with ⟨ds2, compOut⟩
          simp only [hComp] at hDef
          cases compOut with
          | completedPacked bid written usedIdx =>
            rcases hN : stepPciDeviceCheckPackedNotify pciCfg pol ds2 qIdx m eO with ⟨ds3, notifOut⟩
            simp only [hN] at hDef
            cases notifOut <;> cases hDef
          | deferred =>
            have hComp2 : (stepPciDeviceCompletePacked proto pciCfg pol ds1 qIdx req.bufferId).2 = .deferred := by
              rw [hComp]
            have hCanFalse := (stepPciDeviceCompletePacked_deferred_eq proto pciCfg pol ds1 qIdx req.bufferId hComp2).2
            have hDs1Eq : ds1 = (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).1 := by
              rw [hPop]
            rw [hDs1Eq] at hCanFalse
            have hPop2 : (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).2 = .poppedPacked req := by
              rw [hPop]
            have hDevEq : (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).1.devState = ds.devState := by
              unfold stepPciDevicePopPacked
              cases ds.bridged.transport.queues[qIdx]? <;> rfl
            rw [hDevEq] at hCanFalse
            have hReady := stepPciDevicePopPacked_popped_ready pciCfg pol ds qIdx dD iD req hPop2
            exact False.elim (hNotDef (by simp [hReady, hCanFalse]))
          | _ => cases hDef
        | deferred =>
          have hPop2 : (stepPciDevicePopPacked pciCfg pol ds qIdx dD iD).2 = .deferred := by
            rw [hPop]
          exact False.elim (stepPciDevicePopPacked_ne_deferred _ _ _ _ _ _ hPop2)
        | _ => cases hDef

/-- **Universal PCI Split Completion Contract Refinement (§2.7.8, §4.1, §5)**:
    every completed Split request on a certified PCI device satisfies `C.Allowed` on the in-flight
    request's `ChainRequest` and leaves all guest bytes outside `(flatRanges req.writable).take usedLen`
    unmodified. -/
@[oasis_helper] theorem T_device_pci_completeSplit_allowed {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat) (headIdx : BitVec 16)
    (hInv : DevicePciInv C cfg pciCfg ds)
    {elem : UsedElem} {usedLen : Nat}
    (hComp : (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.queue (.completeSplit qIdx headIdx))).2 =
      .queueStep (.completedSplit elem usedLen)) :
    let (ds', _) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.queue (.completeSplit qIdx headIdx))
    ∃ req : SplitInFlightReq,
      lookupSplitInFlight ds.bridged.activeQueues qIdx headIdx = some req ∧
      C.Allowed cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩
        (.completed ds'.devState ds'.mem usedLen) ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hInv.1).2.1
  have hCInv := hInv.2.2.1
  simp only [stepPciDevice, stepPciDeviceQueue] at hComp ⊢
  have hC : (stepPciDeviceCompleteSplit (d.protocol cfg) pciCfg pol ds qIdx headIdx).2 =
      .completedSplit elem usedLen := PciDeviceStepResult.queueStep.inj hComp
  unfold stepPciDeviceCompleteSplit at hC ⊢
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
              cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
              | splitStep sp _ _ _ => simp only [hOp] at hC; cases sp <;> cases hC
              | _ => simp only [hOp] at hC; cases hC
            | some req =>
              simp only [hReq] at hC ⊢
              split at hC
              · cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx 0))).2 with
                | splitStep sp _ _ _ => simp only [hOp] at hC; cases sp <;> cases hC
                | _ => simp only [hOp] at hC; cases hC
              · rename_i hOrd; simp only [hOrd]
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => simp [hEx] at hC
                | faulted _ _ _ => simp [hEx] at hC
                | completed devState' mem' uLen =>
                  simp only [hEx] at hC ⊢
                  cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.split (.completeUsed headIdx uLen))).2 with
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

/-- **Universal PCI Packed Completion Contract Refinement (§2.8.4, §4.1, §5)**:
    every completed Packed request on a certified PCI device satisfies `C.Allowed` on the in-flight
    request's `ChainRequest` and leaves all guest bytes outside `(flatRanges req.writable).take usedLen`
    unmodified. -/
@[oasis_helper] theorem T_device_pci_completePacked_allowed {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat) (bufferId : Nat)
    (hInv : DevicePciInv C cfg pciCfg ds)
    {bid usedLen : Nat} {usedIdx : PackedIndex}
    (hComp : (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.queue (.completePacked qIdx bufferId))).2 =
      .queueStep (.completedPacked bid usedLen usedIdx)) :
    let (ds', _) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.queue (.completePacked qIdx bufferId))
    ∃ req : PackedInFlightReq,
      lookupPackedInFlight ds.bridged.activeQueues qIdx bufferId = some req ∧
      C.Allowed cfg ds.devState ⟨ds.mem, qIdx, req.readable, req.writable⟩
        (.completed ds'.devState ds'.mem usedLen) ∧
      (∀ a, a ∉ (flatRanges req.writable).take usedLen → ds'.mem a = ds.mem a) := by
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hInv.1).2.1
  have hCInv := hInv.2.2.1
  simp only [stepPciDevice, stepPciDeviceQueue] at hComp ⊢
  have hC : (stepPciDeviceCompletePacked (d.protocol cfg) pciCfg pol ds qIdx bufferId).2 =
      .completedPacked bid usedLen usedIdx := PciDeviceStepResult.queueStep.inj hComp
  unfold stepPciDeviceCompletePacked at hC ⊢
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
              cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
              | packedStep pk _ _ _ => simp only [hOp] at hC; cases pk <;> cases hC
              | _ => simp only [hOp] at hC; cases hC
            | some req =>
              simp only [hReq] at hC ⊢
              split at hC
              · cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId 0))).2 with
                | packedStep pk _ _ _ => simp only [hOp] at hC; cases pk <;> cases hC
                | _ => simp only [hOp] at hC; cases hC
              · rename_i hOrd; simp only [hOrd]
                cases hEx : execDeviceProtocolChain (d.protocol cfg) ds.devState ds.mem qIdx req.readable req.writable with
                | deferred _ _ => simp [hEx] at hC
                | faulted _ _ _ => simp [hEx] at hC
                | completed devState' mem' uLen =>
                  simp only [hEx] at hC ⊢
                  cases hOp : (stepPciBridgedQueueOp pciCfg pol ds.bridged qIdx (.packed (.completeUsed bufferId uLen))).2 with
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
                        unfold stepPciBridgedQueueOp at hOp
                        simp only [lookupPciQueue?_of_queues pciCfg _ hQ, hCanU, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hAq] at hOp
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

/-- **Universal PCI Full Reset Soundness (§2.4, §2.5, §4.1.4.3.1)**:
    writing `0` to PCI `device_status` wipes all active queues, restores `initConfigBytes` of
    exact length `pciCfg.configSpaceSize`, invokes `.reset`, preserves `C.Inv`, and preserves `mem`. -/
@[oasis_helper] theorem T_device_pci_reset_sound {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat)
    (hInv : DevicePciInv C cfg pciCfg ds) :
    let (ds', _) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.transport (.driver (.writeCommonField .deviceStatus 0)))
    ds'.bridged.transport.status = 0 ∧
    ds'.bridged.activeQueues = [] ∧
    activeQueueInFlightCount ds'.bridged.activeQueues qIdx = 0 ∧
    ds'.bridged.transport.configSpace.deviceConfig = (d.protocol cfg).initConfigBytes pciCfg.configSpaceSize ∧
    ds'.bridged.transport.configSpace.deviceConfig.length = pciCfg.configSpaceSize ∧
    ds'.devState = (d.protocol cfg).onEvent .reset ds.devState ∧
    C.Inv cfg ds'.devState ∧
    ds'.mem = ds.mem := by
  have hBase := T_pciDevice_reset_wipes_queues_and_resets_dev d.profile (d.protocol cfg) pciCfg pol ds qIdx
  rcases deviceSpec_pciConfigValid_parts hCert hInv.1 with ⟨hProf, hCfg, _⟩
  have hProfProp := (DeviceProfile.pciConfigValid_iff d.profile pciCfg).mp hProf
  have hBytes : (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.transport (.driver (.writeCommonField .deviceStatus 0)))).1.bridged.transport.configSpace.deviceConfig =
      (d.protocol cfg).initConfigBytes pciCfg.configSpaceSize := by
    have hT := (T_pci_reset_complete pciCfg ds.bridged.transport).1
    have hNe : (0 == STATUS_INIT_FEATURES_OK.toNat) = false := by decide
    unfold stepPciDevice stepPciBridged
    simp only [pciCommonAccess, hT, hNe, beq_self_eq_true, Bool.and_self,
      Bool.false_eq_true, Bool.and_false, Bool.false_and, ↓reduceIte]
    split
    · rename_i hEq; exact (beq_iff_eq.mp hEq).symm
    · rfl
  have hLen := hCert.initConfigBytes_length cfg pciCfg.configSpaceSize hCfg
    hProfProp.config_min_size hProfProp.no_extra_config
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, hBytes, (congrArg List.length hBytes).trans hLen,
    hBase.2.2.2.1, by rw [hBase.2.2.2.1]; exact (hCert.reset_sound cfg ds.devState hCfg hInv.2.2.1).1,
    hBase.2.2.2.2⟩

/-- **Universal PCI Per-Queue Reset Isolation (§2.6.1, §4.1.4.3.1)**. -/
@[oasis_helper] theorem T_device_pci_ring_reset_isolates_siblings {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (_hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qIdx : Nat) {q : QueueSlotConfig}
    (hCanRst : canResetQueueStatus ds.bridged.transport.status = true)
    (hq : ds.bridged.transport.queues[qIdx]? = some q)
    (hRst : q.resetting = true) :
    let (ds', _) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.transport (.device (.completeQueueReset qIdx)))
    lookupActiveQueue ds'.bridged.activeQueues qIdx = none ∧
    activeQueueInFlightCount ds'.bridged.activeQueues qIdx = 0 ∧
    (∀ j, j ≠ qIdx → lookupActiveQueue ds'.bridged.activeQueues j =
      lookupActiveQueue ds.bridged.activeQueues j) ∧
    ds'.devState = (d.protocol cfg).onEvent (.queueReset qIdx) ds.devState ∧
    ds'.mem = ds.mem :=
  T_pciDevice_ring_reset_wipes_inflight_and_isolates_siblings d.profile (d.protocol cfg) pciCfg pol ds qIdx hCanRst hq hRst

/-- **Universal PCI Pre-`DRIVER_OK` / Non-Live Queue Gating (§2.1, §3.1.1, §4.1)**. -/
@[oasis_helper] theorem T_device_pci_pre_driver_ok_blocked {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (_hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St) (qAct : DeviceQueueAction)
    (hNotLive : isDeviceLive ds.bridged.transport.status = false)
    (hNotDrain : isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition = false) :
    let (ds', outcome) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds (.queue qAct)
    ds'.bridged = ds.bridged ∧ ds'.mem = ds.mem ∧ ds'.devState = ds.devState ∧
    outcome = .queueStep .rejected :=
  T_pciDevice_pre_driver_ok_blocked_and_mem_unchanged d.profile (d.protocol cfg) pciCfg pol ds qAct hNotLive hNotDrain

/-- **Universal PCI Suspended Config-Write Rejection (§3.4.1, §4.1)**:
    while `VIRTIO_STATUS_SUSPEND` is set, EVERY driver write to PCI device-specific configuration
    space is rejected and leaves `ds` (`bridged`, `mem`, and `devState`) completely unchanged,
    regardless of how `.configWrite` is implemented. -/
@[oasis_helper] theorem T_device_pci_config_write_suspended_rejected {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (offset width val : Nat)
    (hSusp : statusHasBit ds.bridged.transport.status VIRTIO_STATUS_SUSPEND = true) :
    let (ds', outcome) := stepPciDevice profile proto pciCfg pol ds
      (.transport (.driver (.writeDeviceConfig offset width val)))
    ds' = ds ∧
    ∃ err, outcome = .transportStep (.rejected err ds.bridged.transport) none := by
  have hCant : canWriteConfigSpace ds.bridged.transport.status = false := by
    unfold canWriteConfigSpace; simp [hSusp]
  dsimp only
  unfold stepPciDevice
  cases hCW : proto.onEvent (.configWrite pciCfg.offeredFeatures ds.bridged.transport.driverFeatures
      ds.bridged.transport.status ds.bridged.transport.configSpace.deviceConfig offset width val) ds.devState with
  | delegateTransport =>
    simp [hCW, stepPciBridged, stepPci, hCant]
  | handled _ newBytes? =>
    simp only [hCW]
    cases (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
      simp only [Bool.false_eq_true, ↓reduceIte]
    · cases newBytes? <;> simp [hSusp]
    · simp
  | rejectReadOnly =>
    simp only [hCW]
    cases (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
      simp
  | rejectNotAllowed =>
    simp only [hCW]
    cases (!profile.hasConfigSpace || !ds.bridged.transport.configSpace.accessValid offset width) <;>
      simp

/-- **Universal PCI `FEATURES_OK` Lock & Least-Privilege Queue Narrowing (§2.2, §3.1.1, §4.1, §5)**:
    upon successful `FEATURES_OK` from unlocked `STATUS_INIT_DRIVER`, features lock,
    `C.FeaturesLockedInv` is established on `.featuresLocked`, and every queue slot `i` has
    `maxSize = 0` when `queueAllowedAfterFeatures driverFeatures i = false` while allowed slots
    retain their exact pre-lock configuration. -/
@[oasis_helper] theorem T_device_pci_features_ok_locks_and_narrows {Cfg St : Type}
    {d : DeviceSpec Cfg St} {C : DeviceContract d} (hCert : DeviceCertified d C)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState St)
    (hInv : DevicePciInv C cfg pciCfg ds)
    (hSt : ds.bridged.transport.status = STATUS_INIT_DRIVER)
    (hUnl : ds.bridged.transport.featuresLocked = false)
    (hPO : d.profile.offeredFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap = true)
    (hPA : d.profile.acceptedFeaturesValid .pci pciCfg.offeredFeatures ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true)
    (hTO : deviceOfferedFeaturesValid .pci pciCfg.offeredFeatures pciCfg.featureDeps pciCfg.sriovCap = true)
    (hTA : driverAcceptedFeaturesValid .pci pciCfg.offeredFeatures ds.bridged.transport.driverFeatures pciCfg.featureDeps pciCfg.sriovCap = true) :
    let (ds', _) := stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))
    ds'.bridged.transport.featuresLocked = true ∧
    ds'.bridged.transport.status = STATUS_INIT_FEATURES_OK ∧
    ds'.devState = (d.protocol cfg).onEvent (.featuresLocked ds.bridged.transport.driverFeatures) ds.devState ∧
    C.FeaturesLockedInv cfg ds.bridged.transport.driverFeatures ds'.devState ∧
    ds'.bridged.transport.queues =
      applyQueueFeatureMask ((d.protocol cfg).queueAllowedAfterFeatures ds.bridged.transport.driverFeatures)
        ds.bridged.transport.queues ∧
    ds'.mem = ds.mem := by
  have hBase := (T_pciDevice_features_ok_onFeaturesLocked d.profile (d.protocol cfg) pciCfg pol ds hSt).1
    hPO hPA hTO hTA
  have hCfg := (deviceSpec_pciConfigValid_parts hCert hInv.1).2.1
  have hLockValid := DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid hPA
  have hFL := (hCert.lock_sound cfg .pci ds.bridged.transport.driverFeatures ds.devState hCfg hInv.2.2.1 hLockValid).2
  have hPres := stepPciBridged_featuresOk_preserves_queues pciCfg pol ds.bridged none hSt
  have hAdv : ∀ b2, validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat true b2 =
      .advanced STATUS_INIT_FEATURES_OK := fun b2 => by cases b2 <;> decide
  have hNe0 : (STATUS_INIT_FEATURES_OK.toNat == 0) = false := by decide
  have hBrOk : ∃ t', (stepPciBridged pciCfg pol ds.bridged
      (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) none).2.1 = .ok t' ∧
      (stepPciBridged pciCfg pol ds.bridged
        (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)) none).1.transport.driverFeatures =
        ds.bridged.transport.driverFeatures := by
    unfold stepPciBridged stepPci stepPciWriteCommon
    simp only [pciCommonRegisterABI, hSt, hTO, hTA, Bool.and_self, hAdv, hNe0,
      Bool.false_eq_true, Bool.and_false, ↓reduceIte]
    exact ⟨_, rfl, rfl⟩
  have hQueues : (stepPciDevice d.profile (d.protocol cfg) pciCfg pol ds
      (.transport (.driver (.writeCommonField .deviceStatus STATUS_INIT_FEATURES_OK.toNat)))).1.bridged.transport.queues =
      applyQueueFeatureMask ((d.protocol cfg).queueAllowedAfterFeatures ds.bridged.transport.driverFeatures)
        ds.bridged.transport.queues := by
    rcases hBrOk with ⟨t', hOk, hDF⟩
    unfold stepPciDevice
    simp only [pciCommonAccess, hSt, hUnl, hPO, hPA, hNe0, beq_self_eq_true, Bool.and_self,
      Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.and_false, ↓reduceIte, hOk, hDF, hPres.1]
    split
    · rename_i hEq; dsimp only; rw [hPres.1]; exact (beq_iff_eq.mp hEq).symm
    · rfl
  exact ⟨hBase.1, hBase.2.1, hBase.2.2.1, by rw [hBase.2.2.1]; exact hFL, hQueues, hBase.2.2.2⟩

private theorem stepPciDevicePopSplit_not_ready_no_consume {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (aIdx aHead : BitVec 16) (dD iD : List (Nat × SplitDesc))
    (hNotReady : isPciQueueReadyForPop ds qIdx false = false) :
    let (ds', outcome) := stepPciDevicePopSplit cfg pol ds qIdx aIdx aHead dD iD
    (∀ j, lookupActiveQueue ds'.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
    ds'.mem = ds.mem ∧ ds'.devState = ds.devState ∧
    (∀ req, outcome ≠ .poppedSplit req) ∧
    (∀ elem usedLen irq, outcome ≠ .servedSplit elem usedLen irq) := by
  unfold stepPciDevicePopSplit
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none =>
    exact ⟨fun _ => rfl, rfl, rfl, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
  | some q =>
    unfold isPciQueueReadyForPop at hNotReady
    simp only [hQs, Bool.false_eq_true, ↓reduceIte] at hNotReady
    unfold stepPciBridgedQueueOp
    simp only [lookupPciQueue?_of_queues cfg _ hQs]
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q
        (.split (.popAvail aIdx aHead dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases hS : (isDeviceLive ds.bridged.transport.status ||
          isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition &&
            (BridgedQueueOp.split (SplitQueueAction.popAvail aIdx aHead dD iD)).isSuspendDrainOp) <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, classifyPopBridgeOutcome] <;>
        exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q
          (.split (.popAvail 0 0 [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and] at hNotReady
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
      | some aq =>
        cases aq with
        | packed _ => exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
        | split st =>
          simp only [hAq, Bool.not_false, Bool.true_and, Bool.not_eq_false'] at hNotReady
          have hHalt : stepSplitQueue pol cfg.ram st (.popAvail aIdx aHead dD iD) = (st, .haltedNeedsReset) := by
            unfold stepSplitQueue; simp [hNotReady]
          simp only [hHalt, classifyPopBridgeOutcome]
          refine ⟨fun j => ?_, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ h => nomatch h)⟩
          by_cases hj : j = qIdx
          · subst hj; rw [lookupActiveQueue_upsert_eq, hAq]
          · rw [lookupActiveQueue_upsert_ne _ _ _ _ hj]

private theorem stepPciDevicePopPacked_not_ready_no_consume {σ : Type}
    (cfg : PciDeviceConfig) (pol : QueuePolicy) (ds : PciDeviceState σ)
    (qIdx : Nat) (dD iD : List (Nat × PackedDesc))
    (hNotReady : isPciQueueReadyForPop ds qIdx true = false) :
    let (ds', outcome) := stepPciDevicePopPacked cfg pol ds qIdx dD iD
    (∀ j, lookupActiveQueue ds'.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
    ds'.mem = ds.mem ∧ ds'.devState = ds.devState ∧
    (∀ req, outcome ≠ .poppedPacked req) ∧
    (∀ bid usedLen usedIdx irq, outcome ≠ .servedPacked bid usedLen usedIdx irq) := by
  unfold stepPciDevicePopPacked
  cases hQs : ds.bridged.transport.queues[qIdx]? with
  | none =>
    exact ⟨fun _ => rfl, rfl, rfl, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
  | some q =>
    unfold isPciQueueReadyForPop at hNotReady
    simp only [hQs, ↓reduceIte] at hNotReady
    unfold stepPciBridgedQueueOp
    simp only [lookupPciQueue?_of_queues cfg _ hQs]
    cases hCan : canStepBridgedQueue ds.bridged.transport.status q
        (.packed (.popAvail dD iD)) ds.bridged.transport.suspendTransition with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      cases hS : (isDeviceLive ds.bridged.transport.status ||
          isDeviceSuspendingDrain ds.bridged.transport.status ds.bridged.transport.suspendTransition &&
            (BridgedQueueOp.packed (PackedQueueAction.popAvail dD iD)).isSuspendDrainOp) <;>
        simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, classifyPopBridgeOutcome] <;>
        exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
    | true =>
      have hCan0 : canStepBridgedQueue ds.bridged.transport.status q
          (.packed (.popAvail [] [])) ds.bridged.transport.suspendTransition = true := by
        simpa [canStepBridgedQueue, BridgedQueueOp.isRawReset, BridgedQueueOp.isSuspendDrainOp] using hCan
      simp only [hCan0, Bool.true_and] at hNotReady
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases hAq : lookupActiveQueue ds.bridged.activeQueues qIdx with
      | none => exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
      | some aq =>
        cases aq with
        | split _ => exact ⟨fun _ => rfl, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
        | packed st =>
          simp only [hAq, Bool.not_eq_false'] at hNotReady
          have hHalt : stepPackedQueue pol cfg.ram st (.popAvail dD iD) = (st, .haltedNeedsReset) := by
            unfold stepPackedQueue; simp [hNotReady]
          simp only [hHalt, classifyPopBridgeOutcome]
          refine ⟨fun j => ?_, trivial, trivial, (fun _ h => nomatch h), (fun _ _ _ _ h => nomatch h)⟩
          by_cases hj : j = qIdx
          · subst hj; rw [lookupActiveQueue_upsert_eq, hAq]
          · rw [lookupActiveQueue_upsert_ne _ _ _ _ hj]

/-- **PCI Scheduling Gate Non-Consumption (§2.7, §2.8, §4.1)**:
    Whenever `proto.canStart ds.devState qIdx = false`, actual PCI `popSplit`, `serveSplit`,
    `popPacked`, and `servePacked` steps never consume a descriptor (preserving all active queue
    runtimes, guest memory, and device state) and never report a popped or served request —
    including on live, enabled PCI administration virtqueues. -/
@[oasis_helper] theorem T_device_pci_canStart_false_no_consume {σ : Type}
    (profile : DeviceProfile) (proto : DeviceProtocol σ)
    (pciCfg : PciDeviceConfig) (pol : QueuePolicy)
    (ds : PciDeviceState σ) (qIdx : Nat)
    (hCan : proto.canStart ds.devState qIdx = false) :
    (∀ aIdx aHead dD iD,
      let (ds', outcome) := stepPciDevice profile proto pciCfg pol ds (.queue (.popSplit qIdx aIdx aHead dD iD))
      (∀ j, lookupActiveQueue ds'.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
      ds'.mem = ds.mem ∧ ds'.devState = ds.devState ∧
      (∀ req, outcome ≠ .queueStep (.poppedSplit req))) ∧
    (∀ aIdx aHead dD iD aF uE,
      let (ds', outcome) := stepPciDevice profile proto pciCfg pol ds (.queue (.serveSplit qIdx aIdx aHead dD iD aF uE))
      (∀ j, lookupActiveQueue ds'.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
      ds'.mem = ds.mem ∧ ds'.devState = ds.devState ∧
      (∀ req, outcome ≠ .queueStep (.poppedSplit req)) ∧
      (∀ elem usedLen irq, outcome ≠ .queueStep (.servedSplit elem usedLen irq))) ∧
    (∀ dD iD,
      let (ds', outcome) := stepPciDevice profile proto pciCfg pol ds (.queue (.popPacked qIdx dD iD))
      (∀ j, lookupActiveQueue ds'.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
      ds'.mem = ds.mem ∧ ds'.devState = ds.devState ∧
      (∀ req, outcome ≠ .queueStep (.poppedPacked req))) ∧
    (∀ dD iD mode evOff,
      let (ds', outcome) := stepPciDevice profile proto pciCfg pol ds (.queue (.servePacked qIdx dD iD mode evOff))
      (∀ j, lookupActiveQueue ds'.bridged.activeQueues j = lookupActiveQueue ds.bridged.activeQueues j) ∧
      ds'.mem = ds.mem ∧ ds'.devState = ds.devState ∧
      (∀ req, outcome ≠ .queueStep (.poppedPacked req)) ∧
      (∀ bid usedLen usedIdx irq, outcome ≠ .queueStep (.servedPacked bid usedLen usedIdx irq))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro aIdx aHead dD iD
    simp only [stepPciDevice, stepPciDeviceQueue, hCan, Bool.not_false, Bool.and_true]
    cases hR : isPciQueueReadyForPop ds qIdx false with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stepPciDevicePopSplit_not_ready_no_consume pciCfg pol ds qIdx aIdx aHead dD iD hR
      exact ⟨h.1, h.2.1, h.2.2.1, fun req hEq => h.2.2.2.1 req (PciDeviceStepResult.queueStep.inj hEq)⟩
  · intro aIdx aHead dD iD aF uE
    simp only [stepPciDevice, stepPciDeviceQueue, hCan, Bool.not_false, Bool.and_true]
    cases hR : isPciQueueReadyForPop ds qIdx false with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stepPciDevicePopSplit_not_ready_no_consume pciCfg pol ds qIdx aIdx aHead dD iD hR
      rcases hPop : stepPciDevicePopSplit pciCfg pol ds qIdx aIdx aHead dD iD with ⟨ds1, popOut⟩
      simp only [hPop] at h ⊢
      cases popOut with
      | poppedSplit req => exact absurd rfl (h.2.2.2.1 req)
      | servedSplit elem usedLen irq => exact absurd rfl (h.2.2.2.2 elem usedLen irq)
      | _ =>
        dsimp only
        exact ⟨h.1, h.2.1, h.2.2.1, (fun _ hEq => nomatch hEq), (fun _ _ _ hEq => nomatch hEq)⟩
  · intro dD iD
    simp only [stepPciDevice, stepPciDeviceQueue, hCan, Bool.not_false, Bool.and_true]
    cases hR : isPciQueueReadyForPop ds qIdx true with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stepPciDevicePopPacked_not_ready_no_consume pciCfg pol ds qIdx dD iD hR
      exact ⟨h.1, h.2.1, h.2.2.1, fun req hEq => h.2.2.2.1 req (PciDeviceStepResult.queueStep.inj hEq)⟩
  · intro dD iD mode evOff
    simp only [stepPciDevice, stepPciDeviceQueue, hCan, Bool.not_false, Bool.and_true]
    cases hR : isPciQueueReadyForPop ds qIdx true with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h := stepPciDevicePopPacked_not_ready_no_consume pciCfg pol ds qIdx dD iD hR
      rcases hPop : stepPciDevicePopPacked pciCfg pol ds qIdx dD iD with ⟨ds1, popOut⟩
      simp only [hPop] at h ⊢
      cases popOut with
      | poppedPacked req => exact absurd rfl (h.2.2.2.1 req)
      | servedPacked bid usedLen usedIdx irq => exact absurd rfl (h.2.2.2.2 bid usedLen usedIdx irq)
      | _ =>
        dsimp only
        exact ⟨h.1, h.2.1, h.2.2.1, (fun _ hEq => nomatch hEq), (fun _ _ _ _ hEq => nomatch hEq)⟩

/-- Focused regression on live PCI administration virtqueues (Split and Packed):
    raw `stepPciBridgedQueueOp` pops admin queue `1`, while `stepPciDevice` rejects `pop`, `serve`,
    and `complete` without consuming descriptors. A non-live admin queue and a disabled regular
    queue are also rejected; an enabled regular queue with `canStart = false` defers instead. -/
private theorem witness_pci_admin_queue_rejected_without_consume :
    let profile : DeviceProfile :=
      { deviceId := 3, minQueues := 1, hasConfigSpace := false, minConfigSpaceSize := 0 }
    let mkProto (allowQ : Nat → Bool) : DeviceProtocol Nat :=
      { initState := 0
        onEvent := fun ev s =>
          match ev with
          | .reset => 0
          | .queueReset _ | .featuresLocked _ => s
          | .configWrite .. => .delegateTransport
          | .chain .. => .complete s []
        canStart := fun _ q => allowQ q }
    let protoDeferAdmin := mkProto (fun q => q == 0)
    let protoAllowAll := mkProto (fun _ => true)
    let protoDeferAll := mkProto (fun _ => false)
    let baseFeats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_ADMIN_VQ
    let pciCfg : PciDeviceConfig :=
      { offeredFeatures := baseFeats ||| featureBit VIRTIO_F_RING_PACKED
        queueMaxSizes := [8]
        ram := { ranges := [{ addr := 0x1000, len := 0x1000 }] }
        adminQueueIndex := 1#16
        adminQueueNum := 1#16
        adminQueueMaxSize := 8 }
    let mkLiveAdmin := fun (feats : Nat) =>
      let s0 := initPciDeviceState protoDeferAdmin pciCfg
      let aq : QueueSlotConfig :=
        { maxSize := 8, size := 8, descLo := 0x1000#32, driverLo := 0x1100#32,
          deviceLo := 0x1200#32, enabled := true }
      let t := { s0.bridged.transport with
        status := STATUS_INIT_DRIVER_OK
        driverFeatures := feats
        featuresLocked := true
        adminQueues := [aq] }
      let b := { transport := t, activeQueues := [(1, initActiveQueueRuntime aq feats)] }
      { s0 with bridged := b }
    let sSplit := mkLiveAdmin baseFeats
    let sPacked := mkLiveAdmin (baseFeats ||| featureBit VIRTIO_F_RING_PACKED)
    let sNonLive := { sSplit with bridged := { sSplit.bridged with
      transport := { sSplit.bridged.transport with status := STATUS_INIT_FEATURES_OK } } }
    let sDisabledReg := { sSplit with bridged := { sSplit.bridged with
      transport := { sSplit.bridged.transport with
        queues := [{ maxSize := 8, size := 8, enabled := false }] } } }
    let sReadyReg := { sSplit with bridged := { sSplit.bridged with
      transport := { sSplit.bridged.transport with
        queues := [{ maxSize := 8, size := 8, enabled := true }] }
      activeQueues := [(0, initActiveQueueRuntime { maxSize := 8, size := 8, enabled := true } baseFeats)] } }
    let sDescs : List (Nat × SplitDesc) := [(0, { addr := 0x1800#64, len := 4#32, flags := 0#16, next := 0#16 })]
    let pDescs : List (Nat × PackedDesc) := [(0, { addr := 0x1800#64, len := 4#32, id := 0#16, flags := VIRTQ_DESC_F_AVAIL })]
    let popS := DeviceQueueAction.popSplit 1 1#16 0#16 sDescs []
    let srvS := DeviceQueueAction.serveSplit 1 1#16 0#16 sDescs [] 0#16 0#16
    let cmpS := DeviceQueueAction.completeSplit 1 0#16
    let popP := DeviceQueueAction.popPacked 1 pDescs []
    let srvP := DeviceQueueAction.servePacked 1 pDescs [] .Disable { index := 0, wrapCounter := false }
    let cmpP := DeviceQueueAction.completePacked 1 0
    let unchangedOut (s : PciDeviceState Nat) (res : PciDeviceState Nat × PciDeviceStepResult)
        (expected : DeviceQueueOutcome) : Bool :=
      let (s', outcome) := res
      s'.bridged == s.bridged && s'.devState == s.devState && outcome == .queueStep expected
    let (_, rawPopS) := stepPciBridgedQueueOp pciCfg QueuePolicy.oasisStrict sSplit.bridged 1
      (.split (.popAvail 1#16 0#16 sDescs []))
    let (_, rawPopP) := stepPciBridgedQueueOp pciCfg QueuePolicy.oasisStrict sPacked.bridged 1
      (.packed (.popAvail pDescs []))
    (match rawPopS with | .splitStep (.popped _) _ _ _ => true | _ => false) = true ∧
    (match rawPopP with | .packedStep (.popped _) _ _ _ => true | _ => false) = true ∧
    unchangedOut sSplit (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sSplit (.queue popS)) .rejected = true ∧
    unchangedOut sSplit (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sSplit (.queue srvS)) .rejected = true ∧
    unchangedOut sSplit (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sSplit (.queue cmpS)) .rejected = true ∧
    unchangedOut sSplit (stepPciDevice profile protoAllowAll pciCfg QueuePolicy.oasisStrict sSplit (.queue popS)) .rejected = true ∧
    unchangedOut sPacked (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sPacked (.queue popP)) .rejected = true ∧
    unchangedOut sPacked (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sPacked (.queue srvP)) .rejected = true ∧
    unchangedOut sPacked (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sPacked (.queue cmpP)) .rejected = true ∧
    unchangedOut sPacked (stepPciDevice profile protoAllowAll pciCfg QueuePolicy.oasisStrict sPacked (.queue popP)) .rejected = true ∧
    activeQueueInFlightCount (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sSplit (.queue popS)).1.bridged.activeQueues 1 = 0 ∧
    activeQueueInFlightCount (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sPacked (.queue popP)).1.bridged.activeQueues 1 = 0 ∧
    unchangedOut sNonLive (stepPciDevice profile protoDeferAdmin pciCfg QueuePolicy.oasisStrict sNonLive (.queue popS)) .rejected = true ∧
    unchangedOut sDisabledReg (stepPciDevice profile protoDeferAll pciCfg QueuePolicy.oasisStrict sDisabledReg (.queue (.popSplit 0 1#16 0#16 sDescs []))) .rejected = true ∧
    unchangedOut sReadyReg (stepPciDevice profile protoDeferAll pciCfg QueuePolicy.oasisStrict sReadyReg (.queue (.popSplit 0 1#16 0#16 sDescs []))) .deferred = true := by
  decide

end LeanVirtio.Device
