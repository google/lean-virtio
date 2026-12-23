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
# Mandatory Chapter 5 Device Certificate (`DeviceCertified`) & Universal Protocol Theorems

Defines the single mandatory proof certificate `DeviceCertified d C` required for every
concrete OASIS VIRTIO 1.4 Chapter 5 device under `LeanVirtio/Spec/Device/<Dev>/` (enforced
fail-closed by `tools/lint/spec_structure.py` Rule S4e v2), and proves the universal
protocol-level theorems inherited automatically by every certified device:
- `ChainRequest.observe_commit` & `DeviceContract.observed`
- `DeviceCertified.profile_invariants` (unpacking `profile_wf = true`)
- `DeviceCertified.pciConfigValid_iff` / `DeviceCertified.mmioConfigValid_iff`
- `DeviceCertified.reachable_inv` (`ProtocolReachable d C cfg s → C.Inv cfg s`)
- `DeviceCertified.deferred_noop` (`¬ C.MayStart cfg s r.qIdx → r.run ... = .deferred s r.mem`)
- `DeviceCertified.progress` & `DeviceCertified.serves` (1-step liveness + driver acceptance +
  guest RAM observation + spatial confinement)
- `DeviceCertified.rejects_always_fault` (always-faulting models can never be certified)
-/

module

public import LeanVirtio.Spec.Device.Contract
public import LeanVirtio.Proofs.Device.Framework

set_option autoImplicit false

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Guest-Memory Observation Lemmas -/

/-- Every allowed completion exposes its exact response bytes when writable guest addresses do not
    alias (`Nodup`), including across scatter-gather descriptor chains (§2.7.4.1, §2.7.8.2). -/
theorem ChainRequest.observe_commit (r : ChainRequest) (bs : List UInt8) (n : Nat)
    (hd : (flatRanges r.writable).Nodup) (bounds : ConsumerUsedLenSound r.writable bs n) :
    r.observed (writeConsumerStream r.mem r.writable bs) n = bs := by
  unfold ChainRequest.observed readByteStream writeConsumerStream
  rw [bounds.exact_used_len, writeConsumerBytes_eq_writeBytes]
  apply Strong.writeBytes_read_prefix_of_nodup _ _ _ hd
  rw [flatRanges_length]
  exact bounds.within_writable

/-- Recover `ResponseValid` and `Next` on the actual guest-memory-observed prefix from any
    `DeviceContract.Allowed` completion under `Nodup`. -/
theorem DeviceContract.observed {Cfg St : Type} {d : DeviceSpec Cfg St}
    {C : DeviceContract d} {cfg : Cfg} {s t : St} {r : ChainRequest}
    {m : ByteMem} {n : Nat} (hd : (flatRanges r.writable).Nodup)
    (ha : C.Allowed cfg s r (.completed t m n)) :
    C.ResponseValid cfg s r (r.observed m n) n ∧ C.Next cfg s r (r.observed m n) n t := by
  obtain ⟨_, bs, hb, hn, bounds, rfl⟩ := ha
  rw [r.observe_commit bs n hd bounds]
  exact ⟨hb, hn⟩

/-! ## 2. Mandatory Chapter 5 Device Certificate (`DeviceCertified`) -/

/-- Single mandatory machine-checked certificate required for every concrete OASIS VIRTIO 1.4
    Chapter 5 device `d : DeviceSpec Cfg St` paired with its declarative `C : DeviceContract d`.
    Unifies static profile hygiene, config equivalences, lifecycle & transport hook soundness,
    protocol refinement & safety (for all `ConfigValid cfg`), and liveness / driver compatibility /
    constructive dual-polarity non-vacuity (for all `Serviceable cfg`). -/
structure DeviceCertified {Cfg St : Type}
    (d : DeviceSpec Cfg St) (C : DeviceContract d) : Prop where
  -- 1. Static profile hygiene & config equivalences (4 fields)
  /-- Static `DeviceProfile` sanity (§2.2, §2.5, §2.6, §4.1.2, §5); discharged by `decide`. -/
  profile_wf                : d.profile.wellFormed = true
  /-- Every dynamic protocol instance advertises the static `d.profile`. -/
  protocol_profile_eq       : ∀ cfg, (d.protocol cfg).profile = d.profile
  /-- Bidirectional `exec ↔ decl` equivalence for device-specific static config validation. -/
  configValid_iff           : ∀ cfg, d.configValid cfg = true ↔ C.ConfigValid cfg
  /-- Bidirectional `exec ↔ decl` equivalence for device-to-transport compatibility. -/
  transportConfigCompat_iff : ∀ cfg off qm sz,
      d.transportConfigCompat cfg off qm sz = true ↔ C.TransportConfigCompat cfg off qm sz

  -- 2. Lifecycle, hooks & invariant preservation (8 fields, all under `ConfigValid cfg`)
  /-- Every serviceable configuration is a valid configuration. -/
  serviceable_valid         : ∀ cfg, C.Serviceable cfg → C.ConfigValid cfg
  /-- Initial post-reset state satisfies `C.Inv`. -/
  init_inv                  : ∀ cfg, C.ConfigValid cfg → C.Inv cfg (d.protocol cfg).initState
  /-- Full device reset (`Status = 0`, §2.4) preserves `C.Inv` and is idempotent. -/
  reset_sound               : ∀ cfg s, C.ConfigValid cfg → C.Inv cfg s →
      C.Inv cfg ((d.protocol cfg).onReset s) ∧
      (d.protocol cfg).onReset ((d.protocol cfg).onReset s) = (d.protocol cfg).onReset s
  /-- Per-queue reset (`VIRTIO_F_RING_RESET`, §2.6.1) preserves `C.Inv` and `C.FeaturesLockedInv`. -/
  queueReset_preserves      : ∀ cfg q s, C.ConfigValid cfg → C.Inv cfg s →
      C.Inv cfg ((d.protocol cfg).onQueueReset q s) ∧
      (∀ df, C.FeaturesLockedInv cfg df s →
        C.FeaturesLockedInv cfg df ((d.protocol cfg).onQueueReset q s))
  /-- Profile-valid `FEATURES_OK` lock (§3.1.1) preserves `C.Inv` and establishes `C.FeaturesLockedInv`. -/
  lock_sound                : ∀ cfg kind df s, C.ConfigValid cfg → C.Inv cfg s →
      d.profile.lockFeaturesValid kind df = true →
      C.Inv cfg ((d.protocol cfg).onFeaturesLocked df s) ∧
      C.FeaturesLockedInv cfg df ((d.protocol cfg).onFeaturesLocked df s)
  /-- Auxiliary host-side state transitions preserve `C.Inv` and `C.FeaturesLockedInv`. -/
  host_preserves            : ∀ cfg s t, C.ConfigValid cfg → C.Inv cfg s → C.HostStep cfg s t →
      C.Inv cfg t ∧ (∀ df, C.FeaturesLockedInv cfg df s → C.FeaturesLockedInv cfg df t)
  /-- Initial/post-reset config-space byte image has exact length `sz` for valid sizes (§2.4, §2.5). -/
  initConfigBytes_length    : ∀ cfg sz, C.ConfigValid cfg →
      d.profile.minConfigSpaceSize ≤ sz → (d.profile.hasConfigSpace = true ∨ sz = 0) →
      ((d.protocol cfg).initConfigBytes sz).length = sz
  /-- Guarded `.handled` driver config-space writes preserve `C.Inv`, `C.FeaturesLockedInv`, and
      exact `configSpace.deviceConfig.length` (§2.5, §3.4.1). -/
  onConfigWrite_sound       : ∀ cfg offered df status {kind : TransportKind}
      (cs : ConfigSpaceState kind) s cfgOff width val s' newBytes?,
      C.ConfigValid cfg → C.Inv cfg s →
      d.profile.hasConfigSpace = true → cs.accessValid cfgOff width = true →
      statusHasBit status VIRTIO_STATUS_SUSPEND = false →
      (d.protocol cfg).onConfigWrite offered df status cs.deviceConfig s cfgOff width val = .handled s' newBytes? →
      C.Inv cfg s' ∧
      (C.FeaturesLockedInv cfg df s → C.FeaturesLockedInv cfg df s') ∧
      (∀ bs, newBytes? = some bs → bs.length = cs.deviceConfig.length)

  -- 3. Protocol semantics & safety (4 fields, all under `ConfigValid cfg`)
  /-- Executable `canStart` matches declarative `MayStart`. -/
  start_iff                 : ∀ cfg s q, C.ConfigValid cfg →
      ((d.protocol cfg).canStart s q = true ↔ C.MayStart cfg s q)
  /-- Every chain execution refines `C.Allowed` (covering `.completed`, `.faulted`, and `.deferred`). -/
  refines                   : ∀ cfg s r, C.ConfigValid cfg → C.Inv cfg s →
      C.Allowed cfg s r (r.run (d.protocol cfg) s)
  /-- Every allowed execution outcome preserves `C.Inv` and `C.FeaturesLockedInv`. -/
  preserves                 : ∀ cfg s r out, C.ConfigValid cfg → C.Inv cfg s →
      C.Allowed cfg s r out →
      C.Inv cfg (outcomeState out) ∧
      (∀ df, C.FeaturesLockedInv cfg df s → C.FeaturesLockedInv cfg df (outcomeState out))
  /-- Whenever `maxQueues = some maxQ`, any admitted request with `qIdx ≥ maxQ` MUST fault (§2.6, §5). -/
  oob_queue_faults          : ∀ cfg maxQ s (r : ChainRequest), C.ConfigValid cfg → C.Inv cfg s →
      d.profile.maxQueues = some maxQ → maxQ ≤ r.qIdx → C.MayStart cfg s r.qIdx →
      ∃ s' reason, r.run (d.protocol cfg) s = .faulted s' r.mem reason

  -- 4. Liveness, driver compatibility & dual-polarity non-vacuity (5 fields, under `Serviceable cfg`)
  /-- Ready, valid requests on serviceable configurations are admitted by `MayStart`. -/
  ready_start               : ∀ cfg s r, C.Serviceable cfg → C.Inv cfg s →
      C.DriverValid cfg s r → C.Ready cfg s r → C.MayStart cfg s r.qIdx
  /-- Ready, valid requests on serviceable configurations are never allowed to fault. -/
  noFault                   : ∀ cfg s r reason s', C.Serviceable cfg → C.Inv cfg s →
      C.DriverValid cfg s r → C.Ready cfg s r → ¬ C.FaultAllowed cfg s r reason s'
  /-- Driver accepts ALL OASIS-permitted responses (not just the reference handler's choice)
      whenever writable ranges do not alias. -/
  compatible                : ∀ cfg s r bs n, C.Serviceable cfg → C.Inv cfg s →
      C.DriverValid cfg s r → (flatRanges r.writable).Nodup →
      C.ResponseValid cfg s r bs n → C.DriverAccept cfg r bs n
  /-- Constructive non-vacuity for every serviceable configuration: nonempty `Op cfg`, a reachable
      guest-memory-observed completion witness for EVERY `op : C.Op cfg`, and a reachable fault witness. -/
  witnesses                 : ∀ cfg, C.Serviceable cfg →
      Nonempty (C.Op cfg) ∧ (∀ op : C.Op cfg, C.HasWitness cfg op) ∧ C.HasFaultWitness cfg
  /-- Constructive PCI & MMIO transport non-vacuity at serviceable configurations. -/
  transport_inhabited       :
      (∃ cfg pciCfg, C.Serviceable cfg ∧ d.pciConfigValid cfg pciCfg = true) ∧
      (∃ cfg mmioCfg, C.Serviceable cfg ∧ d.mmioConfigValid cfg mmioCfg = true)

/-! ## 3. Universal Derived Protocol Theorems -/

section DeviceCertifiedTheorems

variable {Cfg St : Type} {d : DeviceSpec Cfg St} {C : DeviceContract d}

/-- Extract all static OASIS profile hygiene facts and modern PCI Device ID positivity. -/
theorem DeviceCertified.profile_invariants (hCert : DeviceCertified d C) :
    d.profile.deviceId ≠ VIRTIO_DEV_ID_RESERVED ∧
    PCI_MODERN_DEVICE_ID_BASE < pciModernDeviceId d.profile.deviceId ∧
    0 < d.profile.minQueues ∧
    d.profile.minQueues < U16_MOD ∧
    (∀ maxQ, d.profile.maxQueues = some maxQ → d.profile.minQueues ≤ maxQ ∧ maxQ < U16_MOD) ∧
    (d.profile.definedDeviceFeatures &&& deviceSpecificFeatureSlotMask) = d.profile.definedDeviceFeatures ∧
    (∀ dep ∈ d.profile.deviceFeatureDeps,
      (d.profile.allowedFeaturesMask .pci true).testBit dep.1 = true ∧
      (d.profile.allowedFeaturesMask .pci true).testBit dep.2 = true) ∧
    (d.profile.hasConfigSpace = false → d.profile.minConfigSpaceSize = 0) := by
  rcases (DeviceProfile.wellFormed_iff d.profile).mp hCert.profile_wf with
    ⟨hId, hMinPos, hMinLt, hMax, hFeat, hDeps, hCfg⟩
  have hPciPos : PCI_MODERN_DEVICE_ID_BASE < pciModernDeviceId d.profile.deviceId := by
    unfold pciModernDeviceId PCI_MODERN_DEVICE_ID_BASE VIRTIO_DEV_ID_RESERVED at *
    omega
  exact ⟨hId, hPciPos, hMinPos, hMinLt, hMax, hFeat, hDeps, hCfg⟩

/-- `exec ↔ decl` equivalence for combined PCI configuration validity. -/
theorem DeviceCertified.pciConfigValid_iff (hCert : DeviceCertified d C) (cfg : Cfg) (pciCfg : PciDeviceConfig) :
    d.pciConfigValid cfg pciCfg = true ↔
      DeviceSpecPciConfigProp d C.ConfigValid C.TransportConfigCompat cfg pciCfg :=
  DeviceSpec.pciConfigValid_iff hCert.configValid_iff hCert.transportConfigCompat_iff cfg pciCfg

/-- `exec ↔ decl` equivalence for combined MMIO configuration validity. -/
theorem DeviceCertified.mmioConfigValid_iff (hCert : DeviceCertified d C) (cfg : Cfg) (mmioCfg : MmioDeviceConfig) :
    d.mmioConfigValid cfg mmioCfg = true ↔
      DeviceSpecMmioConfigProp d C.ConfigValid C.TransportConfigCompat cfg mmioCfg :=
  DeviceSpec.mmioConfigValid_iff hCert.configValid_iff hCert.transportConfigCompat_iff cfg mmioCfg

/-- Every protocol-reachable state satisfies `C.Inv` for any valid configuration `cfg`. -/
theorem DeviceCertified.reachable_inv (hCert : DeviceCertified d C) {cfg : Cfg} (hCfg : C.ConfigValid cfg)
    {s : St} (hReach : ProtocolReachable d C cfg s) :
    C.Inv cfg s := by
  induction hReach with
  | init => exact hCert.init_inv cfg hCfg
  | host _ act ih => exact (hCert.host_preserves cfg _ _ hCfg ih act).1
  | configWrite _ hHas hAcc hNotSusp hWrite ih =>
    exact (hCert.onConfigWrite_sound cfg _ _ _ _ _ _ _ _ _ _ hCfg ih hHas hAcc hNotSusp hWrite).1
  | step _ r ih =>
    exact (hCert.preserves cfg _ r _ hCfg ih (hCert.refines cfg _ r hCfg ih)).1
  | reset _ ih => exact (hCert.reset_sound cfg _ hCfg ih).1
  | queueReset _ q ih => exact (hCert.queueReset_preserves cfg q _ hCfg ih).1
  | lock _ kind bits hValid ih => exact (hCert.lock_sound cfg kind bits _ hCfg ih hValid).1

/-- Whenever `¬ C.MayStart cfg s r.qIdx`, chain execution returns `.deferred s r.mem` without
    invoking `handleChain` or mutating state or guest memory. -/
theorem DeviceCertified.deferred_noop (hCert : DeviceCertified d C) {cfg : Cfg} (hCfg : C.ConfigValid cfg)
    (s : St) (r : ChainRequest) (hNotStart : ¬ C.MayStart cfg s r.qIdx) :
    r.run (d.protocol cfg) s = .deferred s r.mem := by
  have hFalse : (d.protocol cfg).canStart s r.qIdx = false := by
    cases hcs : (d.protocol cfg).canStart s r.qIdx with
    | false => rfl
    | true => exact False.elim (hNotStart ((hCert.start_iff cfg s r.qIdx hCfg).mp hcs))
  exact execDeviceProtocolChain_deferred_of_false (d.protocol cfg) s r.mem r.qIdx r.readable r.writable hFalse

/-- One-step liveness (progress): on any serviceable configuration, a valid, ready request from an
    invariant state completes cleanly (neither faulting nor deferring). -/
theorem DeviceCertified.progress (hCert : DeviceCertified d C) {cfg : Cfg} (hServ : C.Serviceable cfg)
    (s : St) (r : ChainRequest)
    (hInv : C.Inv cfg s) (hVal : C.DriverValid cfg s r) (hReady : C.Ready cfg s r) :
    ∃ s' mem' n, r.run (d.protocol cfg) s = .completed s' mem' n := by
  have hCfg := hCert.serviceable_valid cfg hServ
  have hAllowed := hCert.refines cfg s r hCfg hInv
  have hMay := hCert.ready_start cfg s r hServ hInv hVal hReady
  cases hOut : r.run (d.protocol cfg) s with
  | completed s' mem' n => exact ⟨s', mem', n, rfl⟩
  | faulted s' mem' reason =>
    rw [hOut] at hAllowed
    exact (hCert.noFault cfg s r reason s' hServ hInv hVal hReady hAllowed.2.1).elim
  | deferred s' mem' =>
    rw [hOut] at hAllowed
    exact (hAllowed.1 hMay).elim

/-- Complete end-to-end service theorem: on any serviceable configuration, a valid, ready,
    non-aliasing request completes with a contract-allowed response, preserves `C.Inv`, is
    accepted by the driver (`DriverAccept`), commits `bs` verbatim into guest memory
    (`r.observed mem' n = bs`), and leaves all bytes outside `(flatRanges r.writable).take n` intact. -/
theorem DeviceCertified.serves (hCert : DeviceCertified d C) {cfg : Cfg} (hServ : C.Serviceable cfg)
    (s : St) (r : ChainRequest)
    (hInv : C.Inv cfg s) (hVal : C.DriverValid cfg s r) (hReady : C.Ready cfg s r)
    (hNodup : (flatRanges r.writable).Nodup) :
    ∃ s' mem' n bs, r.run (d.protocol cfg) s = .completed s' mem' n ∧
      C.Inv cfg s' ∧ C.ResponseValid cfg s r bs n ∧ C.Next cfg s r bs n s' ∧
      C.DriverAccept cfg r bs n ∧ mem' = writeConsumerStream r.mem r.writable bs ∧
      r.observed mem' n = bs ∧
      (∀ a, a ∉ (flatRanges r.writable).take n → mem' a = r.mem a) := by
  have hCfg := hCert.serviceable_valid cfg hServ
  obtain ⟨s', mem', n, hRun⟩ := hCert.progress hServ s r hInv hVal hReady
  have hAllowed := hCert.refines cfg s r hCfg hInv
  rw [hRun] at hAllowed
  have hInv' := (hCert.preserves cfg s r _ hCfg hInv hAllowed).1
  obtain ⟨_, bs, hResp, hNext, hBounds, hMem⟩ := hAllowed
  have hObs : r.observed mem' n = bs := by
    rw [hMem]
    exact r.observe_commit bs n hNodup hBounds
  exact ⟨s', mem', n, bs, hRun, hInv', hResp, hNext,
    hCert.compatible cfg s r bs n hServ hInv hVal hNodup hResp, hMem, hObs,
    (execDeviceProtocolChain_writes_confined (d.protocol cfg) s s' r.mem mem'
      r.qIdx r.readable r.writable n hRun).1⟩

/-- Meta-theorem: no always-faulting device can ever satisfy `DeviceCertified` (because
    `transport_inhabited` ensures a serviceable config exists, and `witnesses` requires a
    reachable completion for every `op : C.Op` with `Nonempty C.Op`). -/
theorem DeviceCertified.rejects_always_fault
    (hf : ∀ cfg s (r : ChainRequest), ∃ t m why, r.run (d.protocol cfg) s = .faulted t m why) :
    ¬ DeviceCertified d C := by
  intro hCert
  obtain ⟨⟨cfg, _, hServ, _⟩, _⟩ := hCert.transport_inhabited
  obtain ⟨⟨op⟩, hPos, _⟩ := hCert.witnesses cfg hServ
  obtain ⟨s, r, _, _, _, _, _, _, _, _, hComp, _⟩ := hPos op
  obtain ⟨_, _, _, hFault⟩ := hf cfg s r
  rw [hComp] at hFault
  cases hFault

end DeviceCertifiedTheorems

end LeanVirtio.Device
