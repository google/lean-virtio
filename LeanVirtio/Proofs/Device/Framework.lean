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
# Reusable VirtIO 1.4 Device Framework Proofs (§2.2, §2.5, §2.7.4, §2.7.5, §2.7.8, §4.1, §4.2, §5, §6)

Proves:
1. Exact bidirectional `*_iff` equivalences for all 5 `DeviceProfile` executable/declarative pairs
   (`offeredFeaturesValid_iff`, `acceptedFeaturesValid_iff`, `queueCountValid_iff`,
    `pciConfigValid_iff`, `mmioConfigValid_iff`).
2. Bitwise feature-mask inclusion and transport-bridge consequences
   (`allowedFeaturesMask_subset_transport`, `offeredFeaturesValid_implies_transport`,
    `accepted_subset_offered_preserves_profile`).
3. Universal `execDeviceProtocolChain` safety & representation-independence theorems holding
   for every Chapter 5 `DeviceProtocol σ`:
   - `execDeviceProtocolChain_fault_preserves_mem`
   - `execDeviceProtocolChain_writes_confined`
   - `execDeviceProtocolChain_preserves_readable`
   - `execDeviceProtocolChain_usedLen_sound`
   - `execDeviceProtocolChain_writable_framing_independent`
   - `execDeviceProtocolChain_full_framing_independent`
-/

module

public import LeanVirtio.Spec.Device.Framework
public import LeanVirtio.Proofs.Lifecycle
public import LeanVirtio.Proofs.Transport.Pci
public import LeanVirtio.Proofs.Transport.Mmio
public import LeanVirtio.Proofs.Virtqueue.Consumer.Contracts
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Bitwise Feature-Mask & List-Indexing Helper Lemmas -/

/-- Bitwise mask inclusion is transitive: `(a &&& b) = a` and `(b &&& c) = b` imply `(a &&& c) = a`. -/
theorem nat_and_subset_trans {a b c : Nat}
    (hab : (a &&& b) = a) (hbc : (b &&& c) = b) : (a &&& c) = a := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h1 := congrArg (fun n => n.testBit i) hab
  have h2 := congrArg (fun n => n.testBit i) hbc
  simp only [Nat.testBit_and] at h1 h2 ⊢
  cases ha : a.testBit i
  · simp
  · rw [ha] at h1
    cases hb : b.testBit i
    · simp [hb] at h1
    · rw [hb] at h2
      cases hc : c.testBit i
      · simp [hc] at h2
      · rfl

/-- Bitwise mask inclusion transfers bit membership: `(a &&& b) = a → a.testBit i → b.testBit i`. -/
theorem nat_and_subset_testBit {a b : Nat} (h : (a &&& b) = a) (i : Nat)
    (ha : a.testBit i = true) : b.testBit i = true := by
  have hi := congrArg (fun n => n.testBit i) h
  simp only [Nat.testBit_and, ha, Bool.true_and] at hi
  exact hi

/-- Characterization of `hasFeatureBit mask idx = true` in terms of `Nat.testBit`. -/
theorem hasFeatureBit_iff_testBit (mask idx : Nat) :
    hasFeatureBit mask idx = true ↔ mask.testBit idx = true := by
  unfold hasFeatureBit featureBit
  constructor
  · intro h
    cases hF : mask.testBit idx with
    | true => rfl
    | false =>
      have hZero : (mask &&& (1 <<< idx)) = 0 := by
        apply Nat.eq_of_testBit_eq
        intro j
        simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
        by_cases hj : j = idx
        · subst hj; simp [hF]
        · by_cases hge : idx ≤ j
          · have hlt : 1 < 2 ^ (j - idx) := by
              have : 2 ^ 1 ≤ 2 ^ (j - idx) := Nat.pow_le_pow_right (by decide) (by omega)
              omega
            have h1 : (1 : Nat).testBit (j - idx) = false := Nat.testBit_lt_two_pow hlt
            simp [hge, h1]
          · simp [hge]
      simp [hZero] at h
  · intro hT
    have hNe : (mask &&& (1 <<< idx)) ≠ 0 := by
      intro hEq
      have hi := congrArg (fun n => n.testBit idx) hEq
      simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit, hT,
        Nat.le_refl, decide_true, Nat.sub_self, Bool.true_and] at hi
      exact Bool.noConfusion hi
    simp [bne_iff_ne, hNe]

/-- Every bit in `transportReservedFeaturesMask kind sriovCap` is permitted by Phase 2
    `Transport.allowedFeaturesMask kind sriovCap` (§2.2, §6). -/
theorem transportReservedFeaturesMask_subset_allowedFeaturesMask
    (kind : TransportKind) (sriovCap : Bool) :
    (transportReservedFeaturesMask kind sriovCap &&&
      Transport.allowedFeaturesMask kind sriovCap) =
      transportReservedFeaturesMask kind sriovCap := by
  cases kind <;> cases sriovCap <;> decide

/-- Every bit in `deviceSpecificFeatureSlotMask` is permitted by Phase 2
    `Transport.allowedFeaturesMask kind sriovCap` (§2.2). -/
theorem deviceSpecificFeatureSlotMask_subset_allowedFeaturesMask
    (kind : TransportKind) (sriovCap : Bool) :
    (deviceSpecificFeatureSlotMask &&& Transport.allowedFeaturesMask kind sriovCap) =
      deviceSpecificFeatureSlotMask := by
  cases kind <;> cases sriovCap <;> decide

/-- Exact §2.2 bit characterization of `deviceSpecificFeatureSlotMask`:
    a feature bit index `i` lies in the device-specific allocation iff `i < 24` or `50 ≤ i ≤ 127` (§2.2). -/
theorem deviceSpecificFeatureSlotMask_testBit_iff (i : Nat) :
    deviceSpecificFeatureSlotMask.testBit i = true ↔ i < 24 ∨ (50 ≤ i ∧ i ≤ 127) := by
  by_cases hi : i < 128
  · have hFin : ∀ k : Fin 128,
        deviceSpecificFeatureSlotMask.testBit k.val = true ↔
          k.val < 24 ∨ (50 ≤ k.val ∧ k.val ≤ 127) := by
      decide
    exact hFin ⟨i, hi⟩
  · have hLt : deviceSpecificFeatureSlotMask < 2 ^ i := by
      have h128 : deviceSpecificFeatureSlotMask < 2 ^ 128 := by decide
      have hPow : 2 ^ 128 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [Nat.testBit_lt_two_pow hLt]
    simp only [Bool.false_eq_true, false_iff, not_or, not_and]
    omega

/-- Every feature bit permitted by any `DeviceProfile` is also permitted by Phase 2
    `Transport.allowedFeaturesMask` (§2.2, §6). -/
theorem DeviceProfile.allowedFeaturesMask_subset_transport
    (p : DeviceProfile) (kind : TransportKind) (sriovCap : Bool) :
    (p.allowedFeaturesMask kind sriovCap &&& Transport.allowedFeaturesMask kind sriovCap) =
      p.allowedFeaturesMask kind sriovCap := by
  apply Nat.eq_of_testBit_eq
  intro i
  unfold DeviceProfile.allowedFeaturesMask
  simp only [Nat.testBit_and, Nat.testBit_or]
  have hSlot := congrArg (fun n => n.testBit i)
    (deviceSpecificFeatureSlotMask_subset_allowedFeaturesMask kind sriovCap)
  have hRes := congrArg (fun n => n.testBit i)
    (transportReservedFeaturesMask_subset_allowedFeaturesMask kind sriovCap)
  simp only [Nat.testBit_and] at hSlot hRes
  cases hd : p.definedDeviceFeatures.testBit i <;>
  cases hs : deviceSpecificFeatureSlotMask.testBit i <;>
  cases hr : (transportReservedFeaturesMask kind sriovCap).testBit i <;>
  cases ha : (Transport.allowedFeaturesMask kind sriovCap).testBit i <;>
  simp_all

/-- Exact equivalence between membership in `xs.take k` and bounded index access `i < k`. -/
private theorem mem_take_iff_getElem? {α : Type} (xs : List α) (k : Nat) (x : α) :
    x ∈ xs.take k ↔ ∃ i, i < k ∧ xs[i]? = some x := by
  induction xs generalizing k with
  | nil => simp
  | cons hd tl ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.take_succ_cons, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨i, hi, hget⟩)
        · exact ⟨0, Nat.succ_pos k', rfl⟩
        · exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩
      · rintro ⟨i, hi, hget⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          exact Or.inl hget.symm
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hget
          exact Or.inr ⟨i', Nat.lt_of_succ_lt_succ hi, hget⟩

/-! ## 2. Bidirectional `*_iff` Equivalences for `DeviceProfile` (§2.2, §2.5, §4.1, §4.2, §5, §6) -/

/-- `exec ↔ decl` equivalence for `DeviceProfile.offeredFeaturesValid` (§2.2.2, §6.2). -/
theorem DeviceProfile.offeredFeaturesValid_iff
    (p : DeviceProfile) (kind : TransportKind) (offered : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) :
    p.offeredFeaturesValid kind offered extraDeps sriovCap = true ↔
      DeviceProfileOfferedFeaturesProp p kind offered extraDeps sriovCap := by
  unfold DeviceProfile.offeredFeaturesValid DeviceProfile.featureMaskValid
  simp only [Bool.and_eq_true, beq_iff_eq, featureDepsSatisfied_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- `exec ↔ decl` equivalence for `DeviceProfile.acceptedFeaturesValid` (§2.2.1, §6.1). -/
theorem DeviceProfile.acceptedFeaturesValid_iff
    (p : DeviceProfile) (kind : TransportKind) (offered accepted : Nat)
    (extraDeps : List FeatureDep := []) (sriovCap : Bool := true) :
    p.acceptedFeaturesValid kind offered accepted extraDeps sriovCap = true ↔
      DeviceProfileAcceptedFeaturesProp p kind offered accepted extraDeps sriovCap := by
  unfold DeviceProfile.acceptedFeaturesValid DeviceProfile.featureMaskValid
  simp only [Bool.and_eq_true, beq_iff_eq, featureDepsSatisfied_iff]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- `exec ↔ decl` equivalence for `DeviceProfile.queueCountValid` (§2.6, §2.7, §2.8, §5). -/
theorem DeviceProfile.queueCountValid_iff
    (p : DeviceProfile) (queueMaxSizes : List Nat) :
    p.queueCountValid queueMaxSizes = true ↔
      DeviceProfileQueueCountProp p queueMaxSizes := by
  unfold DeviceProfile.queueCountValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨hMin, hU16⟩, hMax⟩, hTake⟩, hAll⟩
    refine ⟨hMin, hU16, ?_, ?_, hAll⟩
    · intro maxQ hEq
      rw [hEq] at hMax
      simpa using hMax
    · intro i hi sz hget
      exact hTake sz ((mem_take_iff_getElem? queueMaxSizes p.minQueues sz).mpr ⟨i, hi, hget⟩)
  · rintro ⟨hMin, hU16, hMax, hReq, hAll⟩
    refine ⟨⟨⟨⟨hMin, hU16⟩, ?_⟩, ?_⟩, hAll⟩
    · cases hEq : p.maxQueues with
      | none => rfl
      | some maxQ => simpa using hMax maxQ hEq
    · intro sz hMem
      rcases (mem_take_iff_getElem? queueMaxSizes p.minQueues sz).mp hMem with ⟨i, hi, hget⟩
      exact hReq i hi sz hget

/-- `exec ↔ decl` equivalence for `DeviceProfile.pciConfigValid` (§4.1.4.3.1, §4.1.4.4.1, §5, §6). -/
theorem DeviceProfile.pciConfigValid_iff
    (p : DeviceProfile) (cfg : PciDeviceConfig) :
    p.pciConfigValid cfg = true ↔ DeviceProfilePciConfigProp p cfg := by
  unfold DeviceProfile.pciConfigValid
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.all_eq_true, DeviceProfile.offeredFeaturesValid_iff, DeviceProfile.queueCountValid_iff,
    pciNotifyCapWF_iff, pciAdminVqConfigValid_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨hId, hFeat⟩, hQ⟩, hU16⟩, hPow2⟩, hMin⟩, hNoEx⟩, hNotif⟩, hAdm⟩
    refine ⟨hId, hFeat, hQ, hU16, ?_, hMin, hNoEx, hNotif, hAdm⟩
    intro sz hMem
    rcases hPow2 sz hMem with (hZero | hPack) | hP2
    · exact Or.inl hZero
    · exact Or.inr (Or.inl hPack)
    · exact Or.inr (Or.inr hP2)
  · rintro ⟨hId, hFeat, hQ, hU16, hPow2, hMin, hNoEx, hNotif, hAdm⟩
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hId, hFeat⟩, hQ⟩, hU16⟩, ?_⟩, hMin⟩, hNoEx⟩, hNotif⟩, hAdm⟩
    intro sz hMem
    rcases hPow2 sz hMem with hZero | hPack | hP2
    · exact Or.inl (Or.inl hZero)
    · exact Or.inl (Or.inr hPack)
    · exact Or.inr hP2

/-- `exec ↔ decl` equivalence for `DeviceProfile.mmioConfigValid` (§4.2, §5, §6). -/
theorem DeviceProfile.mmioConfigValid_iff
    (p : DeviceProfile) (cfg : MmioDeviceConfig) :
    p.mmioConfigValid cfg = true ↔ DeviceProfileMmioConfigProp p cfg := by
  unfold DeviceProfile.mmioConfigValid
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    DeviceProfile.offeredFeaturesValid_iff, DeviceProfile.queueCountValid_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨hId, hMatch⟩, hFeat⟩, hQ⟩, hMin⟩, hNoEx⟩
    exact ⟨hId, hMatch, hFeat, hQ, hMin, hNoEx⟩
  · rintro ⟨hId, hMatch, hFeat, hQ, hMin, hNoEx⟩
    exact ⟨⟨⟨⟨⟨hId, hMatch⟩, hFeat⟩, hQ⟩, hMin⟩, hNoEx⟩

/-- Declarative unpacking of `DeviceProfile.wellFormed = true` into all 5 static OASIS profile
    hygiene invariants (§2.2, §2.5, §2.6, §4.1.2, §4.1.4.3.1, §5, §6). -/
theorem DeviceProfile.wellFormed_iff (p : DeviceProfile) :
    p.wellFormed = true ↔
      p.deviceId ≠ VIRTIO_DEV_ID_RESERVED ∧
      0 < p.minQueues ∧
      p.minQueues < U16_MOD ∧
      (∀ maxQ, p.maxQueues = some maxQ → p.minQueues ≤ maxQ ∧ maxQ < U16_MOD) ∧
      (p.definedDeviceFeatures &&& deviceSpecificFeatureSlotMask) = p.definedDeviceFeatures ∧
      (∀ dep ∈ p.deviceFeatureDeps,
        (p.allowedFeaturesMask .pci true).testBit dep.1 = true ∧
        (p.allowedFeaturesMask .pci true).testBit dep.2 = true) ∧
      (p.hasConfigSpace = false → p.minConfigSpaceSize = 0) := by
  unfold DeviceProfile.wellFormed
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨hId, hMinPos⟩, hMinLt⟩, hMax⟩, hFeat⟩, hDeps⟩, hCfg⟩
    refine ⟨hId, hMinPos, hMinLt, ?_, hFeat, hDeps, ?_⟩
    · intro maxQ hEq
      rw [hEq] at hMax
      simpa using hMax
    · intro hFalse
      rcases hCfg with hTrue | hZero
      · rw [hFalse] at hTrue; cases hTrue
      · exact hZero
  · rintro ⟨hId, hMinPos, hMinLt, hMax, hFeat, hDeps, hCfg⟩
    refine ⟨⟨⟨⟨⟨⟨hId, hMinPos⟩, hMinLt⟩, ?_⟩, hFeat⟩, hDeps⟩, ?_⟩
    · cases hEq : p.maxQueues with
      | none => rfl
      | some maxQ => simpa using hMax maxQ hEq
    · cases hHas : p.hasConfigSpace with
      | true => exact Or.inl rfl
      | false => exact Or.inr (hCfg hHas)

/-- Monotonicity of `allowedFeaturesMask` in `sriovCap`: any bit allowed with `sriovCap = false`
    is also allowed with `sriovCap = true` (§2.2, §6). -/
theorem DeviceProfile.allowedFeaturesMask_sriov_subset
    (p : DeviceProfile) (kind : TransportKind) (sriovCap : Bool) :
    (p.allowedFeaturesMask kind sriovCap &&& p.allowedFeaturesMask kind true) =
      p.allowedFeaturesMask kind sriovCap := by
  cases sriovCap with
  | true =>
    apply Nat.eq_of_testBit_eq
    intro i; simp
  | false =>
    apply Nat.eq_of_testBit_eq
    intro i
    unfold DeviceProfile.allowedFeaturesMask transportReservedFeaturesMask
    cases kind <;> simp only [Nat.testBit_and, Nat.testBit_or]
    · cases h1 : (p.definedDeviceFeatures &&& deviceSpecificFeatureSlotMask).testBit i <;>
      cases h2 : (featureBit VIRTIO_F_INDIRECT_DESC ||| featureBit VIRTIO_F_EVENT_IDX |||
        featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_ACCESS_PLATFORM |||
        featureBit VIRTIO_F_RING_PACKED ||| featureBit VIRTIO_F_IN_ORDER |||
        featureBit VIRTIO_F_ORDER_PLATFORM ||| featureBit VIRTIO_F_NOTIFICATION_DATA |||
        featureBit VIRTIO_F_RING_RESET ||| featureBit VIRTIO_F_SUSPEND).testBit i <;>
      cases h3 : (featureBit VIRTIO_F_NOTIF_CONFIG_DATA ||| featureBit VIRTIO_F_ADMIN_VQ).testBit i <;>
      cases h4 : (featureBit VIRTIO_F_SR_IOV).testBit i <;>
      simp_all [Nat.testBit_or]
    · simp

/-- Any transport-accepted feature mask for `p` automatically satisfies `p.lockFeaturesValid`
    (regardless of `offered`, `extraDeps`, or `sriovCap`), bridging PCI/MMIO `FEATURES_OK`
    transitions into `ProtocolReachable.lock`. -/
theorem DeviceProfile.acceptedFeaturesValid_implies_lockFeaturesValid
    {p : DeviceProfile} {kind : TransportKind} {offered accepted : Nat}
    {extraDeps : List FeatureDep} {sriovCap : Bool}
    (h : p.acceptedFeaturesValid kind offered accepted extraDeps sriovCap = true) :
    p.lockFeaturesValid kind accepted = true := by
  have hProp := (DeviceProfile.acceptedFeaturesValid_iff p kind offered accepted extraDeps sriovCap).mp h
  unfold DeviceProfile.lockFeaturesValid
  rw [DeviceProfile.acceptedFeaturesValid_iff]
  have hSubTrue : (accepted &&& p.allowedFeaturesMask kind true) = accepted :=
    nat_and_subset_trans hProp.profile_allowed (p.allowedFeaturesMask_sriov_subset kind sriovCap)
  refine ⟨hProp.accepts_version_1, hSubTrue, hSubTrue, ?_⟩
  intro dep hMem
  simp only [List.append_nil] at hMem
  exact hProp.deps_satisfied dep (List.mem_append_left extraDeps hMem)

/-- `exec ↔ decl` equivalence for `DeviceSpec.pciConfigValid` (§4.1, §5). -/
theorem DeviceSpec.pciConfigValid_iff {Cfg St : Type}
    {d : DeviceSpec Cfg St}
    {ConfigValid : Cfg → Prop}
    {TransportConfigCompat : Cfg → Nat → List Nat → Nat → Prop}
    (hCfg : ∀ cfg, d.configValid cfg = true ↔ ConfigValid cfg)
    (hCompat : ∀ cfg off qm sz,
      d.transportConfigCompat cfg off qm sz = true ↔ TransportConfigCompat cfg off qm sz)
    (cfg : Cfg) (pciCfg : PciDeviceConfig) :
    d.pciConfigValid cfg pciCfg = true ↔
      DeviceSpecPciConfigProp d ConfigValid TransportConfigCompat cfg pciCfg := by
  unfold DeviceSpec.pciConfigValid
  simp only [Bool.and_eq_true, hCfg, DeviceProfile.pciConfigValid_iff, hCompat]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- `exec ↔ decl` equivalence for `DeviceSpec.mmioConfigValid` (§4.2, §5). -/
theorem DeviceSpec.mmioConfigValid_iff {Cfg St : Type}
    {d : DeviceSpec Cfg St}
    {ConfigValid : Cfg → Prop}
    {TransportConfigCompat : Cfg → Nat → List Nat → Nat → Prop}
    (hCfg : ∀ cfg, d.configValid cfg = true ↔ ConfigValid cfg)
    (hCompat : ∀ cfg off qm sz,
      d.transportConfigCompat cfg off qm sz = true ↔ TransportConfigCompat cfg off qm sz)
    (cfg : Cfg) (mmioCfg : MmioDeviceConfig) :
    d.mmioConfigValid cfg mmioCfg = true ↔
      DeviceSpecMmioConfigProp d ConfigValid TransportConfigCompat cfg mmioCfg := by
  unfold DeviceSpec.mmioConfigValid
  simp only [Bool.and_eq_true, hCfg, DeviceProfile.mmioConfigValid_iff, hCompat]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-! ## 3. Downstream `DeviceProfile` Transport-Bridge Consequences (§2.2, §4.1.2, §5, §6) -/

/-- Any device-profile-valid offered feature mask automatically satisfies Phase 2's
    transport-level `DeviceOfferedFeaturesProp` (§2.2.2, §6.2). -/
theorem DeviceProfile.offeredFeaturesValid_implies_transport
    {p : DeviceProfile} {kind : TransportKind} {offered : Nat}
    {extraDeps : List FeatureDep} {sriovCap : Bool}
    (h : DeviceProfileOfferedFeaturesProp p kind offered extraDeps sriovCap) :
    DeviceOfferedFeaturesProp kind offered (p.deviceFeatureDeps ++ extraDeps) sriovCap :=
  ⟨h.offers_version_1,
   nat_and_subset_trans h.profile_allowed (p.allowedFeaturesMask_subset_transport kind sriovCap),
   h.deps_satisfied⟩

/-- Bitwise transitivity theorem (§2.2.1, §2.2.2): whenever a device offers only
    device-profile-valid features (`DeviceProfileOfferedFeaturesProp`), EVERY transport-valid
    driver-accepted subset (`DriverAcceptedFeaturesProp`) is automatically device-profile-valid
    (`DeviceProfileAcceptedFeaturesProp`), so NO undefined device-specific bit can ever be negotiated. -/
theorem DeviceProfile.accepted_subset_offered_preserves_profile
    {p : DeviceProfile} {kind : TransportKind} {offered accepted : Nat}
    {extraDeps : List FeatureDep} {sriovCap : Bool}
    (hOff : DeviceProfileOfferedFeaturesProp p kind offered extraDeps sriovCap)
    (hAcc : DriverAcceptedFeaturesProp kind offered accepted (p.deviceFeatureDeps ++ extraDeps) sriovCap) :
    DeviceProfileAcceptedFeaturesProp p kind offered accepted extraDeps sriovCap :=
  ⟨hAcc.accepts_version_1,
   hAcc.subset_of_offered,
   nat_and_subset_trans hAcc.subset_of_offered hOff.profile_allowed,
   hAcc.deps_satisfied⟩

/-- Downstream PCI/MMIO profile configuration consequences (§4.1.2, §4.2.2, §5):
    valid device profile configs guarantee non-reserved Device ID (`pciModernDeviceId > 0x1040`),
    non-empty required queue slots within `MAX_QUEUE_SIZE`, and transport-valid offered features. -/
theorem DeviceProfile.config_consequences
    {p : DeviceProfile} {pciCfg : PciDeviceConfig} {mmioCfg : MmioDeviceConfig}
    (hPci : DeviceProfilePciConfigProp p pciCfg)
    (hMmio : DeviceProfileMmioConfigProp p mmioCfg) :
    PCI_MODERN_DEVICE_ID_BASE < pciModernDeviceId p.deviceId ∧
    PCI_VENDOR_ID_VIRTIO = 0x1AF4 ∧
    mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER ∧
    DeviceOfferedFeaturesProp .pci pciCfg.offeredFeatures (p.deviceFeatureDeps ++ pciCfg.featureDeps) pciCfg.sriovCap ∧
    DeviceOfferedFeaturesProp .mmio mmioCfg.offeredFeatures (p.deviceFeatureDeps ++ mmioCfg.featureDeps) false ∧
    (p.hasConfigSpace = false → pciCfg.configSpaceSize = 0 ∧ mmioCfg.configSpaceSize = 0) := by
  have hPos : 0 < p.deviceId := by
    have hNe : p.deviceId ≠ 0 := hPci.valid_device_id
    omega
  refine ⟨by unfold pciModernDeviceId PCI_MODERN_DEVICE_ID_BASE; omega,
          rfl,
          by intro h; have := hMmio.device_id_match; simp [h, MMIO_DEVICE_ID_PLACEHOLDER] at this; exact hMmio.valid_device_id this.symm,
          DeviceProfile.offeredFeaturesValid_implies_transport hPci.offered_features,
          DeviceProfile.offeredFeaturesValid_implies_transport hMmio.offered_features,
          ?_⟩
  intro hNoCfg
  have hP0 : pciCfg.configSpaceSize = 0 := by
    rcases hPci.no_extra_config with hT | hZ
    · simp [hNoCfg] at hT
    · exact hZ
  have hM0 : mmioCfg.configSpaceSize = 0 := by
    rcases hMmio.no_extra_config with hT | hZ
    · simp [hNoCfg] at hT
    · exact hZ
  exact ⟨hP0, hM0⟩

/-- §4.1.4.3.1, §2.7: Any PCI device configuration accepted by `DeviceProfile.pciConfigValid`
    without `VIRTIO_F_RING_PACKED` MUST have power-of-two default `queue_size` for every
    present queue (`sz > 0`), and `num_queues < 2^16`. -/
theorem DeviceProfile.pciConfigValid_split_requires_pow2
    {p : DeviceProfile} {cfg : PciDeviceConfig}
    (hPci : DeviceProfilePciConfigProp p cfg)
    (hNoPacked : hasFeatureBit cfg.offeredFeatures VIRTIO_F_RING_PACKED = false) :
    cfg.queueMaxSizes.length < U16_MOD ∧
    (∀ sz ∈ cfg.queueMaxSizes, 0 < sz → isPowerOfTwo sz = true) := by
  refine ⟨hPci.pci_num_queues_u16, ?_⟩
  intro sz hMem hPos
  rcases hPci.split_pow2_max_sizes sz hMem with hZero | hPack | hPow2
  · omega
  · rw [hNoPacked] at hPack; cases hPack
  · exact hPow2

private theorem pci_admin_vq_readbacks_and_bounds
    {p : DeviceProfile} {cfg : PciDeviceConfig} {st : PciState}
    (hCfg : p.pciConfigValid cfg = true)
    (hInv : PciInv cfg st)
    (hAdmin : hasFeatureBit st.driverFeatures VIRTIO_F_ADMIN_VQ = true)
    (hLocked : st.featuresLocked = true) :
    stepPci cfg st (.driver (.readCommon (pciCommonOffset .adminQueueIndex) 2)) =
      .readOk cfg.adminQueueIndex.toNat st ∧
    stepPci cfg st (.driver (.readCommon (pciCommonOffset .numQueues) 2)) =
      .readOk st.queues.length st ∧
    stepPci cfg st (.driver (.readCommon (pciCommonOffset .adminQueueNum) 2)) =
      .readOk cfg.adminQueueNum.toNat st ∧
    st.queues.length ≤ cfg.adminQueueIndex.toNat ∧
    cfg.adminQueueIndex.toNat + cfg.adminQueueNum.toNat ≤ U16_MOD := by
  have hPci := (DeviceProfile.pciConfigValid_iff p cfg).mp hCfg
  have hAcc :=
    (driverAcceptedFeaturesValid_iff .pci cfg.offeredFeatures st.driverFeatures
      cfg.featureDeps cfg.sriovCap).mp (hInv.2.2.1 hLocked).2
  have hOffered : hasFeatureBit cfg.offeredFeatures VIRTIO_F_ADMIN_VQ = true :=
    (hasFeatureBit_iff_testBit _ _).mpr
      (nat_and_subset_testBit hAcc.subset_of_offered VIRTIO_F_ADMIN_VQ
        ((hasFeatureBit_iff_testBit _ _).mp hAdmin))
  have ⟨hGe, hSum⟩ := hPci.admin_vq_ok hOffered
  have hLen := hInv.1
  have hOffIdx : pciCommonOffset .adminQueueIndex = 0x3C := by decide
  have hOffNumQ : pciCommonOffset .numQueues = 0x12 := by decide
  have hOffNum : pciCommonOffset .adminQueueNum = 0x3E := by decide
  refine ⟨?_, ?_, ?_, by omega, hSum⟩
  · simp [stepPci, stepPciReadCommon, hOffIdx, hAdmin, hLocked]
  · simp [stepPci, stepPciReadCommon, hOffNumQ]
  · simp [stepPci, stepPciReadCommon, hOffNum, hAdmin, hLocked]

/-- §4.1.4.3.1: Once `VIRTIO_F_ADMIN_VQ` is negotiated and locked on a PCI configuration accepted
    by `DeviceProfile.pciConfigValid`, the driver's `admin_queue_index` readback is equal to or
    greater than its `num_queues` readback. -/
@[oasis "pci.common.admin_vq_bounds" refinement]
theorem DeviceProfile.pci_admin_queue_index_ge_num_queues
    {p : DeviceProfile} {cfg : PciDeviceConfig} {st : PciState}
    (hCfg : p.pciConfigValid cfg = true)
    (hInv : PciInv cfg st)
    (hAdmin : hasFeatureBit st.driverFeatures VIRTIO_F_ADMIN_VQ = true)
    (hLocked : st.featuresLocked = true) :
    ∃ adminIdx numQueues afterIdx afterCount,
      stepPci cfg st (.driver (.readCommon (pciCommonOffset .adminQueueIndex) 2)) = .readOk adminIdx afterIdx ∧
      stepPci cfg st (.driver (.readCommon (pciCommonOffset .numQueues) 2)) = .readOk numQueues afterCount ∧
      numQueues ≤ adminIdx := by
  obtain ⟨hReadIdx, hReadNumQ, _, hGe, _⟩ :=
    pci_admin_vq_readbacks_and_bounds hCfg hInv hAdmin hLocked
  exact ⟨cfg.adminQueueIndex.toNat, st.queues.length, st, st, hReadIdx, hReadNumQ, hGe⟩

/-- §4.1.4.3.1: Once `VIRTIO_F_ADMIN_VQ` is negotiated and locked on a PCI configuration accepted
    by `DeviceProfile.pciConfigValid`, the driver's `admin_queue_num` readback is at most
    `0x10000 - admin_queue_index` as observed via `stepPci` readbacks. -/
@[oasis "pci.common.admin_vq_bounds" refinement]
theorem DeviceProfile.pci_admin_queue_num_le_u16_sub_index
    {p : DeviceProfile} {cfg : PciDeviceConfig} {st : PciState}
    (hCfg : p.pciConfigValid cfg = true)
    (hInv : PciInv cfg st)
    (hAdmin : hasFeatureBit st.driverFeatures VIRTIO_F_ADMIN_VQ = true)
    (hLocked : st.featuresLocked = true) :
    ∃ adminIdx adminNum afterIdx afterCount,
      stepPci cfg st (.driver (.readCommon (pciCommonOffset .adminQueueIndex) 2)) = .readOk adminIdx afterIdx ∧
      stepPci cfg st (.driver (.readCommon (pciCommonOffset .adminQueueNum) 2)) = .readOk adminNum afterCount ∧
      adminNum ≤ 0x10000 - adminIdx := by
  obtain ⟨hReadIdx, _, hReadNum, _, hSum⟩ :=
    pci_admin_vq_readbacks_and_bounds hCfg hInv hAdmin hLocked
  refine ⟨cfg.adminQueueIndex.toNat, cfg.adminQueueNum.toNat, st, st, hReadIdx, hReadNum, ?_⟩
  simp only [U16_MOD] at hSum
  omega

/-- Non-vacuity witness exercising both §4.1.4.3.1 `VIRTIO_F_ADMIN_VQ` readback bounds on
    validated PCI configurations at the tight lower (`num_queues = admin_queue_index = 2`) and
    upper (`admin_queue_num = 0x10000 - 0xFFFF = 1`) boundaries after negotiation. -/
private example :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_ADMIN_VQ
    let p : DeviceProfile := { deviceId := 1, minQueues := 2, maxQueues := some 2 }
    let mkCfg (idx num : BitVec 16) : PciDeviceConfig :=
      { offeredFeatures := feats
        queueMaxSizes := [16, 32]
        ram := { ranges := [] }
        configSpaceSize := 0
        sriovCap := false
        adminQueueIndex := idx
        adminQueueNum := num }
    let setup : List PciAction :=
      [ .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_ACK.toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_DRIVER.toNat)
      , .driver (.writeCommon (pciCommonOffset .driverFeatureSelect) 4 1)
      , .driver (.writeCommon (pciCommonOffset .driverFeature) 4 (featureWord feats 1).toNat)
      , .driver (.writeCommon (pciCommonOffset .deviceStatus) 1 STATUS_INIT_FEATURES_OK.toNat) ]
    let cfgLo := mkCfg 2#16 1#16
    let stLo := (runPciTrace cfgLo (initPciState cfgLo) setup).1
    let cfgHi := mkCfg 0xFFFF#16 1#16
    let stHi := (runPciTrace cfgHi (initPciState cfgHi) setup).1
    p.pciConfigValid cfgLo = true ∧
    PciInv cfgLo stLo ∧
    hasFeatureBit stLo.driverFeatures VIRTIO_F_ADMIN_VQ = true ∧
    stLo.featuresLocked = true ∧
    stepPci cfgLo stLo (.driver (.readCommon (pciCommonOffset .numQueues) 2)) = .readOk 2 stLo ∧
    stepPci cfgLo stLo (.driver (.readCommon (pciCommonOffset .adminQueueIndex) 2)) = .readOk 2 stLo ∧
    stepPci cfgLo stLo (.driver (.readCommon (pciCommonOffset .adminQueueNum) 2)) = .readOk 1 stLo ∧
    p.pciConfigValid cfgHi = true ∧
    PciInv cfgHi stHi ∧
    hasFeatureBit stHi.driverFeatures VIRTIO_F_ADMIN_VQ = true ∧
    stHi.featuresLocked = true ∧
    stepPci cfgHi stHi (.driver (.readCommon (pciCommonOffset .adminQueueIndex) 2)) = .readOk 0xFFFF stHi ∧
    stepPci cfgHi stHi (.driver (.readCommon (pciCommonOffset .adminQueueNum) 2)) = .readOk 1 stHi := by
  exact ⟨by decide, T_pci_trace_preserves_inv _ _, by decide, by decide, by decide, by decide,
    by decide, by decide, T_pci_trace_preserves_inv _ _, by decide, by decide, by decide, by decide⟩

/-! ## 4. Universal `execDeviceProtocolChain` Safety, Bounds & Framing Theorems (§2.7.4, §2.7.5, §2.7.8) -/

/-- Exact characterization of `.deferred` outcomes from `execDeviceProtocolChain`. -/
theorem execDeviceProtocolChain_deferred_of_false {σ : Type}
    (proto : DeviceProtocol σ) (st : σ) (mem : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange)
    (hStart : proto.canStart st qIdx = false) :
    execDeviceProtocolChain proto st mem qIdx readable writable = .deferred st mem := by
  unfold execDeviceProtocolChain
  simp [hStart]

/-- Any `.deferred` outcome preserves state and memory untouched and implies `canStart = false`. -/
theorem execDeviceProtocolChain_deferred_inv {σ : Type}
    (proto : DeviceProtocol σ) (st st' : σ) (mem mem' : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange)
    (h : execDeviceProtocolChain proto st mem qIdx readable writable = .deferred st' mem') :
    st' = st ∧ mem' = mem ∧ proto.canStart st qIdx = false := by
  unfold execDeviceProtocolChain at h
  cases hStart : proto.canStart st qIdx with
  | false =>
    simp only [hStart, Bool.not_false, ↓reduceIte] at h
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | true =>
    simp only [hStart, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    cases hRes : proto.handleChain st qIdx (readByteStream mem readable) (!readable.isEmpty)
        (!writable.isEmpty) (totalRangeBytes writable) with
    | fault s r => simp [hRes] at h
    | complete s resp =>
      simp only [hRes] at h
      split at h
      · cases h
      · split at h <;> cases h

/-- A completing `execDeviceProtocolChain` implies `proto.canStart st qIdx = true`. -/
theorem execDeviceProtocolChain_completed_canStart {σ : Type}
    (proto : DeviceProtocol σ) (st st' : σ) (mem mem' : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange) (usedLen : Nat)
    (h : execDeviceProtocolChain proto st mem qIdx readable writable = .completed st' mem' usedLen) :
    proto.canStart st qIdx = true := by
  cases hStart : proto.canStart st qIdx with
  | true => rfl
  | false =>
    rw [execDeviceProtocolChain_deferred_of_false proto st mem qIdx readable writable hStart] at h
    cases h

/-- A faulting `execDeviceProtocolChain` implies `proto.canStart st qIdx = true`. -/
theorem execDeviceProtocolChain_fault_canStart {σ : Type}
    (proto : DeviceProtocol σ) (st st' : σ) (mem mem' : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange) (reason : DeviceFaultReason)
    (h : execDeviceProtocolChain proto st mem qIdx readable writable = .faulted st' mem' reason) :
    proto.canStart st qIdx = true := by
  cases hStart : proto.canStart st qIdx with
  | true => rfl
  | false =>
    rw [execDeviceProtocolChain_deferred_of_false proto st mem qIdx readable writable hStart] at h
    cases h

/-- A faulting `execDeviceProtocolChain` NEVER modifies a single byte of guest memory (§2.7.5.1). -/
theorem execDeviceProtocolChain_fault_preserves_mem {σ : Type}
    (proto : DeviceProtocol σ) (st st' : σ) (mem mem' : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange) (reason : DeviceFaultReason)
    (h : execDeviceProtocolChain proto st mem qIdx readable writable = .faulted st' mem' reason) :
    mem' = mem := by
  have hStart := execDeviceProtocolChain_fault_canStart proto st st' mem mem' qIdx readable writable reason h
  unfold execDeviceProtocolChain at h
  simp only [hStart, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hRes : proto.handleChain st qIdx (readByteStream mem readable) (!readable.isEmpty)
      (!writable.isEmpty) (totalRangeBytes writable) with
  | fault s r =>
    simp only [hRes] at h
    cases h
    rfl
  | complete s resp =>
    simp only [hRes] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h

/-- Exact `ConsumerUsedLenSound` & memory-write characterization of any completed
    `execDeviceProtocolChain` (§2.7.8.2, §2.8.4). -/
theorem execDeviceProtocolChain_usedLen_sound {σ : Type}
    (proto : DeviceProtocol σ) (st st' : σ) (mem mem' : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange) (usedLen : Nat)
    (h : execDeviceProtocolChain proto st mem qIdx readable writable = .completed st' mem' usedLen) :
    ∃ respBytes : List UInt8,
      proto.handleChain st qIdx (readByteStream mem readable) (!readable.isEmpty)
        (!writable.isEmpty) (totalRangeBytes writable) = .complete st' respBytes ∧
      ConsumerUsedLenSound writable respBytes usedLen ∧
      mem' = writeConsumerStream mem writable respBytes := by
  have hStart := execDeviceProtocolChain_completed_canStart proto st st' mem mem' qIdx readable writable usedLen h
  unfold execDeviceProtocolChain at h
  simp only [hStart, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  cases hRes : proto.handleChain st qIdx (readByteStream mem readable) (!readable.isEmpty)
      (!writable.isEmpty) (totalRangeBytes writable) with
  | fault s r =>
    simp only [hRes] at h
    cases h
  | complete s resp =>
    simp only [hRes] at h
    split at h
    · cases h
    · rename_i hNotGt
      split at h
      · cases h
      · rename_i hNotGe
        cases h
        exact ⟨resp, rfl, ⟨rfl, Nat.not_lt.mp hNotGt, Nat.not_le.mp hNotGe⟩, rfl⟩

/-- Spatial write confinement for ALL Chapter 5 devices (§2.7.5.1, §2.7.8.2, §2.8.15):
    `execDeviceProtocolChain` modifies ONLY addresses within `(flatRanges writable).take usedLen`,
    leaving every address beyond `usedLen` and every address outside `flatRanges writable` intact. -/
theorem execDeviceProtocolChain_writes_confined {σ : Type}
    (proto : DeviceProtocol σ) (st st' : σ) (mem mem' : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange) (usedLen : Nat)
    (h : execDeviceProtocolChain proto st mem qIdx readable writable = .completed st' mem' usedLen) :
    (∀ a, a ∉ (flatRanges writable).take usedLen → mem' a = mem a) ∧
    (∀ a, a ∉ flatRanges writable → mem' a = mem a) := by
  rcases execDeviceProtocolChain_usedLen_sound proto st st' mem mem' qIdx readable writable usedLen h with
    ⟨resp, _, hSound, rfl⟩
  have hEqLen : usedLen = resp.length := hSound.exact_used_len
  constructor
  · intro a ha
    unfold writeConsumerStream
    rw [hEqLen] at ha
    exact writeConsumerBytes_prefix_frame mem (flatRanges writable) resp a ha
  · intro a ha
    unfold writeConsumerStream
    exact writeConsumerBytes_frame mem (flatRanges writable) resp a ha

/-- Readable-buffer immutability for ALL Chapter 5 devices (§2.7.5.1, §2.8.15):
    whenever `readable` and `writable` are pairwise `GuestRange.disjoint`, `execDeviceProtocolChain`
    preserves `readByteStream _ readable` intact across `.completed`, `.faulted`, and `.deferred` outcomes. -/
theorem execDeviceProtocolChain_preserves_readable {σ : Type}
    (proto : DeviceProtocol σ) (st : σ) (mem : ByteMem)
    (qIdx : Nat) (readable writable : List GuestRange)
    (hDisj : ∀ r ∈ readable, ∀ w ∈ writable, GuestRange.disjoint r w) :
    match execDeviceProtocolChain proto st mem qIdx readable writable with
    | .completed _ mem' _ => readByteStream mem' readable = readByteStream mem readable
    | .faulted _ mem' _   => readByteStream mem' readable = readByteStream mem readable
    | .deferred _ mem'    => readByteStream mem' readable = readByteStream mem readable := by
  cases hOut : execDeviceProtocolChain proto st mem qIdx readable writable with
  | completed st' mem' usedLen =>
    have hConf := (execDeviceProtocolChain_writes_confined proto st st' mem mem' qIdx readable writable usedLen hOut).2
    unfold readByteStream
    apply List.map_congr_left
    intro a haRead
    apply hConf a
    intro haWrite
    exact (Strong.T2_pairwise_disjoint_iff_flatRanges_disjoint readable writable).mp hDisj a haRead haWrite
  | faulted st' mem' reason =>
    have hMem := execDeviceProtocolChain_fault_preserves_mem proto st st' mem mem' qIdx readable writable reason hOut
    rw [hMem]
  | deferred st' mem' =>
    have hMem := (execDeviceProtocolChain_deferred_inv proto st st' mem mem' qIdx readable writable hOut).2.1
    rw [hMem]

/-- Writable-buffer scatter-gather framing independence for ALL Chapter 5 devices (§2.7.4.1):
    any two writable segmentations `w1, w2` agreeing on emptiness (`w1.isEmpty = w2.isEmpty`)
    with `FramingEquiv w1 w2` yield identical `execDeviceProtocolChain` outcomes and guest byte memory. -/
theorem execDeviceProtocolChain_writable_framing_independent {σ : Type}
    (proto : DeviceProtocol σ) (st : σ) (mem : ByteMem)
    (qIdx : Nat) (readable w1 w2 : List GuestRange)
    (hWEmpty : w1.isEmpty = w2.isEmpty)
    (hW : FramingEquiv w1 w2) :
    execDeviceProtocolChain proto st mem qIdx readable w1 =
      execDeviceProtocolChain proto st mem qIdx readable w2 := by
  have hCap : totalRangeBytes w1 = totalRangeBytes w2 := FramingEquiv.totalRangeBytes_eq hW
  unfold execDeviceProtocolChain writeConsumerStream
  simp only [FramingEquiv] at hW
  rw [hWEmpty, hCap, hW]

/-- Full two-sided scatter-gather framing independence (§2.7.4.1) whenever `r1`/`r2` and `w1`/`w2`
    agree on emptiness, `FramingEquiv r1 r2`, and `FramingEquiv w1 w2`. -/
theorem execDeviceProtocolChain_full_framing_independent {σ : Type}
    (proto : DeviceProtocol σ) (st : σ) (mem : ByteMem)
    (qIdx : Nat) (r1 r2 w1 w2 : List GuestRange)
    (hREmpty : r1.isEmpty = r2.isEmpty)
    (hWEmpty : w1.isEmpty = w2.isEmpty)
    (hR : FramingEquiv r1 r2)
    (hW : FramingEquiv w1 w2) :
    execDeviceProtocolChain proto st mem qIdx r1 w1 =
      execDeviceProtocolChain proto st mem qIdx r2 w2 := by
  have hCap : totalRangeBytes w1 = totalRangeBytes w2 := FramingEquiv.totalRangeBytes_eq hW
  unfold execDeviceProtocolChain readByteStream writeConsumerStream
  simp only [FramingEquiv] at hR hW
  rw [hREmpty, hWEmpty, hR, hCap, hW]

end LeanVirtio.Device
