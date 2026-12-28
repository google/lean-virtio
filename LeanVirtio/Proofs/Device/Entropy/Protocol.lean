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
# OASIS VIRTIO 1.4 §5.4 Entropy Device Proofs

Proves:
1. All 5 bidirectional `*_iff` equivalences + `classifyEntropyRequestError_eq_none_iff`
   (`entropyOfferedFeaturesCheck_iff`, `entropyAcceptedFeaturesCheck_iff`,
    `entropyDriverRequestCheck_iff`, `entropyDeviceResponseCheck_iff`,
    `entropyInOrderBatchSkipAllowed_iff`).
2. Downstream §5.4 conformance & security consequence theorems:
   - `T_entropy_pci_device_ids` (§4.1.2, §4.1.2.1, §5.4.1)
   - `T_entropy_no_device_specific_features` (§2.2, §5.4.3, §6): ∀ bit in `0..23` or `50..127` rejected
   - `T_entropy_mmio_forbids_pci_only_features` (§2.2, §6)
   - `T_entropy_zero_config_space_rejects_all_accesses` (§2.5, §5.4.4)
   - `T_entropy_response_bounds_and_consumer_sound` (§5.4.6.2, §2.7.8.2, §2.8.3, §2.8.4)
   - `T_entropy_step_compliant` (§5.4.6, §2.7.5.1, §2.7.8.2)
   - `T_entropy_driver_roundtrip_under_nodup` (§5.4.6.1, §5.4.6.2, §2.7.8.3)
   - `T_entropy_framing_independent` (§2.7.4.1, §5.4.6)
   - `T_entropy_AMB_ENT_01_readable_divergence` (§5.4.6.1, §2.7.5.1)
   - `T_entropy_AMB_ENT_02_zero_writable_cap_unsatisfiable` (§5.4.6.2, §2.7.8.2)
   - `T_entropy_AMB_ENT_05_in_order_partial_fill_no_skip` (§2.7.9, §2.8.8, §5.4.6.2)
   - `T_entropy_device_consumer_bridge` (Phase 1b `DeviceFramingIndependent` + adversarial worker safety)
-/

module

public import LeanVirtio.Spec.Device.Entropy.Protocol
public import LeanVirtio.Proofs.Device.Framework
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Proofs.Device.Framework
import all LeanVirtio.Proofs.Virtqueue.Consumer.Contracts
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Completeness
import all LeanVirtio.Spec.Virtqueue.Consumer.ByteStream

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Profile Simplification & Helper Lemmas -/

/-- `entropyProfile.allowedFeaturesMask` collapses identically to `transportReservedFeaturesMask`
    because §5.4.3 defines zero device-specific feature bits. -/
private theorem entropyProfile_allowedFeaturesMask_eq (kind : TransportKind) (sriovCap : Bool) :
    entropyProfile.allowedFeaturesMask kind sriovCap =
      transportReservedFeaturesMask kind sriovCap := by
  simp [DeviceProfile.allowedFeaturesMask, entropyProfile]

/-- `drawCyclicBytes` produces exact length `count` whenever `pool ≠ []`. -/
private theorem drawCyclicBytes_length (pool : List UInt8) (cursor count : Nat)
    (hNonEmpty : pool ≠ []) :
    (drawCyclicBytes pool cursor count).length = count := by
  cases pool with
  | nil => exact absurd rfl hNonEmpty
  | cons _ _ => simp [drawCyclicBytes]

/-- `entropyTargetFillLen` satisfies `1 ≤ n ≤ writableCap` and `n < U32_MOD` whenever
    `writableCap > 0` and `cfg.maxChunk ≠ some 0`. -/
private theorem entropyTargetFillLen_bounds (cfg : EntropyConfig) (writableCap : Nat)
    (hCap : 0 < writableCap)
    (hChunk : ∀ k, cfg.maxChunk = some k → 1 ≤ k) :
    1 ≤ entropyTargetFillLen cfg writableCap ∧
    entropyTargetFillLen cfg writableCap ≤ writableCap ∧
    entropyTargetFillLen cfg writableCap < U32_MOD := by
  unfold entropyTargetFillLen U32_MOD
  cases hC : cfg.maxChunk with
  | none =>
    dsimp only
    omega
  | some k =>
    have hk := hChunk k hC
    dsimp only
    omega

/-! ## 2. Bidirectional `*_iff` Equivalences (§5.4.3, §5.4.6, §2.7.8, §2.7.9) -/

/-- `exec ↔ decl` equivalence for `entropyOfferedFeaturesCheck` (§2.2.2, §5.4.3, §6.2). -/
@[model_check "entropy.profile.no_features_and_empty_config"]
private theorem entropyOfferedFeaturesCheck_iff
    (kind : TransportKind) (offered : Nat) (sriovCap : Bool := true) :
    entropyOfferedFeaturesCheck kind offered sriovCap = true ↔
      EntropyOfferedFeaturesValid kind offered sriovCap := by
  unfold entropyOfferedFeaturesCheck
  rw [DeviceProfile.offeredFeaturesValid_iff entropyProfile kind offered [] sriovCap]
  constructor
  · intro h
    refine ⟨h.offers_version_1, ?_⟩
    simpa [entropyProfile_allowedFeaturesMask_eq] using h.profile_allowed
  · intro h
    refine ⟨h.offers_version_1, ?_, ?_⟩
    · simpa [entropyProfile_allowedFeaturesMask_eq] using h.transport_reserved_ok
    · intro dep hMem
      simp [entropyProfile] at hMem

/-- `exec ↔ decl` equivalence for `entropyAcceptedFeaturesCheck` (§2.2.1, §5.4.3, §6.1). -/
@[model_check "entropy.profile.no_features_and_empty_config"]
private theorem entropyAcceptedFeaturesCheck_iff
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool := true) :
    entropyAcceptedFeaturesCheck kind offered accepted sriovCap = true ↔
      EntropyAcceptedFeaturesValid kind offered accepted sriovCap := by
  unfold entropyAcceptedFeaturesCheck
  rw [DeviceProfile.acceptedFeaturesValid_iff entropyProfile kind offered accepted [] sriovCap]
  constructor
  · intro h
    refine ⟨h.accepts_version_1, h.subset_of_offered, ?_⟩
    simpa [entropyProfile_allowedFeaturesMask_eq] using h.profile_allowed
  · intro h
    refine ⟨h.accepts_version_1, h.subset_of_offered, ?_, ?_⟩
    · simpa [entropyProfile_allowedFeaturesMask_eq] using h.transport_reserved_ok
    · intro dep hMem
      simp [entropyProfile] at hMem

/-- `exec ↔ decl` equivalence for `entropyDriverRequestCheck` (§5.4.6.1). -/
@[model_check "entropy.op.no_readable_buffers"]
private theorem entropyDriverRequestCheck_iff
    (pol : EntropyPolicy) (readable writable : List GuestRange) :
    entropyDriverRequestCheck pol readable writable = true ↔
      EntropyDriverRequestValid pol readable writable := by
  unfold entropyDriverRequestCheck
  cases hZ : pol.zeroLenReadableIsViolation
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hR, hW⟩; exact ⟨by simp [hZ, hR], hW⟩
    · rintro ⟨hR, hW⟩; simp [hZ] at hR; exact ⟨hR, hW⟩
  · simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨hR, hW⟩; exact ⟨by simp [hZ, hR], hW⟩
    · rintro ⟨hR, hW⟩; simp [hZ] at hR; exact ⟨hR, hW⟩

/-- `exec ↔ decl` equivalence for `entropyDeviceResponseCheck` (§5.4.6.2, §2.7.8.2, §2.8.4). -/
@[model_check "entropy.op.place_random_bytes_and_partial_fill"]
private theorem entropyDeviceResponseCheck_iff
    (writable : List GuestRange) (payload : List UInt8) (reportedUsedLen : Nat) :
    entropyDeviceResponseCheck writable payload.length reportedUsedLen = true ↔
      EntropyDeviceResponseValid writable payload reportedUsedLen := by
  unfold entropyDeviceResponseCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩

/-- `exec ↔ decl` equivalence for `entropyInOrderBatchSkipAllowed` (`AMB-ENT-05`, §2.7.9, §2.8.8). -/
@[model_check "entropy.op.place_random_bytes_and_partial_fill"]
private theorem entropyInOrderBatchSkipAllowed_iff (bytesWritten writableCap : Nat) :
    entropyInOrderBatchSkipAllowed bytesWritten writableCap = true ↔
      EntropyInOrderBatchSkipOk bytesWritten writableCap := by
  unfold entropyInOrderBatchSkipAllowed
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

/-- `classifyEntropyRequestError` returns `none` iff BOTH `EntropyDriverRequestValid` and
    `EntropyDeviceResponseValid` hold (§5.4.6.1, §5.4.6.2, §2.7.8.2). -/
@[model_check "entropy.op.no_readable_buffers"]
private theorem classifyEntropyRequestError_eq_none_iff
    (pol : EntropyPolicy) (readable writable : List GuestRange)
    (payload : List UInt8) (reportedUsedLen : Nat) :
    classifyEntropyRequestError pol readable writable payload.length reportedUsedLen = none ↔
      (EntropyDriverRequestValid pol readable writable ∧
       EntropyDeviceResponseValid writable payload reportedUsedLen) := by
  unfold classifyEntropyRequestError
  constructor
  · intro h
    by_cases hRb : (if pol.zeroLenReadableIsViolation then !readable.isEmpty else totalRangeBytes readable != 0) = true
    · simp [hRb] at h
    · simp only [hRb, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hW0 : (totalRangeBytes writable == 0) = true
      · simp [hW0] at h
      · simp only [hW0, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hP0 : (payload.length == 0) = true
        · simp [hP0] at h
        · simp only [hP0, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hR0 : (reportedUsedLen == 0) = true
          · simp [hR0] at h
          · simp only [hR0, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hGt : (decide (reportedUsedLen > totalRangeBytes writable) ||
                            decide (payload.length > totalRangeBytes writable)) = true
            · simp [hGt] at h
            · simp only [hGt, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hOv : (decide (reportedUsedLen ≥ U32_MOD) ||
                              decide (payload.length ≥ U32_MOD)) = true
              · simp [hOv] at h
              · simp only [hOv, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hNe : (reportedUsedLen != payload.length) = true
                · simp [hNe] at h
                · have hNoR : if pol.zeroLenReadableIsViolation = true then readable = []
                              else totalRangeBytes readable = 0 := by
                    cases hZ : pol.zeroLenReadableIsViolation
                    · simp only [hZ, Bool.false_eq_true, ↓reduceIte, bne_iff_ne] at hRb ⊢
                      cases hEq0 : totalRangeBytes readable with
                      | zero => rfl
                      | succ m => exact absurd (by omega) hRb
                    · simp only [hZ, ↓reduceIte, Bool.not_eq_true'] at hRb ⊢
                      cases hR : readable with
                      | nil => rfl
                      | cons _ _ => simp [hR] at hRb
                  have hWPos : 0 < totalRangeBytes writable := by
                    have hNe0 : totalRangeBytes writable ≠ 0 := by simpa [beq_iff_eq] using hW0
                    omega
                  have hPPos : 1 ≤ payload.length := by
                    have hNe0 : payload.length ≠ 0 := by simpa [beq_iff_eq] using hP0
                    omega
                  have hPLe : payload.length ≤ totalRangeBytes writable := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hGt
                    omega
                  have hPLt : payload.length < U32_MOD := by
                    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hOv
                    omega
                  have hEq : reportedUsedLen = payload.length := by
                    simpa [bne_iff_ne] using hNe
                  exact ⟨⟨hNoR, hWPos⟩, ⟨hPPos, hPLe, hPLt, hEq⟩⟩
  · rintro ⟨⟨hNoR, hWPos⟩, ⟨hPPos, hPLe, hPLt, hEq⟩⟩
    have hRb : (if pol.zeroLenReadableIsViolation then !readable.isEmpty else totalRangeBytes readable != 0) = false := by
      cases hZ : pol.zeroLenReadableIsViolation <;> simp [hZ] at hNoR ⊢ <;> exact hNoR
    have hW0 : (totalRangeBytes writable == 0) = false := beq_false_of_ne (by omega)
    have hP0 : (payload.length == 0) = false := beq_false_of_ne (by omega)
    have hR0 : (reportedUsedLen == 0) = false := beq_false_of_ne (by omega)
    have hGt : (decide (reportedUsedLen > totalRangeBytes writable) ||
                decide (payload.length > totalRangeBytes writable)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hOv : (decide (reportedUsedLen ≥ U32_MOD) ||
                decide (payload.length ≥ U32_MOD)) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    have hNe : (reportedUsedLen != payload.length) = false := by
      simp [hEq]
    simp [hRb, hW0, hP0, hR0, hGt, hOv, hNe]

/-! ## 3. Downstream §5.4 Consequence Theorems -/

/-- §4.1.2, §4.1.2.1, §5.4.1, §5.4.2: Entropy Device ID (`4`), single `requestq` (`0`),
    modern PCI Device ID (`0x1044`), and transitional PCI Device ID (`0x1005`). -/
@[model_check "entropy.profile.id_and_single_requestq"]
private theorem T_entropy_pci_device_ids :
    VIRTIO_DEV_ID_ENTROPY = 4 ∧
    ENTROPY_REQUESTQ = 0 ∧
    ENTROPY_NUM_QUEUES = 1 ∧
    ENTROPY_PCI_MODERN_DEVICE_ID = 0x1044 ∧
    ENTROPY_PCI_TRANSITIONAL_DEVICE_ID = 0x1005 ∧
    entropyProfile.deviceId = 4 ∧
    entropyProfile.hasConfigSpace = false ∧
    entropyProfile.minConfigSpaceSize = 0 := by
  decide

/-- Helper: `transportReservedFeaturesMask` has `testBit b = false` for all device-specific
    bits `b < 24` and `50 ≤ b < 128` (§2.2, §6). -/
private theorem transportReservedFeaturesMask_no_device_bit
    (kind : TransportKind) (sriovCap : Bool) (b : Nat)
    (hDev : b < 24 ∨ (50 ≤ b ∧ b < 128)) :
    (transportReservedFeaturesMask kind sriovCap).testBit b = false := by
  have hLt44 : transportReservedFeaturesMask kind sriovCap < 2 ^ 44 := by
    cases kind <;> cases sriovCap <;> decide
  rcases hDev with hLow | ⟨hHiLo, _⟩
  · have hDiv : transportReservedFeaturesMask kind sriovCap % (2 ^ 24) = 0 := by
      cases kind <;> cases sriovCap <;> decide
    have hModBit := congrArg (fun n => n.testBit b) hDiv
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit] at hModBit
    simpa [hLow] using hModBit
  · have hPow : 2 ^ 44 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_lt_two_pow (by omega)

/-- **§5.4.3 + §2.2 Feature Isolation Theorem**:
    Because OASIS §5.4.3 defines NO device-specific feature bits, EVERY compliant Entropy device
    offered mask (`EntropyOfferedFeaturesValid`) and EVERY compliant Entropy driver accepted mask
    (`EntropyAcceptedFeaturesValid`) MUST have bit `b = false` for ALL `b ∈ [0..23] ∪ [50..127]`,
    and MUST have `VIRTIO_F_VERSION_1` (`32`) set. -/
private theorem T_entropy_no_device_specific_features
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool)
    (hOff : EntropyOfferedFeaturesValid kind offered sriovCap)
    (hAcc : EntropyAcceptedFeaturesValid kind offered accepted sriovCap) :
    hasFeatureBit offered VIRTIO_F_VERSION_1 = true ∧
    hasFeatureBit accepted VIRTIO_F_VERSION_1 = true ∧
    (∀ b, (b < 24 ∨ (50 ≤ b ∧ b < 128)) → hasFeatureBit offered b = false) ∧
    (∀ b, (b < 24 ∨ (50 ≤ b ∧ b < 128)) → hasFeatureBit accepted b = false) := by
  refine ⟨hOff.offers_version_1, hAcc.accepts_version_1, ?_, ?_⟩
  · intro b hb
    cases hBit : hasFeatureBit offered b with
    | false => rfl
    | true =>
      have hT := (hasFeatureBit_iff_testBit offered b).mp hBit
      have hM := nat_and_subset_testBit hOff.transport_reserved_ok b hT
      rw [transportReservedFeaturesMask_no_device_bit kind sriovCap b hb] at hM
      exact Bool.noConfusion hM
  · intro b hb
    cases hBit : hasFeatureBit accepted b with
    | false => rfl
    | true =>
      have hT := (hasFeatureBit_iff_testBit accepted b).mp hBit
      have hM := nat_and_subset_testBit hAcc.transport_reserved_ok b hT
      rw [transportReservedFeaturesMask_no_device_bit kind sriovCap b hb] at hM
      exact Bool.noConfusion hM

/-- **§2.2 + §6 Transport Feature Restrictions for Entropy**:
    - On MMIO, PCI-only reserved bits (`VIRTIO_F_SR_IOV`, `VIRTIO_F_NOTIF_CONFIG_DATA`,
      `VIRTIO_F_ADMIN_VQ`) are strictly forbidden in offered and accepted Entropy masks.
    - On PCI with `sriovCap = false`, `VIRTIO_F_SR_IOV` is strictly forbidden. -/
private theorem T_entropy_mmio_forbids_pci_only_features
    (offeredMmio acceptedMmio offeredPciNoSriov : Nat)
    (hMmioOff : EntropyOfferedFeaturesValid .mmio offeredMmio false)
    (hMmioAcc : EntropyAcceptedFeaturesValid .mmio offeredMmio acceptedMmio false)
    (hPciNoS : EntropyOfferedFeaturesValid .pci offeredPciNoSriov false) :
    hasFeatureBit offeredMmio VIRTIO_F_SR_IOV = false ∧
    hasFeatureBit offeredMmio VIRTIO_F_NOTIF_CONFIG_DATA = false ∧
    hasFeatureBit offeredMmio VIRTIO_F_ADMIN_VQ = false ∧
    hasFeatureBit acceptedMmio VIRTIO_F_SR_IOV = false ∧
    hasFeatureBit acceptedMmio VIRTIO_F_NOTIF_CONFIG_DATA = false ∧
    hasFeatureBit acceptedMmio VIRTIO_F_ADMIN_VQ = false ∧
    hasFeatureBit offeredPciNoSriov VIRTIO_F_SR_IOV = false := by
  have hDrop : ∀ {m kind sriovCap bit},
      (m &&& transportReservedFeaturesMask kind sriovCap) = m →
      (transportReservedFeaturesMask kind sriovCap).testBit bit = false →
      hasFeatureBit m bit = false := by
    intro m kind sriovCap bit hSub hMaskF
    cases hB : hasFeatureBit m bit with
    | false => rfl
    | true =>
      have hT := nat_and_subset_testBit hSub bit ((hasFeatureBit_iff_testBit m bit).mp hB)
      rw [hMaskF] at hT
      exact Bool.noConfusion hT
  exact ⟨hDrop hMmioOff.transport_reserved_ok (by decide),
         hDrop hMmioOff.transport_reserved_ok (by decide),
         hDrop hMmioOff.transport_reserved_ok (by decide),
         hDrop hMmioAcc.transport_reserved_ok (by decide),
         hDrop hMmioAcc.transport_reserved_ok (by decide),
         hDrop hMmioAcc.transport_reserved_ok (by decide),
         hDrop hPciNoS.transport_reserved_ok (by decide)⟩

/-- **§5.4.4 Zero-Byte Configuration Space Theorem**:
    Because §5.4.4 defines no device-specific configuration layout, EVERY 1-, 2-, or 4-byte
    driver read or write at ANY offset against `ConfigSpaceState.init 0` returns `none`
    (out-of-bounds). -/
private theorem T_entropy_zero_config_space_rejects_all_accesses (kind : TransportKind) (offset width val : Nat) :
    (ConfigSpaceState.init (kind := kind) 0).accessValid offset width = false ∧
    (ConfigSpaceState.init (kind := kind) 0).readLE? offset width = none ∧
    (ConfigSpaceState.init (kind := kind) 0).writeLE? offset width val = none := by
  have hAcc : (ConfigSpaceState.init (kind := kind) 0).accessValid offset width = false := by
    unfold ConfigSpaceState.accessValid ConfigSpaceState.init
    by_cases hw : (width == 1 || width == 2 || width == 4) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at hw
      have hGt : ¬ (offset + width ≤ 0) := by omega
      simp [hGt]
    · simp [hw]
  refine ⟨hAcc, ?_, ?_⟩
  · unfold ConfigSpaceState.readLE?; simp [hAcc]
  · unfold ConfigSpaceState.writeLE?; simp [hAcc]

/-- **§5.4.6.2 + §2.7.8.2 + §2.8.3/§2.8.4 Response Soundness Theorem**:
    Every compliant `EntropyDeviceResponseValid` guarantees:
    1. `1 ≤ reportedUsedLen ≤ totalRangeBytes writable` and `reportedUsedLen < U32_MOD`
    2. Phase 1b `ConsumerUsedLenSound writable payload reportedUsedLen` holds
    3. `decide (payload.length > 0) = true`, so in Packed Virtqueue mode (§2.8.3) `VIRTQ_DESC_F_WRITE`
       MUST be set on every compliant Entropy used descriptor. -/
private theorem T_entropy_response_bounds_and_consumer_sound
    {writable : List GuestRange} {payload : List UInt8} {reportedUsedLen : Nat}
    (h : EntropyDeviceResponseValid writable payload reportedUsedLen) :
    1 ≤ reportedUsedLen ∧
    reportedUsedLen ≤ totalRangeBytes writable ∧
    reportedUsedLen < U32_MOD ∧
    ConsumerUsedLenSound writable payload reportedUsedLen ∧
    decide (payload.length > 0) = true := by
  refine ⟨by rw [h.exact_used_len]; exact h.at_least_one_byte,
          by rw [h.exact_used_len]; exact h.within_writable,
          by rw [h.exact_used_len]; exact h.fits_u32,
          ⟨h.exact_used_len, h.within_writable, h.fits_u32⟩,
          decide_eq_true (by have := h.at_least_one_byte; omega)⟩

/-- **§5.4.6 Compliant Execution Theorem**:
    On any valid §5.4.6.1 driver request (`EntropyDriverRequestValid cfg.policy readable writable`)
    with a non-empty entropy pool (`cfg.pool ≠ []`) and positive chunk cap (`∀ k, maxChunk = some k → 1 ≤ k`),
    `execDeviceProtocolChain (entropyProtocol cfg)` completes on `ENTROPY_REQUESTQ` (`0`) with:
    1. `usedLen = entropyTargetFillLen cfg (totalRangeBytes writable)` satisfying `EntropyDeviceResponseValid`
    2. Exact written bytes `payload := drawCyclicBytes cfg.pool st.cursor usedLen`
    3. Updated `EntropyState` advancing `cursor` and `totalBytesServed` by `usedLen` and `requestsServed` by `1`
    4. Spatial write confinement: every byte outside `(flatRanges writable).take usedLen` is unmodified. -/
@[model_check "entropy.op.place_random_bytes_and_partial_fill"]
private theorem T_entropy_step_compliant
    (cfg : EntropyConfig) (st : EntropyState) (mem : ByteMem)
    (readable writable : List GuestRange)
    (hReq : EntropyDriverRequestValid cfg.policy readable writable)
    (hPool : cfg.pool ≠ [])
    (hChunk : ∀ k, cfg.maxChunk = some k → 1 ≤ k) :
    let n := entropyTargetFillLen cfg (totalRangeBytes writable)
    let payload := drawCyclicBytes cfg.pool st.cursor n
    let st' : EntropyState :=
      { cursor           := st.cursor + n
        totalBytesServed := st.totalBytesServed + n
        requestsServed   := st.requestsServed + 1 }
    let mem' := writeConsumerStream mem writable payload
    execDeviceProtocolChain (entropyProtocol cfg) st mem ENTROPY_REQUESTQ readable writable =
      .completed st' mem' n ∧
    EntropyDeviceResponseValid writable payload n ∧
    (∀ a, a ∉ (flatRanges writable).take n → mem' a = mem a) := by
  have hBnd := entropyTargetFillLen_bounds cfg (totalRangeBytes writable) hReq.has_writable_cap hChunk
  have hLen : (drawCyclicBytes cfg.pool st.cursor (entropyTargetFillLen cfg (totalRangeBytes writable))).length =
      entropyTargetFillLen cfg (totalRangeBytes writable) :=
    drawCyclicBytes_length cfg.pool st.cursor _ hPool
  have hReadBadF : (if cfg.policy.zeroLenReadableIsViolation then !readable.isEmpty
                    else !(readByteStream mem readable).isEmpty) = false := by
    have hNoR := hReq.no_readable
    cases hZ : cfg.policy.zeroLenReadableIsViolation
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hNoR ⊢
      have hLen0 : (readByteStream mem readable).length = 0 := by
        simp [readByteStream, flatRanges_length, hNoR]
      simp [List.eq_nil_of_length_eq_zero hLen0]
    · simp only [hZ, ↓reduceIte] at hNoR ⊢
      subst hNoR; rfl
  have hCapNe0 : (totalRangeBytes writable == 0) = false := beq_false_of_ne (by have := hReq.has_writable_cap; omega)
  have hPoolF : cfg.pool.isEmpty = false := by
    cases hp : cfg.pool with
    | nil => exact absurd hp hPool
    | cons _ _ => rfl
  have hNNe0 : (entropyTargetFillLen cfg (totalRangeBytes writable) == 0) = false :=
    beq_false_of_ne (by omega)
  have hHandle :
      (entropyProtocol cfg).handleChain st ENTROPY_REQUESTQ (readByteStream mem readable)
        (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable) =
      .complete
        { cursor           := st.cursor + entropyTargetFillLen cfg (totalRangeBytes writable)
          totalBytesServed := st.totalBytesServed + entropyTargetFillLen cfg (totalRangeBytes writable)
          requestsServed   := st.requestsServed + 1 }
        (drawCyclicBytes cfg.pool st.cursor (entropyTargetFillLen cfg (totalRangeBytes writable))) := by
    unfold entropyProtocol handleEntropyChain
    dsimp only
    simp [hReadBadF, hCapNe0, hPoolF, hNNe0]
  have hExec :
      execDeviceProtocolChain (entropyProtocol cfg) st mem ENTROPY_REQUESTQ readable writable =
      .completed
        { cursor           := st.cursor + entropyTargetFillLen cfg (totalRangeBytes writable)
          totalBytesServed := st.totalBytesServed + entropyTargetFillLen cfg (totalRangeBytes writable)
          requestsServed   := st.requestsServed + 1 }
        (writeConsumerStream mem writable
          (drawCyclicBytes cfg.pool st.cursor (entropyTargetFillLen cfg (totalRangeBytes writable))))
        (entropyTargetFillLen cfg (totalRangeBytes writable)) := by
    unfold execDeviceProtocolChain
    dsimp only
    rw [hHandle]
    have hNotGt : ¬ (totalRangeBytes writable < entropyTargetFillLen cfg (totalRangeBytes writable)) := by omega
    have hNotGe : ¬ (U32_MOD ≤ entropyTargetFillLen cfg (totalRangeBytes writable)) := by omega
    simp only [entropyProtocol, hLen, gt_iff_lt, ge_iff_le, hNotGt, hNotGe,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine ⟨hExec, ⟨by omega, by omega, by omega, hLen.symm⟩, ?_⟩
  intro a ha
  exact (execDeviceProtocolChain_writes_confined (entropyProtocol cfg) st _ mem _ ENTROPY_REQUESTQ
    readable writable _ hExec).1 a ha

/-- **§5.4.6.1 + §5.4.6.2 + §2.7.8.3 Driver Consumption Round-Trip (Full & Partial Fills)**:
    Under non-aliasing writable ranges (`(flatRanges writable).Nodup`), whenever a compliant
    response (`EntropyDeviceResponseValid writable payload usedLen`) is written via
    `writeConsumerStream`:
    1. `entropyDriverConsumeBytes (readByteStream mem' writable) usedLen` recovers `payload`
       byte-for-byte (both for full fills and partial fills `1 ≤ usedLen < writableCap`),
    2. `usedLen ≤ (readByteStream mem' writable).length` and `received` equals the exact
       `usedLen`-byte prefix `(readByteStream mem' writable).take usedLen`, and
    3. Every unwritten trailing byte in `(flatRanges writable).drop usedLen` stays identical to `mem`. -/
@[model_check "entropy.op.driver_examine_written_len"]
private theorem T_entropy_driver_roundtrip_under_nodup
    (mem : ByteMem) (writable : List GuestRange) (payload : List UInt8) (usedLen : Nat)
    (hNodup : (flatRanges writable).Nodup)
    (hResp : EntropyDeviceResponseValid writable payload usedLen) :
    let mem' := writeConsumerStream mem writable payload
    let received := entropyDriverConsumeBytes (readByteStream mem' writable) usedLen
    received = payload ∧
    usedLen ≤ (readByteStream mem' writable).length ∧
    received = (readByteStream mem' writable).take usedLen ∧
    (∀ a ∈ (flatRanges writable).drop usedLen, mem' a = mem a) := by
  have hFlatLen : payload.length ≤ (flatRanges writable).length := by
    rw [flatRanges_length]; exact hResp.within_writable
  have hRec : entropyDriverConsumeBytes (readByteStream (writeConsumerStream mem writable payload) writable) usedLen =
      payload := by
    unfold entropyDriverConsumeBytes readByteStream writeConsumerStream
    rw [hResp.exact_used_len, writeConsumerBytes_eq_writeBytes]
    exact Strong.writeBytes_read_prefix_of_nodup mem (flatRanges writable) payload hNodup hFlatLen
  refine ⟨hRec, ?_, rfl, ?_⟩
  · simp [readByteStream, flatRanges_length, hResp.exact_used_len, hResp.within_writable]
  · intro a ha
    unfold writeConsumerStream
    rw [hResp.exact_used_len] at ha
    exact writeConsumerBytes_nodup_drop_frame mem (flatRanges writable) payload hNodup ha

/-- **§2.7.4.1 + §5.4.6 Scatter-Gather Framing Independence Theorem**:
    1. For ANY `EntropyConfig`, `execDeviceProtocolChain (entropyProtocol cfg)` is invariant
       across arbitrary `FramingEquiv w1 w2` writable descriptor segmentations.
    2. When `cfg.policy.zeroLenReadableIsViolation = false`, it is fully two-sided
       `DeviceFramingIndependent` across BOTH `FramingEquiv r1 r2` and `FramingEquiv w1 w2`.
    3. `execEntropyExplicitFill` is invariant across arbitrary `FramingEquiv w1 w2`. -/
private theorem T_entropy_framing_independent (cfg : EntropyConfig) :
    (∀ st mem qIdx readable w1 w2,
      FramingEquiv w1 w2 →
      execDeviceProtocolChain (entropyProtocol cfg) st mem qIdx readable w1 =
        execDeviceProtocolChain (entropyProtocol cfg) st mem qIdx readable w2) ∧
    (cfg.policy.zeroLenReadableIsViolation = false →
      DeviceFramingIndependent (fun st mem r w =>
        execDeviceProtocolChain (entropyProtocol cfg) st mem ENTROPY_REQUESTQ r w)) ∧
    (∀ mem readable w1 w2 payload repLen,
      FramingEquiv w1 w2 →
      execEntropyExplicitFill cfg.policy mem readable w1 payload repLen =
        execEntropyExplicitFill cfg.policy mem readable w2 payload repLen) := by
  refine ⟨?_, ?_, ?_⟩
  · intro st mem qIdx readable w1 w2 hW
    have hCap := FramingEquiv.totalRangeBytes_eq hW
    unfold execDeviceProtocolChain entropyProtocol handleEntropyChain writeConsumerStream
    simp only [FramingEquiv] at hW
    rw [hCap, hW]
  · intro hZeroF st mem r1 r2 w1 w2 hR hW
    have hCap := FramingEquiv.totalRangeBytes_eq hW
    unfold execDeviceProtocolChain entropyProtocol handleEntropyChain readByteStream writeConsumerStream
    simp only [FramingEquiv] at hR hW
    simp only [hZeroF, Bool.false_eq_true, ↓reduceIte, hR, hCap, hW]
  · intro mem readable w1 w2 payload repLen hW
    have hCap := FramingEquiv.totalRangeBytes_eq hW
    unfold execEntropyExplicitFill entropyDriverRequestCheck entropyDeviceResponseCheck
      classifyEntropyRequestError writeConsumerStream readByteStream
    simp only [FramingEquiv] at hW
    rw [hCap, hW]

/-- **`AMB-ENT-01` Formal Ambiguity & Universal No-Write-Readable Theorem (§5.4.6.1, §2.7.5.1)**:
    1. On a mixed chain containing a readable buffer alongside a writable buffer, the three
       `EntropyReadablePolicy` interpretations diverge (`.rejectFault` faults with `forbiddenReadableBuffers`,
       `.completeZero` completes with `usedLen = 0`, `.ignoreReadableFillWritable` fills writable bytes).
    2. On a chain with a zero-length readable descriptor `[⟨0x1000, 0⟩]` + writable `[⟨0x2000, 4⟩]`,
       strict `zeroLenReadableIsViolation = true` rejects while permissive `false` accepts.
    3. **Universal safety invariant**: Under ALL `EntropyPolicy` choices, whenever `readable` and
       `writable` are pairwise `GuestRange.disjoint`, `execDeviceProtocolChain (entropyProtocol cfg)`
       NEVER modifies a single byte of `readable`. -/
private theorem T_entropy_AMB_ENT_01_readable_divergence :
    let rBuf : List GuestRange := [⟨0x1000, 4⟩]
    let rZero : List GuestRange := [⟨0x1000, 0⟩]
    let wBuf : List GuestRange := [⟨0x2000, 4⟩]
    let mem0 : ByteMem := fun _ => 0x11
    let cfgStrict : EntropyConfig := { policy := { readablePolicy := .rejectFault } }
    let cfgZero   : EntropyConfig := { policy := { readablePolicy := .completeZero } }
    let cfgLenient : EntropyConfig := { policy := { readablePolicy := .ignoreReadableFillWritable } }
    let cfgPermZeroLen : EntropyConfig := { policy := { readablePolicy := .rejectFault, zeroLenReadableIsViolation := false } }
    (match execDeviceProtocolChain (entropyProtocol cfgStrict) initEntropyState mem0 ENTROPY_REQUESTQ rBuf wBuf with
     | .faulted _ _ (.forbiddenReadableBuffers 4) => true | _ => false) = true ∧
    (match execDeviceProtocolChain (entropyProtocol cfgZero) initEntropyState mem0 ENTROPY_REQUESTQ rBuf wBuf with
     | .completed _ _ 0 => true | _ => false) = true ∧
    (match execDeviceProtocolChain (entropyProtocol cfgLenient) initEntropyState mem0 ENTROPY_REQUESTQ rBuf wBuf with
     | .completed _ _ 4 => true | _ => false) = true ∧
    entropyDriverRequestCheck cfgStrict.policy rZero wBuf = false ∧
    entropyDriverRequestCheck cfgPermZeroLen.policy rZero wBuf = true ∧
    (∀ (cfg : EntropyConfig) (st : EntropyState) (mem : ByteMem) (qIdx : Nat)
        (readable writable : List GuestRange),
      (∀ r ∈ readable, ∀ w ∈ writable, GuestRange.disjoint r w) →
      match execDeviceProtocolChain (entropyProtocol cfg) st mem qIdx readable writable with
      | .completed _ mem' _ => readByteStream mem' readable = readByteStream mem readable
      | .faulted _ mem' _   => readByteStream mem' readable = readByteStream mem readable
      | .deferred _ mem'    => readByteStream mem' readable = readByteStream mem readable) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro cfg st mem qIdx readable writable hDisj
  have hP := execDeviceProtocolChain_preserves_readable (entropyProtocol cfg) st mem qIdx readable writable hDisj
  cases hOut : execDeviceProtocolChain (entropyProtocol cfg) st mem qIdx readable writable with
  | completed _ _ _ => rw [hOut] at hP; exact hP
  | faulted _ _ _   => rw [hOut] at hP; exact hP
  | deferred _ _    => rw [hOut] at hP; exact hP

/-- **`AMB-ENT-02` Formal Unsatisfiability & Policy Divergence Theorem (§5.4.6.2, §2.7.8.2)**:
    1. When `totalRangeBytes writable = 0` (e.g., `writable = []` or `[⟨addr, 0⟩]`), NO payload
       or `usedLen` can simultaneously satisfy §5.4.6.2 (`1 ≤ usedLen`) and §2.7.8.2 (`usedLen ≤ writableCap`).
    2. Under `.rejectFault`, a zero-writable-capacity chain faults with `.zeroWritableCapacity`
       and preserves guest memory; under `.completeZero`, it completes with `usedLen = 0` and
       preserves guest memory. -/
private theorem T_entropy_AMB_ENT_02_zero_writable_cap_unsatisfiable :
    (∀ (writable : List GuestRange) (payload : List UInt8) (usedLen : Nat),
      totalRangeBytes writable = 0 →
      ¬ EntropyDeviceResponseValid writable payload usedLen) ∧
    (let wZero : List GuestRange := [⟨0x2000, 0⟩]
     let mem0 : ByteMem := fun _ => 0x22
     let cfgStrict : EntropyConfig := { policy := { zeroCapPolicy := .rejectFault } }
     let cfgZero   : EntropyConfig := { policy := { zeroCapPolicy := .completeZero } }
     (match execDeviceProtocolChain (entropyProtocol cfgStrict) initEntropyState mem0 ENTROPY_REQUESTQ [] wZero with
      | .faulted _ _ .zeroWritableCapacity => true | _ => false) = true ∧
     (match execDeviceProtocolChain (entropyProtocol cfgZero) initEntropyState mem0 ENTROPY_REQUESTQ [] wZero with
      | .completed _ _ 0 => true | _ => false) = true) := by
  refine ⟨?_, by decide, by decide⟩
  intro writable payload usedLen hZero hResp
  have h1 := hResp.at_least_one_byte
  have h2 := hResp.within_writable
  omega

/-- **`AMB-ENT-05` `VIRTIO_F_IN_ORDER` Batch-Skipping vs. Partial Fill Theorem (§2.7.9, §2.8.8, §5.4.6.2)**:
    Any partial fill (`1 ≤ bytesWritten < writableCap`) CANNOT be batch-skipped under
    `VIRTIO_F_IN_ORDER` (must emit an explicit used entry), whereas any full fill
    (`1 ≤ writableCap < U32_MOD`) MAY be batch-skipped. -/
private theorem T_entropy_AMB_ENT_05_in_order_partial_fill_no_skip :
    (∀ bytesWritten writableCap,
      1 ≤ bytesWritten → bytesWritten < writableCap →
      ¬ EntropyInOrderBatchSkipOk bytesWritten writableCap) ∧
    (∀ writableCap,
      1 ≤ writableCap → writableCap < U32_MOD →
      EntropyInOrderBatchSkipOk writableCap writableCap) := by
  constructor
  · intro bw wc _ hLt hOk
    have := hOk.complete_fill
    omega
  · intro wc h1 h2
    exact ⟨rfl, h1, h2⟩

/-- **Phase 1b `DeviceConsumer` Bridge Theorem (§2.7.4.1, §2.7.5, §2.7.6.1, §5.4.6)**:
    `entropyDeviceConsumer cfg maxAllocBudget` automatically inherits Phase 1b's universal
    device-level framing independence (`DeviceFramingIndependent`) AND adversarial bounded-allocation
    / zero-leak / 16-bit wraparound liveness across arbitrary Split and Packed worker schedules. -/
@[model_check "entropy.conformance.driver_and_device_clauses"]
private theorem T_entropy_device_consumer_bridge
    (cfg : EntropyConfig) (maxAllocBudget : Nat) :
    DeviceFramingIndependent (execDeviceConsumer (entropyDeviceConsumer cfg maxAllocBudget)) ∧
    (∀ (pol : QueuePolicy) (ram : RamLayout) (w : SplitConsumerWorkerState EntropyState)
        (advs : List (SplitSharedRing → SplitSharedRing)),
      SplitConsumerWorkerSafe maxAllocBudget w →
      SplitConsumerWorkerSafe maxAllocBudget
        (runSplitConsumerAdversarialSchedule pol ram (entropyDeviceConsumer cfg maxAllocBudget) w advs).1) ∧
    (∀ (pol : QueuePolicy) (ram : RamLayout) (w : PackedConsumerWorkerState EntropyState)
        (advs : List (PackedSharedRing → PackedSharedRing)),
      PackedConsumerWorkerSafe maxAllocBudget w →
      PackedConsumerWorkerSafe maxAllocBudget
        (runPackedConsumerAdversarialSchedule pol ram (entropyDeviceConsumer cfg maxAllocBudget) w advs).1) := by
  refine ⟨(T_consumer_device_framing_independent (entropyDeviceConsumer cfg maxAllocBudget)).1, ?_, ?_⟩
  · intro pol ram w advs hSafe
    exact (T_consumer_adversarial_bounded_and_live pol ram (entropyDeviceConsumer cfg maxAllocBudget) w hSafe advs).1
  · intro pol ram w advs hSafe
    exact (T_packed_consumer_adversarial_bounded_and_live pol ram (entropyDeviceConsumer cfg maxAllocBudget) w hSafe advs).1

/-! ## 4. Public Single-Obligation §5.4 Entropy Theorems -/

/-- §2.2.2 + §5.4.3: A compliant Entropy device MUST NOT offer any device-specific feature bit. -/
theorem entropy_offered_no_device_features
    (kind : TransportKind) (offered : Nat) (sriovCap : Bool) (b : Nat)
    (hOff : EntropyOfferedFeaturesValid kind offered sriovCap)
    (hDev : b < 24 ∨ (50 ≤ b ∧ b < 128)) :
    hasFeatureBit offered b = false := by
  cases hBit : hasFeatureBit offered b with
  | false => rfl
  | true =>
    have hT := (hasFeatureBit_iff_testBit offered b).mp hBit
    have hM := nat_and_subset_testBit hOff.transport_reserved_ok b hT
    rw [transportReservedFeaturesMask_no_device_bit kind sriovCap b hDev] at hM
    exact Bool.noConfusion hM

/-- §2.2.1 + §5.4.3: A compliant Entropy driver MUST NOT accept any device-specific feature bit. -/
theorem entropy_accepted_no_device_features
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool) (b : Nat)
    (hAcc : EntropyAcceptedFeaturesValid kind offered accepted sriovCap)
    (hDev : b < 24 ∨ (50 ≤ b ∧ b < 128)) :
    hasFeatureBit accepted b = false := by
  cases hBit : hasFeatureBit accepted b with
  | false => rfl
  | true =>
    have hT := (hasFeatureBit_iff_testBit accepted b).mp hBit
    have hM := nat_and_subset_testBit hAcc.transport_reserved_ok b hT
    rw [transportReservedFeaturesMask_no_device_bit kind sriovCap b hDev] at hM
    exact Bool.noConfusion hM

/-- §5.4.6.1: Any accepted `requestq` request contains no device-readable buffers
    (no descriptors under `zeroLenReadableIsViolation = true`, or zero readable bytes otherwise). -/
theorem entropy_request_no_readable
    (pol : EntropyPolicy) (readable writable : List GuestRange)
    (hOk : entropyDriverRequestCheck pol readable writable = true) :
    if pol.zeroLenReadableIsViolation = true then readable = []
    else totalRangeBytes readable = 0 :=
  ((entropyDriverRequestCheck_iff pol readable writable).mp hOk).no_readable

/-- §5.4.6.1: Reference prefix slicing depends only on the first `reportedUsedLen` supplied
    bytes and ignores bytes beyond `reportedUsedLen` (driver ring-examination execution remains
    a documented gap under `entropy.op.driver_examines_written_len_exec`). -/
theorem entropy_consume_ignores_beyond_written_len
    (bs1 bs2 : List UInt8) (reportedUsedLen : Nat)
    (hPrefix : bs1.take reportedUsedLen = bs2.take reportedUsedLen) :
    entropyDriverConsumeBytes bs1 reportedUsedLen =
      entropyDriverConsumeBytes bs2 reportedUsedLen :=
  hPrefix

/-- §5.4.6.2: Any completed response of `entropyProtocol` to a valid `requestq` request places
    at least one byte into the buffer. -/
theorem entropy_step_places_nonzero_bytes
    (cfg : EntropyConfig) (st st' : EntropyState) (mem mem' : ByteMem)
    (readable writable : List GuestRange) (n : Nat)
    (hReq : EntropyDriverRequestValid cfg.policy readable writable)
    (hExec : execDeviceProtocolChain (entropyProtocol cfg) st mem ENTROPY_REQUESTQ readable writable =
      .completed st' mem' n) :
    1 ≤ n := by
  have hReadBadF : (if cfg.policy.zeroLenReadableIsViolation then !readable.isEmpty
                    else !(readByteStream mem readable).isEmpty) = false := by
    have hNoR := hReq.no_readable
    cases hZ : cfg.policy.zeroLenReadableIsViolation
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hNoR ⊢
      have hLen0 : (readByteStream mem readable).length = 0 := by
        simp [readByteStream, flatRanges_length, hNoR]
      simp [List.eq_nil_of_length_eq_zero hLen0]
    · simp only [hZ, ↓reduceIte] at hNoR ⊢
      subst hNoR; rfl
  have hCapNe0 : (totalRangeBytes writable == 0) = false :=
    beq_false_of_ne (by have := hReq.has_writable_cap; omega)
  obtain ⟨resp, hHandle, hSound, _⟩ :=
    execDeviceProtocolChain_usedLen_sound (entropyProtocol cfg) st st' mem mem'
      ENTROPY_REQUESTQ readable writable n hExec
  unfold entropyProtocol handleEntropyChain at hHandle
  dsimp only at hHandle
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hReadBadF, hCapNe0] at hHandle
  cases hEmpty : (cfg.pool.isEmpty || entropyTargetFillLen cfg (totalRangeBytes writable) == 0) with
  | true =>
    simp [hEmpty] at hHandle
  | false =>
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hEmpty
    have hPool : cfg.pool ≠ [] := by
      cases hp : cfg.pool with
      | nil => simp [hp] at hEmpty
      | cons _ _ => simp
    simp only [hEmpty.1, beq_false_of_ne hEmpty.2, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte] at hHandle
    cases hHandle
    have hLen := drawCyclicBytes_length cfg.pool st.cursor
      (entropyTargetFillLen cfg (totalRangeBytes writable)) hPool
    have hEq := hSound.exact_used_len
    omega

/-- §5.4.6.2 (MAY): The Entropy device MAY use fewer bytes than the entire writable buffer length. -/
theorem entropy_partial_fill_allowed
    (writable : List GuestRange) (payload : List UInt8)
    (hPos : 1 ≤ payload.length)
    (hLt : payload.length < totalRangeBytes writable)
    (hU32 : payload.length < U32_MOD) :
    EntropyDeviceResponseValid writable payload payload.length :=
  ⟨hPos, Nat.le_of_lt hLt, hU32, rfl⟩

/-! ## OASIS §5.4 Traceability Bindings -/

attribute [oasis "entropy.profile.no_features_and_empty_config" obligation] entropy_offered_no_device_features
attribute [oasis "entropy.profile.no_features_and_empty_config" obligation] entropy_accepted_no_device_features

attribute [oasis "entropy.op.no_readable_buffers" obligation] entropy_request_no_readable

attribute [oasis "entropy.op.driver_examine_written_len" obligation] entropy_consume_ignores_beyond_written_len

attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" obligation] entropy_step_places_nonzero_bytes
attribute [oasis "entropy.op.place_random_bytes_and_partial_fill" obligation] entropy_partial_fill_allowed


end LeanVirtio.Device
