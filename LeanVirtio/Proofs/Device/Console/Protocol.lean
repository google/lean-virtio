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
# OASIS VIRTIO 1.4 §5.3 Console Device Proofs

Proves:
1. Bidirectional `*_iff` equivalences:
   - `consoleOfferedFeaturesCheck_iff`, `consoleAcceptedFeaturesCheck_iff`
   - `consoleReceiveqRequestCheck_iff`, `consoleTransmitqRequestCheck_iff`,
     `consoleReceiveqResponseCheck_iff`, `consoleDeviceControlEmitCheck_iff`
2. Static identity & feature isolation:
   - `T_console_pci_device_ids` (§4.1.2, §4.1.2.1, §5.3.1–§5.3.4)
   - `T_console_only_defined_device_features` (§2.2, §5.3.3, §6)
   - `T_console_mmio_forbids_pci_only_features` (§2.2, §6)
3. Virtqueue index bijection, disjointness & bounds (§5.3.2):
   - `T_console_queue_role_bijection`
   - `T_console_queue_indices_disjoint`
   - `T_console_queue_indices_in_bounds`
4. Config space & control message little-endian roundtrips (§5.3.4, §5.3.5, §5.3.6.2):
   - `T_console_config_encode_length`, `T_console_config_roundtrip`, `T_console_config_decode_encode`
   - `ConsoleControlEvent.fromBitVec16?_toBitVec16`, `T_console_control_header_roundtrip`
   - `T_console_control_msg_roundtrip`, `T_console_port_name_nul_rejected`
   - `T_console_emerg_write_pre_init_semantics`
5. Data-plane directional rejection & compliant execution (§5.3.6.1):
   - `T_console_receiveq_rejects_readable_strict`
   - `T_console_transmitq_rejects_writable_strict`
   - `T_console_control_directional_rejection_strict`
   - `T_console_receiveq_step_compliant`
   - `T_console_transmitq_step_compliant`
6. Multiport control-protocol port-lifecycle safety (§5.3.6.2.1, §5.3.6.2.2):
   - `initConsoleState_portLifecycleInv`
   - `T_console_emit_preserves_portLifecycleInv`
   - `T_console_apply_driver_preserves_portLifecycleInv`
   - `T_console_handleChain_preserves_portLifecycleInv`
   - `T_console_device_add_rejects_duplicate_and_oob`
   - `T_console_device_remove_rejects_missing`
   - `consoleUnansweredPorts_empty_iff`
-/

module

public import LeanVirtio.Spec.Device.Console.Protocol
public import LeanVirtio.Proofs.Device.Framework
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-! ## 1. Profile Simplification, Device IDs & Feature Isolation (§5.3.1, §5.3.3) -/

/-- `consoleProfile.allowedFeaturesMask` simplifies directly to `consoleAllowedFeaturesMask`. -/
@[oasis_helper] theorem consoleProfile_allowedFeaturesMask_eq (kind : TransportKind) (sriovCap : Bool) :
    consoleProfile.allowedFeaturesMask kind sriovCap =
      consoleAllowedFeaturesMask kind sriovCap := by
  have hMask : (consoleDefinedFeaturesMask &&& deviceSpecificFeatureSlotMask) =
      consoleDefinedFeaturesMask := by decide
  unfold DeviceProfile.allowedFeaturesMask consoleAllowedFeaturesMask consoleProfile
  dsimp only
  rw [hMask]

/-- `exec ↔ decl` equivalence for `consoleOfferedFeaturesCheck` (§2.2.2, §5.3.3, §6.2). -/
@[model_check "console.features.bits_and_config_layout", model_check "console.features.device_no_undefined_offers", oasis_helper]
theorem consoleOfferedFeaturesCheck_iff
    (kind : TransportKind) (offered : Nat) (sriovCap : Bool := true) :
    consoleOfferedFeaturesCheck kind offered sriovCap = true ↔
      ConsoleOfferedFeaturesValid kind offered sriovCap := by
  unfold consoleOfferedFeaturesCheck
  rw [DeviceProfile.offeredFeaturesValid_iff consoleProfile kind offered [] sriovCap]
  constructor
  · intro h
    refine ⟨h.offers_version_1, ?_⟩
    simpa [consoleProfile_allowedFeaturesMask_eq] using h.profile_allowed
  · intro h
    refine ⟨h.offers_version_1, ?_, ?_⟩
    · simpa [consoleProfile_allowedFeaturesMask_eq] using h.console_mask_ok
    · intro dep hMem; simp [consoleProfile] at hMem

/-- `exec ↔ decl` equivalence for `consoleAcceptedFeaturesCheck` (§2.2.1, §5.3.3, §6.1). -/
@[model_check "console.features.bits_and_config_layout", model_check "console.features.driver_no_undefined_acceptance", oasis_helper]
theorem consoleAcceptedFeaturesCheck_iff
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool := true) :
    consoleAcceptedFeaturesCheck kind offered accepted sriovCap = true ↔
      ConsoleAcceptedFeaturesValid kind offered accepted sriovCap := by
  unfold consoleAcceptedFeaturesCheck
  rw [DeviceProfile.acceptedFeaturesValid_iff consoleProfile kind offered accepted [] sriovCap]
  constructor
  · intro h
    refine ⟨h.accepts_version_1, h.subset_of_offered, ?_⟩
    simpa [consoleProfile_allowedFeaturesMask_eq] using h.profile_allowed
  · intro h
    refine ⟨h.accepts_version_1, h.subset_of_offered, ?_, ?_⟩
    · simpa [consoleProfile_allowedFeaturesMask_eq] using h.console_mask_ok
    · intro dep hMem; simp [consoleProfile] at hMem

/-- §4.1.2, §4.1.2.1, §5.3.1–§5.3.4: Console Device ID (`3`), modern PCI Device ID (`0x1043`),
    transitional PCI Device ID (`0x1003`), 2 minimum queues, 12-byte config space. -/
@[oasis_helper] theorem T_console_pci_device_ids :
    VIRTIO_DEV_ID_CONSOLE = 3 ∧
    CONSOLE_PCI_MODERN_DEVICE_ID = 0x1043 ∧
    CONSOLE_PCI_TRANSITIONAL_DEVICE_ID = 0x1003 ∧
    CONSOLE_MIN_QUEUES = 2 ∧
    CONSOLE_CONFIG_SPACE_SIZE = 12 ∧
    consoleConfigLayout.offsetOf .maxNrPorts (by decide) = 4 ∧
    CONSOLE_RESIZE_PAYLOAD_SIZE = 4 ∧
    consoleProfile.deviceId = 3 ∧
    consoleProfile.minQueues = 2 ∧
    consoleProfile.hasConfigSpace = true ∧
    consoleProfile.minConfigSpaceSize = 12 := by
  decide

private theorem consoleAllowedFeaturesMask_no_undefined_dev_bit
    (kind : TransportKind) (sriovCap : Bool) (b : Nat)
    (hUndef : (3 ≤ b ∧ b < 24) ∨ (50 ≤ b ∧ b < 128)) :
    (consoleAllowedFeaturesMask kind sriovCap).testBit b = false := by
  have hLt44 : consoleAllowedFeaturesMask kind sriovCap < 2 ^ 44 := by
    cases kind <;> cases sriovCap <;> decide
  rcases hUndef with ⟨hLo, hHi⟩ | ⟨hHiLo, _⟩
  · have hFin : ∀ k : Fin 24, 3 ≤ k.val →
        (consoleAllowedFeaturesMask kind sriovCap).testBit k.val = false := by
      cases kind <;> cases sriovCap <;> decide
    exact hFin ⟨b, hHi⟩ hLo
  · have hPow : 2 ^ 44 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.testBit_lt_two_pow (by omega)

/-- **§5.3.3 + §2.2 Console Feature Isolation Theorem**:
    Every compliant Console device offered mask and driver accepted mask MUST set
    `VIRTIO_F_VERSION_1` and MUST clear every undefined device-specific bit `b ∈ [3..23] ∪ [50..127]`. -/
@[oasis_helper] theorem T_console_only_defined_device_features
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool)
    (hOff : ConsoleOfferedFeaturesValid kind offered sriovCap)
    (hAcc : ConsoleAcceptedFeaturesValid kind offered accepted sriovCap) :
    hasFeatureBit offered VIRTIO_F_VERSION_1 = true ∧
    hasFeatureBit accepted VIRTIO_F_VERSION_1 = true ∧
    (∀ b, ((3 ≤ b ∧ b < 24) ∨ (50 ≤ b ∧ b < 128)) → hasFeatureBit offered b = false) ∧
    (∀ b, ((3 ≤ b ∧ b < 24) ∨ (50 ≤ b ∧ b < 128)) → hasFeatureBit accepted b = false) := by
  refine ⟨hOff.offers_version_1, hAcc.accepts_version_1, ?_, ?_⟩
  · intro b hb
    cases hBit : hasFeatureBit offered b with
    | false => rfl
    | true =>
      have hT := (hasFeatureBit_iff_testBit offered b).mp hBit
      have hM := nat_and_subset_testBit hOff.console_mask_ok b hT
      rw [consoleAllowedFeaturesMask_no_undefined_dev_bit kind sriovCap b hb] at hM
      exact Bool.noConfusion hM
  · intro b hb
    cases hBit : hasFeatureBit accepted b with
    | false => rfl
    | true =>
      have hT := (hasFeatureBit_iff_testBit accepted b).mp hBit
      have hM := nat_and_subset_testBit hAcc.console_mask_ok b hT
      rw [consoleAllowedFeaturesMask_no_undefined_dev_bit kind sriovCap b hb] at hM
      exact Bool.noConfusion hM

/-- **§2.2 + §6 MMIO PCI-Only Feature Prohibition for Console**. -/
@[oasis_helper] theorem T_console_mmio_forbids_pci_only_features
    (offeredMmio acceptedMmio offeredPciNoSriov : Nat)
    (hMmioOff : ConsoleOfferedFeaturesValid .mmio offeredMmio false)
    (hMmioAcc : ConsoleAcceptedFeaturesValid .mmio offeredMmio acceptedMmio false)
    (hPciNoS : ConsoleOfferedFeaturesValid .pci offeredPciNoSriov false) :
    hasFeatureBit offeredMmio VIRTIO_F_SR_IOV = false ∧
    hasFeatureBit offeredMmio VIRTIO_F_NOTIF_CONFIG_DATA = false ∧
    hasFeatureBit offeredMmio VIRTIO_F_ADMIN_VQ = false ∧
    hasFeatureBit acceptedMmio VIRTIO_F_SR_IOV = false ∧
    hasFeatureBit acceptedMmio VIRTIO_F_NOTIF_CONFIG_DATA = false ∧
    hasFeatureBit acceptedMmio VIRTIO_F_ADMIN_VQ = false ∧
    hasFeatureBit offeredPciNoSriov VIRTIO_F_SR_IOV = false := by
  have hDrop : ∀ {m kind sriovCap bit},
      (m &&& consoleAllowedFeaturesMask kind sriovCap) = m →
      (consoleAllowedFeaturesMask kind sriovCap).testBit bit = false →
      hasFeatureBit m bit = false := by
    intro m kind sriovCap bit hSub hMaskF
    cases hB : hasFeatureBit m bit with
    | false => rfl
    | true =>
      have hT := nat_and_subset_testBit hSub bit ((hasFeatureBit_iff_testBit m bit).mp hB)
      rw [hMaskF] at hT
      exact Bool.noConfusion hT
  exact ⟨hDrop hMmioOff.console_mask_ok (by decide),
         hDrop hMmioOff.console_mask_ok (by decide),
         hDrop hMmioOff.console_mask_ok (by decide),
         hDrop hMmioAcc.console_mask_ok (by decide),
         hDrop hMmioAcc.console_mask_ok (by decide),
         hDrop hMmioAcc.console_mask_ok (by decide),
         hDrop hPciNoS.console_mask_ok (by decide)⟩

/-! ## 2. §5.3.2 Virtqueue Index Bijection, Disjointness & Bounds -/

/-- **§5.3.2 Virtqueue Role Bijection Theorem**:
    `consoleQueueRole` and `consoleRoleQueueIdx` form a two-sided bijection between `Nat`
    and `ConsoleQueueRole`. -/
@[model_check "console.ports.one_or_more_and_queues", oasis_helper]
theorem T_console_queue_role_bijection :
    (∀ p, consoleQueueRole (consoleReceiveqIdx p) = .receiveq p) ∧
    (∀ p, consoleQueueRole (consoleTransmitqIdx p) = .transmitq p) ∧
    consoleQueueRole CONSOLE_CONTROL_RXQ = .controlRx ∧
    consoleQueueRole CONSOLE_CONTROL_TXQ = .controlTx ∧
    (∀ qIdx, consoleRoleQueueIdx (consoleQueueRole qIdx) = qIdx) ∧
    (∀ role, consoleQueueRole (consoleRoleQueueIdx role) = role) := by
  have hRx : ∀ p, consoleQueueRole (consoleReceiveqIdx p) = .receiveq p := by
    intro p
    cases p with
    | zero => rfl
    | succ k =>
      unfold consoleReceiveqIdx consoleQueueRole
      have hNe0 : (k + 1 == 0) = false := by simp
      have h0 : (2 * (k + 1 + 1) == 0) = false := beq_false_of_ne (by omega)
      have h1 : (2 * (k + 1 + 1) == 1) = false := beq_false_of_ne (by omega)
      have h2 : (2 * (k + 1 + 1) == 2) = false := beq_false_of_ne (by omega)
      have h3 : (2 * (k + 1 + 1) == 3) = false := beq_false_of_ne (by omega)
      have hEven : (2 * (k + 1 + 1) % 2 == 0) = true := by simp
      simp only [hNe0, h0, h1, h2, h3, hEven, Bool.false_eq_true, ↓reduceIte]
      congr 1; omega
  have hTx : ∀ p, consoleQueueRole (consoleTransmitqIdx p) = .transmitq p := by
    intro p
    cases p with
    | zero => rfl
    | succ k =>
      unfold consoleTransmitqIdx consoleQueueRole
      have hNe0 : (k + 1 == 0) = false := by simp
      have h0 : (2 * (k + 1 + 1) + 1 == 0) = false := beq_false_of_ne (by omega)
      have h1 : (2 * (k + 1 + 1) + 1 == 1) = false := beq_false_of_ne (by omega)
      have h2 : (2 * (k + 1 + 1) + 1 == 2) = false := beq_false_of_ne (by omega)
      have h3 : (2 * (k + 1 + 1) + 1 == 3) = false := beq_false_of_ne (by omega)
      have hOdd : ((2 * (k + 1 + 1) + 1) % 2 == 0) = false := beq_false_of_ne (by omega)
      simp only [hNe0, h0, h1, h2, h3, hOdd, Bool.false_eq_true, ↓reduceIte]
      congr 1; omega
  have hLeft : ∀ qIdx, consoleRoleQueueIdx (consoleQueueRole qIdx) = qIdx := by
    intro qIdx
    match qIdx with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | n + 4 =>
      unfold consoleQueueRole
      have h0 : (n + 4 == 0) = false := beq_false_of_ne (by omega)
      have h1 : (n + 4 == 1) = false := beq_false_of_ne (by omega)
      have h2 : (n + 4 == 2) = false := beq_false_of_ne (by omega)
      have h3 : (n + 4 == 3) = false := beq_false_of_ne (by omega)
      simp only [h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
      by_cases hEv : (n + 4) % 2 = 0
      · have hEvB : ((n + 4) % 2 == 0) = true := beq_iff_eq.mpr hEv
        simp only [hEvB, ↓reduceIte, consoleRoleQueueIdx, consoleReceiveqIdx]
        have hPos : ((n + 4) / 2 - 1 == 0) = false := beq_false_of_ne (by omega)
        simp only [hPos, Bool.false_eq_true, ↓reduceIte]
        omega
      · have hEvB : ((n + 4) % 2 == 0) = false := beq_false_of_ne hEv
        simp only [hEvB, Bool.false_eq_true, ↓reduceIte, consoleRoleQueueIdx, consoleTransmitqIdx]
        have hPos : ((n + 4) / 2 - 1 == 0) = false := beq_false_of_ne (by omega)
        simp only [hPos, Bool.false_eq_true, ↓reduceIte]
        omega
  have hRight : ∀ role, consoleQueueRole (consoleRoleQueueIdx role) = role := by
    intro role
    cases role with
    | receiveq p  => exact hRx p
    | transmitq p => exact hTx p
    | controlRx   => rfl
    | controlTx   => rfl
  exact ⟨hRx, hTx, rfl, rfl, hLeft, hRight⟩

/-- **§5.3.2 Virtqueue Index Disjointness & Injectivity Theorem**:
    `receiveq(p)`, `transmitq(q)`, `controlRx (2)`, and `controlTx (3)` are pairwise disjoint
    and injective in the port index. -/
@[oasis_helper] theorem T_console_queue_indices_disjoint :
    (∀ p q, consoleReceiveqIdx p ≠ consoleTransmitqIdx q) ∧
    (∀ p, consoleReceiveqIdx p ≠ CONSOLE_CONTROL_RXQ ∧ consoleReceiveqIdx p ≠ CONSOLE_CONTROL_TXQ) ∧
    (∀ p, consoleTransmitqIdx p ≠ CONSOLE_CONTROL_RXQ ∧ consoleTransmitqIdx p ≠ CONSOLE_CONTROL_TXQ) ∧
    (∀ p q, consoleReceiveqIdx p = consoleReceiveqIdx q → p = q) ∧
    (∀ p q, consoleTransmitqIdx p = consoleTransmitqIdx q → p = q) := by
  have hBij := T_console_queue_role_bijection
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p q hEq
    have h := congrArg consoleQueueRole hEq
    rw [hBij.1 p, hBij.2.1 q] at h
    exact ConsoleQueueRole.noConfusion h
  · intro p
    constructor <;> intro hEq
    · have h := congrArg consoleQueueRole hEq
      rw [hBij.1 p, hBij.2.2.1] at h
      exact ConsoleQueueRole.noConfusion h
    · have h := congrArg consoleQueueRole hEq
      rw [hBij.1 p, hBij.2.2.2.1] at h
      exact ConsoleQueueRole.noConfusion h
  · intro p
    constructor <;> intro hEq
    · have h := congrArg consoleQueueRole hEq
      rw [hBij.2.1 p, hBij.2.2.1] at h
      exact ConsoleQueueRole.noConfusion h
    · have h := congrArg consoleQueueRole hEq
      rw [hBij.2.1 p, hBij.2.2.2.1] at h
      exact ConsoleQueueRole.noConfusion h
  · intro p q hEq
    have h := congrArg consoleQueueRole hEq
    rw [hBij.1 p, hBij.1 q] at h
    injection h
  · intro p q hEq
    have h := congrArg consoleQueueRole hEq
    rw [hBij.2.1 p, hBij.2.1 q] at h
    injection h

/-- **§5.3.2 Multiport & Single-Port Queue Bounds Theorem**:
    For any `p < maxNrPorts` (with `0 < maxNrPorts`), both `receiveq(p)` and `transmitq(p)` as
    well as `controlRx (2)` and `controlTx (3)` lie strictly within `consoleNumQueues true maxNrPorts`. -/
@[model_check "console.ports.one_or_more_and_queues", oasis_helper]
theorem T_console_queue_indices_in_bounds (maxNrPorts p : Nat)
    (hp : p < maxNrPorts) :
    consoleQueueValid true maxNrPorts (consoleReceiveqIdx p) = true ∧
    consoleQueueValid true maxNrPorts (consoleTransmitqIdx p) = true ∧
    consoleQueueValid true maxNrPorts CONSOLE_CONTROL_RXQ = true ∧
    consoleQueueValid true maxNrPorts CONSOLE_CONTROL_TXQ = true ∧
    consoleQueueValid false maxNrPorts CONSOLE_PORT0_RXQ = true ∧
    consoleQueueValid false maxNrPorts CONSOLE_PORT0_TXQ = true ∧
    consoleQueueValid false maxNrPorts CONSOLE_CONTROL_RXQ = false := by
  unfold consoleQueueValid consoleNumQueues consoleReceiveqIdx consoleTransmitqIdx
    CONSOLE_PORT0_RXQ CONSOLE_PORT0_TXQ CONSOLE_CONTROL_RXQ CONSOLE_CONTROL_TXQ CONSOLE_MIN_QUEUES
  cases p with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
            by omega, by omega, by decide⟩
  | succ k =>
    have hNe0 : (k + 1 == 0) = false := by simp
    simp only [hNe0, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
            by omega, by omega, by decide⟩

/-! ## 3. §5.3.4 Config Space & §5.3.6.2 Control Message Roundtrip Theorems -/

/-- §5.3.4: The bytes at each `virtio_console_config` field encode that field's value. -/
@[oasis_helper] theorem T_console_config_field_slices (c : ConsoleConfigSpace) :
    let bytes := encodeConsoleConfig c
    (bytes.drop (consoleConfigLayout.offsetOf .cols (by decide))).take (consoleConfigLayout.widthOf .cols (by decide)) =
      encodeLE16 c.cols ∧
    (bytes.drop (consoleConfigLayout.offsetOf .rows (by decide))).take (consoleConfigLayout.widthOf .rows (by decide)) =
      encodeLE16 c.rows ∧
    (bytes.drop (consoleConfigLayout.offsetOf .maxNrPorts (by decide))).take
      (consoleConfigLayout.widthOf .maxNrPorts (by decide)) = encodeLE32 c.maxNrPorts ∧
    (bytes.drop (consoleConfigLayout.offsetOf .emergWr (by decide))).take
      (consoleConfigLayout.widthOf .emergWr (by decide)) = encodeLE32 c.emergWr :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- §5.3.4: Every encoded `ConsoleConfigSpace` has exact length `12`. -/
@[oasis_helper] theorem T_console_config_encode_length (c : ConsoleConfigSpace) :
    (encodeConsoleConfig c).length = CONSOLE_CONFIG_SPACE_SIZE := rfl

/-- **§5.3.4 Config Space Encode → Decode Roundtrip Theorem**. -/
@[model_check "console.features.bits_and_config_layout", oasis_helper]
theorem T_console_config_roundtrip (c : ConsoleConfigSpace) :
    decodeConsoleConfig? (encodeConsoleConfig c) = some c := by
  cases c with
  | mk cols rows maxNrPorts emergWr =>
    have hCols := Strong.decodeLE16_encodeLE16 cols
    have hRows := Strong.decodeLE16_encodeLE16 rows
    have hMax := Strong.decodeLE32_encodeLE32 maxNrPorts
    have hEmerg := Strong.decodeLE32_encodeLE32 emergWr
    unfold encodeConsoleConfig encodeLE32 encodeLE16 decodeConsoleConfig? at *
    simp only [List.cons_append, List.nil_append] at *
    rw [hCols, hRows, hMax, hEmerg]

/-- **§5.3.4 Config Space Decode → Encode Roundtrip Theorem**. -/
@[oasis_helper] theorem T_console_config_decode_encode (bs : List UInt8) (c : ConsoleConfigSpace)
    (h : decodeConsoleConfig? bs = some c) :
    encodeConsoleConfig c = bs := by
  match bs with
  | [c0, c1, r0, r1, m0, m1, m2, m3, e0, e1, e2, e3] =>
    unfold decodeConsoleConfig? at h
    cases h
    unfold encodeConsoleConfig
    rw [Strong.encodeLE16_decodeLE16, Strong.encodeLE16_decodeLE16,
        Strong.encodeLE32_decodeLE32, Strong.encodeLE32_decodeLE32]
    rfl
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _]
  | [_, _, _, _, _, _] | [_, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _] | [_, _, _, _, _, _, _, _, _, _]
  | [_, _, _, _, _, _, _, _, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp [decodeConsoleConfig?] at h

/-- §5.3.6.2: All 8 `ConsoleControlEvent` values roundtrip through `toBitVec16` and `fromBitVec16?`. -/
@[oasis_helper] theorem ConsoleControlEvent.fromBitVec16?_toBitVec16 (ev : ConsoleControlEvent) :
    ConsoleControlEvent.fromBitVec16? ev.toBitVec16 = some ev := by
  cases ev <;> decide

/-- §5.3.6.2: The bytes at each `virtio_console_control` field encode that field's value. -/
@[oasis_helper] theorem T_console_control_header_field_slices (h : ConsoleControlHeader) :
    let bytes := encodeConsoleControlHeader h
    (bytes.drop (consoleControlLayout.offsetOf .id (by decide))).take
      (consoleControlLayout.widthOf .id (by decide)) = encodeLE32 h.id ∧
    (bytes.drop (consoleControlLayout.offsetOf .event (by decide))).take
      (consoleControlLayout.widthOf .event (by decide)) = encodeLE16 h.event ∧
    (bytes.drop (consoleControlLayout.offsetOf .value (by decide))).take
      (consoleControlLayout.widthOf .value (by decide)) = encodeLE16 h.value :=
  ⟨rfl, rfl, rfl⟩

/-- §5.3.6.2: A `RESIZE` message carries exactly a `virtio_console_resize` payload after the
    header, with the column and row values at their respective fields. -/
@[oasis_helper] theorem T_console_resize_payload_field_slices (pid : BitVec 32) (cols rows : BitVec 16) :
    let payload := (encodeConsoleControlMsg (.resize pid cols rows)).drop CONSOLE_CONTROL_HEADER_SIZE
    payload.length = CONSOLE_RESIZE_PAYLOAD_SIZE ∧
    (payload.drop (consoleResizeLayout.offsetOf .cols (by decide))).take
      (consoleResizeLayout.widthOf .cols (by decide)) = encodeLE16 cols ∧
    (payload.drop (consoleResizeLayout.offsetOf .rows (by decide))).take
      (consoleResizeLayout.widthOf .rows (by decide)) = encodeLE16 rows :=
  ⟨rfl, rfl, rfl⟩

/-- §5.3.6.2: `ConsoleControlHeader` roundtrips cleanly through 8-byte LE encoding/decoding. -/
@[oasis_helper] theorem T_console_control_header_roundtrip (h : ConsoleControlHeader) :
    decodeConsoleControlHeader? (encodeConsoleControlHeader h) = some h := by
  cases h with
  | mk id ev val =>
    have hId := Strong.decodeLE32_encodeLE32 id
    have hEv := Strong.decodeLE16_encodeLE16 ev
    have hVal := Strong.decodeLE16_encodeLE16 val
    unfold encodeConsoleControlHeader encodeLE32 encodeLE16 decodeConsoleControlHeader? at *
    simp only [List.cons_append, List.nil_append] at *
    rw [hId, hEv, hVal]

private theorem decodeConsoleControlMsg?_encode_header
    (h : ConsoleControlHeader) (tail : List UInt8) :
    decodeConsoleControlMsg? (encodeConsoleControlHeader h ++ tail) =
      match ConsoleControlEvent.fromBitVec16? h.event with
      | none => none
      | some .deviceReady =>
        if tail.isEmpty && (h.value == 0 || h.value == 1) then
          some (.deviceReady (h.value == 1))
        else none
      | some .deviceAdd =>
        if tail.isEmpty then some (.deviceAdd h.id) else none
      | some .deviceRemove =>
        if tail.isEmpty then some (.deviceRemove h.id) else none
      | some .portReady =>
        if tail.isEmpty && (h.value == 0 || h.value == 1) then
          some (.portReady h.id (h.value == 1))
        else none
      | some .consolePort =>
        if tail.isEmpty && (h.value == 0 || h.value == 1) then
          some (.consolePort h.id (h.value == 1))
        else none
      | some .resize =>
        match tail with
        | [c0, c1, r0, r1] => some (.resize h.id (decodeLE16 c0 c1) (decodeLE16 r0 r1))
        | _ => none
      | some .portOpen =>
        if tail.isEmpty && (h.value == 0 || h.value == 1) then
          some (.portOpen h.id (h.value == 1))
        else none
      | some .portName =>
        if tail.any (fun b => b == 0) then none else some (.portName h.id tail) := by
  have hLen : (encodeConsoleControlHeader h).length = CONSOLE_CONTROL_HEADER_SIZE := rfl
  have hGe : ¬ ((encodeConsoleControlHeader h ++ tail).length < CONSOLE_CONTROL_HEADER_SIZE) := by
    simp only [List.length_append, hLen]
    omega
  have hTake : (encodeConsoleControlHeader h ++ tail).take CONSOLE_CONTROL_HEADER_SIZE =
      encodeConsoleControlHeader h := by
    rw [← hLen, List.take_left]
  have hDrop : (encodeConsoleControlHeader h ++ tail).drop CONSOLE_CONTROL_HEADER_SIZE = tail := by
    rw [← hLen, List.drop_left]
  unfold decodeConsoleControlMsg?
  simp only [hGe, ↓reduceIte, hTake, hDrop, T_console_control_header_roundtrip]
  rfl

/-- **§5.3.6.2 Control Message Encode → Decode Roundtrip Theorem**:
    Every `ConsoleControlMsg` (with non-NUL `PORT_NAME` bytes) roundtrips losslessly. -/
@[model_check "console.multiport.driver_device_ready", oasis_helper]
theorem T_console_control_msg_roundtrip (msg : ConsoleControlMsg)
    (hNoNul : ∀ pid bs, msg = .portName pid bs → ∀ b ∈ bs, b ≠ 0) :
    decodeConsoleControlMsg? (encodeConsoleControlMsg msg) = some msg := by
  have hHdr := decodeConsoleControlMsg?_encode_header
  cases msg with
  | deviceReady ok =>
    cases ok <;> decide
  | deviceAdd pid =>
    have hEv : ConsoleControlEvent.fromBitVec16? VIRTIO_CONSOLE_DEVICE_ADD = some .deviceAdd := rfl
    simpa [encodeConsoleControlMsg, hEv] using
      hHdr { id := pid, event := VIRTIO_CONSOLE_DEVICE_ADD, value := 0 } []
  | deviceRemove pid =>
    have hEv : ConsoleControlEvent.fromBitVec16? VIRTIO_CONSOLE_DEVICE_REMOVE = some .deviceRemove := rfl
    simpa [encodeConsoleControlMsg, hEv] using
      hHdr { id := pid, event := VIRTIO_CONSOLE_DEVICE_REMOVE, value := 0 } []
  | portReady pid ok =>
    have hEv : ConsoleControlEvent.fromBitVec16? VIRTIO_CONSOLE_PORT_READY = some .portReady := rfl
    cases ok
    · simpa [encodeConsoleControlMsg, hEv] using
        hHdr { id := pid, event := VIRTIO_CONSOLE_PORT_READY, value := 0 } []
    · simpa [encodeConsoleControlMsg, hEv] using
        hHdr { id := pid, event := VIRTIO_CONSOLE_PORT_READY, value := 1 } []
  | consolePort pid isCon =>
    have hEv : ConsoleControlEvent.fromBitVec16? VIRTIO_CONSOLE_CONSOLE_PORT = some .consolePort := rfl
    cases isCon
    · simpa [encodeConsoleControlMsg, hEv] using
        hHdr { id := pid, event := VIRTIO_CONSOLE_CONSOLE_PORT, value := 0 } []
    · simpa [encodeConsoleControlMsg, hEv] using
        hHdr { id := pid, event := VIRTIO_CONSOLE_CONSOLE_PORT, value := 1 } []
  | resize pid cols rows =>
    have hCols := Strong.decodeLE16_encodeLE16 cols
    have hRows := Strong.decodeLE16_encodeLE16 rows
    have h := hHdr { id := pid, event := VIRTIO_CONSOLE_RESIZE, value := 0 } (encodeLE16 cols ++ encodeLE16 rows)
    change decodeConsoleControlMsg? (encodeConsoleControlHeader { id := pid, event := VIRTIO_CONSOLE_RESIZE, value := 0 } ++ encodeLE16 cols ++ encodeLE16 rows) = _
    rw [List.append_assoc, h]
    unfold encodeLE16 at hCols hRows ⊢
    have hEv : ConsoleControlEvent.fromBitVec16? VIRTIO_CONSOLE_RESIZE = some .resize := rfl
    simp [hEv, hCols, hRows]
  | portOpen pid isOpen =>
    have hEv : ConsoleControlEvent.fromBitVec16? VIRTIO_CONSOLE_PORT_OPEN = some .portOpen := rfl
    cases isOpen
    · simpa [encodeConsoleControlMsg, hEv] using
        hHdr { id := pid, event := VIRTIO_CONSOLE_PORT_OPEN, value := 0 } []
    · simpa [encodeConsoleControlMsg, hEv] using
        hHdr { id := pid, event := VIRTIO_CONSOLE_PORT_OPEN, value := 1 } []
  | portName pid nameBytes =>
    have hNul : nameBytes.any (fun b => b == 0) = false := by
      cases hAny : nameBytes.any (fun b => b == 0) with
      | false => rfl
      | true =>
        rcases List.any_eq_true.mp hAny with ⟨b, hbMem, hbEq⟩
        exact absurd (beq_iff_eq.mp hbEq) (hNoNul pid nameBytes rfl b hbMem)
    have h := hHdr { id := pid, event := VIRTIO_CONSOLE_PORT_NAME, value := 0 } nameBytes
    have hEv : ConsoleControlEvent.fromBitVec16? VIRTIO_CONSOLE_PORT_NAME = some .portName := rfl
    simpa [encodeConsoleControlMsg, hEv, hNul] using h

/-- §5.3.6.2: Any `PORT_NAME` payload containing a NUL (`0x00`) byte is rejected by `decodeConsoleControlMsg?`. -/
@[oasis_helper] theorem T_console_port_name_nul_rejected (pid : BitVec 32) (nameBytes : List UInt8)
    (hHasNul : (0 : UInt8) ∈ nameBytes) :
    decodeConsoleControlMsg? (encodeConsoleControlMsg (.portName pid nameBytes)) = none := by
  have hAny : nameBytes.any (fun b => b == 0) = true :=
    List.any_eq_true.mpr ⟨0, hHasNul, rfl⟩
  have h := decodeConsoleControlMsg?_encode_header { id := pid, event := VIRTIO_CONSOLE_PORT_NAME, value := 0 } nameBytes
  have hEv : ConsoleControlEvent.fromBitVec16? VIRTIO_CONSOLE_PORT_NAME = some .portName := rfl
  simpa [encodeConsoleControlMsg, hEv, hAny] using h

/-- §5.3.5.1: `applyConsoleEmergWrite` appends the lower byte of `val` to `emergLog`
    while preserving all port states and `ConsolePortLifecycleInv`. -/
@[oasis_helper] theorem T_console_emerg_write_pre_init_semantics (st : ConsoleState) (val : BitVec 32)
    (hInv : ConsolePortLifecycleInv st) :
    let st' := applyConsoleEmergWrite st val
    st'.emergLog = st.emergLog ++ [UInt8.ofNat (val.toNat % 256)] ∧
    st'.ports = st.ports ∧
    ConsolePortLifecycleInv st' := by
  have hByte : consoleEmergWrByte val = UInt8.ofNat (val.toNat % 256) := by
    apply UInt8.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    simp [consoleEmergWrByte, BitVec.extractLsb'_toNat, UInt8.toNat_ofNat']
  exact ⟨by simp [applyConsoleEmergWrite, hByte], rfl, ⟨hInv.ports_in_bounds, hInv.ports_unique⟩⟩

/-! ## 4. Bidirectional `*_iff` Equivalences for §5.3.6 Data & Control Validators -/

/-- `exec ↔ decl` equivalence for `consoleReceiveqRequestCheck` (§5.3.6.1). -/
@[model_check "console.data.no_readable_in_receiveq", oasis_helper]
theorem consoleReceiveqRequestCheck_iff
    (pol : ConsolePolicy) (readable writable : List GuestRange) :
    consoleReceiveqRequestCheck pol readable writable = true ↔
      ConsoleReceiveqRequestValid pol readable writable := by
  unfold consoleReceiveqRequestCheck
  cases hZ : pol.zeroLenDirIsViolation
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hR, hW⟩; exact ⟨by simp [hZ, hR], hW⟩
    · rintro ⟨hR, hW⟩; simp [hZ] at hR; exact ⟨hR, hW⟩
  · simp only [↓reduceIte, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨hR, hW⟩; exact ⟨by simp [hZ, hR], hW⟩
    · rintro ⟨hR, hW⟩; simp [hZ] at hR; exact ⟨hR, hW⟩

/-- `exec ↔ decl` equivalence for `consoleTransmitqRequestCheck` (§5.3.6.1). -/
@[model_check "console.data.no_writable_in_transmitq", oasis_helper]
theorem consoleTransmitqRequestCheck_iff
    (pol : ConsolePolicy) (readable writable : List GuestRange) :
    consoleTransmitqRequestCheck pol readable writable = true ↔
      ConsoleTransmitqRequestValid pol readable writable := by
  unfold consoleTransmitqRequestCheck
  cases hZ : pol.zeroLenDirIsViolation
  · simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hW; exact ⟨by simp [hZ, hW]⟩
    · intro h; have hW := h.no_writable; simp [hZ] at hW; exact hW
  · simp only [↓reduceIte, List.isEmpty_iff]
    constructor
    · intro hW; exact ⟨by simp [hZ, hW]⟩
    · intro h; have hW := h.no_writable; simp [hZ] at hW; exact hW

/-- `exec ↔ decl` equivalence for `consoleReceiveqResponseCheck` (§5.3.6, §2.7.8.2). -/
@[model_check "console.data.no_readable_in_receiveq", oasis_helper]
theorem consoleReceiveqResponseCheck_iff
    (writable : List GuestRange) (payload : List UInt8) (reportedUsedLen : Nat) :
    consoleReceiveqResponseCheck writable payload.length reportedUsedLen = true ↔
      ConsoleReceiveqResponseValid writable payload reportedUsedLen := by
  unfold consoleReceiveqResponseCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

@[local simp] private theorem consolePortDriverReady_iff (ports : List ConsolePortState) (pid : Nat) :
    consolePortDriverReady ports pid = true ↔
      ∃ p, lookupConsolePort ports pid = some p ∧ p.driverReady = true := by
  unfold consolePortDriverReady
  cases h : lookupConsolePort ports pid with
  | none => simp
  | some p => simp

@[local simp] private theorem consolePortIsReadyConsole_iff (ports : List ConsolePortState) (pid : Nat) :
    consolePortIsReadyConsole ports pid = true ↔
      ∃ p, lookupConsolePort ports pid = some p ∧ p.driverReady = true ∧ p.isConsole = true := by
  unfold consolePortIsReadyConsole
  cases h : lookupConsolePort ports pid with
  | none => simp
  | some p => simp [Bool.and_eq_true]

/-- `exec ↔ decl` equivalence for `consoleDeviceControlEmitCheck` (§5.3.5, §5.3.6.2.1). -/
@[model_check "console.multiport.device_add_unique_and_bounded",
  model_check "console.multiport.device_remove_existing_only",
  model_check "console.multiport.init_handshake_order", oasis_helper]
theorem consoleDeviceControlEmitCheck_iff
    (st : ConsoleState) (msg : ConsoleControlMsg) :
    consoleDeviceControlEmitCheck st msg = true ↔
      ConsoleDeviceControlEmitValid st msg := by
  cases msg <;> simp [consoleDeviceControlEmitCheck, ConsoleDeviceControlEmitValid, and_assoc]

/-! ## 5. Data-Plane Directional Rejection & Compliant Execution (§5.3.6.1) -/

/-- **§5.3.6.1 Receiveq Directional Rejection Theorem**:
    Under strict policy, placing ANY device-readable descriptor on `receiveq(p)` faults with
    `.forbiddenReadableBuffers` and leaves guest RAM completely unmodified (`mem' = mem`). -/
@[oasis_helper] theorem T_console_receiveq_rejects_readable_strict
    (cfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem) (p : Nat)
    (readable writable : List GuestRange)
    (hStrict : cfg.policy = ConsolePolicy.oasisStrict)
    (hQValid : consoleQueueValid st.multiport st.maxNrPorts (consoleReceiveqIdx p) = true)
    (hReadable : readable ≠ []) :
    execDeviceProtocolChain (consoleProtocol cfg) st mem (consoleReceiveqIdx p) readable writable =
      .faulted st mem (.forbiddenReadableBuffers (readByteStream mem readable).length) := by
  have hRole := T_console_queue_role_bijection.1 p
  have hNotEmpty : (!readable.isEmpty) = true := by
    cases readable with
    | nil => exact absurd rfl hReadable
    | cons _ _ => rfl
  unfold execDeviceProtocolChain consoleProtocol handleConsoleChain
  dsimp only
  simp [hQValid, hRole, hStrict, ConsolePolicy.oasisStrict, hNotEmpty]

/-- **§5.3.6.1 Transmitq Directional Rejection Theorem**:
    Under strict policy, placing ANY device-writable descriptor (including zero-length) on
    `transmitq(p)` faults with `.forbiddenWritableBuffers` and leaves guest RAM unmodified (`mem' = mem`). -/
@[oasis_helper] theorem T_console_transmitq_rejects_writable_strict
    (cfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem) (p : Nat)
    (readable writable : List GuestRange)
    (hStrict : cfg.policy = ConsolePolicy.oasisStrict)
    (hQValid : consoleQueueValid st.multiport st.maxNrPorts (consoleTransmitqIdx p) = true)
    (hWritable : writable ≠ []) :
    execDeviceProtocolChain (consoleProtocol cfg) st mem (consoleTransmitqIdx p) readable writable =
      .faulted st mem (.forbiddenWritableBuffers (totalRangeBytes writable)) := by
  have hRole := T_console_queue_role_bijection.2.1 p
  have hNotEmpty : (!writable.isEmpty) = true := by
    cases writable with
    | nil => exact absurd rfl hWritable
    | cons _ _ => rfl
  unfold execDeviceProtocolChain consoleProtocol handleConsoleChain
  dsimp only
  simp [hQValid, hRole, hStrict, ConsolePolicy.oasisStrict, hNotEmpty]

/-- **§5.3.6.1 + §5.3.6.2 Control-Queue Directional Rejection Theorem**:
    Under strict policy, ANY readable descriptor on `control receiveq (2)` faults with
    `.forbiddenReadableBuffers`, and ANY writable descriptor (including zero-length) on
    `control transmitq (3)` faults with `.forbiddenWritableBuffers`, preserving guest RAM in both cases. -/
@[oasis_helper] theorem T_console_control_directional_rejection_strict
    (cfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem)
    (readable writable : List GuestRange)
    (hStrict : cfg.policy = ConsolePolicy.oasisStrict)
    (hMp : st.multiport = true) (hMax : 0 < st.maxNrPorts) :
    (readable ≠ [] →
      execDeviceProtocolChain (consoleProtocol cfg) st mem CONSOLE_CONTROL_RXQ readable writable =
        .faulted st mem (.forbiddenReadableBuffers (readByteStream mem readable).length)) ∧
    (writable ≠ [] →
      execDeviceProtocolChain (consoleProtocol cfg) st mem CONSOLE_CONTROL_TXQ readable writable =
        .faulted st mem (.forbiddenWritableBuffers (totalRangeBytes writable))) := by
  have hQvRx : consoleQueueValid st.multiport st.maxNrPorts CONSOLE_CONTROL_RXQ = true := by
    rw [hMp]; exact (T_console_queue_indices_in_bounds st.maxNrPorts 0 hMax).2.2.1
  have hQvTx : consoleQueueValid st.multiport st.maxNrPorts CONSOLE_CONTROL_TXQ = true := by
    rw [hMp]; exact (T_console_queue_indices_in_bounds st.maxNrPorts 0 hMax).2.2.2.1
  constructor
  · intro hReadable
    have hNotEmpty : (!readable.isEmpty) = true := by
      cases readable with
      | nil => exact absurd rfl hReadable
      | cons _ _ => rfl
    unfold execDeviceProtocolChain consoleProtocol handleConsoleChain
    dsimp only
    simp [hQvRx, T_console_queue_role_bijection.2.2.1, hStrict, ConsolePolicy.oasisStrict, hNotEmpty]
  · intro hWritable
    have hNotEmpty : (!writable.isEmpty) = true := by
      cases writable with
      | nil => exact absurd rfl hWritable
      | cons _ _ => rfl
    unfold execDeviceProtocolChain consoleProtocol handleConsoleChain
    dsimp only
    simp [hQvTx, T_console_queue_role_bijection.2.2.2.1, hStrict, ConsolePolicy.oasisStrict, hNotEmpty]

/-- **§5.3.6 Compliant Receiveq Execution Theorem**:
    On a valid `receiveq(p)` request for a driver-ready, host-open port `port`, `execDeviceProtocolChain`
    writes `chunk := port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))`,
    reports `usedLen = chunk.length` satisfying `ConsoleReceiveqResponseValid`, and confines
    writes strictly to `(flatRanges writable).take chunk.length`. -/
@[oasis_helper] theorem T_console_receiveq_step_compliant
    (cfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem)
    (p : Nat) (port : ConsolePortState) (readable writable : List GuestRange)
    (hQValid : consoleQueueValid st.multiport st.maxNrPorts (consoleReceiveqIdx p) = true)
    (hReq : ConsoleReceiveqRequestValid cfg.policy readable writable)
    (hPort : lookupConsolePort st.ports p = some port)
    (hReady : port.driverReady = true)
    (hHostOpen : port.hostOpen = true) :
    let maxN := min (totalRangeBytes writable) (U32_MOD - 1)
    let chunk := port.rxPending.take maxN
    let rest := port.rxPending.drop maxN
    let st' : ConsoleState :=
      { st with
        ports          := updateConsolePort st.ports { port with rxPending := rest }
        rxBytesServed  := st.rxBytesServed + chunk.length
        requestsServed := st.requestsServed + 1 }
    let mem' := writeConsumerStream mem writable chunk
    execDeviceProtocolChain (consoleProtocol cfg) st mem (consoleReceiveqIdx p) readable writable =
      .completed st' mem' chunk.length ∧
    ConsoleReceiveqResponseValid writable chunk chunk.length ∧
    (∀ a, a ∉ (flatRanges writable).take chunk.length → mem' a = mem a) := by
  have hRole := T_console_queue_role_bijection.1 p
  have hReadBadF : (if cfg.policy.zeroLenDirIsViolation then !readable.isEmpty
                    else !(readByteStream mem readable).isEmpty) = false := by
    have hNoR := hReq.no_readable
    cases hZ : cfg.policy.zeroLenDirIsViolation
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hNoR ⊢
      have hLen0 : (readByteStream mem readable).length = 0 := by
        simp [readByteStream, flatRanges_length, hNoR]
      simp [List.eq_nil_of_length_eq_zero hLen0]
    · simp only [hZ, ↓reduceIte] at hNoR ⊢
      subst hNoR; rfl
  have hCapNe0 : (totalRangeBytes writable == 0) = false :=
    beq_false_of_ne (by have := hReq.has_writable_cap; omega)
  have hChunkLe : (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))).length ≤
      totalRangeBytes writable := by
    rw [List.length_take]; omega
  have hChunkLt : (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))).length < U32_MOD := by
    rw [List.length_take]; unfold U32_MOD; omega
  have hHandle :
      (consoleProtocol cfg).onEvent (.chain (consoleReceiveqIdx p) (readByteStream mem readable)
        (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable)) st =
      .complete
        { st with
          ports          := updateConsolePort st.ports { port with rxPending := port.rxPending.drop (min (totalRangeBytes writable) (U32_MOD - 1)) }
          rxBytesServed  := st.rxBytesServed + (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))).length
          requestsServed := st.requestsServed + 1 }
        (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))) := by
    unfold consoleProtocol handleConsoleChain
    dsimp only
    simp [hQValid, hRole, hReadBadF, hCapNe0, hPort, hReady, hHostOpen]
  have hExec :
      execDeviceProtocolChain (consoleProtocol cfg) st mem (consoleReceiveqIdx p) readable writable =
      .completed
        { st with
          ports          := updateConsolePort st.ports { port with rxPending := port.rxPending.drop (min (totalRangeBytes writable) (U32_MOD - 1)) }
          rxBytesServed  := st.rxBytesServed + (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))).length
          requestsServed := st.requestsServed + 1 }
        (writeConsumerStream mem writable (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))))
        (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))).length := by
    unfold execDeviceProtocolChain
    dsimp only
    rw [hHandle]
    have hNotGt : ¬ (totalRangeBytes writable < (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))).length) := by omega
    have hNotGe : ¬ (U32_MOD ≤ (port.rxPending.take (min (totalRangeBytes writable) (U32_MOD - 1))).length) := by omega
    have hCanStart : (consoleProtocol cfg).canStart st (consoleReceiveqIdx p) = true := rfl
    simp only [hCanStart, Bool.not_true, Bool.false_eq_true, gt_iff_lt, ge_iff_le, hNotGt, hNotGe, ↓reduceIte]
  refine ⟨hExec, ⟨hChunkLe, hChunkLt, rfl⟩, ?_⟩
  intro a ha
  exact (execDeviceProtocolChain_writes_confined (consoleProtocol cfg) st _ mem _
    (consoleReceiveqIdx p) readable writable _ hExec).1 a ha

/-- **§5.3.6 Compliant Transmitq Execution Theorem**:
    On a valid `transmitq(p)` request (`ConsoleTransmitqRequestValid`) for a driver-ready,
    guest-open port `port`, `execDeviceProtocolChain` consumes `reqBytes := readByteStream mem readable`,
    reports `usedLen = 0` (§2.7.8.2, §5.3.6.3), and leaves guest RAM completely unmodified (`mem' = mem`). -/
@[oasis_helper] theorem T_console_transmitq_step_compliant
    (cfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem)
    (p : Nat) (port : ConsolePortState) (readable writable : List GuestRange)
    (hQValid : consoleQueueValid st.multiport st.maxNrPorts (consoleTransmitqIdx p) = true)
    (hReq : ConsoleTransmitqRequestValid cfg.policy readable writable)
    (hPort : lookupConsolePort st.ports p = some port)
    (hReady : port.driverReady = true)
    (hGuestOpen : port.guestOpen = true) :
    let reqBytes := readByteStream mem readable
    let st' : ConsoleState :=
      { st with
        ports           := updateConsolePort st.ports { port with txLog := port.txLog ++ reqBytes }
        txBytesConsumed := st.txBytesConsumed + reqBytes.length
        requestsServed  := st.requestsServed + 1 }
    execDeviceProtocolChain (consoleProtocol cfg) st mem (consoleTransmitqIdx p) readable writable =
      .completed st' mem 0 := by
  have hRole := T_console_queue_role_bijection.2.1 p
  have hWriteBadF : (if cfg.policy.zeroLenDirIsViolation then !writable.isEmpty
                     else decide (totalRangeBytes writable > 0)) = false := by
    have hNoW := hReq.no_writable
    cases hZ : cfg.policy.zeroLenDirIsViolation
    · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hNoW ⊢
      simp [hNoW]
    · simp only [hZ, ↓reduceIte] at hNoW ⊢
      subst hNoW; rfl
  have hWriteEmpty : writeConsumerStream mem writable [] = mem := by
    unfold writeConsumerStream writeConsumerBytes
    cases flatRanges writable <;> rfl
  unfold execDeviceProtocolChain consoleProtocol handleConsoleChain
  dsimp only
  simp only [hQValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRole, hWriteBadF,
    hPort, hReady, hGuestOpen, Bool.and_self,
    List.length_nil, gt_iff_lt, ge_iff_le, Nat.not_lt_zero, Nat.not_le.mpr (by decide : 0 < U32_MOD),
    hWriteEmpty]

/-! ## 6. Multiport Control-Protocol Port-Lifecycle Safety (§5.3.6.2.1, §5.3.6.2.2) -/

private theorem consolePortExists_eq_false_iff (ports : List ConsolePortState) (pid : Nat) :
    consolePortExists ports pid = false ↔ pid ∉ ports.map ConsolePortState.portId := by
  unfold consolePortExists
  simp only [List.any_eq_false, beq_iff_eq, List.mem_map]
  constructor
  · intro h ⟨p, hp, hEq⟩; exact h p hp hEq
  · intro h p hp hEq; exact h ⟨p, hp, hEq⟩

private theorem map_portId_updateConsolePort (ports : List ConsolePortState) (p : ConsolePortState) :
    (updateConsolePort ports p).map ConsolePortState.portId = ports.map ConsolePortState.portId := by
  induction ports with
  | nil => rfl
  | cons hd tl ih =>
    simp only [updateConsolePort, List.map_cons] at ih ⊢
    by_cases hEq : hd.portId = p.portId
    · simp only [hEq, beq_self_eq_true, ↓reduceIte, ih]
    · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte, ih]

private theorem updateConsolePort_preserves_bounds (ports : List ConsolePortState)
    (p : ConsolePortState) (maxNr : Nat)
    (hBnd : ∀ q ∈ ports, q.portId < maxNr) :
    ∀ q ∈ updateConsolePort ports p, q.portId < maxNr := by
  intro q hq
  unfold updateConsolePort at hq
  rcases List.mem_map.mp hq with ⟨cur, hCur, rfl⟩
  by_cases hEq : cur.portId = p.portId
  · simp only [hEq, beq_self_eq_true, ↓reduceIte]
    rw [← hEq]; exact hBnd cur hCur
  · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte]
    exact hBnd cur hCur

private theorem removeConsolePort_preserves_inv (ports : List ConsolePortState)
    (pid maxNr : Nat)
    (hBnd : ∀ q ∈ ports, q.portId < maxNr)
    (hNodup : (ports.map ConsolePortState.portId).Nodup) :
    (∀ q ∈ removeConsolePort ports pid, q.portId < maxNr) ∧
    ((removeConsolePort ports pid).map ConsolePortState.portId).Nodup := by
  constructor
  · intro q hq
    exact hBnd q (List.mem_filter.mp hq).1
  · induction ports with
    | nil => simp [removeConsolePort]
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      have hBndTl : ∀ q ∈ tl, q.portId < maxNr := fun q hq => hBnd q (List.mem_cons_of_mem hd hq)
      have hRec := ih hBndTl hNodup.2
      unfold removeConsolePort
      by_cases hNe : hd.portId != pid
      · simp only [List.filter_cons, hNe, ↓reduceIte, List.map_cons, List.nodup_cons]
        refine ⟨?_, hRec⟩
        intro hMem
        rcases List.mem_map.mp hMem with ⟨q, hqF, hqEq⟩
        exact hNodup.1 (List.mem_map.mpr ⟨q, (List.mem_filter.mp hqF).1, hqEq⟩)
      · simp only [List.filter_cons, hNe, Bool.false_eq_true, ↓reduceIte]
        exact hRec

/-- Clean initial `initConsoleState cfg` always satisfies `ConsolePortLifecycleInv` (§5.3.6.2.1). -/
@[oasis_helper] theorem initConsoleState_portLifecycleInv (cfg : ConsoleConfig) :
    ConsolePortLifecycleInv (initConsoleState cfg) := by
  unfold initConsoleState
  cases cfg.multiport with
  | false =>
    refine ⟨?_, by simp⟩
    intro p hp
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hp
    subst hp
    dsimp only
    omega
  | true =>
    refine ⟨?_, by simp⟩
    intro _ hp
    simp only [↓reduceIte, List.not_mem_nil] at hp

/-- **§5.3.6.2.1 Device Control Emission Port-Lifecycle Safety Theorem**:
    Every accepted `emitConsoleDeviceControl` preserves `ConsolePortLifecycleInv`
    (all port IDs strictly `< maxNrPorts` and strictly duplicate-free). -/
@[model_check "console.multiport.device_add_unique_and_bounded", oasis_helper]
theorem T_console_emit_preserves_portLifecycleInv
    (st st' : ConsoleState) (msg : ConsoleControlMsg)
    (hInv : ConsolePortLifecycleInv st)
    (hEmit : emitConsoleDeviceControl st msg = some st') :
    ConsolePortLifecycleInv st' := by
  unfold emitConsoleDeviceControl at hEmit
  cases hChk : consoleDeviceControlEmitCheck st msg with
  | false => simp [hChk] at hEmit
  | true =>
    simp only [hChk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hEmit
    cases msg with
    | deviceAdd pid =>
      cases hEmit
      have hValid := (consoleDeviceControlEmitCheck_iff st (.deviceAdd pid)).mp hChk
      rcases hValid with ⟨_, _, hLt, hNotEx⟩
      have hNotMem := (consolePortExists_eq_false_iff st.ports pid.toNat).mp hNotEx
      refine ⟨?_, ?_⟩
      · intro q hq
        simp only [List.mem_append, List.mem_singleton] at hq
        rcases hq with hOld | rfl
        · exact hInv.ports_in_bounds q hOld
        · exact hLt
      · simp only [List.map_append, List.map_singleton]
        exact List.nodup_append.mpr ⟨hInv.ports_unique, by simp, fun a ha b hb => by
          simp only [List.mem_singleton] at hb; subst hb; intro hEq; subst hEq; exact hNotMem ha⟩
    | deviceRemove pid =>
      cases hEmit
      have hRem := removeConsolePort_preserves_inv st.ports pid.toNat st.maxNrPorts
        hInv.ports_in_bounds hInv.ports_unique
      exact ⟨hRem.1, hRem.2⟩
    | consolePort pid isCon =>
      cases hEmit
      cases hL : lookupConsolePort st.ports pid.toNat with
      | none => exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
      | some port =>
        exact ⟨updateConsolePort_preserves_bounds st.ports _ st.maxNrPorts hInv.ports_in_bounds,
               by rw [map_portId_updateConsolePort]; exact hInv.ports_unique⟩
    | resize pid cols rows =>
      cases hEmit
      cases hL : lookupConsolePort st.ports pid.toNat with
      | none => exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
      | some port =>
        exact ⟨updateConsolePort_preserves_bounds st.ports _ st.maxNrPorts hInv.ports_in_bounds,
               by rw [map_portId_updateConsolePort]; exact hInv.ports_unique⟩
    | portOpen pid isOpen =>
      cases hEmit
      cases hL : lookupConsolePort st.ports pid.toNat with
      | none => exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
      | some port =>
        exact ⟨updateConsolePort_preserves_bounds st.ports _ st.maxNrPorts hInv.ports_in_bounds,
               by rw [map_portId_updateConsolePort]; exact hInv.ports_unique⟩
    | portName pid nameBytes =>
      cases hEmit
      cases hL : lookupConsolePort st.ports pid.toNat with
      | none => exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
      | some port =>
        exact ⟨updateConsolePort_preserves_bounds st.ports _ st.maxNrPorts hInv.ports_in_bounds,
               by rw [map_portId_updateConsolePort]; exact hInv.ports_unique⟩
    | deviceReady _ | portReady _ _ =>
      cases hEmit

/-- **§5.3.6.2 Driver Control Application Port-Lifecycle Safety Theorem**:
    Every accepted `applyConsoleDriverControl` preserves `ConsolePortLifecycleInv`. -/
@[model_check "console.multiport.driver_device_ready", oasis_helper]
theorem T_console_apply_driver_preserves_portLifecycleInv
    (st st' : ConsoleState) (msg : ConsoleControlMsg)
    (hInv : ConsolePortLifecycleInv st)
    (hApp : applyConsoleDriverControl st msg = some st') :
    ConsolePortLifecycleInv st' := by
  cases msg with
  | deviceReady ok =>
    unfold applyConsoleDriverControl at hApp
    dsimp only at hApp
    cases hMp : st.multiport with
    | false => simp [hMp] at hApp
    | true =>
      simp only [hMp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp
      cases hApp; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
  | portReady pid ok =>
    unfold applyConsoleDriverControl at hApp
    dsimp only at hApp
    by_cases hPre : (!st.multiport || !st.driverDeviceReady) = true
    · simp [hPre] at hApp
    · simp only [hPre] at hApp
      cases hL : lookupConsolePort st.ports pid.toNat with
      | none => simp [hL] at hApp
      | some port =>
        simp only [hL] at hApp; cases hApp
        exact ⟨updateConsolePort_preserves_bounds st.ports _ st.maxNrPorts hInv.ports_in_bounds,
               by rw [map_portId_updateConsolePort]; exact hInv.ports_unique⟩
  | portOpen pid isOpen =>
    unfold applyConsoleDriverControl at hApp
    dsimp only at hApp
    by_cases hPre : (!st.multiport || !st.driverDeviceReady) = true
    · simp [hPre] at hApp
    · simp only [hPre] at hApp
      cases hL : lookupConsolePort st.ports pid.toNat with
      | none => simp [hL] at hApp
      | some port =>
        simp only [hL] at hApp
        cases hDr : port.driverReady with
        | false => simp [hDr] at hApp
        | true =>
          simp only [hDr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hApp
          cases hApp
          exact ⟨updateConsolePort_preserves_bounds st.ports _ st.maxNrPorts hInv.ports_in_bounds,
                 by rw [map_portId_updateConsolePort]; exact hInv.ports_unique⟩
  | deviceAdd _ | deviceRemove _ | consolePort _ _ | resize _ _ _ | portName _ _ =>
    simp [applyConsoleDriverControl] at hApp

/-- Every `handleConsoleChain` step preserves `ConsolePortLifecycleInv` across all queues. -/
@[oasis_helper] theorem T_console_handleChain_preserves_portLifecycleInv
    (cfg : ConsoleConfig) (st st' : ConsoleState) (qIdx : Nat)
    (reqBytes : List UInt8) (hasReadableDesc hasWritableDesc : Bool)
    (writableCap : Nat) (respBytes : List UInt8)
    (hInv : ConsolePortLifecycleInv st)
    (hRes : handleConsoleChain cfg st qIdx reqBytes hasReadableDesc hasWritableDesc writableCap = .complete st' respBytes) :
    ConsolePortLifecycleInv st' := by
  unfold handleConsoleChain at hRes
  split at hRes
  · cases hRes
  · dsimp only at hRes
    split at hRes
    · rename_i pid _
      by_cases hRb : (if cfg.policy.zeroLenDirIsViolation then hasReadableDesc else !reqBytes.isEmpty) = true
      · simp only [hRb, ↓reduceIte] at hRes
        cases hPol : cfg.policy.dirViolationPolicy with
        | rejectFault => simp only [hPol] at hRes; cases hRes
        | completeZero => simp only [hPol] at hRes; cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
      · have hRbF : (if cfg.policy.zeroLenDirIsViolation then hasReadableDesc else !reqBytes.isEmpty) = false :=
          Bool.eq_false_iff.mpr hRb
        simp only [hRbF, Bool.false_eq_true, ↓reduceIte] at hRes
        split at hRes
        · cases hRes
        · cases hL : lookupConsolePort st.ports pid with
          | none =>
            simp only [hL] at hRes; cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
          | some port =>
            simp only [hL] at hRes
            split at hRes
            · cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
            · cases hRes
              exact ⟨updateConsolePort_preserves_bounds st.ports _ st.maxNrPorts hInv.ports_in_bounds,
                     by rw [map_portId_updateConsolePort]; exact hInv.ports_unique⟩
    · rename_i pid _
      by_cases hWb : (if cfg.policy.zeroLenDirIsViolation then hasWritableDesc else decide (writableCap > 0)) = true
      · simp only [hWb, ↓reduceIte] at hRes
        cases hPol : cfg.policy.dirViolationPolicy with
        | rejectFault => simp only [hPol] at hRes; cases hRes
        | completeZero => simp only [hPol] at hRes; cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
      · have hWbF : (if cfg.policy.zeroLenDirIsViolation then hasWritableDesc else decide (writableCap > 0)) = false :=
          Bool.eq_false_iff.mpr hWb
        simp only [hWbF, Bool.false_eq_true, ↓reduceIte] at hRes
        cases hL : lookupConsolePort st.ports pid with
        | none =>
          simp only [hL] at hRes; cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
        | some port =>
          simp only [hL] at hRes
          split at hRes
          · cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
          · cases hRes
            exact ⟨updateConsolePort_preserves_bounds st.ports _ st.maxNrPorts hInv.ports_in_bounds,
                   by rw [map_portId_updateConsolePort]; exact hInv.ports_unique⟩
    · by_cases hRb : (if cfg.policy.zeroLenDirIsViolation then hasReadableDesc else !reqBytes.isEmpty) = true
      · simp only [hRb, ↓reduceIte] at hRes
        cases hPol : cfg.policy.dirViolationPolicy with
        | rejectFault => simp only [hPol] at hRes; cases hRes
        | completeZero => simp only [hPol] at hRes; cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
      · have hRbF : (if cfg.policy.zeroLenDirIsViolation then hasReadableDesc else !reqBytes.isEmpty) = false :=
          Bool.eq_false_iff.mpr hRb
        simp only [hRbF, Bool.false_eq_true, ↓reduceIte] at hRes
        split at hRes
        · cases hRes
        · cases hPend : st.pendingControlRx with
          | nil => simp only [hPend] at hRes; cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
          | cons m ms =>
            simp only [hPend] at hRes
            split at hRes
            · cases hRes
            · split at hRes
              · cases hRes
              · cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
    · by_cases hWb : (if cfg.policy.zeroLenDirIsViolation then hasWritableDesc else decide (writableCap > 0)) = true
      · simp only [hWb, ↓reduceIte] at hRes
        cases hPol : cfg.policy.dirViolationPolicy with
        | rejectFault => simp only [hPol] at hRes; cases hRes
        | completeZero => simp only [hPol] at hRes; cases hRes; exact ⟨hInv.ports_in_bounds, hInv.ports_unique⟩
      · have hWbF : (if cfg.policy.zeroLenDirIsViolation then hasWritableDesc else decide (writableCap > 0)) = false :=
          Bool.eq_false_iff.mpr hWb
        simp only [hWbF, Bool.false_eq_true, ↓reduceIte] at hRes
        cases hDec : decodeConsoleControlMsg? reqBytes with
        | none => simp only [hDec] at hRes; cases hRes
        | some msg =>
          simp only [hDec] at hRes
          cases hApp : applyConsoleDriverControl st msg with
          | none => simp only [hApp] at hRes; cases hRes
          | some st1 =>
            simp only [hApp] at hRes; cases hRes
            have h1 := T_console_apply_driver_preserves_portLifecycleInv st st1 msg hInv hApp
            exact ⟨h1.ports_in_bounds, h1.ports_unique⟩

/-- **§5.3.6.2.1 `DEVICE_ADD` Normative Rejection Theorem**:
    The device MUST NOT specify an existing port or a port `≥ max_nr_ports` in `DEVICE_ADD`. -/
@[oasis_helper] theorem T_console_device_add_rejects_duplicate_and_oob (st : ConsoleState) (pid : BitVec 32) :
    (consolePortExists st.ports pid.toNat = true →
      emitConsoleDeviceControl st (.deviceAdd pid) = none) ∧
    (st.maxNrPorts ≤ pid.toNat →
      emitConsoleDeviceControl st (.deviceAdd pid) = none) := by
  constructor
  · intro hEx
    simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, hEx]
  · intro hGe
    have hNotLt : ¬ (pid.toNat < st.maxNrPorts) := by omega
    simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, hNotLt]

/-- **§5.3.6.2.1 `DEVICE_REMOVE` Normative Rejection Theorem**:
    The device MUST NOT specify a port in `DEVICE_REMOVE` that was not created by `DEVICE_ADD`. -/
@[oasis "console.multiport.device_remove_existing_only" refinement]
theorem T_console_device_remove_rejects_missing (st : ConsoleState) (pid : BitVec 32)
    (hMissing : consolePortExists st.ports pid.toNat = false) :
    emitConsoleDeviceControl st (.deviceRemove pid) = none := by
  simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, hMissing]

/-- **§5.3.5 Item 3 `DEVICE_READY` Ordering Gate (`AMB-CON-06`)**:
    Before the driver signals `VIRTIO_CONSOLE_DEVICE_READY(1)` (or when `multiport = false`),
    the device MUST NOT emit `DEVICE_ADD`, `DEVICE_REMOVE`, or any per-port control message,
    and the driver cannot apply `PORT_READY` or `PORT_OPEN`. -/
@[oasis_helper] theorem T_console_device_add_requires_device_ready (st : ConsoleState) (pid : BitVec 32)
    (hNotReady : st.multiport = false ∨ st.driverDeviceReady = false) :
    emitConsoleDeviceControl st (.deviceAdd pid) = none ∧
    emitConsoleDeviceControl st (.deviceRemove pid) = none ∧
    applyConsoleDriverControl st (.portReady pid true) = none ∧
    applyConsoleDriverControl st (.portOpen pid true) = none := by
  rcases hNotReady with h | h <;>
    simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, applyConsoleDriverControl, h]

/-- **§5.3.5 Item 3 + §5.3.6.2 `PORT_READY` Ordering Gate (`AMB-CON-06`)**:
    After `DEVICE_ADD(pid)`, until the driver acknowledges `VIRTIO_CONSOLE_PORT_READY(pid, 1)`
    (`port.driverReady = true`), the device MUST NOT emit `CONSOLE_PORT`, `RESIZE`, `PORT_OPEN`,
    or `PORT_NAME` for `pid`, and driver `PORT_OPEN(pid, _)` is rejected. -/
@[oasis_helper] theorem T_console_per_port_options_require_port_ready
    (st : ConsoleState) (pid : BitVec 32) (port : ConsolePortState)
    (isCon isOpen : Bool) (cols rows : BitVec 16) (nameBytes : List UInt8)
    (hLook : lookupConsolePort st.ports pid.toNat = some port)
    (hNotReady : port.driverReady = false) :
    emitConsoleDeviceControl st (.consolePort pid isCon) = none ∧
    emitConsoleDeviceControl st (.resize pid cols rows) = none ∧
    emitConsoleDeviceControl st (.portOpen pid isOpen) = none ∧
    emitConsoleDeviceControl st (.portName pid nameBytes) = none ∧
    applyConsoleDriverControl st (.portOpen pid isOpen) = none := by
  have hDr : consolePortDriverReady st.ports pid.toNat = false := by
    simp [consolePortDriverReady, hLook, hNotReady]
  have hRc : consolePortIsReadyConsole st.ports pid.toNat = false := by
    simp [consolePortIsReadyConsole, hLook, hNotReady]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, hDr]
  · simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, hRc]
  · simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, hDr]
  · simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, hDr]
  · unfold applyConsoleDriverControl
    by_cases hPre : (!st.multiport || !st.driverDeviceReady) = true
    · simp [hPre]
    · simp [hPre, hLook, hNotReady]

/-- **§5.3.6.2 `RESIZE` Console-Port Gate**:
    `VIRTIO_CONSOLE_RESIZE` is rejected on any port with `isConsole = false`. -/
@[oasis_helper] theorem T_console_resize_requires_console_port
    (st : ConsoleState) (pid : BitVec 32) (port : ConsolePortState) (cols rows : BitVec 16)
    (hLook : lookupConsolePort st.ports pid.toNat = some port)
    (hNotCon : port.isConsole = false) :
    emitConsoleDeviceControl st (.resize pid cols rows) = none := by
  have hRc : consolePortIsReadyConsole st.ports pid.toNat = false := by
    simp [consolePortIsReadyConsole, hLook, hNotCon]
  simp [emitConsoleDeviceControl, consoleDeviceControlEmitCheck, hRc]

/-- **§5.3.6.2 Data-Plane Open-Port Gate**:
    - On `receiveq(p)`, if port `p` is not both driver-ready and host-open, a valid chain completes
      with `usedLen = 0` without draining `rxPending` or mutating guest RAM.
    - On `transmitq(p)`, if port `p` is not both driver-ready and guest-open, a valid chain
      completes with `usedLen = 0` without appending to `txLog` or advancing `txBytesConsumed`. -/
@[oasis_helper] theorem T_console_data_plane_requires_port_open
    (cfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem)
    (p : Nat) (port : ConsolePortState) (readable writable : List GuestRange)
    (hPort : lookupConsolePort st.ports p = some port) :
    (consoleQueueValid st.multiport st.maxNrPorts (consoleReceiveqIdx p) = true →
      ConsoleReceiveqRequestValid cfg.policy readable writable →
      (port.driverReady = false ∨ port.hostOpen = false) →
      execDeviceProtocolChain (consoleProtocol cfg) st mem (consoleReceiveqIdx p) readable writable =
        .completed { st with requestsServed := st.requestsServed + 1 } mem 0) ∧
    (consoleQueueValid st.multiport st.maxNrPorts (consoleTransmitqIdx p) = true →
      ConsoleTransmitqRequestValid cfg.policy readable writable →
      (port.driverReady = false ∨ port.guestOpen = false) →
      execDeviceProtocolChain (consoleProtocol cfg) st mem (consoleTransmitqIdx p) readable writable =
        .completed { st with requestsServed := st.requestsServed + 1 } mem 0) := by
  have hWriteEmpty : writeConsumerStream mem writable [] = mem := by
    unfold writeConsumerStream writeConsumerBytes
    cases flatRanges writable <;> rfl
  constructor
  · intro hQValid hReq hClosed
    have hRole := T_console_queue_role_bijection.1 p
    have hReadBadF : (if cfg.policy.zeroLenDirIsViolation then !readable.isEmpty
                      else !(readByteStream mem readable).isEmpty) = false := by
      have hNoR := hReq.no_readable
      cases hZ : cfg.policy.zeroLenDirIsViolation
      · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hNoR ⊢
        have hLen0 : (readByteStream mem readable).length = 0 := by
          simp [readByteStream, flatRanges_length, hNoR]
        simp [List.eq_nil_of_length_eq_zero hLen0]
      · simp only [hZ, ↓reduceIte] at hNoR ⊢
        subst hNoR; rfl
    have hCapNe0 : (totalRangeBytes writable == 0) = false :=
      beq_false_of_ne (by have := hReq.has_writable_cap; omega)
    have hOpenF : (port.driverReady && port.hostOpen) = false := by
      rcases hClosed with h | h <;> simp [h]
    unfold execDeviceProtocolChain consoleProtocol handleConsoleChain
    dsimp only
    simp only [hQValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRole, hReadBadF,
      hCapNe0, Bool.false_and, hPort, hOpenF, Bool.not_false,
      List.length_nil, gt_iff_lt, ge_iff_le, Nat.not_lt_zero,
      Nat.not_le.mpr (by decide : 0 < U32_MOD), hWriteEmpty]
  · intro hQValid hReq hClosed
    have hRole := T_console_queue_role_bijection.2.1 p
    have hWriteBadF : (if cfg.policy.zeroLenDirIsViolation then !writable.isEmpty
                       else decide (totalRangeBytes writable > 0)) = false := by
      have hNoW := hReq.no_writable
      cases hZ : cfg.policy.zeroLenDirIsViolation
      · simp only [hZ, Bool.false_eq_true, ↓reduceIte] at hNoW ⊢
        simp [hNoW]
      · simp only [hZ, ↓reduceIte] at hNoW ⊢
        subst hNoW; rfl
    have hOpenF : (port.driverReady && port.guestOpen) = false := by
      rcases hClosed with h | h <;> simp [h]
    unfold execDeviceProtocolChain consoleProtocol handleConsoleChain
    dsimp only
    simp only [hQValid, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hRole, hWriteBadF,
      hPort, hOpenF, Bool.not_false,
      List.length_nil, gt_iff_lt, ge_iff_le, Nat.not_lt_zero,
      Nat.not_le.mpr (by decide : 0 < U32_MOD), hWriteEmpty]

/-- The trace check recognizes exactly the §5.3.6.2 driver response requirement. -/
@[model_check "console.multiport.console_port_open_response", oasis_helper]
theorem consoleUnansweredPorts_empty_iff (driverFeatures : Nat) (trace : List ConsolePortEvent) :
    (hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT = true → consoleUnansweredPorts trace = []) ↔
    ConsolePortOpenResponse driverFeatures trace := by
  unfold ConsolePortOpenResponse
  apply forall_congr'
  intro _
  induction trace with
  | nil => simp [consoleUnansweredPorts]
  | cons event rest ih =>
    constructor
    · intro h before pid after heq
      cases before with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        by_cases hn : ConsolePortEvent.sentPortOpen pid true ∈ rest
        · exact hn
        simp [consoleUnansweredPorts, hn] at h
      | cons hd tl =>
        have hr : consoleUnansweredPorts rest = [] := by
          cases event with
          | sentPortOpen => exact h
          | receivedConsolePort =>
            simp only [consoleUnansweredPorts] at h
            split at h
            · exact h
            · contradiction
        exact ih.mp hr tl pid after (List.cons.inj heq).2
    · intro h
      have hr := ih.mpr fun before pid after heq => h (event :: before) pid after (by rw [heq]; rfl)
      cases event with
      | sentPortOpen => exact hr
      | receivedConsolePort pid => simp [consoleUnansweredPorts, h [] pid rest rfl, hr]

namespace ConsoleMultiportDriver

private theorem mem_replies_iff {State : Type} (step : Step State) (initial : State)
    (inputs : Inputs) (start count : Nat) (e : ConsolePortEvent) :
    e ∈ replies step initial inputs start count ↔
      ∃ offset < count,
        let (_, msgs) := run step initial inputs (start + offset)
        ∃ pid opened, e = .sentPortOpen pid opened ∧ ConsoleControlMsg.portOpen pid opened ∈ msgs := by
  simp only [replies, List.mem_flatMap, List.mem_range, List.mem_filterMap]
  constructor
  · rintro ⟨offset, hLt, msg, hMem, h⟩
    cases msg <;> simp at h
    exact ⟨offset, hLt, _, _, h.symm, hMem⟩
  · rintro ⟨offset, hLt, pid, opened, rfl, hMem⟩
    exact ⟨offset, hLt, .portOpen pid opened, hMem, rfl⟩

/-- The two mandatory §5.3.6.2.2 messages in terms of actual driver output: `DEVICE_READY`
    at initialization and a matching `PORT_OPEN(1)` after every receipt, even under continuous input. -/
@[model_check "console.multiport.console_port_open_on_receipt",
  model_check "console.multiport.driver_sends_device_ready", oasis_helper]
theorem mustConformance_iff {State : Type} (driverFeatures : Nat) (init : Init State) (step : Step State) :
    (SendsDeviceReady driverFeatures init ∧ OpensConsolePortOnReceipt driverFeatures init step) ↔
      let (initial, initMsgs) := init driverFeatures
      hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT = true →
      (∃ ok, ConsoleControlMsg.deviceReady ok ∈ initMsgs) ∧
      ∀ (inputs : Inputs) i pid, inputs i = some pid →
        ∃ j ≥ i,
          let (_, msgs) := run step initial inputs j
          ConsoleControlMsg.portOpen pid true ∈ msgs := by
  unfold SendsDeviceReady OpensConsolePortOnReceipt
  obtain ⟨initial, initMsgs⟩ := init driverFeatures
  dsimp only
  rw [← forall_and]
  apply forall_congr'
  intro hMp
  apply and_congr_right
  intro _
  constructor
  · intro h inputs i pid hRecv
    obtain ⟨count, hTrace⟩ := h inputs i pid hRecv
    have hSent := hTrace hMp [] pid _ rfl
    obtain ⟨offset, _, _, _, he, hMem⟩ := (mem_replies_iff ..).mp hSent
    cases he
    exact ⟨i + offset, Nat.le_add_right .., hMem⟩
  · intro h inputs i pid hRecv
    obtain ⟨j, hLe, hMem⟩ := h inputs i pid hRecv
    obtain ⟨offset, rfl⟩ := Nat.exists_eq_add_of_le hLe
    refine ⟨offset + 1, ?_⟩
    intro _ before p after heq
    cases before with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, ConsolePortEvent.receivedConsolePort.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact (mem_replies_iff ..).mpr ⟨offset, Nat.lt_succ_self _, pid, true, rfl, hMem⟩
    | cons hd tl =>
      obtain ⟨_, hTail⟩ := List.cons.inj heq
      have hOther : ConsolePortEvent.receivedConsolePort p ∈
          replies step initial inputs i (offset + 1) := by
        rw [hTail]
        simp
      obtain ⟨_, _, _, _, he, _⟩ := (mem_replies_iff ..).mp hOther
      contradiction

end ConsoleMultiportDriver

/-! ## 7. Public Single-Obligation §5.3 Console Theorems -/

/-- §2.2.2 + §5.3.3: A compliant Console device MUST NOT offer undefined device-specific feature bits. -/
theorem console_offered_only_defined_device_features
    (kind : TransportKind) (offered : Nat) (sriovCap : Bool) (b : Nat)
    (hOff : ConsoleOfferedFeaturesValid kind offered sriovCap)
    (hUndef : (3 ≤ b ∧ b < 24) ∨ (50 ≤ b ∧ b < 128)) :
    hasFeatureBit offered b = false := by
  cases hBit : hasFeatureBit offered b with
  | false => rfl
  | true =>
    have hT := (hasFeatureBit_iff_testBit offered b).mp hBit
    have hM := nat_and_subset_testBit hOff.console_mask_ok b hT
    rw [consoleAllowedFeaturesMask_no_undefined_dev_bit kind sriovCap b hUndef] at hM
    exact Bool.noConfusion hM

/-- §2.2.1 + §5.3.3: A compliant Console driver MUST NOT accept undefined device-specific feature bits. -/
theorem console_accepted_only_defined_device_features
    (kind : TransportKind) (offered accepted : Nat) (sriovCap : Bool) (b : Nat)
    (hAcc : ConsoleAcceptedFeaturesValid kind offered accepted sriovCap)
    (hUndef : (3 ≤ b ∧ b < 24) ∨ (50 ≤ b ∧ b < 128)) :
    hasFeatureBit accepted b = false := by
  cases hBit : hasFeatureBit accepted b with
  | false => rfl
  | true =>
    have hT := (hasFeatureBit_iff_testBit accepted b).mp hBit
    have hM := nat_and_subset_testBit hAcc.console_mask_ok b hT
    rw [consoleAllowedFeaturesMask_no_undefined_dev_bit kind sriovCap b hUndef] at hM
    exact Bool.noConfusion hM

/-- §5.3.6.1: Any accepted `receiveq` request contains no device-readable buffers
    (no descriptors under `zeroLenDirIsViolation = true`, or zero readable bytes otherwise). -/
theorem console_receiveq_request_no_readable
    (pol : ConsolePolicy) (readable writable : List GuestRange)
    (hOk : consoleReceiveqRequestCheck pol readable writable = true) :
    if pol.zeroLenDirIsViolation = true then readable = []
    else totalRangeBytes readable = 0 :=
  ((consoleReceiveqRequestCheck_iff pol readable writable).mp hOk).no_readable

/-- §5.3.6.1: Any accepted `transmitq` request contains no device-writable buffers
    (no descriptors under `zeroLenDirIsViolation = true`, or zero writable bytes otherwise). -/
theorem console_transmitq_request_no_writable
    (pol : ConsolePolicy) (readable writable : List GuestRange)
    (hOk : consoleTransmitqRequestCheck pol readable writable = true) :
    if pol.zeroLenDirIsViolation = true then writable = []
    else totalRangeBytes writable = 0 :=
  ((consoleTransmitqRequestCheck_iff pol readable writable).mp hOk).no_writable

/-- §5.3.6.2.1: `VIRTIO_CONSOLE_DEVICE_ADD` MUST NOT specify an existing port. -/
theorem console_device_add_rejects_existing (st : ConsoleState) (pid : BitVec 32)
    (hExists : consolePortExists st.ports pid.toNat = true) :
    emitConsoleDeviceControl st (.deviceAdd pid) = none :=
  (T_console_device_add_rejects_duplicate_and_oob st pid).1 hExists

/-- §5.3.6.2.1: `VIRTIO_CONSOLE_DEVICE_ADD` MUST NOT specify a port `≥ max_nr_ports`. -/
theorem console_device_add_rejects_oob (st : ConsoleState) (pid : BitVec 32)
    (hOob : st.maxNrPorts ≤ pid.toNat) :
    emitConsoleDeviceControl st (.deviceAdd pid) = none :=
  (T_console_device_add_rejects_duplicate_and_oob st pid).2 hOob

/-! ## OASIS §5.3 Proof Traceability Bindings -/

attribute [oasis "console.features.device_no_undefined_offers" obligation] console_offered_only_defined_device_features
attribute [oasis "console.features.driver_no_undefined_acceptance" obligation] console_accepted_only_defined_device_features

attribute [oasis "console.data.no_readable_in_receiveq" obligation] console_receiveq_request_no_readable

attribute [oasis "console.data.no_writable_in_transmitq" obligation] console_transmitq_request_no_writable

attribute [oasis "console.multiport.device_add_unique_and_bounded" obligation] console_device_add_rejects_existing
attribute [oasis "console.multiport.device_add_unique_and_bounded" obligation] console_device_add_rejects_oob

attribute [oasis "console.multiport.device_remove_existing_only" obligation] T_console_device_remove_rejects_missing

end LeanVirtio.Device
