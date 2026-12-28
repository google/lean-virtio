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
# Lifecycle, Feature Negotiation, Config Space & Notification Proofs (§2.1–§2.5, §2.9, §3.1, §6)

Proves:
- Lifecycle monotonicity (`T_lifecycle_status_monotonic`)
- Complete reset on writing `0` (`T_lifecycle_reset_complete`)
- `FAILED` and `DEVICE_NEEDS_RESET` absorption until reset + recovery after reset
- Feature lock-in after `FEATURES_OK`, §6 reserved-feature & transport constraints
- §2.5 `config_generation` coalescing & atomic read consistency
- §2.9 32-bit driver notification encode/decode round-trip
- Shared `updateListAt` / `initQueueSlots` / `assembleAddr64` transport-bridge lemmas
-/

module

public import LeanVirtio.Spec.Transport
import LeanVirtio.Proofs.Virtqueue.Split.Layout
import LeanVirtio.Proofs.Virtqueue.Packed.Layout
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

/-! ## 1. Shared Bitwise, List, Address, and Notification Lemmas -/

@[oasis_helper] theorem bv8_or_64_and_64 (x : BitVec 8) : ((x ||| 64#8) &&& 64#8) = 64#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases BitVec.getLsbD 64#8 i <;> simp

@[oasis_helper] theorem bv8_or_128_and_8 (x : BitVec 8) : ((x ||| 128#8) &&& 8#8) = (x &&& 8#8) := by
  simp [BitVec.and_or_distrib_right]

@[oasis_helper] theorem bv8_or_64_and_8 (x : BitVec 8) : ((x ||| 64#8) &&& 8#8) = (x &&& 8#8) := by
  simp [BitVec.and_or_distrib_right]

@[simp, oasis_helper]
theorem updateListAt_length {α : Type} (xs : List α) (idx : Nat) (f : α → α) :
    (updateListAt xs idx f).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp [updateListAt]
  | cons x rest ih =>
    cases idx with
    | zero => simp [updateListAt]
    | succ n => simp [updateListAt, ih]

@[oasis_helper] theorem updateListAt_getElem?_eq {α : Type} (xs : List α) (idx : Nat) (f : α → α) :
    (updateListAt xs idx f)[idx]? = (xs[idx]?).map f := by
  induction xs generalizing idx with
  | nil => simp [updateListAt]
  | cons x rest ih =>
    cases idx with
    | zero => simp [updateListAt]
    | succ n => simp [updateListAt, ih]

@[oasis_helper] theorem updateListAt_getElem?_ne {α : Type} (xs : List α) (idx j : Nat) (f : α → α)
    (hne : j ≠ idx) :
    (updateListAt xs idx f)[j]? = xs[j]? := by
  induction xs generalizing idx j with
  | nil => simp [updateListAt]
  | cons x rest ih =>
    cases idx with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => simp [updateListAt]
    | succ n =>
      cases j with
      | zero => simp [updateListAt]
      | succ m =>
        have hne' : m ≠ n := fun h => hne (by omega)
        simp [updateListAt, ih n m hne']

@[oasis_helper] theorem updateListAt_getElem?_cases {α : Type} (xs : List α) (idx j : Nat) (f : α → α) {q : α}
    (h : (updateListAt xs idx f)[j]? = some q) :
    (j = idx ∧ ∃ q0, xs[idx]? = some q0 ∧ q = f q0) ∨ (j ≠ idx ∧ xs[j]? = some q) := by
  by_cases hje : j = idx
  · subst hje
    rw [updateListAt_getElem?_eq] at h
    cases hq0 : xs[j]? with
    | none => simp [hq0] at h
    | some q0 =>
      simp [hq0] at h
      exact Or.inl ⟨rfl, q0, rfl, h.symm⟩
  · rw [updateListAt_getElem?_ne xs idx j f hje] at h
    exact Or.inr ⟨hje, h⟩

@[oasis_helper] theorem initQueueSlots_length (kind : TransportKind) (maxSizes : List Nat) :
    (initQueueSlots kind maxSizes).length = maxSizes.length := by
  simp [initQueueSlots]

@[oasis_helper] theorem initQueueSlots_all_disabled (kind : TransportKind) (maxSizes : List Nat) (i : Nat)
    {q : QueueSlotConfig} (hq : (initQueueSlots kind maxSizes)[i]? = some q) :
    q.enabled = false ∧
    q.resetting = false ∧
    q.descLo = 0 ∧ q.descHi = 0 ∧
    q.driverLo = 0 ∧ q.driverHi = 0 ∧
    q.deviceLo = 0 ∧ q.deviceHi = 0 ∧
    q.msixVector = VIRTIO_MSI_NO_VECTOR := by
  unfold initQueueSlots at hq
  rw [List.getElem?_zipWith] at hq
  cases hi1 : (List.range maxSizes.length)[i]? with
  | none => simp [hi1] at hq
  | some idx =>
    cases hi2 : maxSizes[i]? with
    | none => simp [hi1, hi2] at hq
    | some ms =>
      simp [hi1, hi2] at hq
      subst hq
      simp [QueueSlotConfig.initFor]

/-- Reassembled 64-bit address fits strictly below `2^64`. -/
@[oasis_helper] theorem assembleAddr64_lt_U64 (lo hi : BitVec 32) :
    (assembleAddr64 lo hi).toNat < U64_MOD :=
  (assembleAddr64 lo hi).isLt

/-- Reassembled 64-bit address decomposes cleanly into its low and high 32-bit halves. -/
@[oasis_helper] theorem assembleAddr64_split_parts (lo hi : BitVec 32) :
    (assembleAddr64 lo hi).extractLsb' 0 32 = lo ∧
    (assembleAddr64 lo hi).extractLsb' 32 32 = hi :=
  ⟨BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left⟩

/-- §2.9 round-trip: decoding an encoded 32-bit driver notification recovers all fields. -/
@[oasis_helper] theorem decodeDriverNotify32_encodeDriverNotify32 (p : DriverNotifyPayload) :
    decodeDriverNotify32 (encodeDriverNotify32 p) = p := by
  cases p with
  | mk vqId nextOff nextWrap =>
    unfold decodeDriverNotify32 encodeDriverNotify32
    dsimp only
    congr 1
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
      simp [hi]
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
      simp [hi, show ¬ (16 + i < 16) by omega]
    · simp only [BitVec.getLsbD_append]
      simp

/-! ## 1b. Full 4-Combination Driver Notification `iff` & Split/Packed Round-Trips (§2.9, §4.1.5.2, §4.2.3.3) -/

/-- Exact `exec ↔ decl` equivalence for `decodeDriverNotify` (§2.9, §4.1.5.2.1, §4.2.2.2, §6). -/
@[model_check "lifecycle.features.notif_config_data_transport_scope",
  model_check "pci.notify.notif_config_data_token",
  model_check "pci.notify.width_and_payload_data", oasis_helper]
theorem decodeDriverNotify_ok_iff
    (kind : TransportKind)
    (notificationData notifConfigData ringPacked : Bool)
    (vqIndex queueNotifConfigData : BitVec 16)
    (widthBytes : Nat)
    (raw : BitVec 32)
    (decoded : DecodedNotifyData) :
    decodeDriverNotify kind notificationData notifConfigData ringPacked
        vqIndex queueNotifConfigData widthBytes raw = .ok decoded ↔
      DriverNotifyEncodedOk kind notificationData notifConfigData ringPacked
        vqIndex queueNotifConfigData widthBytes raw decoded := by
  unfold decodeDriverNotify DriverNotifyEncodedOk
  cases kind <;> cases notifConfigData
  -- Case 4: mmio + notifConfigData = true -> both sides False
  case mmio.true =>
    simp
  -- Remaining 3 valid (kind, notifConfigData) combinations:
  all_goals
    cases notificationData <;> cases ringPacked <;> dsimp only
    all_goals
      simp only [show (TransportKind.pci == TransportKind.mmio) = false by rfl,
        show (TransportKind.mmio == TransportKind.mmio) = true by rfl,
        show (TransportKind.pci = TransportKind.mmio) ↔ False by decide,
        Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, false_implies, true_implies, true_and]
      constructor
      · intro h
        split at h
        · cases h
        · rename_i hw
          have hwEq := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hw)
          first
          | (split at h
             · cases h
             · rename_i hhi
               have hhiEq := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hhi)
               split at h
               · cases h
               · rename_i htok
                 have htokEq := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr htok)
                 cases h
                 exact ⟨hwEq, hhiEq, htokEq, rfl⟩)
          | (split at h
             · cases h
             · rename_i htok
               have htokEq := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr htok)
               cases h
               exact ⟨hwEq, (fun hc => by cases hc), htokEq, rfl⟩)
      · rintro ⟨hwEq, hhiEq, htokEq, rfl⟩
        first
        | (rw [hwEq, htokEq]; simp; done)
        | (rw [hwEq, hhiEq, htokEq]; simp)

/-- §2.9 round-trip without `VIRTIO_F_NOTIFICATION_DATA` across PCI (2-byte) and MMIO (4-byte),
    handling both `NOTIF_CONFIG_DATA = false` (`vqIndex`) and `true` (`queueNotifConfigData`). -/
@[oasis_helper] theorem decodeDriverNotify_vqOnly_roundtrip
    (kind : TransportKind) (notifConfigData ringPacked : Bool)
    (vqIndex queueNotifConfigData : BitVec 16)
    (hMmio : kind = .mmio → notifConfigData = false) :
    let tok := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
    let widthBytes := match kind with | .pci => 2 | .mmio => 4
    decodeDriverNotify kind false notifConfigData ringPacked
        vqIndex queueNotifConfigData widthBytes (0#16 ++ tok) = .ok (.vqOnly tok) := by
  dsimp only
  rw [decodeDriverNotify_ok_iff]
  unfold DriverNotifyEncodedOk
  have hLo : (0#16 ++ expectedNotifyToken notifConfigData vqIndex queueNotifConfigData).extractLsb 15 0 =
      expectedNotifyToken notifConfigData vqIndex queueNotifConfigData := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
    simp [hi]
  have hHi : (0#16 ++ expectedNotifyToken notifConfigData vqIndex queueNotifConfigData).extractLsb 31 16 = 0#16 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
    simp [hi, show ¬ (16 + i < 16) by omega]
  refine ⟨hMmio, ?_, fun _ => hHi, hLo, ?_⟩
  · cases kind <;> rfl
  · simp [hLo]

/-- §2.9 Split Virtqueue round-trip with `VIRTIO_F_NOTIFICATION_DATA` (16-bit `availIdx` in `[31:16]`),
    covering both `NOTIF_CONFIG_DATA = false` and `true` on PCI and `false` on MMIO. -/
@[oasis_helper] theorem decodeDriverNotify_encodeSplitNotify32
    (kind : TransportKind) (notifConfigData : Bool)
    (vqIndex queueNotifConfigData availIdx : BitVec 16)
    (hMmio : kind = .mmio → notifConfigData = false) :
    let tok := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
    decodeDriverNotify kind true notifConfigData false
        vqIndex queueNotifConfigData 4 (encodeSplitNotify32 tok availIdx) =
      .ok (.splitWithData tok availIdx) := by
  dsimp only
  rw [decodeDriverNotify_ok_iff]
  unfold DriverNotifyEncodedOk encodeSplitNotify32
  have hLo : (availIdx ++ expectedNotifyToken notifConfigData vqIndex queueNotifConfigData).extractLsb 15 0 =
      expectedNotifyToken notifConfigData vqIndex queueNotifConfigData := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
    simp [hi]
  have hHi : (availIdx ++ expectedNotifyToken notifConfigData vqIndex queueNotifConfigData).extractLsb 31 16 =
      availIdx := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb, BitVec.getLsbD_append]
    simp [hi, show ¬ (16 + i < 16) by omega]
  refine ⟨hMmio, ?_, (fun h => by cases h), hLo, ?_⟩
  · cases kind <;> rfl
  · simp [hLo, hHi]

/-- §2.9 Packed Virtqueue round-trip with `VIRTIO_F_NOTIFICATION_DATA` (15-bit `nextOff` in `[30:16]`,
    1-bit `nextWrap` in bit `31`), proving bit `31` never bleeds into `nextOff` when `nextWrap = true`. -/
@[oasis_helper] theorem decodeDriverNotify_encodePackedNotify32
    (kind : TransportKind) (notifConfigData : Bool)
    (vqIndex queueNotifConfigData : BitVec 16) (nextOff : BitVec 15) (nextWrap : Bool)
    (hMmio : kind = .mmio → notifConfigData = false) :
    let tok := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
    decodeDriverNotify kind true notifConfigData true
        vqIndex queueNotifConfigData 4 (encodePackedNotify32 tok nextOff nextWrap) =
      .ok (.packedWithData tok nextOff nextWrap) := by
  dsimp only
  rw [decodeDriverNotify_ok_iff]
  unfold DriverNotifyEncodedOk encodePackedNotify32
  have hDec := decodeDriverNotify32_encodeDriverNotify32
    { vqId := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
      nextOff := nextOff
      nextWrap := nextWrap }
  unfold decodeDriverNotify32 encodeDriverNotify32 at hDec
  have hLo := congrArg DriverNotifyPayload.vqId hDec
  have hOffEq := congrArg DriverNotifyPayload.nextOff hDec
  have hWrapEq := congrArg DriverNotifyPayload.nextWrap hDec
  dsimp only at hLo hOffEq hWrapEq
  refine ⟨hMmio, ?_, (fun h => by cases h), hLo, ?_⟩
  · cases kind <;> rfl
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLo, hOffEq, hWrapEq]

/-- §6 / §4.2 (`AMB-16`): `VIRTIO_F_NOTIF_CONFIG_DATA` is PCI-only; MMIO rejects it unconditionally. -/
@[oasis_helper] theorem decodeDriverNotify_mmio_forbids_notifConfigData
    (nd rp : Bool) (vqIndex qcfg : BitVec 16) (widthBytes : Nat) (raw : BitVec 32) :
    decodeDriverNotify .mmio nd true rp vqIndex qcfg widthBytes raw =
      .error .notifConfigDataUnsupportedOnMmio := rfl

/-- §2.9 / §4.1.5.2.1 / §4.2.2.2: `decodeDriverNotify` rejects wrong byte width and
    non-zero upper 16 bits when `VIRTIO_F_NOTIFICATION_DATA` is not negotiated. -/
@[oasis_helper] theorem decodeDriverNotify_rejects_wrong_width_and_high_bits :
    decodeDriverNotify .pci false false false 0#16 0#16 4 0#32 = .error (.invalidAccessWidth 4) ∧
    decodeDriverNotify .pci true false false 0#16 0#16 2 0#32 = .error (.invalidAccessWidth 2) ∧
    decodeDriverNotify .mmio false false false 0#16 0#16 2 0#32 = .error (.invalidAccessWidth 2) ∧
    decodeDriverNotify .mmio false false false 0#16 0#16 4 0x10000#32 = .error (.highBitsNonZeroWithoutNotifData 0x10000#32) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- §4.1.5.2.1: Without `VIRTIO_F_NOTIFICATION_DATA`, a PCI driver notification MUST be 16-bit. -/
theorem pci_notify_16bit_without_notif_data
    {notifConfigData ringPacked : Bool} {vqIndex qcfg : BitVec 16}
    {widthBytes : Nat} {raw : BitVec 32} {decoded : DecodedNotifyData}
    (h : decodeDriverNotify .pci false notifConfigData ringPacked vqIndex qcfg widthBytes raw = .ok decoded) :
    widthBytes = 2 := by
  have hEnc := (decodeDriverNotify_ok_iff _ _ _ _ _ _ _ _ _).mp h
  exact hEnc.2.1

/-- §4.1.5.2.1: With `VIRTIO_F_NOTIFICATION_DATA`, a PCI driver notification MUST be 32-bit. -/
theorem pci_notify_32bit_with_notif_data
    {notifConfigData ringPacked : Bool} {vqIndex qcfg : BitVec 16}
    {widthBytes : Nat} {raw : BitVec 32} {decoded : DecodedNotifyData}
    (h : decodeDriverNotify .pci true notifConfigData ringPacked vqIndex qcfg widthBytes raw = .ok decoded) :
    widthBytes = 4 := by
  have hEnc := (decodeDriverNotify_ok_iff _ _ _ _ _ _ _ _ _).mp h
  exact hEnc.2.1

/-- §4.1.5.2.1: Without `VIRTIO_F_NOTIF_CONFIG_DATA` and without `VIRTIO_F_NOTIFICATION_DATA`,
    a PCI driver notification value MUST equal the virtqueue index. -/
theorem pci_notify_vq_index_without_notif_data_and_config_data
    {ringPacked : Bool} {vqIndex qcfg : BitVec 16}
    {widthBytes : Nat} {raw : BitVec 32} {decoded : DecodedNotifyData}
    (h : decodeDriverNotify .pci false false ringPacked vqIndex qcfg widthBytes raw = .ok decoded) :
    raw.extractLsb 15 0 = vqIndex := by
  have hEnc := (decodeDriverNotify_ok_iff _ _ _ _ _ _ _ _ _).mp h
  simpa [expectedNotifyToken] using hEnc.2.2.2.1

/-- §4.1.5.2.1: Without `VIRTIO_F_NOTIF_CONFIG_DATA` and with `VIRTIO_F_NOTIFICATION_DATA`,
    `vq_index` in a PCI driver notification MUST equal the virtqueue index. -/
theorem pci_notify_vq_index_with_notif_data_without_config_data
    {ringPacked : Bool} {vqIndex qcfg : BitVec 16}
    {widthBytes : Nat} {raw : BitVec 32} {decoded : DecodedNotifyData}
    (h : decodeDriverNotify .pci true false ringPacked vqIndex qcfg widthBytes raw = .ok decoded) :
    raw.extractLsb 15 0 = vqIndex := by
  have hEnc := (decodeDriverNotify_ok_iff _ _ _ _ _ _ _ _ _).mp h
  simpa [expectedNotifyToken] using hEnc.2.2.2.1

/-- §4.1.5.2.1: With `VIRTIO_F_NOTIF_CONFIG_DATA` and without `VIRTIO_F_NOTIFICATION_DATA`,
    a PCI driver notification value MUST equal `queue_notif_config_data`. -/
theorem pci_notify_config_data_without_notif_data
    {ringPacked : Bool} {vqIndex qcfg : BitVec 16}
    {widthBytes : Nat} {raw : BitVec 32} {decoded : DecodedNotifyData}
    (h : decodeDriverNotify .pci false true ringPacked vqIndex qcfg widthBytes raw = .ok decoded) :
    raw.extractLsb 15 0 = qcfg := by
  have hEnc := (decodeDriverNotify_ok_iff _ _ _ _ _ _ _ _ _).mp h
  simpa [expectedNotifyToken] using hEnc.2.2.2.1

/-- §4.1.5.2.1: With `VIRTIO_F_NOTIF_CONFIG_DATA` and with `VIRTIO_F_NOTIFICATION_DATA`,
    `vq_notif_config_data` in a PCI driver notification MUST equal `queue_notif_config_data`. -/
theorem pci_notify_config_data_with_notif_data
    {ringPacked : Bool} {vqIndex qcfg : BitVec 16}
    {widthBytes : Nat} {raw : BitVec 32} {decoded : DecodedNotifyData}
    (h : decodeDriverNotify .pci true true ringPacked vqIndex qcfg widthBytes raw = .ok decoded) :
    raw.extractLsb 15 0 = qcfg := by
  have hEnc := (decodeDriverNotify_ok_iff _ _ _ _ _ _ _ _ _).mp h
  simpa [expectedNotifyToken] using hEnc.2.2.2.1

/-! ## 2. Device Status Lifecycle Monotonicity & Reset Proofs (§2.1, §2.4, §3.1) -/

/-- Valid cumulative status values reachable along normal initialization (§3.1.1). -/
@[expose] def ValidForwardStep (cur next : BitVec 8) : Prop :=
  (cur = 0#8 ∧ next = STATUS_INIT_ACK) ∨
  (cur = STATUS_INIT_ACK ∧ next = STATUS_INIT_DRIVER) ∨
  (cur = STATUS_INIT_DRIVER ∧ next = STATUS_INIT_FEATURES_OK) ∨
  (cur = STATUS_INIT_FEATURES_OK ∧ next = STATUS_INIT_DRIVER_OK)

/-- Exact `exec ↔ decl` equivalence between `validateStatusWrite` and multi-constructor
    inductive `StatusWriteRel` (§2.1, §2.2.2, §2.4, §3.1.1, §3.4). -/
@[model_check "lifecycle.features.device_offered_and_features_ok",
  model_check "lifecycle.reset.device_zero_and_quiesce",
  model_check "lifecycle.status.failed_and_needs_reset_gates",
  model_check "lifecycle.suspend.device_preinit_and_unnegotiated_ignore", oasis_helper]
theorem validateStatusWrite_iff_rel
    (cur : BitVec 8) (newS : Nat) (acc suspNeg : Bool) (res : StatusWriteResult) :
    validateStatusWrite cur newS acc suspNeg = res ↔ StatusWriteRel cur newS acc suspNeg res := by
  have hOfNatEq : ∀ {a : Nat} {b : BitVec 8}, a < 256 → BitVec.ofNat 8 a = b → a = b.toNat := by
    intro a b hLt hEq
    have := congrArg BitVec.toNat hEq
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt] at this
  constructor
  · intro h
    unfold validateStatusWrite at h
    by_cases h0 : newS = 0
    · subst h0; simp at h; subst h; exact .reset cur acc suspNeg
    · have h0F : (newS == 0) = false := beq_false_of_ne h0
      simp only [h0F, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hLt : newS < 256
      · have hNotGe : ¬ (newS ≥ 256) := by omega
        simp only [hNotGe, ↓reduceIte] at h
        by_cases hvb : statusValidBits (BitVec.ofNat 8 newS) = true
        · simp only [hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          by_cases hnr : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
              statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true
          · simp only [hnr, ↓reduceIte] at h; subst h
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr
            exact .err_driver_wrote_needs_reset h0 hLt hvb hnr.1 hnr.2
          · simp only [hnr, Bool.false_eq_true, ↓reduceIte] at h
            have hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
                statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
              cases hc : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET
              · cases hn : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET
                · exact Or.inr rfl
                · simp [hc, hn] at hnr
              · exact Or.inl rfl
            by_cases hclr : ((BitVec.ofNat 8 newS &&& cur) != cur) = true
            · simp only [hclr, ↓reduceIte] at h; subst h
              exact .err_cleared_bit h0 hLt hvb hNrOk (bne_iff_ne.mp hclr)
            · simp only [hclr, Bool.false_eq_true, ↓reduceIte] at h
              have hMono : (BitVec.ofNat 8 newS &&& cur) = cur := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hclr)
              by_cases hcf : statusHasBit cur VIRTIO_STATUS_FAILED = true
              · simp only [hcf, ↓reduceIte] at h; subst h
                exact .err_after_failed h0 hLt hvb hNrOk hMono hcf
              · have hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false := Bool.eq_false_iff.mpr hcf
                simp only [hCurNoFail, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hnf : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_FAILED = true
                · simp only [hnf, ↓reduceIte] at h
                  by_cases hex : BitVec.ofNat 8 newS = (cur ||| VIRTIO_STATUS_FAILED)
                  · have hexT : (BitVec.ofNat 8 newS == (cur ||| VIRTIO_STATUS_FAILED)) = true := beq_iff_eq.mpr hex
                    simp only [hexT, ↓reduceIte] at h; subst h
                    exact .latch_failed h0 hLt hvb hNrOk hMono hCurNoFail hnf hex
                  · have hexF : (BitVec.ofNat 8 newS == (cur ||| VIRTIO_STATUS_FAILED)) = false := beq_false_of_ne hex
                    simp only [hexF, Bool.false_eq_true, ↓reduceIte] at h; subst h
                    exact .err_failed_with_extra_bits h0 hLt hvb hNrOk hMono hCurNoFail hnf hex
                · have hNewNoFail : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_FAILED = false := Bool.eq_false_iff.mpr hnf
                  simp only [hNewNoFail, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases hcnr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true
                  · simp only [hcnr, ↓reduceIte] at h; subst h
                    exact .err_after_needs_reset h0 hLt hvb hMono hCurNoFail hNewNoFail hcnr
                  · have hCurNoNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := Bool.eq_false_iff.mpr hcnr
                    have hNewNoNr : statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET = false :=
                      hNrOk.resolve_left (by simp [hCurNoNr])
                    simp only [hCurNoNr, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h1 : cur = 0#8 ∧ BitVec.ofNat 8 newS = STATUS_INIT_ACK
                    · rcases h1 with ⟨rfl, hnew⟩
                      have hs := hOfNatEq hLt hnew
                      simp only [hnew, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
                      subst h hs; exact .advance_ack acc suspNeg
                    · have h1F : (cur == 0#8 && BitVec.ofNat 8 newS == STATUS_INIT_ACK) = false := by
                        by_cases ha : cur = 0#8
                        · have hb : BitVec.ofNat 8 newS ≠ STATUS_INIT_ACK := fun hb => h1 ⟨ha, hb⟩
                          simp [ha, beq_false_of_ne hb]
                        · simp [beq_false_of_ne ha]
                      simp only [h1F, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases h2 : cur = STATUS_INIT_ACK ∧ BitVec.ofNat 8 newS = STATUS_INIT_DRIVER
                      · rcases h2 with ⟨rfl, hnew⟩
                        have hs := hOfNatEq hLt hnew
                        simp only [hnew, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
                        subst h hs; exact .advance_driver acc suspNeg
                      · have h2F : (cur == STATUS_INIT_ACK && BitVec.ofNat 8 newS == STATUS_INIT_DRIVER) = false := by
                          by_cases ha : cur = STATUS_INIT_ACK
                          · have hb : BitVec.ofNat 8 newS ≠ STATUS_INIT_DRIVER := fun hb => h2 ⟨ha, hb⟩
                            simp [ha, beq_false_of_ne hb]
                          · simp [beq_false_of_ne ha]
                        simp only [h2F, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases h3 : cur = STATUS_INIT_DRIVER ∧ BitVec.ofNat 8 newS = STATUS_INIT_FEATURES_OK
                        · rcases h3 with ⟨rfl, hnew⟩
                          have hs := hOfNatEq hLt hnew
                          simp only [hnew, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
                          cases acc
                          · simp at h; subst h hs; exact .reject_features_ok suspNeg
                          · simp at h; subst h hs; exact .advance_features_ok suspNeg
                        · have h3F : (cur == STATUS_INIT_DRIVER && BitVec.ofNat 8 newS == STATUS_INIT_FEATURES_OK) = false := by
                            by_cases ha : cur = STATUS_INIT_DRIVER
                            · have hb : BitVec.ofNat 8 newS ≠ STATUS_INIT_FEATURES_OK := fun hb => h3 ⟨ha, hb⟩
                              simp [ha, beq_false_of_ne hb]
                            · simp [beq_false_of_ne ha]
                          simp only [h3F, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases h4 : cur = STATUS_INIT_FEATURES_OK ∧ BitVec.ofNat 8 newS = STATUS_INIT_DRIVER_OK
                          · rcases h4 with ⟨rfl, hnew⟩
                            have hs := hOfNatEq hLt hnew
                            simp only [hnew, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
                            subst h hs; exact .advance_driver_ok acc suspNeg
                          · have h4F : (cur == STATUS_INIT_FEATURES_OK && BitVec.ofNat 8 newS == STATUS_INIT_DRIVER_OK) = false := by
                              by_cases ha : cur = STATUS_INIT_FEATURES_OK
                              · have hb : BitVec.ofNat 8 newS ≠ STATUS_INIT_DRIVER_OK := fun hb => h4 ⟨ha, hb⟩
                                simp [ha, beq_false_of_ne hb]
                              · simp [beq_false_of_ne ha]
                            simp only [h4F, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases h5 : cur = STATUS_INIT_DRIVER_OK ∧ BitVec.ofNat 8 newS = STATUS_SUSPENDING
                            · rcases h5 with ⟨rfl, hnew⟩
                              have hs := hOfNatEq hLt hnew
                              simp only [hnew, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
                              cases suspNeg
                              · simp at h; subst h hs; exact .err_suspend_not_negotiated acc
                              · simp at h; subst h hs; exact .request_suspend acc
                            · have h5F : (cur == STATUS_INIT_DRIVER_OK && BitVec.ofNat 8 newS == STATUS_SUSPENDING) = false := by
                                by_cases ha : cur = STATUS_INIT_DRIVER_OK
                                · have hb : BitVec.ofNat 8 newS ≠ STATUS_SUSPENDING := fun hb => h5 ⟨ha, hb⟩
                                  simp [ha, beq_false_of_ne hb]
                                · simp [beq_false_of_ne ha]
                              simp only [h5F, Bool.false_eq_true, ↓reduceIte] at h
                              by_cases h6 : cur = STATUS_SUSPENDED ∧ BitVec.ofNat 8 newS = STATUS_SUSPENDING
                              · rcases h6 with ⟨rfl, hnew⟩
                                have hs := hOfNatEq hLt hnew
                                simp only [hnew, beq_self_eq_true, Bool.and_self, ↓reduceIte] at h
                                cases suspNeg
                                · simp at h; subst h hs; exact .err_resume_not_negotiated acc
                                · simp at h; subst h hs; exact .request_resume acc
                              · have h6F : (cur == STATUS_SUSPENDED && BitVec.ofNat 8 newS == STATUS_SUSPENDING) = false := by
                                  by_cases ha : cur = STATUS_SUSPENDED
                                  · have hb : BitVec.ofNat 8 newS ≠ STATUS_SUSPENDING := fun hb => h6 ⟨ha, hb⟩
                                    simp [ha, beq_false_of_ne hb]
                                  · simp [beq_false_of_ne ha]
                                simp only [h6F, Bool.false_eq_true, ↓reduceIte] at h; subst h
                                exact .err_invalid_sequence h0 hLt hvb hCurNoNr hNewNoNr hMono hCurNoFail hNewNoFail
                                  h1 h2 h3 h4 h5 h6
        · have hvbF : statusValidBits (BitVec.ofNat 8 newS) = false := Bool.eq_false_iff.mpr hvb
          simp only [hvbF, Bool.not_false, ↓reduceIte] at h; subst h
          exact .err_undefined_bits h0 (fun hv => hvb hv.2)
      · have hGe : newS ≥ 256 := by omega
        simp only [hGe, ↓reduceIte] at h; subst h
        exact .err_undefined_bits h0 (fun hv => hLt hv.1)
  · intro hRel
    cases hRel with
    | reset _ _ _ => rfl
    | err_undefined_bits hNz hUndef =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      by_cases hLt : newS < 256
      · have hNotGe : ¬ (newS ≥ 256) := by omega
        have hvbF : statusValidBits (BitVec.ofNat 8 newS) = false :=
          Bool.eq_false_iff.mpr (fun hv => hUndef ⟨hLt, hv⟩)
        simp [validateStatusWrite, h0F, hNotGe, hvbF]
      · have hGe : newS ≥ 256 := by omega
        simp [validateStatusWrite, h0F, hGe]
    | err_driver_wrote_needs_reset hNz hLt hValid hCurNoNr hNewNr =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hNotGe : ¬ (newS ≥ 256) := by omega
      simp [validateStatusWrite, h0F, hNotGe, hValid, hCurNoNr, hNewNr]
    | err_cleared_bit hNz hLt hValid hNrOk hCleared =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hNotGe : ¬ (newS ≥ 256) := by omega
      have hnrF : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
        rcases hNrOk with hc | hn
        · simp [hc]
        · simp [hn]
      have hclrT : ((BitVec.ofNat 8 newS &&& cur) != cur) = true := bne_iff_ne.mpr hCleared
      simp [validateStatusWrite, h0F, hNotGe, hValid, hnrF, hclrT]
    | err_after_failed hNz hLt hValid hNrOk hMono hCurFailed =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hNotGe : ¬ (newS ≥ 256) := by omega
      have hnrF : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
        rcases hNrOk with hc | hn
        · simp [hc]
        · simp [hn]
      simp [validateStatusWrite, h0F, hNotGe, hValid, hnrF, hMono, hCurFailed]
    | latch_failed hNz hLt hValid hNrOk hMono hCurNoFail hNewFail hExact =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hNotGe : ¬ (newS ≥ 256) := by omega
      have hnrF : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
        rcases hNrOk with hc | hn
        · simp [hc]
        · simp [hn]
      have hexT : (BitVec.ofNat 8 newS == (cur ||| VIRTIO_STATUS_FAILED)) = true := beq_iff_eq.mpr hExact
      simp [validateStatusWrite, h0F, hNotGe, hValid, hnrF, hMono, hCurNoFail, hNewFail, hexT]
    | err_failed_with_extra_bits hNz hLt hValid hNrOk hMono hCurNoFail hNewFail hNotExact =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hNotGe : ¬ (newS ≥ 256) := by omega
      have hnrF : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
        rcases hNrOk with hc | hn
        · simp [hc]
        · simp [hn]
      have hexF : (BitVec.ofNat 8 newS == (cur ||| VIRTIO_STATUS_FAILED)) = false := beq_false_of_ne hNotExact
      simp [validateStatusWrite, h0F, hNotGe, hValid, hnrF, hMono, hCurNoFail, hNewFail, hexF]
    | err_after_needs_reset hNz hLt hValid hMono hCurNoFail hNewNoFail hCurNr =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hNotGe : ¬ (newS ≥ 256) := by omega
      simp [validateStatusWrite, h0F, hNotGe, hValid, hMono, hCurNoFail, hNewNoFail, hCurNr]
    | advance_ack acc suspNeg => cases acc <;> cases suspNeg <;> decide
    | advance_driver acc suspNeg => cases acc <;> cases suspNeg <;> decide
    | advance_features_ok suspNeg => cases suspNeg <;> decide
    | reject_features_ok suspNeg => cases suspNeg <;> decide
    | advance_driver_ok acc suspNeg => cases acc <;> cases suspNeg <;> decide
    | request_suspend acc => cases acc <;> decide
    | err_suspend_not_negotiated acc => cases acc <;> decide
    | request_resume acc => cases acc <;> decide
    | err_resume_not_negotiated acc => cases acc <;> decide
    | err_invalid_sequence hNz hLt hValid hCurNoNr hNewNoNr hMono hCurNoFail hNewNoFail h1 h2 h3 h4 h5 h6 =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hNotGe : ¬ (newS ≥ 256) := by omega
      have h1F : (cur == 0#8 && BitVec.ofNat 8 newS == STATUS_INIT_ACK) = false := by
        by_cases ha : cur = 0#8
        · simp [ha, beq_false_of_ne (fun hb => h1 ⟨ha, hb⟩)]
        · simp [beq_false_of_ne ha]
      have h2F : (cur == STATUS_INIT_ACK && BitVec.ofNat 8 newS == STATUS_INIT_DRIVER) = false := by
        by_cases ha : cur = STATUS_INIT_ACK
        · simp [ha, beq_false_of_ne (fun hb => h2 ⟨ha, hb⟩)]
        · simp [beq_false_of_ne ha]
      have h3F : (cur == STATUS_INIT_DRIVER && BitVec.ofNat 8 newS == STATUS_INIT_FEATURES_OK) = false := by
        by_cases ha : cur = STATUS_INIT_DRIVER
        · simp [ha, beq_false_of_ne (fun hb => h3 ⟨ha, hb⟩)]
        · simp [beq_false_of_ne ha]
      have h4F : (cur == STATUS_INIT_FEATURES_OK && BitVec.ofNat 8 newS == STATUS_INIT_DRIVER_OK) = false := by
        by_cases ha : cur = STATUS_INIT_FEATURES_OK
        · simp [ha, beq_false_of_ne (fun hb => h4 ⟨ha, hb⟩)]
        · simp [beq_false_of_ne ha]
      have h5F : (cur == STATUS_INIT_DRIVER_OK && BitVec.ofNat 8 newS == STATUS_SUSPENDING) = false := by
        by_cases ha : cur = STATUS_INIT_DRIVER_OK
        · simp [ha, beq_false_of_ne (fun hb => h5 ⟨ha, hb⟩)]
        · simp [beq_false_of_ne ha]
      have h6F : (cur == STATUS_SUSPENDED && BitVec.ofNat 8 newS == STATUS_SUSPENDING) = false := by
        by_cases ha : cur = STATUS_SUSPENDED
        · simp [ha, beq_false_of_ne (fun hb => h6 ⟨ha, hb⟩)]
        · simp [beq_false_of_ne ha]
      simp [validateStatusWrite, h0F, hNotGe, hValid, hCurNoNr, hNewNoNr, hMono, hCurNoFail, hNewNoFail,
        h1F, h2F, h3F, h4F, h5F, h6F]

/-- **Target Theorem 1a (Lifecycle Monotonicity)**:
    Every accepted forward `validateStatusWrite` step follows strictly one of the four
    canonical OASIS §3.1.1 initialization transitions, preserves all previously set bits,
    and requires device feature acceptance when latching `FEATURES_OK`. -/
@[oasis_helper] theorem T_lifecycle_status_monotonic
    {cur next : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .advanced next) :
    ValidForwardStep cur next ∧
    (next &&& cur) = cur ∧
    (next = STATUS_INIT_FEATURES_OK → acc = true) := by
  have hRel := (validateStatusWrite_iff_rel cur newS acc suspNeg (.advanced next)).mp h
  cases hRel with
  | advance_ack =>
    exact ⟨Or.inl ⟨rfl, rfl⟩, rfl, fun hEq => by cases hEq⟩
  | advance_driver =>
    exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, fun hEq => by cases hEq⟩
  | advance_features_ok =>
    exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, fun _ => rfl⟩
  | advance_driver_ok =>
    exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl, fun hEq => by cases hEq⟩

/-- Helper: `.failedLatched nextStatus` always equals `cur ||| VIRTIO_STATUS_FAILED`. -/
@[oasis_helper] theorem validateStatusWrite_failedLatched_eq
    {cur next : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .failedLatched next) :
    next = (cur ||| VIRTIO_STATUS_FAILED) := by
  cases (validateStatusWrite_iff_rel cur newS acc suspNeg (.failedLatched next)).mp h with
  | latch_failed _ _ _ _ _ _ _ hExact => exact hExact

/-- Helper: `.featuresOkRejected nextStatus` leaves `status` equal to `cur`. -/
@[oasis_helper] theorem validateStatusWrite_featuresOkRejected_eq
    {cur next : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .featuresOkRejected next) :
    next = cur := by
  cases (validateStatusWrite_iff_rel cur newS acc suspNeg (.featuresOkRejected next)).mp h
  rfl

/-- Helper: `.suspendRequested nextStatus` implies `cur = STATUS_INIT_DRIVER_OK`,
    `nextStatus = STATUS_SUSPENDING`, and `suspNeg = true` (§3.4). -/
@[oasis_helper] theorem validateStatusWrite_suspendRequested_eq
    {cur next : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .suspendRequested next) :
    cur = STATUS_INIT_DRIVER_OK ∧ next = STATUS_SUSPENDING ∧ suspNeg = true := by
  cases (validateStatusWrite_iff_rel cur newS acc suspNeg (.suspendRequested next)).mp h
  exact ⟨rfl, rfl, rfl⟩

/-- Helper: `.resumeRequested nextStatus` implies `cur = STATUS_SUSPENDED`,
    `nextStatus = STATUS_SUSPENDING`, and `suspNeg = true` (§3.4). -/
@[oasis_helper] theorem validateStatusWrite_resumeRequested_eq
    {cur next : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .resumeRequested next) :
    cur = STATUS_SUSPENDED ∧ next = STATUS_SUSPENDING ∧ suspNeg = true := by
  cases (validateStatusWrite_iff_rel cur newS acc suspNeg (.resumeRequested next)).mp h
  exact ⟨rfl, rfl, rfl⟩

/-- Writing `0` to `validateStatusWrite` ALWAYS produces `.reset` from any status. -/
@[oasis_helper] theorem validateStatusWrite_zero_always_resets (cur : BitVec 8) (acc : Bool) (suspNeg : Bool := false) :
    validateStatusWrite cur 0 acc suspNeg = .reset := by
  simp [validateStatusWrite]

/-- §2.1.1 / §3.1.1: Every accepted forward status write follows the canonical initialization sequence. -/
theorem status_advance_follows_init_sequence
    {cur next : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .advanced next) :
    ValidForwardStep cur next :=
  (T_lifecycle_status_monotonic h).1

/-- §2.1.1: Any non-zero status write that clears an already-set status bit is rejected. -/
theorem status_write_rejects_cleared_bit
    {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (hNz : newS ≠ 0)
    (hCleared : (BitVec.ofNat 8 newS &&& cur) ≠ cur) :
    ∃ err, validateStatusWrite cur newS acc suspNeg = .rejected err := by
  unfold validateStatusWrite
  have hne : (newS == 0) = false := beq_false_of_ne hNz
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  by_cases hGe : newS ≥ 256
  · simp only [hGe, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hGe, ↓reduceIte]
    by_cases h1 : (!statusValidBits (BitVec.ofNat 8 newS)) = true
    · simp only [h1, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [h1]
      by_cases h2 : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true
      · simp only [h2, ↓reduceIte]; exact ⟨_, rfl⟩
      · have hclr : ((BitVec.ofNat 8 newS &&& cur) != cur) = true := bne_iff_ne.mpr hCleared
        simp only [h2, hclr, ↓reduceIte]; exact ⟨_, rfl⟩

/-- §2.2.2: When the device does not accept the negotiated features, writing `FEATURES_OK`
    leaves `FEATURES_OK` clear. -/
theorem features_ok_rejected_when_unacceptable (suspNeg : Bool) :
    validateStatusWrite STATUS_INIT_DRIVER STATUS_INIT_FEATURES_OK.toNat false suspNeg =
      .featuresOkRejected STATUS_INIT_DRIVER := by
  cases suspNeg <;> decide

/-- §2.1.1 / §3.1.1: Once `FAILED` is set, no non-zero status write can advance or latch again. -/
theorem T_lifecycle_failed_blocks_progress
    {cur : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (hFailed : statusHasBit cur VIRTIO_STATUS_FAILED = true)
    (hNonZero : newS ≠ 0) :
    ∃ err, validateStatusWrite cur newS acc suspNeg = .rejected err := by
  unfold validateStatusWrite
  have hne : (newS == 0) = false := beq_false_of_ne hNonZero
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  by_cases hGe : newS ≥ 256
  · simp only [hGe, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [hGe, ↓reduceIte]
    by_cases h1 : (!statusValidBits (BitVec.ofNat 8 newS)) = true
    · simp only [h1, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [h1]
      by_cases h2 : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit (BitVec.ofNat 8 newS) VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true
      · simp only [h2, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [h2]
        by_cases h3 : ((BitVec.ofNat 8 newS &&& cur) != cur) = true
        · simp only [h3, ↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [h3, hFailed, ↓reduceIte]; exact ⟨_, rfl⟩

/-- Concrete negative witness (§2.1.1): after `FAILED` is set, a non-zero status write attempting
    to continue initialization is rejected until reset. -/
private theorem neg_lifecycle_failed_blocks_progress :
    validateStatusWrite VIRTIO_STATUS_FAILED (VIRTIO_STATUS_FAILED ||| STATUS_INIT_ACK).toNat true false =
      .rejected (.failedRequiresReset VIRTIO_STATUS_FAILED (VIRTIO_STATUS_FAILED ||| STATUS_INIT_ACK)) := by
  decide

/-- §3.1.1 / §2.1.1: Once `DEVICE_NEEDS_RESET` is set, no forward initialization transition
    is permitted until reset (note: §2.1.1 states `SHOULD NOT rely on completion`; §3.1.1 forbids
    continuing initialization after an irrecoverable error). -/
theorem T_lifecycle_needsReset_blocks_forward
    {cur next : BitVec 8} {newS : Nat} {acc suspNeg : Bool}
    (hNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
    validateStatusWrite cur newS acc suspNeg ≠ .advanced next := by
  intro hAdv
  have ⟨hStep, _, _⟩ := T_lifecycle_status_monotonic hAdv
  rcases hStep with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    revert hNr <;> decide

/-- **Target Theorem 1b (Complete Lifecycle Reset)**:
    Writing `0` to status resets the transport-agnostic lifecycle FSM to `initLifecycleState`,
    clearing `status`, `driverFeatures`, `featuresLocked`, `configChangePending`,
    `suspendTransition`, and `deferredConfigChange`. -/
@[model_check "lifecycle.reset.device_zero_and_quiesce", oasis_helper]
theorem T_lifecycle_reset_complete (cfg : LifecycleConfig) (st : LifecycleState) :
    stepLifecycle cfg st (.writeStatus 0) = .ok initLifecycleState := by
  simp [stepLifecycle, validateStatusWrite_zero_always_resets]

/-- §2.4: Writing `0` to device status succeeds and reinitializes `status` to `0`. -/
theorem lifecycle_reset_sets_status_zero (cfg : LifecycleConfig) (st : LifecycleState) :
    ∃ st', stepLifecycle cfg st (.writeStatus 0) = .ok st' ∧ st'.status = 0#8 :=
  ⟨initLifecycleState, T_lifecycle_reset_complete cfg st, rfl⟩

/-- §2.4.1: After writing `0` to reset, no pending configuration-change notification remains. -/
theorem lifecycle_reset_clears_config_change_pending (cfg : LifecycleConfig) (st : LifecycleState) :
    (stepLifecycle cfg st (.writeStatus 0)).state.configChangePending = false := by
  simp [T_lifecycle_reset_complete, LifecycleOutcome.state, initLifecycleState]

/-- Setting `DEVICE_NEEDS_RESET` while `DRIVER_OK` is set latches bit 6 AND sets
    `configChangePending = true` (§2.1.2). -/
@[oasis_helper] theorem T_lifecycle_needsReset_notifies_when_driver_ok
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hDrvOk : statusHasBit st.status VIRTIO_STATUS_DRIVER_OK = true) :
    ∃ st',
      stepLifecycle cfg st .deviceSignalNeedsReset = .ok st' ∧
      statusHasBit st'.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      st'.configChangePending = true := by
  refine ⟨{ st with
    status := st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET
    configChangePending := st.configChangePending || statusHasBit st.status VIRTIO_STATUS_DRIVER_OK
    suspendTransition := .none
    deferredConfigChange := false },
    rfl, ?_, ?_⟩
  · simp only [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, bv8_or_64_and_64]
    decide
  · simp [hDrvOk]

/-- §2.1.2: If `DRIVER_OK` is set when the device sets `DEVICE_NEEDS_RESET`, the device MUST
    send a configuration change notification. -/
theorem lifecycle_needs_reset_notifies_when_driver_ok
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hDrvOk : statusHasBit st.status VIRTIO_STATUS_DRIVER_OK = true) :
    (stepLifecycle cfg st .deviceSignalNeedsReset).state.configChangePending = true := by
  obtain ⟨st', hStep, _, hNotif⟩ := T_lifecycle_needsReset_notifies_when_driver_ok cfg st hDrvOk
  simp [hStep, LifecycleOutcome.state, hNotif]

/-- **Feature Lock-In Invariant (§2.2, §3.1.1 step 5, §6)**:
    Inductive invariant of the lifecycle FSM asserting that whenever `featuresLocked` is true,
    the negotiated `driverFeatures` satisfy modern `VIRTIO_F_VERSION_1`, subset-of-offered,
    transport restrictions (including `cfg.sriovCap` PCI capability gating), and feature dependencies. -/
@[expose] def LifecycleInv (cfg : LifecycleConfig) (st : LifecycleState) : Prop :=
  (statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true → st.featuresLocked = true) ∧
  (st.featuresLocked = true →
    deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true ∧
    driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap = true)

@[oasis_helper] theorem initLifecycleState_inv (cfg : LifecycleConfig) :
    LifecycleInv cfg initLifecycleState := by
  constructor
  · intro h; simp [initLifecycleState, statusHasBit, VIRTIO_STATUS_FEATURES_OK] at h
  · intro h; simp [initLifecycleState] at h

@[oasis_helper] theorem stepLifecycle_preserves_inv (cfg : LifecycleConfig) {st : LifecycleState}
    (hInv : LifecycleInv cfg st) (act : LifecycleAction) :
    LifecycleInv cfg (stepLifecycle cfg st act).state := by
  rcases hInv with ⟨hFeatLock, hValid⟩
  cases act with
  | writeDriverFeatureWord sel word =>
    simp only [stepLifecycle]
    by_cases hBlock : (!canWriteDriverFeatures st.status || st.featuresLocked) = true
    · simp only [hBlock, ↓reduceIte, LifecycleOutcome.state]
      exact ⟨hFeatLock, hValid⟩
    · simp only [hBlock, LifecycleOutcome.state]
      have hNotLock : st.featuresLocked = false := by
        cases hL : st.featuresLocked with
        | false => rfl
        | true => simp [hL] at hBlock
      constructor
      · intro hF
        exact absurd (hFeatLock hF) (by simp [hNotLock])
      · intro hL
        simp [hNotLock] at hL
  | writeStatus val =>
    simp only [stepLifecycle]
    cases hVal : validateStatusWrite st.status val
        (deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
         driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)
        (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) with
    | reset =>
      simp only [LifecycleOutcome.state]
      exact initLifecycleState_inv cfg
    | advanced nextStatus =>
      simp only [LifecycleOutcome.state]
      have ⟨hStep, _, hAcc⟩ := T_lifecycle_status_monotonic hVal
      constructor
      · intro hF; simp [hF]
      · intro hL
        simp only [Bool.or_eq_true] at hL
        rcases hL with hOld | hNewF
        · exact hValid hOld
        · rcases hStep with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hPrev, rfl⟩
          · simp [STATUS_INIT_ACK, statusHasBit, VIRTIO_STATUS_ACKNOWLEDGE, VIRTIO_STATUS_FEATURES_OK] at hNewF
          · simp [STATUS_INIT_DRIVER, statusHasBit, VIRTIO_STATUS_ACKNOWLEDGE, VIRTIO_STATUS_DRIVER, VIRTIO_STATUS_FEATURES_OK] at hNewF
          · have hA := hAcc rfl
            simp only [Bool.and_eq_true] at hA
            exact hA
          · have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
              rw [hPrev]; decide
            exact hValid (hFeatLock hOldF)
    | suspendRequested nextStatus =>
      simp only [LifecycleOutcome.state]
      have ⟨hCur, _, _⟩ := validateStatusWrite_suspendRequested_eq hVal
      have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
        rw [hCur]; decide
      exact ⟨fun _ => hFeatLock hOldF, hValid⟩
    | resumeRequested nextStatus =>
      simp only [LifecycleOutcome.state]
      have ⟨hCur, _, _⟩ := validateStatusWrite_resumeRequested_eq hVal
      have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
        rw [hCur]; decide
      exact ⟨fun _ => hFeatLock hOldF, hValid⟩
    | failedLatched nextStatus =>
      simp only [LifecycleOutcome.state]
      have hEq := validateStatusWrite_failedLatched_eq hVal
      constructor
      · intro hF
        rw [hEq] at hF
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          simpa [statusHasBit, VIRTIO_STATUS_FAILED, VIRTIO_STATUS_FEATURES_OK, bv8_or_128_and_8] using hF
        exact hFeatLock hOldF
      · exact hValid
    | featuresOkRejected nextStatus =>
      simp only [LifecycleOutcome.state]
      rw [validateStatusWrite_featuresOkRejected_eq hVal]
      exact ⟨hFeatLock, hValid⟩
    | rejected err =>
      simp only [LifecycleOutcome.state]
      exact ⟨hFeatLock, hValid⟩
  | deviceSignalNeedsReset =>
    simp only [stepLifecycle, LifecycleOutcome.state]
    constructor
    · intro hF
      have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
        simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
      exact hFeatLock hOldF
    · exact hValid
  | ackConfigChange =>
    exact ⟨hFeatLock, hValid⟩
  | deviceConfigChange =>
    simp only [stepLifecycle]
    split
    · exact ⟨hFeatLock, hValid⟩
    · split <;> exact ⟨hFeatLock, hValid⟩
  | deviceCompleteSuspend succeeded =>
    simp only [stepLifecycle]
    split
    · rename_i hPend
      simp only [Bool.and_eq_true, beq_iff_eq] at hPend
      cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, LifecycleOutcome.state]
        constructor
        · intro hF
          have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
            simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
          exact hFeatLock hOldF
        · exact hValid
      · simp only [↓reduceIte, LifecycleOutcome.state]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        exact ⟨fun _ => hFeatLock hOldF, hValid⟩
    · exact ⟨hFeatLock, hValid⟩
  | deviceCompleteResume succeeded =>
    simp only [stepLifecycle]
    split
    · rename_i hPend
      simp only [Bool.and_eq_true, beq_iff_eq] at hPend
      cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, LifecycleOutcome.state]
        constructor
        · intro hF
          have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
            simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
          exact hFeatLock hOldF
        · exact hValid
      · simp only [↓reduceIte, LifecycleOutcome.state]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        exact ⟨fun _ => hFeatLock hOldF, hValid⟩
    · exact ⟨hFeatLock, hValid⟩

/-- Trace-level preservation of `LifecycleInv` across any `runLifecycleTrace` sequence (§2.1–§3.4). -/
@[oasis_helper] theorem T_lifecycle_trace_preserves_inv (cfg : LifecycleConfig) (acts : List LifecycleAction) :
    LifecycleInv cfg (runLifecycleTrace cfg initLifecycleState acts).1 := by
  suffices h : ∀ (st : LifecycleState) (acc : List LifecycleOutcome),
      LifecycleInv cfg st →
      LifecycleInv cfg (acts.foldl (fun (cur, a) act =>
        let out := stepLifecycle cfg cur act
        (out.state, a ++ [out])) (st, acc)).1 from
    h initLifecycleState [] (initLifecycleState_inv cfg)
  induction acts with
  | nil => intro st acc hInv; exact hInv
  | cons act rest ih =>
    intro st acc hInv
    exact ih (stepLifecycle cfg st act).state (acc ++ [stepLifecycle cfg st act])
      (stepLifecycle_preserves_inv cfg hInv act)

/-- Classification soundness of `classifyStatus` across all 9 `LifecyclePhase` variants (§2.1, §3.1, §3.4). -/
@[model_check "lifecycle.status.monotonic_init", oasis_helper]
theorem classifyStatus_init_ladder :
    classifyStatus 0#8 = .reset ∧
    classifyStatus STATUS_INIT_ACK = .acknowledged ∧
    classifyStatus STATUS_INIT_DRIVER = .driverLoaded ∧
    classifyStatus STATUS_INIT_FEATURES_OK = .featuresOk ∧
    classifyStatus STATUS_INIT_DRIVER_OK = .driverOk ∧
    classifyStatus STATUS_SUSPENDING = .suspending ∧
    classifyStatus STATUS_SUSPENDED = .suspended ∧
    classifyStatus VIRTIO_STATUS_FAILED = .failed ∧
    classifyStatus VIRTIO_STATUS_DEVICE_NEEDS_RESET = .needsReset := by
  decide

/-- Feature writes are always rejected once `featuresLocked = true` (§3.1.1 step 5). -/
@[oasis_helper] theorem T_lifecycle_features_immutable_once_locked
    (cfg : LifecycleConfig) (st : LifecycleState) (sel word : Nat)
    (hLocked : st.featuresLocked = true) :
    stepLifecycle cfg st (.writeDriverFeatureWord sel word) =
      .rejected (.featureWriteNotAllowed st.status) st := by
  simp [stepLifecycle, hLocked]

/-- §3.1.1 step 5: Once `FEATURES_OK` is set in `device status`, driver feature writes are rejected
    without modifying state. -/
theorem lifecycle_features_immutable_after_features_ok
    (cfg : LifecycleConfig) (st : LifecycleState) (sel word : Nat)
    (hFok : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true) :
    ∃ err, stepLifecycle cfg st (.writeDriverFeatureWord sel word) = .rejected err st :=
  ⟨.featureWriteNotAllowed st.status, by simp [stepLifecycle, canWriteDriverFeatures, hFok]⟩

/-! ## 2b. Bidirectional `exec ↔ decl` Feature & Lifecycle Equivalences and `sriovCap` Proofs -/

/-- Exact `exec ↔ decl` equivalence for `featureDepsSatisfied` (§2.2.1, §2.2.2). -/
@[oasis_helper] theorem featureDepsSatisfied_iff (mask : Nat) (deps : List FeatureDep) :
    featureDepsSatisfied mask deps = true ↔ FeatureDepsSatisfiedProp mask deps := by
  unfold featureDepsSatisfied FeatureDepsSatisfiedProp
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h dep hmem hreq
    rcases h dep hmem with hF | hT
    · exact absurd hreq (by simp [hF])
    · exact hT
  · intro h dep hmem
    cases hr : hasFeatureBit mask dep.1
    · exact Or.inl rfl
    · exact Or.inr (h dep hmem hr)

/-- Exact `exec ↔ decl` equivalence for `deviceOfferedFeaturesValid` (§2.2.2, §6.2). -/
@[model_check "lifecycle.features.device_offered_and_features_ok",
  model_check "lifecycle.features.sriov_pci_cap_gate",
  model_check "lifecycle.features.version_1_required", oasis_helper]
theorem deviceOfferedFeaturesValid_iff
    (kind : TransportKind) (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool) :
    deviceOfferedFeaturesValid kind offered deps sriovCap = true ↔
      DeviceOfferedFeaturesProp kind offered deps sriovCap := by
  unfold deviceOfferedFeaturesValid featureMaskTransportValid
  simp only [Bool.and_eq_true, beq_iff_eq, featureDepsSatisfied_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Exact `exec ↔ decl` equivalence for `driverAcceptedFeaturesValid` (§2.2.1, §6.1). -/
@[model_check "lifecycle.features.driver_subset_and_deps",
  model_check "lifecycle.features.sriov_pci_cap_gate",
  model_check "lifecycle.features.version_1_required",
  model_check "lifecycle.features.vq_feature_projection", oasis_helper]
theorem driverAcceptedFeaturesValid_iff
    (kind : TransportKind) (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool) :
    driverAcceptedFeaturesValid kind offered accepted deps sriovCap = true ↔
      DriverAcceptedFeaturesProp kind offered accepted deps sriovCap := by
  unfold driverAcceptedFeaturesValid featureMaskTransportValid
  simp only [Bool.and_eq_true, beq_iff_eq, featureDepsSatisfied_iff]
  exact ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ => ⟨h1, h2, h3, h4⟩,
         fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩

/-- On MMIO transport, PCI-only reserved features (`SR_IOV`, `NOTIF_CONFIG_DATA`, `ADMIN_VQ`)
    can never be validly accepted (§6). -/
@[model_check "lifecycle.features.notif_config_data_transport_scope", oasis_helper]
theorem T_mmio_forbids_pci_only_features (offered accepted : Nat) (deps : List FeatureDep)
    (hValid : driverAcceptedFeaturesValid .mmio offered accepted deps = true) :
    hasFeatureBit accepted VIRTIO_F_SR_IOV = false ∧
    hasFeatureBit accepted VIRTIO_F_NOTIF_CONFIG_DATA = false ∧
    hasFeatureBit accepted VIRTIO_F_ADMIN_VQ = false := by
  unfold driverAcceptedFeaturesValid featureMaskTransportValid at hValid
  simp only [Bool.and_eq_true, beq_iff_eq] at hValid
  have hMask : (accepted &&& allowedFeaturesMask .mmio) = accepted := hValid.1.2
  have hNoBit : ∀ b, (allowedFeaturesMask .mmio &&& featureBit b) = 0 → hasFeatureBit accepted b = false := by
    intro b hZero
    unfold hasFeatureBit
    have : (accepted &&& featureBit b) = 0 := by
      rw [← hMask]
      rw [Nat.and_assoc, hZero]
      simp
    simp [this]
  refine ⟨hNoBit VIRTIO_F_SR_IOV (by decide),
          hNoBit VIRTIO_F_NOTIF_CONFIG_DATA (by decide),
          hNoBit VIRTIO_F_ADMIN_VQ (by decide)⟩

private theorem mmio_mask_forbids_bit {mask : Nat} {b : Nat} (sriovCap : Bool)
    (hMask : (mask &&& allowedFeaturesMask .mmio sriovCap) = mask)
    (hZero : (allowedFeaturesMask .mmio true &&& featureBit b) = 0) :
    hasFeatureBit mask b = false := by
  have hMaskEq : allowedFeaturesMask .mmio sriovCap = allowedFeaturesMask .mmio true := by
    cases sriovCap <;> rfl
  rw [hMaskEq] at hMask
  unfold hasFeatureBit
  have : (mask &&& featureBit b) = 0 := by
    rw [← hMask, Nat.and_assoc, hZero]
    simp
  simp [this]

/-- §6.2: A modern device MUST offer `VIRTIO_F_VERSION_1`. -/
theorem device_offered_requires_version_1
    (kind : TransportKind) (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : deviceOfferedFeaturesValid kind offered deps sriovCap = true) :
    hasFeatureBit offered VIRTIO_F_VERSION_1 = true :=
  ((deviceOfferedFeaturesValid_iff kind offered deps sriovCap).mp hValid).offers_version_1

/-- §6.1: A modern driver MUST accept `VIRTIO_F_VERSION_1` if offered (legacy interface out of scope;
    §6.2 leaves device rejection of omitting `VIRTIO_F_VERSION_1` as `MAY`). -/
theorem driver_accepted_requires_version_1
    (kind : TransportKind) (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : driverAcceptedFeaturesValid kind offered accepted deps sriovCap = true) :
    hasFeatureBit accepted VIRTIO_F_VERSION_1 = true :=
  ((driverAcceptedFeaturesValid_iff kind offered accepted deps sriovCap).mp hValid).accepts_version_1

/-- §2.2.1: A driver MUST NOT accept a feature which the device did not offer. -/
theorem driver_accepted_subset_of_offered
    (kind : TransportKind) (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : driverAcceptedFeaturesValid kind offered accepted deps sriovCap = true) :
    (accepted &&& offered) = accepted :=
  ((driverAcceptedFeaturesValid_iff kind offered accepted deps sriovCap).mp hValid).subset_of_offered

/-- §2.2.1: A driver MUST NOT accept a feature which requires another feature that was not accepted. -/
theorem driver_accepted_requires_deps
    (kind : TransportKind) (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : driverAcceptedFeaturesValid kind offered accepted deps sriovCap = true) :
    ∀ dep ∈ deps, hasFeatureBit accepted dep.1 = true → hasFeatureBit accepted dep.2 = true :=
  ((driverAcceptedFeaturesValid_iff kind offered accepted deps sriovCap).mp hValid).deps_satisfied

/-- §2.2.2: A device MUST NOT offer a feature which requires another feature that was not offered. -/
theorem device_offered_requires_deps
    (kind : TransportKind) (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : deviceOfferedFeaturesValid kind offered deps sriovCap = true) :
    ∀ dep ∈ deps, hasFeatureBit offered dep.1 = true → hasFeatureBit offered dep.2 = true :=
  ((deviceOfferedFeaturesValid_iff kind offered deps sriovCap).mp hValid).deps_satisfied

/-- §2.2.1: A driver MUST NOT accept reserved, undefined, or transport-unsupported feature bits. -/
theorem driver_accepted_transport_allowed
    (kind : TransportKind) (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : driverAcceptedFeaturesValid kind offered accepted deps sriovCap = true) :
    (accepted &&& allowedFeaturesMask kind sriovCap) = accepted :=
  ((driverAcceptedFeaturesValid_iff kind offered accepted deps sriovCap).mp hValid).transport_allowed

/-- §2.2.2: A device MUST NOT offer reserved, undefined, or transport-unsupported feature bits. -/
theorem device_offered_transport_allowed
    (kind : TransportKind) (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : deviceOfferedFeaturesValid kind offered deps sriovCap = true) :
    (offered &&& allowedFeaturesMask kind sriovCap) = offered :=
  ((deviceOfferedFeaturesValid_iff kind offered deps sriovCap).mp hValid).transport_allowed

/-- §6.1: A driver MUST NOT negotiate `VIRTIO_F_SR_IOV` on MMIO. -/
theorem mmio_driver_forbids_sriov (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : driverAcceptedFeaturesValid .mmio offered accepted deps sriovCap = true) :
    hasFeatureBit accepted VIRTIO_F_SR_IOV = false :=
  mmio_mask_forbids_bit sriovCap
    (driver_accepted_transport_allowed .mmio offered accepted deps sriovCap hValid) (by decide)

/-- §6.2: A device MUST NOT offer `VIRTIO_F_SR_IOV` on MMIO. -/
theorem mmio_device_forbids_sriov (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : deviceOfferedFeaturesValid .mmio offered deps sriovCap = true) :
    hasFeatureBit offered VIRTIO_F_SR_IOV = false :=
  mmio_mask_forbids_bit sriovCap
    (device_offered_transport_allowed .mmio offered deps sriovCap hValid) (by decide)

/-- §6: A driver MUST NOT accept PCI-only `VIRTIO_F_ADMIN_VQ` on MMIO. -/
theorem mmio_driver_forbids_admin_vq (offered accepted : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : driverAcceptedFeaturesValid .mmio offered accepted deps sriovCap = true) :
    hasFeatureBit accepted VIRTIO_F_ADMIN_VQ = false :=
  mmio_mask_forbids_bit sriovCap
    (driver_accepted_transport_allowed .mmio offered accepted deps sriovCap hValid) (by decide)

/-- §6: A device MUST NOT offer PCI-only `VIRTIO_F_ADMIN_VQ` on MMIO. -/
theorem mmio_device_forbids_admin_vq (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool)
    (hValid : deviceOfferedFeaturesValid .mmio offered deps sriovCap = true) :
    hasFeatureBit offered VIRTIO_F_ADMIN_VQ = false :=
  mmio_mask_forbids_bit sriovCap
    (device_offered_transport_allowed .mmio offered deps sriovCap hValid) (by decide)

/-- **PCI SR-IOV Capability Gate (§6)**:
    A PCI device WITHOUT a PCI SR-IOV capability structure (`sriovCap = false`) MUST NOT offer
    `VIRTIO_F_SR_IOV`, and a driver MUST NOT negotiate `VIRTIO_F_SR_IOV` on it. -/
@[oasis_helper] theorem pci_without_sriov_cap_forbids_sriov (offered accepted : Nat) (deps : List FeatureDep) :
    (DeviceOfferedFeaturesProp .pci offered deps false → hasFeatureBit offered VIRTIO_F_SR_IOV = false) ∧
    (DriverAcceptedFeaturesProp .pci offered accepted deps false → hasFeatureBit accepted VIRTIO_F_SR_IOV = false) := by
  have hZero : (allowedFeaturesMask .pci false &&& featureBit VIRTIO_F_SR_IOV) = 0 := by decide
  have hKill : ∀ m, (m &&& allowedFeaturesMask .pci false) = m → hasFeatureBit m VIRTIO_F_SR_IOV = false := by
    intro m hm
    unfold hasFeatureBit
    have : (m &&& featureBit VIRTIO_F_SR_IOV) = 0 := by
      rw [← hm, Nat.and_assoc, hZero]; simp
    simp [this]
  exact ⟨fun h => hKill offered h.transport_allowed, fun h => hKill accepted h.transport_allowed⟩

/-- §6.2: A PCI device without a PCI SR-IOV capability structure MUST NOT offer `VIRTIO_F_SR_IOV`. -/
theorem pci_device_without_sriov_cap_forbids_sriov (offered : Nat) (deps : List FeatureDep)
    (hValid : deviceOfferedFeaturesValid .pci offered deps false = true) :
    hasFeatureBit offered VIRTIO_F_SR_IOV = false :=
  (pci_without_sriov_cap_forbids_sriov offered 0 deps).1
    ((deviceOfferedFeaturesValid_iff .pci offered deps false).mp hValid)

/-- §6.1: A driver MUST NOT negotiate `VIRTIO_F_SR_IOV` on a PCI device without an SR-IOV capability. -/
theorem pci_driver_without_sriov_cap_forbids_sriov (offered accepted : Nat) (deps : List FeatureDep)
    (hValid : driverAcceptedFeaturesValid .pci offered accepted deps false = true) :
    hasFeatureBit accepted VIRTIO_F_SR_IOV = false :=
  (pci_without_sriov_cap_forbids_sriov offered accepted deps).2
    ((driverAcceptedFeaturesValid_iff .pci offered accepted deps false).mp hValid)

/-- Independent consequence theorem on `DeviceOfferedFeaturesProp` and `DriverAcceptedFeaturesProp`
    refuting missing `VIRTIO_F_VERSION_1`, unoffered feature acceptance, broken dependencies,
    MMIO PCI-only bits, and PCI `SR_IOV` without SR-IOV capability (§2.2, §6). -/
@[oasis_helper] theorem feature_props_consequences :
    (∀ kind deps sriovCap, ¬ DeviceOfferedFeaturesProp kind 0 deps sriovCap) ∧
    (¬ DriverAcceptedFeaturesProp .pci (featureBit VIRTIO_F_VERSION_1) 0 [] true) ∧
    (¬ DriverAcceptedFeaturesProp .pci (featureBit VIRTIO_F_VERSION_1)
      (featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_RING_PACKED) [] true) ∧
    (¬ DriverAcceptedFeaturesProp .pci (featureBit VIRTIO_F_VERSION_1 ||| featureBit 0)
      (featureBit VIRTIO_F_VERSION_1 ||| featureBit 0) [(0, 1)] true) ∧
    (¬ DriverAcceptedFeaturesProp .mmio (featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SR_IOV)
      (featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SR_IOV) [] true) ∧
    (¬ DriverAcceptedFeaturesProp .pci (featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SR_IOV)
      (featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SR_IOV) [] false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kind deps sriovCap h
    have hv := h.offers_version_1
    simp [hasFeatureBit, featureBit, VIRTIO_F_VERSION_1] at hv
  · intro h
    have hv := h.accepts_version_1
    simp [hasFeatureBit, featureBit, VIRTIO_F_VERSION_1] at hv
  · intro h
    have hs := h.subset_of_offered
    revert hs; decide
  · intro h
    have hd := h.deps_satisfied (0, 1) (by simp) (by decide)
    revert hd; decide
  · intro h
    have ht := h.transport_allowed
    revert ht; decide
  · intro h
    have hno := (pci_without_sriov_cap_forbids_sriov _ _ []).2 h
    revert hno; decide

/-- Exact `exec ↔ decl` equivalence between `stepLifecycle` and multi-constructor
    inductive `LifecycleStepRel` (§2.1–§2.4, §3.1, §3.4, §6). -/
@[model_check "lifecycle.features.immutable_after_features_ok",
  model_check "lifecycle.status.device_operational_and_needs_reset",
  model_check "lifecycle.status.monotonic_init",
  model_check "lifecycle.suspend.device_completion_or_needs_reset",
  model_check "lifecycle.suspend.device_quiescence_and_deferred_config_irq",
  model_check "lifecycle.suspend.driver_preconditions_and_handshake", oasis_helper]
theorem stepLifecycle_iff_rel
    (cfg : LifecycleConfig) (st : LifecycleState) (act : LifecycleAction) (out : LifecycleOutcome) :
    stepLifecycle cfg st act = out ↔ LifecycleStepRel cfg st act out := by
  have hAccIff :
      (deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
       driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap) = true ↔
      (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
       DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap) := by
    simp only [Bool.and_eq_true, deviceOfferedFeaturesValid_iff, driverAcceptedFeaturesValid_iff]
  constructor
  · intro h
    cases act with
    | writeDriverFeatureWord sel word =>
      unfold stepLifecycle at h
      by_cases hBlk : (!canWriteDriverFeatures st.status || st.featuresLocked) = true
      · simp only [hBlk, ↓reduceIte] at h; subst h
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hBlk
        exact .feature_write_rejected hBlk
      · simp only [hBlk, Bool.false_eq_true, ↓reduceIte] at h; subst h
        have hBlkF : (!canWriteDriverFeatures st.status || st.featuresLocked) = false := Bool.eq_false_iff.mpr hBlk
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hBlkF
        exact .feature_write_ok hBlkF.1 hBlkF.2
    | writeStatus val =>
      unfold stepLifecycle at h
      dsimp only at h
      cases hVal : validateStatusWrite st.status val
          (deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
           driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)
          (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) with
      | reset =>
        rw [hVal] at h; subst h
        exact .status_reset hAccIff ((validateStatusWrite_iff_rel _ _ _ _ _).mp hVal)
      | advanced nextStatus =>
        rw [hVal] at h; subst h
        exact .status_advanced hAccIff ((validateStatusWrite_iff_rel _ _ _ _ _).mp hVal)
      | suspendRequested nextStatus =>
        rw [hVal] at h; subst h
        exact .status_suspend_requested hAccIff ((validateStatusWrite_iff_rel _ _ _ _ _).mp hVal)
      | resumeRequested nextStatus =>
        rw [hVal] at h; subst h
        exact .status_resume_requested hAccIff ((validateStatusWrite_iff_rel _ _ _ _ _).mp hVal)
      | failedLatched nextStatus =>
        rw [hVal] at h; subst h
        exact .status_failed_latched hAccIff ((validateStatusWrite_iff_rel _ _ _ _ _).mp hVal)
      | featuresOkRejected nextStatus =>
        rw [hVal] at h; subst h
        exact .status_features_rejected hAccIff ((validateStatusWrite_iff_rel _ _ _ _ _).mp hVal)
      | rejected err =>
        rw [hVal] at h; subst h
        exact .status_rejected hAccIff ((validateStatusWrite_iff_rel _ _ _ _ _).mp hVal)
    | deviceSignalNeedsReset =>
      unfold stepLifecycle at h; subst h; exact .signal_needs_reset st
    | ackConfigChange =>
      unfold stepLifecycle at h; subst h; exact .ack_config_change st
    | deviceConfigChange =>
      unfold stepLifecycle at h
      by_cases hLive : isDeviceLive st.status = true
      · simp only [hLive, ↓reduceIte] at h; subst h
        exact .config_change_live hLive
      · have hLiveF : isDeviceLive st.status = false := Bool.eq_false_iff.mpr hLive
        simp only [hLiveF, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hDef : isDeviceConfigChangeDeferred st.status st.suspendTransition = true
        · simp only [hDef, ↓reduceIte] at h; subst h
          exact .config_change_deferred hLiveF hDef
        · have hDefF : isDeviceConfigChangeDeferred st.status st.suspendTransition = false :=
            Bool.eq_false_iff.mpr hDef
          simp only [hDefF, Bool.false_eq_true, ↓reduceIte] at h; subst h
          exact .config_change_noop hLiveF hDefF
    | deviceCompleteSuspend succeeded =>
      unfold stepLifecycle at h
      by_cases hPend : (st.suspendTransition == .suspending && st.status == STATUS_SUSPENDING) = true
      · simp only [hPend, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hPend
        cases succeeded
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; subst h
          exact .complete_suspend_fail hPend
        · simp only [↓reduceIte] at h; subst h
          exact .complete_suspend_ok hPend
      · simp only [hPend, Bool.false_eq_true, ↓reduceIte] at h; subst h
        have hNotPend : ¬ (st.suspendTransition = .suspending ∧ st.status = STATUS_SUSPENDING) := by
          intro hc; apply hPend; simp [hc.1, hc.2]
        exact .complete_suspend_not_pending hNotPend
    | deviceCompleteResume succeeded =>
      unfold stepLifecycle at h
      by_cases hPend : (st.suspendTransition == .resuming && st.status == STATUS_SUSPENDING) = true
      · simp only [hPend, ↓reduceIte] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hPend
        cases succeeded
        · simp only [Bool.false_eq_true, ↓reduceIte] at h; subst h
          exact .complete_resume_fail hPend
        · simp only [↓reduceIte] at h; subst h
          exact .complete_resume_ok hPend
      · simp only [hPend, Bool.false_eq_true, ↓reduceIte] at h; subst h
        have hNotPend : ¬ (st.suspendTransition = .resuming ∧ st.status = STATUS_SUSPENDING) := by
          intro hc; apply hPend; simp [hc.1, hc.2]
        exact .complete_resume_not_pending hNotPend
  · intro hRel
    have hAccEq : ∀ (acc : Bool),
        (acc = true ↔
          (DeviceOfferedFeaturesProp cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap ∧
           DriverAcceptedFeaturesProp cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap)) →
        acc = (deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
               driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap) := by
      intro acc hA
      apply Bool.eq_iff_iff.mpr
      exact hA.trans hAccIff.symm
    cases hRel with
    | feature_write_rejected hBlk =>
      have hB : (!canWriteDriverFeatures st.status || st.featuresLocked) = true := by
        rcases hBlk with h1 | h2
        · simp [h1]
        · simp [h2]
      simp [stepLifecycle, hB]
    | feature_write_ok hCan hUnl =>
      simp [stepLifecycle, hCan, hUnl]
    | status_reset hA hS =>
      have hEq := hAccEq _ hA
      have hV := (validateStatusWrite_iff_rel _ _ _ _ _).mpr hS
      rw [hEq] at hV
      simp [stepLifecycle, hV]
    | status_advanced hA hS =>
      have hEq := hAccEq _ hA
      have hV := (validateStatusWrite_iff_rel _ _ _ _ _).mpr hS
      rw [hEq] at hV
      simp [stepLifecycle, hV]
    | status_suspend_requested hA hS =>
      have hEq := hAccEq _ hA
      have hV := (validateStatusWrite_iff_rel _ _ _ _ _).mpr hS
      rw [hEq] at hV
      simp [stepLifecycle, hV]
    | status_resume_requested hA hS =>
      have hEq := hAccEq _ hA
      have hV := (validateStatusWrite_iff_rel _ _ _ _ _).mpr hS
      rw [hEq] at hV
      simp [stepLifecycle, hV]
    | status_failed_latched hA hS =>
      have hEq := hAccEq _ hA
      have hV := (validateStatusWrite_iff_rel _ _ _ _ _).mpr hS
      rw [hEq] at hV
      simp [stepLifecycle, hV]
    | status_features_rejected hA hS =>
      have hEq := hAccEq _ hA
      have hV := (validateStatusWrite_iff_rel _ _ _ _ _).mpr hS
      rw [hEq] at hV
      simp [stepLifecycle, hV]
    | status_rejected hA hS =>
      have hEq := hAccEq _ hA
      have hV := (validateStatusWrite_iff_rel _ _ _ _ _).mpr hS
      rw [hEq] at hV
      simp [stepLifecycle, hV]
    | signal_needs_reset => rfl
    | ack_config_change => rfl
    | config_change_live hLive =>
      simp [stepLifecycle, hLive]
    | config_change_deferred hNotLive hDef =>
      simp [stepLifecycle, hNotLive, hDef]
    | config_change_noop hNotLive hNotDef =>
      simp [stepLifecycle, hNotLive, hNotDef]
    | complete_suspend_ok hPend =>
      simp [stepLifecycle, hPend.1, hPend.2]
    | complete_suspend_fail hPend =>
      simp [stepLifecycle, hPend.1, hPend.2]
    | complete_suspend_not_pending hNotPend =>
      have hF : (st.suspendTransition == .suspending && st.status == STATUS_SUSPENDING) = false := by
        cases hT : (st.suspendTransition == .suspending)
        · simp
        · cases hS : (st.status == STATUS_SUSPENDING)
          · simp
          · exact absurd ⟨beq_iff_eq.mp hT, beq_iff_eq.mp hS⟩ hNotPend
      simp [stepLifecycle, hF]
    | complete_resume_ok hPend =>
      simp [stepLifecycle, hPend.1, hPend.2]
    | complete_resume_fail hPend =>
      simp [stepLifecycle, hPend.1, hPend.2]
    | complete_resume_not_pending hNotPend =>
      have hF : (st.suspendTransition == .resuming && st.status == STATUS_SUSPENDING) = false := by
        cases hT : (st.suspendTransition == .resuming)
        · simp
        · cases hS : (st.status == STATUS_SUSPENDING)
          · simp
          · exact absurd ⟨beq_iff_eq.mp hT, beq_iff_eq.mp hS⟩ hNotPend
      simp [stepLifecycle, hF]

/-! ## 2c. OASIS VIRTIO 1.4 Device Suspend & Resume Consequence Theorems (§2.1, §3.4, §6) -/

/-- §3.4.1 / §6: Setting `SUSPEND` without negotiating `VIRTIO_F_SUSPEND` is rejected. -/
@[oasis_helper] theorem T_lifecycle_suspend_requires_feature (acc : Bool) :
    validateStatusWrite STATUS_INIT_DRIVER_OK STATUS_SUSPENDING.toNat acc false =
      .rejected (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING) ∧
    validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat acc false =
      .rejected (.suspendNotNegotiated STATUS_SUSPENDED STATUS_SUSPENDING) := by
  cases acc <;> decide

/-- §3.4.2 (`dev-device-suspend#967db59e`): Any driver attempt to set `SUSPEND` before
    the device has completed initialization (`DRIVER_OK`) is rejected/ignored regardless
    of feature acceptance or `VIRTIO_F_SUSPEND` negotiation. -/
@[oasis_helper] theorem T_lifecycle_suspend_ignored_before_driver_ok
    {cur : BitVec 8} (acc suspNeg : Bool)
    (hPre : cur = 0#8 ∨ cur = STATUS_INIT_ACK ∨ cur = STATUS_INIT_DRIVER ∨ cur = STATUS_INIT_FEATURES_OK) :
    ∃ err, validateStatusWrite cur (cur ||| VIRTIO_STATUS_SUSPEND).toNat acc suspNeg = .rejected err := by
  rcases hPre with rfl | rfl | rfl | rfl <;> cases acc <;> cases suspNeg <;>
    exact ⟨_, rfl⟩

/-- §3.4: Complete Device Suspend & Resume lifecycle roundtrip:
    `DRIVER_OK` → write `SUSPEND` (`STATUS_SUSPENDING`) → `deviceCompleteSuspend true` (`STATUS_SUSPENDED`)
    → write `DRIVER_OK` (`STATUS_SUSPENDING`, resuming) → `deviceCompleteResume true` (`STATUS_INIT_DRIVER_OK`). -/
@[oasis_helper] theorem T_lifecycle_suspend_resume_roundtrip
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hDok : st.status = STATUS_INIT_DRIVER_OK)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st (.writeStatus STATUS_SUSPENDING.toNat)
    let o2 := stepLifecycle cfg o1.state (.deviceCompleteSuspend true)
    let o3 := stepLifecycle cfg o2.state (.writeStatus STATUS_SUSPENDING.toNat)
    let o4 := stepLifecycle cfg o3.state (.deviceCompleteResume true)
    o1.state.status = STATUS_SUSPENDING ∧
    o1.state.suspendTransition = .suspending ∧
    o2.state.status = STATUS_SUSPENDED ∧
    o2.state.suspendTransition = .none ∧
    o3.state.status = STATUS_SUSPENDING ∧
    o3.state.suspendTransition = .resuming ∧
    o4.state.status = STATUS_INIT_DRIVER_OK ∧
    o4.state.suspendTransition = .none := by
  have hVal1 : ∀ b, validateStatusWrite STATUS_INIT_DRIVER_OK STATUS_SUSPENDING.toNat b true =
      .suspendRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  have hVal2 : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hDok, hLocked, hFeat, hVal1, hVal2]

/-- §3.4: Writing `SUSPEND` from `DRIVER_OK` with `VIRTIO_F_SUSPEND` negotiated enters `STATUS_SUSPENDING`. -/
theorem lifecycle_suspend_request_accepted
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hDok : st.status = STATUS_INIT_DRIVER_OK)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    (stepLifecycle cfg st (.writeStatus STATUS_SUSPENDING.toNat)).state.status = STATUS_SUSPENDING :=
  (T_lifecycle_suspend_resume_roundtrip cfg st hDok hLocked hFeat).1

/-- §3.4.2: A successful suspend presents `SUSPEND = 1` and `DRIVER_OK = 0` (`STATUS_SUSPENDED`). -/
theorem lifecycle_suspend_completes_to_suspended
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hDok : st.status = STATUS_INIT_DRIVER_OK)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st (.writeStatus STATUS_SUSPENDING.toNat)
    let o2 := stepLifecycle cfg o1.state (.deviceCompleteSuspend true)
    o2.state.status = STATUS_SUSPENDED :=
  (T_lifecycle_suspend_resume_roundtrip cfg st hDok hLocked hFeat).2.2.1

/-- §3.4: Writing `DRIVER_OK` from `STATUS_SUSPENDED` with `VIRTIO_F_SUSPEND` negotiated enters `STATUS_SUSPENDING`. -/
theorem lifecycle_resume_request_accepted
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hSusp : st.status = STATUS_SUSPENDED)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    (stepLifecycle cfg st (.writeStatus STATUS_SUSPENDING.toNat)).state.status = STATUS_SUSPENDING := by
  have hVal : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hSusp, hLocked, hFeat, hVal]

/-- §3.4.2: A successful resume clears `SUSPEND` and presents `DRIVER_OK = 1` (`STATUS_INIT_DRIVER_OK`). -/
theorem lifecycle_resume_completes_to_driver_ok
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hSusp : st.status = STATUS_SUSPENDED)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st (.writeStatus STATUS_SUSPENDING.toNat)
    let o2 := stepLifecycle cfg o1.state (.deviceCompleteResume true)
    o2.state.status = STATUS_INIT_DRIVER_OK := by
  have hVal : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hSusp, hLocked, hFeat, hVal]

/-- §3.4.2: Failing to suspend or failing to resume MUST set `DEVICE_NEEDS_RESET`
    and signal a configuration-change notification. -/
@[oasis_helper] theorem T_lifecycle_suspend_resume_failure_sets_needs_reset
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hStatus : st.status = STATUS_SUSPENDING) :
    (st.suspendTransition = .suspending →
      let o := stepLifecycle cfg st (.deviceCompleteSuspend false)
      statusHasBit o.state.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      o.state.configChangePending = true ∧
      o.state.suspendTransition = .none) ∧
    (st.suspendTransition = .resuming →
      let o := stepLifecycle cfg st (.deviceCompleteResume false)
      statusHasBit o.state.status VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      o.state.configChangePending = true ∧
      o.state.suspendTransition = .none) := by
  constructor
  · intro hT
    simp [stepLifecycle, LifecycleOutcome.state, hStatus, hT]
    decide
  · intro hT
    simp [stepLifecycle, LifecycleOutcome.state, hStatus, hT]
    decide

/-- §3.4.2: Failing to suspend MUST set `DEVICE_NEEDS_RESET`. -/
theorem lifecycle_suspend_failure_sets_needs_reset
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending) :
    statusHasBit (stepLifecycle cfg st (.deviceCompleteSuspend false)).state.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true :=
  ((T_lifecycle_suspend_resume_failure_sets_needs_reset cfg st hStatus).1 hTrans).1

/-- §3.4.2: Failing to resume MUST set `DEVICE_NEEDS_RESET`. -/
theorem lifecycle_resume_failure_sets_needs_reset
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .resuming) :
    statusHasBit (stepLifecycle cfg st (.deviceCompleteResume false)).state.status
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true :=
  ((T_lifecycle_suspend_resume_failure_sets_needs_reset cfg st hStatus).2 hTrans).1

/-- §2.1.2 / §3.4.2: Setting `DEVICE_NEEDS_RESET` upon suspend failure under `DRIVER_OK`
    MUST trigger a configuration change notification. -/
theorem lifecycle_suspend_failure_notifies_config_change
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending) :
    (stepLifecycle cfg st (.deviceCompleteSuspend false)).state.configChangePending = true :=
  ((T_lifecycle_suspend_resume_failure_sets_needs_reset cfg st hStatus).1 hTrans).2.1

/-- §2.1.2 / §3.4.2: Setting `DEVICE_NEEDS_RESET` upon resume failure under `DRIVER_OK`
    MUST trigger a configuration change notification. -/
theorem lifecycle_resume_failure_notifies_config_change
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .resuming) :
    (stepLifecycle cfg st (.deviceCompleteResume false)).state.configChangePending = true :=
  ((T_lifecycle_suspend_resume_failure_sets_needs_reset cfg st hStatus).2 hTrans).2.1

/-- §3.4.2 (`AMB-22`): A configuration change occurring while suspended (`STATUS_SUSPENDED`)
    MUST NOT raise `configChangePending` immediately; instead it is latched in
    `deferredConfigChange` and delivered upon successful resume. -/
@[oasis_helper] theorem T_lifecycle_suspend_defers_config_change_until_resume
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hSusp : st.status = STATUS_SUSPENDED)
    (hClean : st.configChangePending = false)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st .deviceConfigChange
    let o2 := stepLifecycle cfg o1.state (.writeStatus STATUS_SUSPENDING.toNat)
    let o3 := stepLifecycle cfg o2.state (.deviceCompleteResume true)
    o1.state.configChangePending = false ∧
    o1.state.deferredConfigChange = true ∧
    o3.state.status = STATUS_INIT_DRIVER_OK ∧
    o3.state.configChangePending = true ∧
    o3.state.deferredConfigChange = false := by
  have hNotLive : isDeviceLive STATUS_SUSPENDED = false := by decide
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hSusp, hClean, hLocked, hFeat, hNotLive, hDef, hValRes]

/-- §3.4.2: A configuration change while suspended MUST NOT send a configuration change notification immediately. -/
theorem lifecycle_suspended_suppresses_config_change_notification
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hSusp : st.status = STATUS_SUSPENDED) :
    (stepLifecycle cfg st .deviceConfigChange).state.configChangePending = st.configChangePending := by
  have hNotLive : isDeviceLive STATUS_SUSPENDED = false := by decide
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hSusp, hNotLive, hDef]

/-- §3.4.2: A configuration change occurring while suspended MUST trigger a configuration change notification on resume. -/
theorem lifecycle_suspended_config_change_notifies_on_resume
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hSusp : st.status = STATUS_SUSPENDED)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st .deviceConfigChange
    let o2 := stepLifecycle cfg o1.state (.writeStatus STATUS_SUSPENDING.toNat)
    let o3 := stepLifecycle cfg o2.state (.deviceCompleteResume true)
    o3.state.configChangePending = true := by
  have hNotLive : isDeviceLive STATUS_SUSPENDED = false := by decide
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hSusp, hLocked, hFeat, hNotLive, hDef, hValRes]

/-- §3.4.2: A configuration change occurring during the `.suspending` drain window
    (`STATUS_SUSPENDING`, `suspendTransition = .suspending`) is NOT silently dropped; it is
    latched in `deferredConfigChange`, survives `deviceCompleteSuspend true`, and is delivered
    upon `deviceCompleteResume true`. -/
@[oasis_helper] theorem T_lifecycle_suspending_defers_config_change_until_resume
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending)
    (hClean : st.configChangePending = false)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st .deviceConfigChange
    let o2 := stepLifecycle cfg o1.state (.deviceCompleteSuspend true)
    let o3 := stepLifecycle cfg o2.state (.writeStatus STATUS_SUSPENDING.toNat)
    let o4 := stepLifecycle cfg o3.state (.deviceCompleteResume true)
    o1.state.configChangePending = false ∧
    o1.state.deferredConfigChange = true ∧
    o2.state.status = STATUS_SUSPENDED ∧
    o2.state.deferredConfigChange = true ∧
    o4.state.status = STATUS_INIT_DRIVER_OK ∧
    o4.state.configChangePending = true ∧
    o4.state.deferredConfigChange = false := by
  have hNotLive : isDeviceLive STATUS_SUSPENDING = false := by decide
  have hDef : isDeviceConfigChangeDeferred STATUS_SUSPENDING .suspending = true := by decide
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hStatus, hTrans, hClean, hLocked, hFeat,
    hNotLive, hDef, hValRes]

/-- §3.4.1 / §3.4.2: Whenever `SUSPEND` is set (`STATUS_SUSPENDING` or `STATUS_SUSPENDED`),
    the device is NOT live (`isDeviceLive = false`) and driver Configuration Space writes
    and feature writes are blocked (`canWriteConfigSpace = false`, `canWriteDriverFeatures = false`). -/
@[model_check "lifecycle.suspend.driver_quiescence", oasis_helper]
theorem T_lifecycle_suspend_blocks_live_and_config_writes
    {s : BitVec 8} (hSusp : statusHasBit s VIRTIO_STATUS_SUSPEND = true) :
    isDeviceLive s = false ∧
    canWriteConfigSpace s = false ∧
    canWriteDriverFeatures s = false := by
  simp [isDeviceLive, canWriteConfigSpace, canWriteDriverFeatures, hSusp]

/-- §3.4.1 / §3.4.2: Once `SUSPEND` is set, the device is not live. -/
theorem lifecycle_suspend_not_live
    {s : BitVec 8} (hSusp : statusHasBit s VIRTIO_STATUS_SUSPEND = true) :
    isDeviceLive s = false :=
  (T_lifecycle_suspend_blocks_live_and_config_writes hSusp).1

/-- §3.4.1: Once `SUSPEND` is set, driver writes to device-specific configuration space are blocked. -/
theorem lifecycle_suspend_blocks_config_writes
    {s : BitVec 8} (hSusp : statusHasBit s VIRTIO_STATUS_SUSPEND = true) :
    canWriteConfigSpace s = false :=
  (T_lifecycle_suspend_blocks_live_and_config_writes hSusp).2.1

/-- §3.4.1: Once `SUSPEND` is set, driver feature writes are blocked. -/
theorem lifecycle_suspend_blocks_feature_writes
    {s : BitVec 8} (hSusp : statusHasBit s VIRTIO_STATUS_SUSPEND = true) :
    canWriteDriverFeatures s = false :=
  (T_lifecycle_suspend_blocks_live_and_config_writes hSusp).2.2

/-- §2.1 / §3.4: `isDeviceLive` is always `false` whenever `FAILED` or `DEVICE_NEEDS_RESET` is set. -/
@[model_check "lifecycle.status.failed_and_needs_reset_gates", oasis_helper]
theorem T_isDeviceLive_false_of_failed_or_needs_reset {s : BitVec 8}
    (h : statusHasBit s VIRTIO_STATUS_FAILED = true ∨
      statusHasBit s VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
    isDeviceLive s = false := by
  rcases h with hF | hNR
  · simp [isDeviceLive, hF]
  · simp [isDeviceLive, hNR]

/-- §2.1.1: Once `FAILED` is set, the device is not live. -/
theorem lifecycle_failed_not_live {s : BitVec 8}
    (hFailed : statusHasBit s VIRTIO_STATUS_FAILED = true) :
    isDeviceLive s = false :=
  T_isDeviceLive_false_of_failed_or_needs_reset (Or.inl hFailed)

/-- §3.1.1 / §2.1.1: Once `DEVICE_NEEDS_RESET` is set, the device is not live (note: §2.1.1 states
    `SHOULD NOT rely on completion`; §3.1.1 forbids continuing initialization after an irrecoverable error). -/
theorem lifecycle_needs_reset_not_live {s : BitVec 8}
    (hNr : statusHasBit s VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
    isDeviceLive s = false :=
  T_isDeviceLive_false_of_failed_or_needs_reset (Or.inr hNr)

/-- §3.4: `classifyStatus` maps `STATUS_SUSPENDING` to `.suspending` and `STATUS_SUSPENDED` to `.suspended`. -/
@[model_check "lifecycle.suspend.driver_preconditions_and_handshake", oasis_helper]
theorem T_classifyStatus_suspend :
    classifyStatus STATUS_SUSPENDING = .suspending ∧
    classifyStatus STATUS_SUSPENDED = .suspended := by
  decide

/-- §3.4.2 (`dev-device-suspend#967db59e`): `stepLifecycle` rejects any `SUSPEND` status write
    when `VIRTIO_F_SUSPEND` is not negotiated or before `DRIVER_OK` is set. -/
@[model_check "lifecycle.suspend.device_preinit_and_unnegotiated_ignore", oasis_helper]
theorem T_stepLifecycle_suspend_rejected_unnegotiated_or_preinit
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hCase : (st.status = STATUS_INIT_DRIVER_OK ∧ hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = false) ∨
      (st.status = 0#8 ∨ st.status = STATUS_INIT_ACK ∨ st.status = STATUS_INIT_DRIVER ∨
        st.status = STATUS_INIT_FEATURES_OK)) :
    ∃ err, stepLifecycle cfg st (.writeStatus (st.status ||| VIRTIO_STATUS_SUSPEND).toNat) = .rejected err st := by
  unfold stepLifecycle
  dsimp only
  rcases hCase with ⟨hDok, hNoF⟩ | hPre
  · have hVal : ∀ b, validateStatusWrite STATUS_INIT_DRIVER_OK
        STATUS_SUSPENDING.toNat b false =
        .rejected (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING) := fun b => by
      cases b <;> decide
    have hOr : (STATUS_INIT_DRIVER_OK.toNat ||| VIRTIO_STATUS_SUSPEND.toNat) = STATUS_SUSPENDING.toNat := by decide
    simp only [hDok, hNoF, Bool.and_false, BitVec.toNat_or, hOr, hVal]
    exact ⟨_, rfl⟩
  · obtain ⟨err, hErr⟩ := T_lifecycle_suspend_ignored_before_driver_ok
      (deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
        driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures
          cfg.featureDeps cfg.sriovCap)
      (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) hPre
    rw [hErr]
    exact ⟨.statusError err, rfl⟩

/-- §3.4.2: Writing `SUSPEND` before `DRIVER_OK` is rejected without mutating state. -/
theorem stepLifecycle_suspend_rejected_before_driver_ok
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hPre : st.status = 0#8 ∨ st.status = STATUS_INIT_ACK ∨ st.status = STATUS_INIT_DRIVER ∨
      st.status = STATUS_INIT_FEATURES_OK) :
    ∃ err, stepLifecycle cfg st (.writeStatus (st.status ||| VIRTIO_STATUS_SUSPEND).toNat) = .rejected err st :=
  T_stepLifecycle_suspend_rejected_unnegotiated_or_preinit cfg st (Or.inr hPre)

/-- §6: `VIRTIO_F_SUSPEND` (bit 43) is a transport-common modern feature allowed on BOTH
    PCI and MMIO transports alongside `VIRTIO_F_VERSION_1`. -/
@[oasis_helper] theorem T_suspend_feature_allowed_on_pci_and_mmio :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND
    deviceOfferedFeaturesValid .pci feats [] false = true ∧
    driverAcceptedFeaturesValid .pci feats feats [] false = true ∧
    deviceOfferedFeaturesValid .mmio feats [] false = true ∧
    driverAcceptedFeaturesValid .mmio feats feats [] false = true := by
  decide

/-! ## 3. Device Configuration Space & Generation Counter Proofs (§2.5) -/

variable {kind : TransportKind}

/-- Exact `exec ↔ decl` equivalence for `ConfigSpaceState.accessValid` (§4.1.3.1, §4.2.2.2). -/
@[oasis_helper] theorem configAccessValid_iff (cs : ConfigSpaceState kind) (offset width : Nat) :
    cs.accessValid offset width = true ↔ cs.AccessValidProp offset width := by
  unfold ConfigSpaceState.accessValid
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hw, hal⟩, hbd⟩
    refine ⟨?_, hal, hbd⟩
    rcases hw with (h1 | h2) | h4
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr h4)
  · rintro ⟨hw, hal, hbd⟩
    refine ⟨⟨?_, hal⟩, hbd⟩
    rcases hw with h1 | h2 | h4
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr h4

/-- §4.1.3.1 / §4.2.2.2: `ConfigSpaceState.readLE?` succeeds iff `AccessValidProp` holds. -/
@[model_check "config.access.width_alignment_and_bounds", oasis_helper]
theorem configReadLE?_isSome_iff_accessValid (cs : ConfigSpaceState kind) (offset width : Nat) :
    (cs.readLE? offset width).isSome = true ↔ cs.AccessValidProp offset width := by
  rw [← configAccessValid_iff]
  unfold ConfigSpaceState.readLE?
  cases hv : cs.accessValid offset width with
  | false => simp
  | true =>
    have hp := (configAccessValid_iff cs offset width).mp hv
    rcases hp with ⟨hw, _, hbd⟩
    rcases hw with rfl | rfl | rfl
    · simp [List.getElem?_eq_getElem (by omega : offset < cs.deviceConfig.length)]
    · simp [List.getElem?_eq_getElem (by omega : offset < cs.deviceConfig.length),
        List.getElem?_eq_getElem (by omega : offset + 1 < cs.deviceConfig.length)]
    · simp [List.getElem?_eq_getElem (by omega : offset < cs.deviceConfig.length),
        List.getElem?_eq_getElem (by omega : offset + 1 < cs.deviceConfig.length),
        List.getElem?_eq_getElem (by omega : offset + 2 < cs.deviceConfig.length),
        List.getElem?_eq_getElem (by omega : offset + 3 < cs.deviceConfig.length)]

/-- §4.1.3.1 / §4.2.2.2: `ConfigSpaceState.writeLE?` succeeds iff `AccessValidProp` holds. -/
@[model_check "config.access.width_alignment_and_bounds", oasis_helper]
theorem configWriteLE?_isSome_iff_accessValid (cs : ConfigSpaceState kind) (offset width val : Nat) :
    (cs.writeLE? offset width val).isSome = true ↔ cs.AccessValidProp offset width := by
  rw [← configAccessValid_iff]
  unfold ConfigSpaceState.writeLE?
  cases hv : cs.accessValid offset width with
  | false => simp
  | true =>
    have hp := (configAccessValid_iff cs offset width).mp hv
    rcases hp with ⟨hw, _, _⟩
    rcases hw with rfl | rfl | rfl <;> simp

/-- §4.1.3.1 / §4.2.2.2: Any accepted configuration-space read uses width 1, 2, or 4 bytes. -/
theorem config_read_valid_width (cs : ConfigSpaceState kind) (offset width : Nat)
    (hOk : (cs.readLE? offset width).isSome = true) :
    width = 1 ∨ width = 2 ∨ width = 4 :=
  ((configReadLE?_isSome_iff_accessValid cs offset width).mp hOk).width_ok

/-- §4.1.3.1 / §4.2.2.2: Any accepted configuration-space read is naturally aligned. -/
theorem config_read_naturally_aligned (cs : ConfigSpaceState kind) (offset width : Nat)
    (hOk : (cs.readLE? offset width).isSome = true) :
    offset % width = 0 :=
  ((configReadLE?_isSome_iff_accessValid cs offset width).mp hOk).aligned

/-- §4.2.2.2: Any accepted configuration-space read falls within `deviceConfig.length`. -/
theorem config_read_in_bounds (cs : ConfigSpaceState kind) (offset width : Nat)
    (hOk : (cs.readLE? offset width).isSome = true) :
    offset + width ≤ cs.deviceConfig.length :=
  ((configReadLE?_isSome_iff_accessValid cs offset width).mp hOk).in_bounds

/-- §4.1.3.1 / §4.2.2.2: Any accepted configuration-space write uses width 1, 2, or 4 bytes. -/
theorem config_write_valid_width (cs : ConfigSpaceState kind) (offset width val : Nat)
    (hOk : (cs.writeLE? offset width val).isSome = true) :
    width = 1 ∨ width = 2 ∨ width = 4 :=
  ((configWriteLE?_isSome_iff_accessValid cs offset width val).mp hOk).width_ok

/-- §4.1.3.1 / §4.2.2.2: Any accepted configuration-space write is naturally aligned. -/
theorem config_write_naturally_aligned (cs : ConfigSpaceState kind) (offset width val : Nat)
    (hOk : (cs.writeLE? offset width val).isSome = true) :
    offset % width = 0 :=
  ((configWriteLE?_isSome_iff_accessValid cs offset width val).mp hOk).aligned

/-- §4.2.2.2: Any accepted configuration-space write falls within `deviceConfig.length`. -/
theorem config_write_in_bounds (cs : ConfigSpaceState kind) (offset width val : Nat)
    (hOk : (cs.writeLE? offset width val).isSome = true) :
    offset + width ≤ cs.deviceConfig.length :=
  ((configWriteLE?_isSome_iff_accessValid cs offset width val).mp hOk).in_bounds

/-- Independent consequence theorem on `ConfigSpaceState.AccessValidProp` rejecting unaligned,
    wrong-width, and out-of-bounds accesses (§4.1.3.1, §4.2.2.2). -/
@[oasis_helper] theorem configAccessValid_rejects_misaligned_and_bad_width :
    let cs8 : ConfigSpaceState .pci := ConfigSpaceState.init 8
    (¬ cs8.AccessValidProp 2 4) ∧
    (¬ cs8.AccessValidProp 1 2) ∧
    (¬ cs8.AccessValidProp 0 3) ∧
    (¬ cs8.AccessValidProp 0 8) ∧
    (¬ cs8.AccessValidProp 8 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have := h.aligned; omega
  · intro h; have := h.aligned; omega
  · intro h; rcases h.width_ok with h1 | h2 | h4 <;> omega
  · intro h; rcases h.width_ok with h1 | h2 | h4 <;> omega
  · intro h; have := h.in_bounds; simp [ConfigSpaceState.init] at this

/-- Exact `exec ↔ decl` equivalence for `configSnapshotConsistentCheck` (§2.5.1, §4.2.2). -/
@[oasis_helper] theorem configSnapshotConsistentCheck_iff (genBefore genAfter : Nat) :
    configSnapshotConsistentCheck genBefore genAfter = true ↔
      ConfigSnapshotConsistent genBefore genAfter := by
  unfold configSnapshotConsistentCheck ConfigSnapshotConsistent
  simp [beq_iff_eq]

/-- No bound on device writes is needed between consecutive data reads. A changed byte
    forces a different generation even when the increment itself wraps. -/
@[model_check "config.generation.device_bump_on_change", oasis_helper]
theorem T_config_generation_unchanged_implies_no_update
    {cs0 cs1 : ConfigSpaceState kind} {updates : List (Nat × List UInt8)}
    (hRun : updates.foldl (fun cur u => (cur.deviceUpdate? u.1 u.2).getD cur) cs0 = cs1)
    (hGen : cs1.afterRead.configGeneration = cs0.configGeneration) :
    cs1.deviceConfig = cs0.deviceConfig := by
  have h : cs1.configGeneration = cs0.configGeneration ∧
      (cs1.dirty = false → cs0.dirty = false ∧ cs1.deviceConfig = cs0.deviceConfig) := by
    clear hGen
    induction updates generalizing cs0 with
    | nil => cases hRun; exact ⟨rfl, fun hd => ⟨hd, rfl⟩⟩
    | cons u rest ih =>
      rw [List.foldl_cons] at hRun
      cases hStep : cs0.deviceUpdate? u.1 u.2 with
      | none => rw [hStep] at hRun; exact ih hRun
      | some next =>
        rw [hStep] at hRun
        have ⟨hg, hclean⟩ := ih (cs0 := next) hRun
        unfold ConfigSpaceState.deviceUpdate? at hStep
        split at hStep
        · cases hStep
          exact ⟨hg, fun hd => by cases (hclean hd).1⟩
        · cases hStep
  cases hd : cs1.dirty with
  | false => exact (h.2 hd).2
  | true =>
    simp only [ConfigSpaceState.afterRead, hd, ↓reduceIte, h.1] at hGen
    have heq := congrArg BitVec.toNat hGen
    rw [BitVec.toNat_add] at heq
    cases kind <;> simp [TransportKind.generationWidth] at heq <;> omega

/-- §4.1.4.3.1 / §4.2.2.1: A driver reading configuration space after any change observes
    a changed generation counter. -/
theorem config_generation_changes_after_reading_changed_config
    {cs0 cs1 : ConfigSpaceState kind} {updates : List (Nat × List UInt8)}
    (hRun : updates.foldl (fun cur u => (cur.deviceUpdate? u.1 u.2).getD cur) cs0 = cs1)
    (hChanged : cs1.deviceConfig ≠ cs0.deviceConfig) :
    cs1.afterRead.exposedGeneration ≠ cs0.exposedGeneration := by
  intro hEq
  apply hChanged
  apply T_config_generation_unchanged_implies_no_update hRun
  exact BitVec.eq_of_toNat_eq hEq

private theorem readConfigSeqAt_const_step_irrel
    (snap : ConfigSpaceState kind) :
    ∀ (reqs : List (Nat × Nat)) (t1 t2 : StepIdx),
      readConfigSeqAt (fun _ => snap) t1 reqs = readConfigSeqAt (fun _ => snap) t2 reqs
  | [], _t1, _t2 => rfl
  | (off, w) :: rest, t1, t2 => by
    unfold readConfigSeqAt
    cases snap.readLE? off w with
    | none => rfl
    | some v =>
      dsimp only
      rw [readConfigSeqAt_const_step_irrel snap rest (t1 + 1) (t2 + 1)]

private theorem readConfigSeqAt_eq_of_const_bytes
    (trace : StepIdx → ConfigSpaceState kind)
    (snap : ConfigSpaceState kind) :
    ∀ (reqs : List (Nat × Nat)) (t : StepIdx),
      (∀ i, i < reqs.length → (trace (t + i)).deviceConfig = snap.deviceConfig) →
      readConfigSeqAt trace t reqs = readConfigSeqAt (fun _ => snap) 0 reqs
  | [], _t, _h => rfl
  | (off, w) :: rest, t, h => by
    unfold readConfigSeqAt
    have h0 : (trace t).deviceConfig = snap.deviceConfig := by
      have := h 0 (by simp)
      simpa using this
    have hread : (trace t).readLE? off w = snap.readLE? off w := by
      unfold ConfigSpaceState.readLE? ConfigSpaceState.accessValid
      rw [h0]
    have hih : readConfigSeqAt trace (t + 1) rest = readConfigSeqAt (fun _ => snap) 0 rest := by
      apply readConfigSeqAt_eq_of_const_bytes trace snap rest (t + 1)
      intro i hi
      have hstep := h (i + 1) (Nat.succ_lt_succ hi)
      have heq_idx : t + 1 + i = t + (i + 1) := by
        rw [Nat.add_assoc, Nat.add_comm 1 i]
      rw [heq_idx]
      exact hstep
    rw [hread, hih, readConfigSeqAt_const_step_irrel snap rest 1 0]

/-- **Headline `config_generation` Snapshot Soundness Theorem (§2.5.1, §4.1.4.3.1, §4.2.2)**:
    For any `MonotonicConfigTrace trace ticks`, if `readConfigSnapshotLoop` returns
    `some (vals, tStart, tEnd)` and fewer than `256` (PCI `u8`) / `2^32` (MMIO `u32`) dirty reads
    occurred between `tStart` and `tEnd`, then:
    1. `(trace t).deviceConfig = (trace tStart).deviceConfig` at EVERY intermediate read step `t ∈ [tStart, tEnd]`, and
    2. `vals` is identical to reading `reqs` atomically from the single snapshot `trace tStart`. -/
@[oasis_helper] theorem readConfigSnapshotLoop_atomic_snapshot_sound
    (kind : TransportKind)
    (trace : StepIdx → ConfigSpaceState kind)
    (reqs : List (Nat × Nat))
    {ticks : StepIdx → Nat} (hMono : MonotonicConfigTrace trace ticks) :
    ∀ (fuel : Nat) (t0 : StepIdx) (vals : List Nat) (tStart tEnd : StepIdx),
      readConfigSnapshotLoop kind trace reqs fuel t0 = some (vals, tStart, tEnd) →
      ticks tEnd - ticks tStart < 2 ^ kind.generationWidth →
      tEnd = tStart + 1 + reqs.length ∧
      (∀ t, tStart ≤ t ∧ t ≤ tEnd → (trace t).deviceConfig = (trace tStart).deviceConfig) ∧
      readConfigSeqAt (fun _ => trace tStart) 0 reqs = some vals := by
  intro fuel
  induction fuel with
  | zero =>
    intro t0 vals tStart tEnd hloop
    simp [readConfigSnapshotLoop] at hloop
  | succ fuel' ih =>
    intro t0 vals tStart tEnd hloop hnoWrap
    unfold readConfigSnapshotLoop at hloop
    cases hseq : readConfigSeqAt trace (t0 + 1) reqs with
    | none => simp [hseq] at hloop
    | some vTry =>
      simp only [hseq] at hloop
      cases hcons : configSnapshotConsistentCheck
          (trace t0).exposedGeneration (trace (t0 + 1 + reqs.length)).exposedGeneration with
      | false =>
        simp only [hcons, Bool.false_eq_true, ↓reduceIte] at hloop
        exact ih (t0 + 1 + reqs.length + 1) vals tStart tEnd hloop hnoWrap
      | true =>
        simp only [hcons, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hloop
        rcases hloop with ⟨hvals, htStart, htEnd⟩
        subst hvals htStart htEnd
        rw [configSnapshotConsistentCheck_iff] at hcons
        unfold ConfigSnapshotConsistent ConfigSpaceState.exposedGeneration at hcons
        rw [hMono.register, hMono.register, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hcons
        have hle := hMono.gen_mono t0 (t0 + 1 + reqs.length) (by rw [Nat.add_assoc]; exact Nat.le_add_right t0 _)
        have hgen_eq : ticks (t0 + 1 + reqs.length) = ticks t0 := by
          cases kind <;> simp only [TransportKind.generationWidth] at hcons hnoWrap <;> omega
        have hbytes_const : ∀ t, t0 ≤ t ∧ t ≤ t0 + 1 + reqs.length →
            (trace t).deviceConfig = (trace t0).deviceConfig := by
          intro t ⟨hlo, hhi⟩
          exact Classical.byContradiction fun hdiff => by
            have hlt1 := hMono.change_increments_gen t0 t hlo (Ne.symm hdiff)
            have hle2 := hMono.gen_mono t (t0 + 1 + reqs.length) hhi
            omega
        refine ⟨rfl, hbytes_const, ?_⟩
        rw [← hseq]
        symm
        apply readConfigSeqAt_eq_of_const_bytes trace (trace t0) reqs (t0 + 1)
        intro i hi
        exact hbytes_const (t0 + 1 + i)
          ⟨by rw [Nat.add_assoc]; exact Nat.le_add_right t0 _,
           Nat.add_le_add_left (Nat.le_of_lt hi) (t0 + 1)⟩

/-- **Retry-on-Torn-Read Theorem (§2.5.1)**:
    When a concurrent device config mutation occurs mid-read between the `lo` (`t = 1`) and `hi`
    (`t = 2`) 32-bit halves of a 64-bit config field (mutating `2 + 1 * 2^32` to `4 + 3 * 2^32`
    and advancing `configGeneration` from `0` to `1`, then stabilizing),
    1. Single-pass `fuel = 1` REJECTS the torn hybrid read (`2 + 3 * 2^32`), returning `none`.
    2. Two-pass `fuel = 2` retries and returns the exact post-mutation atomic 64-bit value
       `4 + 3 * 2^32`. -/
@[model_check "config.generation.bracket_and_retry", oasis_helper]
theorem readConfigU64Snapshot_rejects_torn_pass_and_recovers_on_retry (kind : TransportKind) :
    let snapOld : ConfigSpaceState kind := { deviceConfig := encodeLE64 (BitVec.ofNat 64 (2 + 1 * U32_MOD)), configGeneration := 0 }
    let snapNew : ConfigSpaceState kind := { deviceConfig := encodeLE64 (BitVec.ofNat 64 (4 + 3 * U32_MOD)), configGeneration := 1 }
    let trace : StepIdx → ConfigSpaceState kind := fun t => if t ≤ 1 then snapOld else snapNew
    readConfigU64Snapshot kind trace 0 1 0 = none ∧
    readConfigU64Snapshot kind trace 0 2 0 = some (4 + 3 * U32_MOD, 4, 7) := by
  cases kind <;> decide

/-- 256 dirty reads wrap PCI, but not MMIO (§4.1.4.3.1, §4.2.2). -/
@[model_check "config.generation.device_bump_on_change", oasis_helper]
theorem pci_generation_wraps_at_256_while_mmio_distinguishes
    (pci : ConfigSpaceState .pci) (mmio : ConfigSpaceState .mmio) :
    ({ pci with configGeneration := pci.configGeneration + 256 }).exposedGeneration = pci.exposedGeneration ∧
    ({ mmio with configGeneration := mmio.configGeneration + 256 }).exposedGeneration ≠ mmio.exposedGeneration := by
  unfold ConfigSpaceState.exposedGeneration
  dsimp only
  rw [BitVec.toNat_add, BitVec.toNat_add]
  simp [TransportKind.generationWidth]
  omega

/-! ### 3a. Config Reader Machine-Level Conformance (§2.5.1) -/

namespace ConfigReader

private theorem runReader_readConfigSeqProg_spec
    (trace : StepIdx → ConfigSpaceState kind)
    (tStart t : StepIdx) (reqs : List (Nat × Nat)) (acc : List Nat)
    (k : Option (List Nat) → ConfigReaderProg) :
    (∀ goodPrefix badOff badW restReqs,
      reqs = goodPrefix ++ (badOff, badW) :: restReqs →
      (trace (t + goodPrefix.length)).readLE? badOff badW = none →
      (∀ i, i < goodPrefix.length →
        ∀ p, goodPrefix[i]? = some p → ((trace (t + i)).readLE? p.1 p.2).isSome = true) →
      ∃ dataOps vs,
        dataOpsMatchAt t goodPrefix dataOps vs ∧
        runReader trace tStart t (readConfigSeqProg reqs acc k) =
          (dataOps ++ (runReader trace tStart (t + goodPrefix.length + 1) (k none)).1,
           (runReader trace tStart (t + goodPrefix.length + 1) (k none)).2)) ∧
    (∀ vals,
      readConfigSeqAt trace t reqs = some vals →
      ∃ dataOps,
        dataOpsMatchAt t reqs dataOps vals ∧
        runReader trace tStart t (readConfigSeqProg reqs acc k) =
          (dataOps ++ (runReader trace tStart (t + reqs.length) (k (some (acc.reverse ++ vals)))).1,
           (runReader trace tStart (t + reqs.length) (k (some (acc.reverse ++ vals)))).2)) := by
  induction reqs generalizing t acc with
  | nil =>
    constructor
    · intro gp bo bw rr hSplit
      cases gp <;> simp at hSplit
    · intro vals hSeq
      simp [readConfigSeqAt] at hSeq
      subst hSeq
      refine ⟨[], trivial, ?_⟩
      simp [readConfigSeqProg]
  | cons rw rest ih =>
    rcases rw with ⟨off, w⟩
    constructor
    · intro gp bo bw rr hSplit hNone hGood
      cases gp with
      | nil =>
        simp only [List.nil_append, List.cons.injEq, Prod.mk.injEq] at hSplit
        rcases hSplit with ⟨⟨rfl, rfl⟩, rfl⟩
        have hN : (trace t).readLE? off w = none := by simpa using hNone
        refine ⟨[], [], trivial, ?_⟩
        simp [readConfigSeqProg, runReader, hN]
      | cons hd tl =>
        simp only [List.cons_append, List.cons.injEq] at hSplit
        rcases hSplit with ⟨rfl, hRestEq⟩
        have hSome := hGood 0 (by simp) (off, w) (by simp)
        cases hv : (trace t).readLE? off w with
        | none => simp [hv] at hSome
        | some v =>
          have ⟨dataOps, vs, hMatch, hRun⟩ := (ih (t + 1) (v :: acc)).1 tl bo bw rr hRestEq
            (by
              rw [show t + 1 + tl.length = t + ((off, w) :: tl).length by
                simp only [List.length_cons]; dsimp only [StepIdx] at *; omega]
              exact hNone)
            (fun i hi p hp => by
              rw [show t + 1 + i = t + (i + 1) by dsimp only [StepIdx] at *; omega]
              exact hGood (i + 1) (Nat.succ_lt_succ hi) p (by simpa using hp))
          refine ⟨.readData t off w v :: dataOps, v :: vs, ⟨rfl, rfl, rfl, rfl, hMatch⟩, ?_⟩
          simp only [readConfigSeqProg, runReader, hv, hRun, List.cons_append, List.length_cons]
          have hIdx : t + 1 + tl.length + 1 = t + (tl.length + 1) + 1 := by
            dsimp only [StepIdx] at *; omega
          rw [hIdx]
    · intro vals hSeq
      unfold readConfigSeqAt at hSeq
      cases hv : (trace t).readLE? off w with
      | none => simp [hv] at hSeq
      | some v =>
        simp only [hv] at hSeq
        cases hr : readConfigSeqAt trace (t + 1) rest with
        | none => simp [hr] at hSeq
        | some vs =>
          simp only [hr, Option.some.injEq] at hSeq
          subst hSeq
          have ⟨dataOps, hMatch, hRun⟩ := (ih (t + 1) (v :: acc)).2 vs hr
          refine ⟨.readData t off w v :: dataOps, ⟨rfl, rfl, rfl, rfl, hMatch⟩, ?_⟩
          simp only [readConfigSeqProg, runReader, hv, hRun, List.cons_append, List.length_cons,
            List.reverse_cons, List.append_assoc, List.nil_append]
          have hIdx : t + 1 + rest.length = t + (rest.length + 1) := by
            dsimp only [StepIdx] at *; omega
          rw [hIdx]

private theorem runReader_readConfigSeqProg_none_split
    (trace : StepIdx → ConfigSpaceState kind)
    (tStart t : StepIdx) (reqs : List (Nat × Nat)) (acc : List Nat)
    (k : Option (List Nat) → ConfigReaderProg)
    (hNone : readConfigSeqAt trace t reqs = none) :
    ∃ goodPrefix badOff badW restReqs dataOps vs,
      reqs = goodPrefix ++ (badOff, badW) :: restReqs ∧
      dataOpsMatchAt t goodPrefix dataOps vs ∧
      (trace (t + goodPrefix.length)).readLE? badOff badW = none ∧
      runReader trace tStart t (readConfigSeqProg reqs acc k) =
        (dataOps ++ (runReader trace tStart (t + goodPrefix.length + 1) (k none)).1,
         (runReader trace tStart (t + goodPrefix.length + 1) (k none)).2) := by
  induction reqs generalizing t acc with
  | nil => simp [readConfigSeqAt] at hNone
  | cons rw rest ih =>
    rcases rw with ⟨off, w⟩
    unfold readConfigSeqAt at hNone
    cases hv : (trace t).readLE? off w with
    | none =>
      refine ⟨[], off, w, rest, [], [], rfl, trivial, by simpa using hv, ?_⟩
      simp [readConfigSeqProg, runReader, hv]
    | some v =>
      simp only [hv] at hNone
      cases hr : readConfigSeqAt trace (t + 1) rest with
      | some vs => simp [hr] at hNone
      | none =>
      have ⟨gp, bo, bw, rr, dOps, vs, hSplit, hMatch, hBad, hRun⟩ :=
        ih (t + 1) (v :: acc) hr
      refine ⟨(off, w) :: gp, bo, bw, rr, .readData t off w v :: dOps, v :: vs,
        by simp [hSplit], ⟨rfl, rfl, rfl, rfl, hMatch⟩, ?_, ?_⟩
      · rw [show t + ((off, w) :: gp).length = t + 1 + gp.length by
          simp only [List.length_cons]; dsimp only [StepIdx] at *; omega]
        exact hBad
      · simp only [readConfigSeqProg, runReader, hv, hRun, List.cons_append, List.length_cons]
        rw [show t + 1 + gp.length + 1 = t + (gp.length + 1) + 1 by
          dsimp only [StepIdx] at *; omega]

private theorem dataOpsIn_dataOpsMatchAt
    (t : StepIdx) (reqs : List (Nat × Nat)) (dataOps : List ConfigReadOp) (vals : List Nat)
    (lo hi : StepIdx) (hLo : lo ≤ t) (hHi : t + reqs.length ≤ hi + 1)
    (h : dataOpsMatchAt t reqs dataOps vals) :
    dataOpsIn dataOps lo hi = expectedDataOps reqs vals := by
  induction reqs generalizing t dataOps vals with
  | nil =>
    cases dataOps <;> cases vals <;> simp [dataOpsMatchAt, dataOpsIn, expectedDataOps] at h ⊢
  | cons rw rest ih =>
    rcases rw with ⟨off, w⟩
    cases dataOps with
    | nil => cases vals <;> simp [dataOpsMatchAt] at h
    | cons op ops =>
      cases vals with
      | nil => simp [dataOpsMatchAt] at h
      | cons v vs =>
        cases op with
        | readGen _ _ => simp [dataOpsMatchAt] at h
        | readData t' off' w' v' =>
          simp only [dataOpsMatchAt] at h
          rcases h with ⟨ht, hof, hw, hv, hrest⟩
          subst ht hof hw hv
          have hIn : (lo ≤ t' && t' ≤ hi) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            simp only [List.length_cons] at hHi
            dsimp only [StepIdx] at *
            exact ⟨hLo, by omega⟩
          simp only [dataOpsIn, List.filterMap_cons, hIn, ↓reduceIte, expectedDataOps,
            List.zip_cons_cons, List.map_cons]
          congr 1
          exact ih (t' + 1) ops vs (Nat.le_trans hLo (Nat.le_succ _))
            (by simp only [List.length_cons] at hHi; dsimp only [StepIdx] at *; omega) hrest

private theorem readConfigSeqAt_length {trace : StepIdx → ConfigSpaceState kind}
    {t : StepIdx} {reqs : List (Nat × Nat)} {vals : List Nat}
    (h : readConfigSeqAt trace t reqs = some vals) :
    vals.length = reqs.length := by
  induction reqs generalizing t vals with
  | nil => simp [readConfigSeqAt] at h; simp [h]
  | cons rw rest ih =>
    rcases rw with ⟨off, w⟩
    unfold readConfigSeqAt at h
    cases hv : (trace t).readLE? off w with
    | none => simp [hv] at h
    | some v =>
      simp only [hv] at h
      cases hr : readConfigSeqAt trace (t + 1) rest with
      | none => simp [hr] at h
      | some vs =>
        simp only [hr, Option.some.injEq] at h
        subst h
        simp [ih hr]

/-- `readConfigSnapshotLoopRun` produces the exact same `result` as `readConfigSnapshotLoop`. -/
@[oasis_helper] theorem readConfigSnapshotLoopRun_result_eq
    (kind : TransportKind)
    (trace : StepIdx → ConfigSpaceState kind)
    (reqs : List (Nat × Nat)) (fuel : Nat) (t0 : StepIdx) :
    (runReader trace t0 t0 (readConfigSnapshotLoopRun reqs fuel)).2 =
    readConfigSnapshotLoop kind trace reqs fuel t0 := by
  induction fuel generalizing t0 with
  | zero => rfl
  | succ fuel' ih =>
    unfold readConfigSnapshotLoopRun readConfigSnapshotLoop
    simp only [runReader]
    cases hs : readConfigSeqAt trace (t0 + 1) reqs with
    | none =>
      suffices hAny : ∀ k : Option (List Nat) → ConfigReaderProg,
          k none = .done none →
          (runReader trace t0 (t0 + 1) (readConfigSeqProg reqs [] k)).2 = none from
        hAny _ rfl
      intro k hk
      obtain ⟨_, _, _, _, _, _, _, _, _, hRun⟩ :=
        runReader_readConfigSeqProg_none_split trace t0 (t0 + 1) reqs [] k hs
      rw [hRun, hk]
      rfl
    | some vals =>
      suffices hAny : ∀ k : Option (List Nat) → ConfigReaderProg,
          (runReader trace t0 (t0 + 1) (readConfigSeqProg reqs [] k)).2 =
          (runReader trace t0 (t0 + 1 + reqs.length) (k (some vals))).2 by
        rw [hAny]
        simp only [runReader, configSnapshotConsistentCheck]
        by_cases hEq : (trace t0).exposedGeneration = (trace (t0 + 1 + reqs.length)).exposedGeneration
        · simp [hEq, runReader, show t0 + 1 + reqs.length + 1 > t0 by
            dsimp only [StepIdx] at *; omega]
        · simp [hEq, runReader]
          exact ih (t0 + 1 + reqs.length + 1)
      intro k
      obtain ⟨_, _, hRun⟩ := (runReader_readConfigSeqProg_spec trace t0 (t0 + 1) reqs [] k).2 vals hs
      simp [hRun]

private theorem readConfigSnapshotLoopRun_spec
    (kind : TransportKind)
    (trace : StepIdx → ConfigSpaceState kind)
    (reqs : List (Nat × Nat)) (fuel : Nat) (t0 : StepIdx) :
    let run := runReader trace t0 t0 (readConfigSnapshotLoopRun reqs fuel)
    BracketAttempts trace reqs t0 run.1 run.2 ∧
    (∀ vals tStart tEnd,
      run.2 = some (vals, tStart, tEnd) →
      t0 ≤ tStart ∧ tStart ≤ tEnd ∧
      vals.length = reqs.length ∧
      List.Sublist (expectedDataOps reqs vals) (dataOpsIn run.1 tStart tEnd)) := by
  induction fuel generalizing t0 with
  | zero =>
    exact ⟨BracketAttempts.empty t0, by simp [readConfigSnapshotLoopRun, runReader]⟩
  | succ fuel' ih =>
    unfold readConfigSnapshotLoopRun
    simp only [runReader]
    cases hs : readConfigSeqAt trace (t0 + 1) reqs with
    | none =>
      suffices hAny : ∀ k : Option (List Nat) → ConfigReaderProg,
          k none = .done none →
          let run := runReader trace t0 (t0 + 1) (readConfigSeqProg reqs [] k)
          BracketAttempts trace reqs t0 (.readGen t0 (trace t0).exposedGeneration :: run.1) run.2 ∧
          (∀ vals tStart tEnd, run.2 = some (vals, tStart, tEnd) →
            t0 ≤ tStart ∧ tStart ≤ tEnd ∧ vals.length = reqs.length ∧
            List.Sublist (expectedDataOps reqs vals)
              (dataOpsIn (.readGen t0 (trace t0).exposedGeneration :: run.1) tStart tEnd)) from
        hAny _ rfl
      intro k hk
      obtain ⟨gp, bo, bw, rr, dOps, vs, hSplit, hMatch, hBad, hRun⟩ :=
        runReader_readConfigSeqProg_none_split trace t0 (t0 + 1) reqs [] k hs
      rw [hRun, hk]
      simp only [runReader, List.append_nil]
      exact ⟨BracketAttempts.readError t0 _ gp bo bw rr dOps vs hSplit hMatch hBad, by simp⟩
    | some vals =>
      have hLen : vals.length = reqs.length := readConfigSeqAt_length hs
      suffices hAny : ∀ k : Option (List Nat) → ConfigReaderProg,
          (∃ dOps, dataOpsMatchAt (t0 + 1) reqs dOps vals ∧
            runReader trace t0 (t0 + 1) (readConfigSeqProg reqs [] k) =
              (dOps ++ (runReader trace t0 (t0 + 1 + reqs.length) (k (some vals))).1,
               (runReader trace t0 (t0 + 1 + reqs.length) (k (some vals))).2)) by
        obtain ⟨dOps, hMatch, hRun⟩ := hAny _
        rw [hRun]
        dsimp only
        simp only [runReader]
        cases hEqB : ((trace t0).exposedGeneration == (trace (t0 + 1 + reqs.length)).exposedGeneration) with
        | true =>
          simp only [↓reduceIte, runReader, show t0 + 1 + reqs.length + 1 > t0 by
            dsimp only [StepIdx] at *; omega, Nat.add_sub_cancel]
          refine ⟨BracketAttempts.accept t0 _ _ dOps vals hMatch (beq_iff_eq.mp hEqB), ?_⟩
          intro v' ts te hRes
          simp only [Option.some.injEq, Prod.mk.injEq] at hRes
          rcases hRes with ⟨rfl, rfl, rfl⟩
          refine ⟨Nat.le_refl _, by dsimp only [StepIdx] at *; omega, hLen, ?_⟩
          have hDataIn := dataOpsIn_dataOpsMatchAt (t0 + 1) reqs dOps vals t0 (t0 + 1 + reqs.length)
            (Nat.le_succ _) (Nat.le_succ _) hMatch
          change List.Sublist (expectedDataOps reqs vals)
            (dataOpsIn ((ConfigReadOp.readGen t0 (trace t0).exposedGeneration :: dOps) ++
              [ConfigReadOp.readGen (t0 + 1 + reqs.length)
                (trace (t0 + 1 + reqs.length)).exposedGeneration]) t0 (t0 + 1 + reqs.length))
          simp only [dataOpsIn, List.filterMap_cons, List.filterMap_append, List.filterMap_nil,
            List.append_nil]
          change List.Sublist (expectedDataOps reqs vals) (dataOpsIn dOps t0 (t0 + 1 + reqs.length))
          rw [hDataIn]
          exact List.Sublist.refl _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, runReader]
          have hNe : ¬ ConfigSnapshotConsistent
              (trace t0).exposedGeneration (trace (t0 + 1 + reqs.length)).exposedGeneration :=
            fun hc => by rw [beq_iff_eq.mpr hc] at hEqB; cases hEqB
          obtain ⟨hRestBr, hRestBd⟩ := ih (t0 + 1 + reqs.length + 1)
          refine ⟨by simpa [List.cons_append, List.append_assoc] using
              BracketAttempts.retry t0 _ _ dOps vals _ _ hMatch hNe hRestBr, ?_⟩
          intro v' ts te hRes
          obtain ⟨hTs, hTe, hVLen, hSub⟩ := hRestBd v' ts te hRes
          refine ⟨by dsimp only [StepIdx] at *; omega, hTe, hVLen, ?_⟩
          have hSubApp : List.Sublist
              (dataOpsIn (runReader trace (t0 + 1 + reqs.length + 1) (t0 + 1 + reqs.length + 1)
                (readConfigSnapshotLoopRun reqs fuel')).1 ts te)
              (dataOpsIn (ConfigReadOp.readGen t0 (trace t0).exposedGeneration ::
                (dOps ++ ConfigReadOp.readGen (t0 + 1 + reqs.length)
                  (trace (t0 + 1 + reqs.length)).exposedGeneration ::
                  (runReader trace (t0 + 1 + reqs.length + 1) (t0 + 1 + reqs.length + 1)
                    (readConfigSnapshotLoopRun reqs fuel')).1)) ts te) := by
            simp only [dataOpsIn, List.filterMap_cons, List.filterMap_append]
            exact List.sublist_append_right _ _
          exact hSub.trans hSubApp
      intro k
      simpa using (runReader_readConfigSeqProg_spec trace t0 (t0 + 1) reqs [] k).2 vals hs

/-- The reference §2.5.1 reader satisfies machine-level `MustConformance` over all
    admissible monotonic histories (retaining the `< 2 ^ kind.generationWidth` wrap bound). -/
theorem readConfigSnapshotLoopRun_must_conformance (kind : TransportKind) :
    MustConformance kind readConfigSnapshotLoopRun := by
  intro trace ticks reqs fuel t0 hMono
  dsimp only
  intro vals tStart tEnd hRes
  obtain ⟨hTs, hTe, hVLen, hSub⟩ :=
    (readConfigSnapshotLoopRun_spec kind trace reqs fuel t0).2 vals tStart tEnd hRes
  refine ⟨hVLen, hSub, ?_⟩
  intro hNoWrap
  rw [readConfigSnapshotLoopRun_result_eq] at hRes
  exact ⟨tStart, Nat.le_refl _, hTe,
    (readConfigSnapshotLoop_atomic_snapshot_sound kind trace reqs hMono fuel t0 vals tStart tEnd
      hRes hNoWrap).2.2⟩

/-- The reference §2.5.1 reader satisfies machine-level `ShouldConformance` over all histories. -/
theorem readConfigSnapshotLoopRun_should_conformance (kind : TransportKind) :
    ShouldConformance kind readConfigSnapshotLoopRun :=
  fun trace reqs fuel t0 => (readConfigSnapshotLoopRun_spec kind trace reqs fuel t0).1

/-- The reference §2.5.1 reader satisfies `StrictConformance` (both mandatory and recommended). -/
@[oasis_helper] theorem readConfigSnapshotLoopRun_strict_conformance (kind : TransportKind) :
    StrictConformance kind readConfigSnapshotLoopRun :=
  ⟨readConfigSnapshotLoopRun_must_conformance kind,
   readConfigSnapshotLoopRun_should_conformance kind⟩

end ConfigReader

/-- Alternative sound reader reading `config_generation` twice before the data reads and once after. -/
@[expose] def extraGenCheckReader : ConfigReader.Reader
  | _, 0 => .done none
  | reqs, fuel' + 1 =>
    .readGen fun g0 =>
      .readGen fun g1 =>
        ConfigReader.readConfigSeqProg reqs [] fun
          | none => .done none
          | some vals =>
            .readGen fun g2 =>
              if g0 == g2 && g1 == g2 then
                .done (some vals)
              else
                .retry (extraGenCheckReader reqs fuel')

private theorem extraGenCheckReader_spec {kind : TransportKind}
    (trace : StepIdx → ConfigSpaceState kind) (reqs : List (Nat × Nat)) (fuel : Nat) (t0 : StepIdx) :
    let run := ConfigReader.runReader trace t0 t0 (extraGenCheckReader reqs fuel)
    ∀ vals tStart tEnd,
      run.2 = some (vals, tStart, tEnd) →
      tStart ≤ tEnd ∧
      tEnd = tStart + 2 + reqs.length ∧
      vals.length = reqs.length ∧
      List.Sublist (ConfigReader.expectedDataOps reqs vals) (ConfigReader.dataOpsIn run.1 tStart tEnd) ∧
      (trace tStart).exposedGeneration = (trace tEnd).exposedGeneration ∧
      readConfigSeqAt trace (tStart + 2) reqs = some vals := by
  induction fuel generalizing t0 with
  | zero => simp [extraGenCheckReader, ConfigReader.runReader]
  | succ fuel' ih =>
    unfold extraGenCheckReader
    simp only [ConfigReader.runReader]
    rw [Nat.add_assoc t0 1 1]
    cases hs : readConfigSeqAt trace (t0 + 2) reqs with
    | none =>
      suffices hAny : ∀ k : Option (List Nat) → ConfigReader.ConfigReaderProg,
          k none = .done none →
          ∀ vals tStart tEnd,
            (ConfigReader.runReader trace t0 (t0 + 2)
              (ConfigReader.readConfigSeqProg reqs [] k)).2 = some (vals, tStart, tEnd) →
            tStart ≤ tEnd ∧ tEnd = tStart + 2 + reqs.length ∧ vals.length = reqs.length ∧
              List.Sublist (ConfigReader.expectedDataOps reqs vals)
                (ConfigReader.dataOpsIn
                  (ConfigReader.ConfigReadOp.readGen t0 (trace t0).exposedGeneration ::
                    ConfigReader.ConfigReadOp.readGen (t0 + 1) (trace (t0 + 1)).exposedGeneration ::
                    (ConfigReader.runReader trace t0 (t0 + 2)
                      (ConfigReader.readConfigSeqProg reqs [] k)).1) tStart tEnd) ∧
              (trace tStart).exposedGeneration = (trace tEnd).exposedGeneration ∧
              readConfigSeqAt trace (tStart + 2) reqs = some vals from
        hAny _ rfl
      intro k hk vals tStart tEnd hRes
      obtain ⟨_, _, _, _, _, _, _, _, _, hRun⟩ :=
        ConfigReader.runReader_readConfigSeqProg_none_split trace t0 (t0 + 2) reqs [] k hs
      rw [hRun, hk] at hRes
      cases hRes
    | some vals =>
      have hLen : vals.length = reqs.length := ConfigReader.readConfigSeqAt_length hs
      suffices hAny : ∀ k : Option (List Nat) → ConfigReader.ConfigReaderProg,
          (∃ dOps, ConfigReader.dataOpsMatchAt (t0 + 2) reqs dOps vals ∧
            ConfigReader.runReader trace t0 (t0 + 2) (ConfigReader.readConfigSeqProg reqs [] k) =
              (dOps ++ (ConfigReader.runReader trace t0 (t0 + 2 + reqs.length) (k (some vals))).1,
               (ConfigReader.runReader trace t0 (t0 + 2 + reqs.length) (k (some vals))).2)) by
        obtain ⟨dOps, hMatch, hRun⟩ := hAny _
        rw [hRun]
        dsimp only
        simp only [ConfigReader.runReader]
        cases hChk : ((trace t0).exposedGeneration == (trace (t0 + 2 + reqs.length)).exposedGeneration &&
            (trace (t0 + 1)).exposedGeneration == (trace (t0 + 2 + reqs.length)).exposedGeneration) with
        | true =>
          have hEq02 : (trace t0).exposedGeneration = (trace (t0 + 2 + reqs.length)).exposedGeneration := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hChk; exact hChk.1
          simp only [↓reduceIte, ConfigReader.runReader,
            show t0 + 2 + reqs.length + 1 > t0 by dsimp only [StepIdx] at *; omega,
            Nat.add_sub_cancel]
          intro v' ts te hRes
          simp only [Option.some.injEq, Prod.mk.injEq] at hRes
          rcases hRes with ⟨rfl, rfl, rfl⟩
          refine ⟨by dsimp only [StepIdx] at *; omega, rfl, hLen, ?_, hEq02, hs⟩
          have hDataIn := ConfigReader.dataOpsIn_dataOpsMatchAt (t0 + 2) reqs dOps vals
            t0 (t0 + 2 + reqs.length) (by dsimp only [StepIdx] at *; omega)
            (by dsimp only [StepIdx] at *; omega) hMatch
          simp only [ConfigReader.dataOpsIn, List.filterMap_cons, List.filterMap_append,
            List.filterMap_nil, List.append_nil]
          change List.Sublist (ConfigReader.expectedDataOps reqs vals)
            (ConfigReader.dataOpsIn dOps t0 (t0 + 2 + reqs.length))
          rw [hDataIn]
          exact List.Sublist.refl _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, ConfigReader.runReader]
          intro v' ts te hRes
          obtain ⟨hTe, hEnd, hVLen, hSub, hGenEq, hSeq⟩ := ih (t0 + 2 + reqs.length + 1) v' ts te hRes
          refine ⟨hTe, hEnd, hVLen, ?_, hGenEq, hSeq⟩
          have hSubApp : List.Sublist
              (ConfigReader.dataOpsIn (ConfigReader.runReader trace (t0 + 2 + reqs.length + 1)
                (t0 + 2 + reqs.length + 1) (extraGenCheckReader reqs fuel')).1 ts te)
              (ConfigReader.dataOpsIn (ConfigReader.ConfigReadOp.readGen t0 (trace t0).exposedGeneration ::
                ConfigReader.ConfigReadOp.readGen (t0 + 1) (trace (t0 + 1)).exposedGeneration ::
                (dOps ++ ConfigReader.ConfigReadOp.readGen (t0 + 2 + reqs.length)
                  (trace (t0 + 2 + reqs.length)).exposedGeneration ::
                  (ConfigReader.runReader trace (t0 + 2 + reqs.length + 1)
                    (t0 + 2 + reqs.length + 1) (extraGenCheckReader reqs fuel')).1)) ts te) := by
            simp only [ConfigReader.dataOpsIn, List.filterMap_cons, List.filterMap_append]
            exact List.sublist_append_right _ _
          exact hSub.trans hSubApp
      intro k
      simpa using (ConfigReader.runReader_readConfigSeqProg_spec trace t0 (t0 + 2) reqs [] k).2 vals hs

/-- Soundness proof for `extraGenCheckReader` under `ConfigReader.MustConformance`. -/
@[oasis_helper] theorem extraGenCheckReader_mandatory (kind : TransportKind) :
    ConfigReader.MustConformance kind extraGenCheckReader := by
  intro trace ticks reqs fuel t0 hMono
  dsimp only
  intro vals tStart tEnd hRes
  obtain ⟨hTe, hEnd, hVLen, hSub, hGenEq, hSeq⟩ :=
    extraGenCheckReader_spec trace reqs fuel t0 vals tStart tEnd hRes
  refine ⟨hVLen, hSub, ?_⟩
  intro hNoWrap
  unfold ConfigSpaceState.exposedGeneration at hGenEq
  rw [hMono.register, hMono.register, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hGenEq
  have hLe := hMono.gen_mono tStart tEnd hTe
  have hTickEq : ticks tEnd = ticks tStart := by
    cases kind <;> simp only [TransportKind.generationWidth] at hGenEq hNoWrap <;> omega
  have hConst : ∀ t, tStart ≤ t ∧ t ≤ tEnd → (trace t).deviceConfig = (trace tStart).deviceConfig := by
    intro t ⟨hlo, hhi⟩
    exact Classical.byContradiction fun hdiff => by
      have h1 := hMono.change_increments_gen tStart t hlo (Ne.symm hdiff)
      have h2 := hMono.gen_mono t tEnd hhi
      omega
  refine ⟨tStart, Nat.le_refl _, hTe, ?_⟩
  rw [← hSeq]
  symm
  exact readConfigSeqAt_eq_of_const_bytes trace (trace tStart) reqs (tStart + 2)
    (fun i hi => hConst (tStart + 2 + i)
      ⟨by dsimp only [StepIdx] at *; omega, by dsimp only [StepIdx] at *; omega⟩)

/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.status.monotonic_init" obligation] status_advance_follows_init_sequence
attribute [oasis "lifecycle.status.monotonic_init" obligation] status_write_rejects_cleared_bit
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" obligation] T_lifecycle_failed_blocks_progress
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" witness] neg_lifecycle_failed_blocks_progress
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" obligation] T_lifecycle_needsReset_blocks_forward
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" obligation] lifecycle_failed_not_live
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" obligation] lifecycle_needs_reset_not_live
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] lifecycle_needs_reset_notifies_when_driver_ok
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] lifecycle_suspend_failure_notifies_config_change
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" obligation] lifecycle_resume_failure_notifies_config_change
attribute [oasis "lifecycle.features.driver_subset_and_deps" obligation] driver_accepted_subset_of_offered
attribute [oasis "lifecycle.features.driver_subset_and_deps" obligation] driver_accepted_requires_deps
attribute [oasis "lifecycle.features.driver_subset_and_deps" obligation] driver_accepted_transport_allowed
attribute [oasis "lifecycle.features.driver_subset_and_deps" obligation] mmio_driver_forbids_admin_vq
attribute [oasis "lifecycle.features.device_offered_and_features_ok" obligation] features_ok_rejected_when_unacceptable
attribute [oasis "lifecycle.features.device_offered_and_features_ok" obligation] device_offered_requires_deps
attribute [oasis "lifecycle.features.device_offered_and_features_ok" obligation] device_offered_transport_allowed
attribute [oasis "lifecycle.features.device_offered_and_features_ok" obligation] mmio_device_forbids_admin_vq
attribute [oasis "lifecycle.features.immutable_after_features_ok" obligation] lifecycle_features_immutable_after_features_ok
attribute [oasis "lifecycle.features.version_1_required" obligation] device_offered_requires_version_1
attribute [oasis "lifecycle.features.version_1_required" obligation] driver_accepted_requires_version_1
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" obligation] pci_device_without_sriov_cap_forbids_sriov
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" obligation] pci_driver_without_sriov_cap_forbids_sriov
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" obligation] mmio_device_forbids_sriov
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" obligation] mmio_driver_forbids_sriov
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" obligation] lifecycle_reset_sets_status_zero
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" obligation] lifecycle_reset_clears_config_change_pending
attribute [oasis "config.generation.atomic_snapshot_retry" obligation] ConfigReader.readConfigSnapshotLoopRun_must_conformance
attribute [oasis "config.generation.atomic_snapshot_retry" refinement] ConfigReader.readConfigSnapshotLoopRun_must_conformance
attribute [oasis "config.generation.bracket_and_retry" obligation] ConfigReader.readConfigSnapshotLoopRun_should_conformance
attribute [oasis "config.generation.bracket_and_retry" refinement] ConfigReader.readConfigSnapshotLoopRun_should_conformance
attribute [oasis "config.generation.device_bump_on_change" obligation] config_generation_changes_after_reading_changed_config
attribute [oasis "config.access.width_alignment_and_bounds" obligation] config_read_valid_width
attribute [oasis "config.access.width_alignment_and_bounds" obligation] config_read_naturally_aligned
attribute [oasis "config.access.width_alignment_and_bounds" obligation] config_read_in_bounds
attribute [oasis "config.access.width_alignment_and_bounds" obligation] config_write_valid_width
attribute [oasis "config.access.width_alignment_and_bounds" obligation] config_write_naturally_aligned
attribute [oasis "config.access.width_alignment_and_bounds" obligation] config_write_in_bounds
attribute [oasis "config.access.width_alignment_and_bounds" witness] configAccessValid_rejects_misaligned_and_bad_width
attribute [oasis "pci.notify.width_and_payload_data" obligation] pci_notify_16bit_without_notif_data
attribute [oasis "pci.notify.width_and_payload_data" obligation] pci_notify_32bit_with_notif_data
attribute [oasis "pci.notify.width_and_payload_data" obligation] pci_notify_vq_index_without_notif_data_and_config_data
attribute [oasis "pci.notify.width_and_payload_data" obligation] pci_notify_vq_index_with_notif_data_without_config_data
attribute [oasis "pci.notify.width_and_payload_data" witness] decodeDriverNotify_rejects_wrong_width_and_high_bits
attribute [oasis "pci.notify.notif_config_data_token" obligation] pci_notify_config_data_without_notif_data
attribute [oasis "pci.notify.notif_config_data_token" obligation] pci_notify_config_data_with_notif_data
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" obligation] lifecycle_suspend_request_accepted
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" obligation] lifecycle_resume_request_accepted
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] lifecycle_suspend_not_live
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] lifecycle_suspend_blocks_config_writes
attribute [oasis "lifecycle.suspend.driver_quiescence" obligation] lifecycle_suspend_blocks_feature_writes
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" obligation] stepLifecycle_suspend_rejected_before_driver_ok
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] lifecycle_suspended_suppresses_config_change_notification
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" obligation] lifecycle_suspended_config_change_notifies_on_resume
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" obligation] lifecycle_suspend_completes_to_suspended
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" obligation] lifecycle_resume_completes_to_driver_ok
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" obligation] lifecycle_suspend_failure_sets_needs_reset
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" obligation] lifecycle_resume_failure_sets_needs_reset

end LeanVirtio.Transport
