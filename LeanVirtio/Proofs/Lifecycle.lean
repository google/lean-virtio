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
- §2.5 `config_generation` monotonicity & atomic read consistency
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

theorem nat_or_64_and_64 (x : Nat) : ((x ||| 64) &&& 64) = 64 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases Nat.testBit 64 i <;> simp

theorem nat_or_128_and_8 (x : Nat) : ((x ||| 128) &&& 8) = (x &&& 8) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  have hDisj : (Nat.testBit 128 i && Nat.testBit 8 i) = false := by
    have h0 : Nat.testBit (128 &&& 8) i = false := by simp
    rwa [Nat.testBit_and] at h0
  cases h8 : Nat.testBit 8 i
  · simp
  · rw [h8, Bool.and_true] at hDisj
    simp [hDisj]

theorem nat_or_64_and_8 (x : Nat) : ((x ||| 64) &&& 8) = (x &&& 8) := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_or]
  have hDisj : (Nat.testBit 64 i && Nat.testBit 8 i) = false := by
    have h0 : Nat.testBit (64 &&& 8) i = false := by simp
    rwa [Nat.testBit_and] at h0
  cases h8 : Nat.testBit 8 i
  · simp
  · rw [h8, Bool.and_true] at hDisj
    simp [hDisj]

@[simp]
theorem updateListAt_length {α : Type} (xs : List α) (idx : Nat) (f : α → α) :
    (updateListAt xs idx f).length = xs.length := by
  induction xs generalizing idx with
  | nil => simp [updateListAt]
  | cons x rest ih =>
    cases idx with
    | zero => simp [updateListAt]
    | succ n => simp [updateListAt, ih]

theorem updateListAt_getElem?_eq {α : Type} (xs : List α) (idx : Nat) (f : α → α) :
    (updateListAt xs idx f)[idx]? = (xs[idx]?).map f := by
  induction xs generalizing idx with
  | nil => simp [updateListAt]
  | cons x rest ih =>
    cases idx with
    | zero => simp [updateListAt]
    | succ n => simp [updateListAt, ih]

theorem updateListAt_getElem?_ne {α : Type} (xs : List α) (idx j : Nat) (f : α → α)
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

theorem updateListAt_getElem?_cases {α : Type} (xs : List α) (idx j : Nat) (f : α → α) {q : α}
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

theorem initQueueSlots_length (kind : TransportKind) (maxSizes : List Nat) :
    (initQueueSlots kind maxSizes).length = maxSizes.length := by
  simp [initQueueSlots]

theorem initQueueSlots_all_disabled (kind : TransportKind) (maxSizes : List Nat) (i : Nat)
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
theorem assembleAddr64_lt_U64 (lo hi : Nat) :
    assembleAddr64 lo hi < U64_MOD := by
  unfold assembleAddr64 U32_MOD U64_MOD
  have hlo : lo % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hhi : hi % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  omega

/-- Reassembled 64-bit address decomposes cleanly into its low and high 32-bit halves. -/
theorem assembleAddr64_split_parts (lo hi : Nat) :
    assembleAddr64 lo hi % U32_MOD = lo % U32_MOD ∧
    assembleAddr64 lo hi / U32_MOD = hi % U32_MOD := by
  unfold assembleAddr64 U32_MOD
  have hlo : lo % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  constructor <;> omega

/-- §2.9 round-trip: decoding an encoded 32-bit driver notification recovers all fields. -/
theorem decodeDriverNotify32_encodeDriverNotify32 (p : DriverNotifyPayload)
    (hvq : p.vqId < U16_MOD) (hoff : p.nextOff < 32768) :
    decodeDriverNotify32 (encodeDriverNotify32 p) = p := by
  cases p with
  | mk vqId nextOff nextWrap =>
    simp only [U16_MOD] at hvq
    have hvqMod : vqId % 65536 = vqId := Nat.mod_eq_of_lt hvq
    have hoffMod : nextOff % 32768 = nextOff := Nat.mod_eq_of_lt hoff
    have hTestBitVq : ∀ i, i ≥ 16 → vqId.testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (by
        have : (2 : Nat) ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
        omega)
    have hTestBitOff : ∀ i, i ≥ 15 → nextOff.testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (by
        have : (2 : Nat) ^ 15 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
        omega)
    have hEqFields : ∀ (w : Bool),
        let raw := vqId ||| (nextOff <<< 16) ||| (if w then (1 <<< 31) else 0)
        raw % 65536 = vqId ∧ (raw >>> 16) % 32768 = nextOff ∧ (((raw >>> 31) % 2) == 1) = w := by
      intro w
      have hWBitLt : ∀ j, j < 31 → (if w then (1 <<< 31) else 0).testBit j = false := by
        intro j hj
        cases w
        · simp
        · simp only [↓reduceIte, Nat.testBit_shiftLeft]
          have hGe : ¬ (31 ≤ j) := by omega
          simp [hGe]
      refine ⟨?_, ?_, ?_⟩
      · apply Nat.eq_of_testBit_eq
        intro i
        have hPow16 : (65536 : Nat) = 2 ^ 16 := rfl
        rw [hPow16, Nat.testBit_mod_two_pow]
        by_cases hi : i < 16
        · simp only [hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
          have h1 : decide (16 ≤ i) = false := decide_eq_false (by omega)
          have h2 : (if w then (1 <<< 31) else 0).testBit i = false := hWBitLt i (by omega)
          rw [h1, h2]
          simp
        · simp only [hi, decide_false, Bool.false_and]
          exact (hTestBitVq i (by omega)).symm
      · apply Nat.eq_of_testBit_eq
        intro i
        have hPow15 : (32768 : Nat) = 2 ^ 15 := rfl
        rw [hPow15, Nat.testBit_mod_two_pow]
        by_cases hi : i < 15
        · simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or,
            Nat.testBit_shiftLeft]
          have hVq0 : vqId.testBit (16 + i) = false := hTestBitVq (16 + i) (by omega)
          have hLe : decide (16 ≤ 16 + i) = true := decide_eq_true (by omega)
          have hSub : 16 + i - 16 = i := by omega
          have hW0 : (if w then (1 <<< 31) else 0).testBit (16 + i) = false := hWBitLt (16 + i) (by omega)
          rw [hVq0, hLe, hSub, hW0]
          simp
        · simp only [hi, decide_false, Bool.false_and]
          exact (hTestBitOff i (by omega)).symm
      · have hBit31 : (vqId ||| (nextOff <<< 16) ||| (if w then (1 <<< 31) else 0)).testBit 31 = w := by
          simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
          have hVq0 : vqId.testBit 31 = false := hTestBitVq 31 (by omega)
          have hOff0 : nextOff.testBit (31 - 16) = false := hTestBitOff 15 (by omega)
          rw [hVq0, hOff0]
          cases w
          · simp
          · simp only [↓reduceIte, Bool.false_or]
            decide
        have hEqBit : ∀ n : Nat, ((n >>> 31) % 2 == 1) = n.testBit 31 := by
          intro n
          rw [Nat.testBit, Nat.and_comm, Nat.and_one_is_mod]
          cases hmod : (n >>> 31) % 2 with
          | zero => rfl
          | succ k =>
            have hlt : (n >>> 31) % 2 < 2 := Nat.mod_lt _ (by decide)
            have hk : k = 0 := by omega
            subst hk
            rfl
        rw [hEqBit, hBit31]
    have ⟨h1, h2, h3⟩ := hEqFields nextWrap
    simp only [decodeDriverNotify32, encodeDriverNotify32, U16_MOD, hvqMod, hoffMod]
    rw [h1, h2, h3]

/-! ## 1b. Full 4-Combination Driver Notification `iff` & Split/Packed Round-Trips (§2.9, §4.1.5.2, §4.2.3.3) -/

/-- Exact `exec ↔ decl` equivalence for `decodeDriverNotify` (§2.9, §4.1.5.2.1, §4.2.2.2, §6). -/
theorem decodeDriverNotify_ok_iff
    (kind : TransportKind)
    (notificationData notifConfigData ringPacked : Bool)
    (vqIndex queueNotifConfigData widthBytes raw : Nat)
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
theorem decodeDriverNotify_vqOnly_roundtrip
    (kind : TransportKind) (notifConfigData ringPacked : Bool)
    (vqIndex queueNotifConfigData : Nat)
    (hMmio : kind = .mmio → notifConfigData = false) :
    let tok := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
    let widthBytes := match kind with | .pci => 2 | .mmio => 4
    decodeDriverNotify kind false notifConfigData ringPacked
        vqIndex queueNotifConfigData widthBytes tok = .ok (.vqOnly tok) := by
  dsimp only
  rw [decodeDriverNotify_ok_iff]
  unfold DriverNotifyEncodedOk
  have hTokLt : expectedNotifyToken notifConfigData vqIndex queueNotifConfigData < U16_MOD :=
    Nat.mod_lt _ (by decide)
  have hShift0 : expectedNotifyToken notifConfigData vqIndex queueNotifConfigData >>> 16 = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt (by simpa [U16_MOD] using hTokLt)
  have hMod : expectedNotifyToken notifConfigData vqIndex queueNotifConfigData % U16_MOD =
      expectedNotifyToken notifConfigData vqIndex queueNotifConfigData :=
    Nat.mod_eq_of_lt hTokLt
  refine ⟨hMmio, ?_, fun _ => hShift0, hMod, ?_⟩
  · cases kind <;> rfl
  · simp [hMod]

/-- §2.9 Split Virtqueue round-trip with `VIRTIO_F_NOTIFICATION_DATA` (16-bit `availIdx` in `[31:16]`),
    covering both `NOTIF_CONFIG_DATA = false` and `true` on PCI and `false` on MMIO. -/
theorem decodeDriverNotify_encodeSplitNotify32
    (kind : TransportKind) (notifConfigData : Bool)
    (vqIndex queueNotifConfigData availIdx : Nat)
    (hMmio : kind = .mmio → notifConfigData = false)
    (hAvail : availIdx < U16_MOD) :
    let tok := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
    decodeDriverNotify kind true notifConfigData false
        vqIndex queueNotifConfigData 4 (encodeSplitNotify32 tok availIdx) =
      .ok (.splitWithData tok availIdx) := by
  dsimp only
  rw [decodeDriverNotify_ok_iff]
  unfold DriverNotifyEncodedOk encodeSplitNotify32
  have hTokLt : expectedNotifyToken notifConfigData vqIndex queueNotifConfigData < U16_MOD :=
    Nat.mod_lt _ (by decide)
  have hTokMod : expectedNotifyToken notifConfigData vqIndex queueNotifConfigData % U16_MOD =
      expectedNotifyToken notifConfigData vqIndex queueNotifConfigData :=
    Nat.mod_eq_of_lt hTokLt
  have hAvMod : availIdx % U16_MOD = availIdx := Nat.mod_eq_of_lt hAvail
  rw [hTokMod, hAvMod]
  have hTestBitLt16 : ∀ (x : Nat), x < U16_MOD → ∀ i, i ≥ 16 → x.testBit i = false := fun x hx i hi =>
    Nat.testBit_lt_two_pow (by
      have : (2 : Nat) ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
      simp only [U16_MOD] at hx
      omega)
  have hLo : (expectedNotifyToken notifConfigData vqIndex queueNotifConfigData ||| (availIdx <<< 16)) % U16_MOD =
      expectedNotifyToken notifConfigData vqIndex queueNotifConfigData := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hPow : U16_MOD = 2 ^ 16 := rfl
    rw [hPow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 16
    · simp only [hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h1 : decide (16 ≤ i) = false := decide_eq_false (by omega)
      simp [h1]
    · simp only [hi, decide_false, Bool.false_and]
      exact (hTestBitLt16 _ hTokLt i (by omega)).symm
  have hHi : ((expectedNotifyToken notifConfigData vqIndex queueNotifConfigData ||| (availIdx <<< 16)) >>> 16) % U16_MOD =
      availIdx := by
    apply Nat.eq_of_testBit_eq
    intro i
    have hPow : U16_MOD = 2 ^ 16 := rfl
    rw [hPow, Nat.testBit_mod_two_pow]
    by_cases hi : i < 16
    · simp only [hi, decide_true, Bool.true_and, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hT0 := hTestBitLt16 _ hTokLt (16 + i) (by omega)
      have hLe : decide (16 ≤ 16 + i) = true := decide_eq_true (by omega)
      have hSub : 16 + i - 16 = i := by omega
      rw [hT0, hLe, hSub]
      simp
    · simp only [hi, decide_false, Bool.false_and]
      exact (hTestBitLt16 _ hAvail i (by omega)).symm
  refine ⟨hMmio, ?_, (fun h => by cases h), hLo, ?_⟩
  · cases kind <;> rfl
  · simp [hLo, hHi]

/-- §2.9 Packed Virtqueue round-trip with `VIRTIO_F_NOTIFICATION_DATA` (15-bit `nextOff` in `[30:16]`,
    1-bit `nextWrap` in bit `31`), proving bit `31` never bleeds into `nextOff` when `nextWrap = true`. -/
theorem decodeDriverNotify_encodePackedNotify32
    (kind : TransportKind) (notifConfigData : Bool)
    (vqIndex queueNotifConfigData nextOff : Nat) (nextWrap : Bool)
    (hMmio : kind = .mmio → notifConfigData = false)
    (hOff : nextOff < MAX_QUEUE_SIZE) :
    let tok := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData
    ∃ raw,
      encodePackedNotify32 tok nextOff nextWrap = some raw ∧
      decodeDriverNotify kind true notifConfigData true
          vqIndex queueNotifConfigData 4 raw = .ok (.packedWithData tok nextOff nextWrap) := by
  dsimp only
  have hNotGe : ¬ (nextOff ≥ MAX_QUEUE_SIZE) := by omega
  have hTokLt : expectedNotifyToken notifConfigData vqIndex queueNotifConfigData < U16_MOD :=
    Nat.mod_lt _ (by decide)
  have hTokMod : expectedNotifyToken notifConfigData vqIndex queueNotifConfigData % U16_MOD =
      expectedNotifyToken notifConfigData vqIndex queueNotifConfigData :=
    Nat.mod_eq_of_lt hTokLt
  let raw := expectedNotifyToken notifConfigData vqIndex queueNotifConfigData |||
    (nextOff <<< 16) ||| (if nextWrap then (1 <<< 31) else 0)
  refine ⟨raw, ?_, ?_⟩
  · simp [encodePackedNotify32, hNotGe, hTokMod, raw]
  · rw [decodeDriverNotify_ok_iff]
    unfold DriverNotifyEncodedOk
    have hTestBitTok : ∀ i, i ≥ 16 →
        (expectedNotifyToken notifConfigData vqIndex queueNotifConfigData).testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (by
        have : (2 : Nat) ^ 16 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
        simp only [U16_MOD] at hTokLt
        omega)
    have hTestBitOff : ∀ i, i ≥ 15 → nextOff.testBit i = false := fun i hi =>
      Nat.testBit_lt_two_pow (by
        have : (2 : Nat) ^ 15 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
        simp only [MAX_QUEUE_SIZE] at hOff
        omega)
    have hWBitLt : ∀ j, j < 31 → (if nextWrap then (1 <<< 31) else 0).testBit j = false := by
      intro j hj
      cases nextWrap
      · simp
      · simp only [↓reduceIte, Nat.testBit_shiftLeft]
        have hGe : ¬ (31 ≤ j) := by omega
        simp [hGe]
    have hLo : raw % U16_MOD = expectedNotifyToken notifConfigData vqIndex queueNotifConfigData := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hPow : U16_MOD = 2 ^ 16 := rfl
      rw [hPow, Nat.testBit_mod_two_pow]
      by_cases hi : i < 16
      · simp only [raw, hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_shiftLeft]
        have h1 : decide (16 ≤ i) = false := decide_eq_false (by omega)
        have h2 := hWBitLt i (by omega)
        rw [h1, h2]; simp
      · simp only [hi, decide_false, Bool.false_and]
        exact (hTestBitTok i (by omega)).symm
    have hOffEq : (raw >>> 16) &&& 0x7FFF = nextOff := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi : i < 15
      · have hMaskT : (0x7FFF : Nat).testBit i = true := by
          have : (0x7FFF : Nat) = 2 ^ 15 - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hi
        simp only [raw, hMaskT, Bool.and_true, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hT0 := hTestBitTok (16 + i) (by omega)
        have hLe : decide (16 ≤ 16 + i) = true := decide_eq_true (by omega)
        have hSub : 16 + i - 16 = i := by omega
        have hW0 := hWBitLt (16 + i) (by omega)
        rw [hT0, hLe, hSub, hW0]; simp
      · have hMaskF : (0x7FFF : Nat).testBit i = false := by
          have : (0x7FFF : Nat) = 2 ^ 15 - 1 := rfl
          rw [this, Nat.testBit_two_pow_sub_one]; exact decide_eq_false hi
        rw [hMaskF, Bool.and_false]
        exact (hTestBitOff i (by omega)).symm
    have hWrapEq : (((raw >>> 31) &&& 1) == 1) = nextWrap := by
      have hBit31 : raw.testBit 31 = nextWrap := by
        simp only [raw, Nat.testBit_or, Nat.testBit_shiftLeft]
        have hT0 := hTestBitTok 31 (by omega)
        have hO0 : nextOff.testBit (31 - 16) = false := hTestBitOff 15 (by omega)
        rw [hT0, hO0]
        cases nextWrap
        · simp
        · simp only [↓reduceIte, Bool.false_or]; decide
      have hEqBit : ∀ n : Nat, (((n >>> 31) &&& 1) == 1) = n.testBit 31 := by
        intro n
        rw [Nat.testBit, Nat.and_one_is_mod, Nat.and_comm 1, Nat.and_one_is_mod]
        cases hmod : (n >>> 31) % 2 with
        | zero => rfl
        | succ k =>
          have hlt : (n >>> 31) % 2 < 2 := Nat.mod_lt _ (by decide)
          have hk : k = 0 := by omega
          subst hk; rfl
      rw [hEqBit, hBit31]
    refine ⟨hMmio, ?_, (fun h => by cases h), hLo, ?_⟩
    · cases kind <;> rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hLo, hOffEq, hWrapEq]

/-- §6 / §4.2: `VIRTIO_F_NOTIF_CONFIG_DATA` is PCI-only; MMIO rejects it unconditionally. -/
theorem decodeDriverNotify_mmio_forbids_notifConfigData
    (nd rp : Bool) (vqIndex qcfg widthBytes raw : Nat) :
    decodeDriverNotify .mmio nd true rp vqIndex qcfg widthBytes raw =
      .error .notifConfigDataUnsupportedOnMmio := rfl

/-- §2.9 / §4.1.5.2.1 / §4.2.2.2: `decodeDriverNotify` rejects wrong byte width and
    non-zero upper 16 bits when `VIRTIO_F_NOTIFICATION_DATA` is not negotiated. -/
theorem decodeDriverNotify_rejects_wrong_width_and_high_bits :
    decodeDriverNotify .pci false false false 0 0 4 0 = .error (.invalidAccessWidth 4) ∧
    decodeDriverNotify .pci true false false 0 0 2 0 = .error (.invalidAccessWidth 2) ∧
    decodeDriverNotify .mmio false false false 0 0 2 0 = .error (.invalidAccessWidth 2) ∧
    decodeDriverNotify .mmio false false false 0 0 4 0x10000 = .error (.highBitsNonZeroWithoutNotifData 0x10000) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ## 2. Device Status Lifecycle Monotonicity & Reset Proofs (§2.1, §2.4, §3.1) -/

/-- Valid cumulative status values reachable along normal initialization (§3.1.1). -/
@[expose] def ValidForwardStep (cur next : Nat) : Prop :=
  (cur = 0 ∧ next = STATUS_INIT_ACK) ∨
  (cur = STATUS_INIT_ACK ∧ next = STATUS_INIT_DRIVER) ∨
  (cur = STATUS_INIT_DRIVER ∧ next = STATUS_INIT_FEATURES_OK) ∨
  (cur = STATUS_INIT_FEATURES_OK ∧ next = STATUS_INIT_DRIVER_OK)

/-- Exact `exec ↔ decl` equivalence between `validateStatusWrite` and multi-constructor
    inductive `StatusWriteRel` (§2.1, §2.2.2, §2.4, §3.1.1, §3.4). -/
theorem validateStatusWrite_iff_rel
    (cur newS : Nat) (acc suspNeg : Bool) (res : StatusWriteResult) :
    validateStatusWrite cur newS acc suspNeg = res ↔ StatusWriteRel cur newS acc suspNeg res := by
  have hValidIff : ∀ s, statusValidBits s = true ↔ (s < 256 ∧ (s &&& VIRTIO_STATUS_KNOWN_MASK) = s) := by
    intro s; unfold statusValidBits; simp [Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    unfold validateStatusWrite at h
    by_cases h0 : newS = 0
    · subst h0; simp at h; subst h; exact .reset cur acc suspNeg
    · have h0F : (newS == 0) = false := beq_false_of_ne h0
      simp only [h0F, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hvb : statusValidBits newS = true
      · have hValid : newS < 256 ∧ (newS &&& VIRTIO_STATUS_KNOWN_MASK) = newS := (hValidIff newS).mp hvb
        simp only [hvb, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hnr : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
            statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true
        · simp only [hnr, ↓reduceIte] at h; subst h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hnr
          exact .err_driver_wrote_needs_reset h0 hValid hnr.1 hnr.2
        · simp only [hnr, Bool.false_eq_true, ↓reduceIte] at h
          have hNrOk : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∨
              statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := by
            cases hc : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET
            · cases hn : statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET
              · exact Or.inr rfl
              · simp [hc, hn] at hnr
            · exact Or.inl rfl
          by_cases hclr : ((newS &&& cur) != cur) = true
          · simp only [hclr, ↓reduceIte] at h; subst h
            exact .err_cleared_bit h0 hValid hNrOk (bne_iff_ne.mp hclr)
          · simp only [hclr, Bool.false_eq_true, ↓reduceIte] at h
            have hMono : (newS &&& cur) = cur := bne_eq_false_iff_eq.mp (Bool.eq_false_iff.mpr hclr)
            by_cases hcf : statusHasBit cur VIRTIO_STATUS_FAILED = true
            · simp only [hcf, ↓reduceIte] at h; subst h
              exact .err_after_failed h0 hValid hNrOk hMono hcf
            · have hCurNoFail : statusHasBit cur VIRTIO_STATUS_FAILED = false := Bool.eq_false_iff.mpr hcf
              simp only [hCurNoFail, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hnf : statusHasBit newS VIRTIO_STATUS_FAILED = true
              · simp only [hnf, ↓reduceIte] at h
                by_cases hex : newS = (cur ||| VIRTIO_STATUS_FAILED)
                · have hexT : (newS == (cur ||| VIRTIO_STATUS_FAILED)) = true := beq_iff_eq.mpr hex
                  simp only [hexT, ↓reduceIte] at h; subst h
                  exact .latch_failed h0 hValid hNrOk hMono hCurNoFail hnf hex
                · have hexF : (newS == (cur ||| VIRTIO_STATUS_FAILED)) = false := beq_false_of_ne hex
                  simp only [hexF, Bool.false_eq_true, ↓reduceIte] at h; subst h
                  exact .err_failed_with_extra_bits h0 hValid hNrOk hMono hCurNoFail hnf hex
              · have hNewNoFail : statusHasBit newS VIRTIO_STATUS_FAILED = false := Bool.eq_false_iff.mpr hnf
                simp only [hNewNoFail, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hcnr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true
                · simp only [hcnr, ↓reduceIte] at h; subst h
                  exact .err_after_needs_reset h0 hValid hMono hCurNoFail hNewNoFail hcnr
                · have hCurNoNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = false := Bool.eq_false_iff.mpr hcnr
                  have hNewNoNr : statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET = false :=
                    hNrOk.resolve_left (by simp [hCurNoNr])
                  simp only [hCurNoNr, Bool.false_eq_true, ↓reduceIte] at h
                  by_cases h1 : cur = 0 ∧ newS = STATUS_INIT_ACK
                  · rcases h1 with ⟨rfl, rfl⟩; simp at h; subst h; exact .advance_ack acc suspNeg
                  · have h1F : (cur == 0 && newS == STATUS_INIT_ACK) = false := by
                      by_cases ha : cur = 0
                      · have hb : newS ≠ STATUS_INIT_ACK := fun hb => h1 ⟨ha, hb⟩
                        simp [ha, beq_false_of_ne hb]
                      · simp [beq_false_of_ne ha]
                    simp only [h1F, Bool.false_eq_true, ↓reduceIte] at h
                    by_cases h2 : cur = STATUS_INIT_ACK ∧ newS = STATUS_INIT_DRIVER
                    · rcases h2 with ⟨rfl, rfl⟩; simp at h; subst h; exact .advance_driver acc suspNeg
                    · have h2F : (cur == STATUS_INIT_ACK && newS == STATUS_INIT_DRIVER) = false := by
                        by_cases ha : cur = STATUS_INIT_ACK
                        · have hb : newS ≠ STATUS_INIT_DRIVER := fun hb => h2 ⟨ha, hb⟩
                          simp [ha, beq_false_of_ne hb]
                        · simp [beq_false_of_ne ha]
                      simp only [h2F, Bool.false_eq_true, ↓reduceIte] at h
                      by_cases h3 : cur = STATUS_INIT_DRIVER ∧ newS = STATUS_INIT_FEATURES_OK
                      · rcases h3 with ⟨rfl, rfl⟩
                        cases acc
                        · simp at h; subst h; exact .reject_features_ok suspNeg
                        · simp at h; subst h; exact .advance_features_ok suspNeg
                      · have h3F : (cur == STATUS_INIT_DRIVER && newS == STATUS_INIT_FEATURES_OK) = false := by
                          by_cases ha : cur = STATUS_INIT_DRIVER
                          · have hb : newS ≠ STATUS_INIT_FEATURES_OK := fun hb => h3 ⟨ha, hb⟩
                            simp [ha, beq_false_of_ne hb]
                          · simp [beq_false_of_ne ha]
                        simp only [h3F, Bool.false_eq_true, ↓reduceIte] at h
                        by_cases h4 : cur = STATUS_INIT_FEATURES_OK ∧ newS = STATUS_INIT_DRIVER_OK
                        · rcases h4 with ⟨rfl, rfl⟩; simp at h; subst h; exact .advance_driver_ok acc suspNeg
                        · have h4F : (cur == STATUS_INIT_FEATURES_OK && newS == STATUS_INIT_DRIVER_OK) = false := by
                            by_cases ha : cur = STATUS_INIT_FEATURES_OK
                            · have hb : newS ≠ STATUS_INIT_DRIVER_OK := fun hb => h4 ⟨ha, hb⟩
                              simp [ha, beq_false_of_ne hb]
                            · simp [beq_false_of_ne ha]
                          simp only [h4F, Bool.false_eq_true, ↓reduceIte] at h
                          by_cases h5 : cur = STATUS_INIT_DRIVER_OK ∧ newS = STATUS_SUSPENDING
                          · rcases h5 with ⟨rfl, rfl⟩
                            cases suspNeg
                            · simp at h; subst h; exact .err_suspend_not_negotiated acc
                            · simp at h; subst h; exact .request_suspend acc
                          · have h5F : (cur == STATUS_INIT_DRIVER_OK && newS == STATUS_SUSPENDING) = false := by
                              by_cases ha : cur = STATUS_INIT_DRIVER_OK
                              · have hb : newS ≠ STATUS_SUSPENDING := fun hb => h5 ⟨ha, hb⟩
                                simp [ha, beq_false_of_ne hb]
                              · simp [beq_false_of_ne ha]
                            simp only [h5F, Bool.false_eq_true, ↓reduceIte] at h
                            by_cases h6 : cur = STATUS_SUSPENDED ∧ newS = STATUS_SUSPENDING
                            · rcases h6 with ⟨rfl, rfl⟩
                              cases suspNeg
                              · simp at h; subst h; exact .err_resume_not_negotiated acc
                              · simp at h; subst h; exact .request_resume acc
                            · have h6F : (cur == STATUS_SUSPENDED && newS == STATUS_SUSPENDING) = false := by
                                by_cases ha : cur = STATUS_SUSPENDED
                                · have hb : newS ≠ STATUS_SUSPENDING := fun hb => h6 ⟨ha, hb⟩
                                  simp [ha, beq_false_of_ne hb]
                                · simp [beq_false_of_ne ha]
                              simp only [h6F, Bool.false_eq_true, ↓reduceIte] at h; subst h
                              exact .err_invalid_sequence h0 hValid hCurNoNr hNewNoNr hMono hCurNoFail hNewNoFail
                                h1 h2 h3 h4 h5 h6
      · have hvbF : statusValidBits newS = false := Bool.eq_false_iff.mpr hvb
        simp only [hvbF, Bool.not_false, ↓reduceIte] at h; subst h
        exact .err_undefined_bits h0 (fun hv => hvb ((hValidIff newS).mpr hv))
  · intro hRel
    cases hRel with
    | reset _ _ _ => rfl
    | err_undefined_bits hNz hUndef =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hvbF : statusValidBits newS = false :=
        Bool.eq_false_iff.mpr (fun hv => hUndef ((hValidIff newS).mp hv))
      simp [validateStatusWrite, h0F, hvbF]
    | err_driver_wrote_needs_reset hNz hValid hCurNoNr hNewNr =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hvbT : statusValidBits newS = true := (hValidIff newS).mpr hValid
      simp [validateStatusWrite, h0F, hvbT, hCurNoNr, hNewNr]
    | err_cleared_bit hNz hValid hNrOk hCleared =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hvbT : statusValidBits newS = true := (hValidIff newS).mpr hValid
      have hnrF : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
        rcases hNrOk with hc | hn
        · simp [hc]
        · simp [hn]
      have hclrT : ((newS &&& cur) != cur) = true := bne_iff_ne.mpr hCleared
      simp [validateStatusWrite, h0F, hvbT, hnrF, hclrT]
    | err_after_failed hNz hValid hNrOk hMono hCurFailed =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hvbT : statusValidBits newS = true := (hValidIff newS).mpr hValid
      have hnrF : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
        rcases hNrOk with hc | hn
        · simp [hc]
        · simp [hn]
      simp [validateStatusWrite, h0F, hvbT, hnrF, hMono, hCurFailed]
    | latch_failed hNz hValid hNrOk hMono hCurNoFail hNewFail hExact =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hvbT : statusValidBits newS = true := (hValidIff newS).mpr hValid
      have hnrF : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
        rcases hNrOk with hc | hn
        · simp [hc]
        · simp [hn]
      have hexT : (newS == (cur ||| VIRTIO_STATUS_FAILED)) = true := beq_iff_eq.mpr hExact
      simp [validateStatusWrite, h0F, hvbT, hnrF, hMono, hCurNoFail, hNewFail, hexT]
    | err_failed_with_extra_bits hNz hValid hNrOk hMono hCurNoFail hNewFail hNotExact =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hvbT : statusValidBits newS = true := (hValidIff newS).mpr hValid
      have hnrF : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
          statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET) = false := by
        rcases hNrOk with hc | hn
        · simp [hc]
        · simp [hn]
      have hexF : (newS == (cur ||| VIRTIO_STATUS_FAILED)) = false := beq_false_of_ne hNotExact
      simp [validateStatusWrite, h0F, hvbT, hnrF, hMono, hCurNoFail, hNewFail, hexF]
    | err_after_needs_reset hNz hValid hMono hCurNoFail hNewNoFail hCurNr =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hvbT : statusValidBits newS = true := (hValidIff newS).mpr hValid
      simp [validateStatusWrite, h0F, hvbT, hMono, hCurNoFail, hNewNoFail, hCurNr]
    | advance_ack acc suspNeg => cases acc <;> cases suspNeg <;> decide
    | advance_driver acc suspNeg => cases acc <;> cases suspNeg <;> decide
    | advance_features_ok suspNeg => cases suspNeg <;> decide
    | reject_features_ok suspNeg => cases suspNeg <;> decide
    | advance_driver_ok acc suspNeg => cases acc <;> cases suspNeg <;> decide
    | request_suspend acc => cases acc <;> decide
    | err_suspend_not_negotiated acc => cases acc <;> decide
    | request_resume acc => cases acc <;> decide
    | err_resume_not_negotiated acc => cases acc <;> decide
    | err_invalid_sequence hNz hValid hCurNoNr hNewNoNr hMono hCurNoFail hNewNoFail h1 h2 h3 h4 h5 h6 =>
      have h0F : (newS == 0) = false := beq_false_of_ne hNz
      have hvbT : statusValidBits newS = true := (hValidIff newS).mpr hValid
      have h1F : (cur == 0 && newS == STATUS_INIT_ACK) = false := by
        by_cases ha : cur = 0
        · have hb : newS ≠ STATUS_INIT_ACK := fun hb => h1 ⟨ha, hb⟩
          simp [ha, beq_false_of_ne hb]
        · simp [beq_false_of_ne ha]
      have h2F : (cur == STATUS_INIT_ACK && newS == STATUS_INIT_DRIVER) = false := by
        by_cases ha : cur = STATUS_INIT_ACK
        · have hb : newS ≠ STATUS_INIT_DRIVER := fun hb => h2 ⟨ha, hb⟩
          simp [ha, beq_false_of_ne hb]
        · simp [beq_false_of_ne ha]
      have h3F : (cur == STATUS_INIT_DRIVER && newS == STATUS_INIT_FEATURES_OK) = false := by
        by_cases ha : cur = STATUS_INIT_DRIVER
        · have hb : newS ≠ STATUS_INIT_FEATURES_OK := fun hb => h3 ⟨ha, hb⟩
          simp [ha, beq_false_of_ne hb]
        · simp [beq_false_of_ne ha]
      have h4F : (cur == STATUS_INIT_FEATURES_OK && newS == STATUS_INIT_DRIVER_OK) = false := by
        by_cases ha : cur = STATUS_INIT_FEATURES_OK
        · have hb : newS ≠ STATUS_INIT_DRIVER_OK := fun hb => h4 ⟨ha, hb⟩
          simp [ha, beq_false_of_ne hb]
        · simp [beq_false_of_ne ha]
      have h5F : (cur == STATUS_INIT_DRIVER_OK && newS == STATUS_SUSPENDING) = false := by
        by_cases ha : cur = STATUS_INIT_DRIVER_OK
        · have hb : newS ≠ STATUS_SUSPENDING := fun hb => h5 ⟨ha, hb⟩
          simp [ha, beq_false_of_ne hb]
        · simp [beq_false_of_ne ha]
      have h6F : (cur == STATUS_SUSPENDED && newS == STATUS_SUSPENDING) = false := by
        by_cases ha : cur = STATUS_SUSPENDED
        · have hb : newS ≠ STATUS_SUSPENDING := fun hb => h6 ⟨ha, hb⟩
          simp [ha, beq_false_of_ne hb]
        · simp [beq_false_of_ne ha]
      simp [validateStatusWrite, h0F, hvbT, hCurNoNr, hNewNoNr, hMono, hCurNoFail, hNewNoFail,
        h1F, h2F, h3F, h4F, h5F, h6F]

/-- **Target Theorem 1a (Lifecycle Monotonicity)**:
    Every accepted forward `validateStatusWrite` step follows strictly one of the four
    canonical OASIS §3.1.1 initialization transitions, preserves all previously set bits,
    and requires device feature acceptance when latching `FEATURES_OK`. -/
theorem T_lifecycle_status_monotonic
    {cur newS next : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .advanced next) :
    ValidForwardStep cur next ∧
    (next &&& cur) = cur ∧
    (next = STATUS_INIT_FEATURES_OK → acc = true) := by
  have hRel := (validateStatusWrite_iff_rel cur newS acc suspNeg (.advanced next)).mp h
  cases hRel with
  | advance_ack =>
    exact ⟨Or.inl ⟨rfl, rfl⟩, rfl, fun hEq => by
      simp [STATUS_INIT_ACK, STATUS_INIT_FEATURES_OK, VIRTIO_STATUS_ACKNOWLEDGE,
        VIRTIO_STATUS_DRIVER, VIRTIO_STATUS_FEATURES_OK] at hEq⟩
  | advance_driver =>
    exact ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), rfl, fun hEq => by
      simp [STATUS_INIT_DRIVER, STATUS_INIT_FEATURES_OK, VIRTIO_STATUS_ACKNOWLEDGE,
        VIRTIO_STATUS_DRIVER, VIRTIO_STATUS_FEATURES_OK] at hEq⟩
  | advance_features_ok =>
    exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), rfl, fun _ => rfl⟩
  | advance_driver_ok =>
    exact ⟨Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)), rfl, fun hEq => by
      simp [STATUS_INIT_DRIVER_OK, STATUS_INIT_FEATURES_OK, VIRTIO_STATUS_ACKNOWLEDGE,
        VIRTIO_STATUS_DRIVER, VIRTIO_STATUS_FEATURES_OK, VIRTIO_STATUS_DRIVER_OK] at hEq⟩

/-- Helper: `.failedLatched nextStatus` always equals `cur ||| VIRTIO_STATUS_FAILED`. -/
theorem validateStatusWrite_failedLatched_eq
    {cur newS next : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .failedLatched next) :
    next = (cur ||| VIRTIO_STATUS_FAILED) := by
  cases (validateStatusWrite_iff_rel cur newS acc suspNeg (.failedLatched next)).mp h with
  | latch_failed _ _ _ _ _ _ hExact => exact hExact

/-- Helper: `.featuresOkRejected nextStatus` leaves `status` equal to `cur`. -/
theorem validateStatusWrite_featuresOkRejected_eq
    {cur newS next : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .featuresOkRejected next) :
    next = cur := by
  cases (validateStatusWrite_iff_rel cur newS acc suspNeg (.featuresOkRejected next)).mp h
  rfl

/-- Helper: `.suspendRequested nextStatus` implies `cur = STATUS_INIT_DRIVER_OK`,
    `nextStatus = STATUS_SUSPENDING`, and `suspNeg = true` (§3.4). -/
theorem validateStatusWrite_suspendRequested_eq
    {cur newS next : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .suspendRequested next) :
    cur = STATUS_INIT_DRIVER_OK ∧ next = STATUS_SUSPENDING ∧ suspNeg = true := by
  cases (validateStatusWrite_iff_rel cur newS acc suspNeg (.suspendRequested next)).mp h
  exact ⟨rfl, rfl, rfl⟩

/-- Helper: `.resumeRequested nextStatus` implies `cur = STATUS_SUSPENDED`,
    `nextStatus = STATUS_SUSPENDING`, and `suspNeg = true` (§3.4). -/
theorem validateStatusWrite_resumeRequested_eq
    {cur newS next : Nat} {acc suspNeg : Bool}
    (h : validateStatusWrite cur newS acc suspNeg = .resumeRequested next) :
    cur = STATUS_SUSPENDED ∧ next = STATUS_SUSPENDING ∧ suspNeg = true := by
  cases (validateStatusWrite_iff_rel cur newS acc suspNeg (.resumeRequested next)).mp h
  exact ⟨rfl, rfl, rfl⟩

/-- Writing `0` to `validateStatusWrite` ALWAYS produces `.reset` from any status. -/
theorem validateStatusWrite_zero_always_resets (cur : Nat) (acc : Bool) (suspNeg : Bool := false) :
    validateStatusWrite cur 0 acc suspNeg = .reset := by
  simp [validateStatusWrite]

/-- Once `FAILED` is set, no non-zero status write can advance or latch again (§2.1.1). -/
theorem T_lifecycle_failed_blocks_progress
    {cur newS : Nat} {acc suspNeg : Bool}
    (hFailed : statusHasBit cur VIRTIO_STATUS_FAILED = true)
    (hNonZero : newS ≠ 0) :
    ∃ err, validateStatusWrite cur newS acc suspNeg = .rejected err := by
  unfold validateStatusWrite
  have hne : (newS == 0) = false := beq_false_of_ne hNonZero
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  by_cases h1 : (!statusValidBits newS) = true
  · simp only [h1, ↓reduceIte]; exact ⟨_, rfl⟩
  · simp only [h1]
    by_cases h2 : (!statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET &&
        statusHasBit newS VIRTIO_STATUS_DEVICE_NEEDS_RESET) = true
    · simp only [h2, ↓reduceIte]; exact ⟨_, rfl⟩
    · simp only [h2]
      by_cases h3 : ((newS &&& cur) != cur) = true
      · simp only [h3, ↓reduceIte]; exact ⟨_, rfl⟩
      · simp only [h3, hFailed, ↓reduceIte]; exact ⟨_, rfl⟩

/-- Once `DEVICE_NEEDS_RESET` is set, no forward status transition is permitted (§2.1.1). -/
theorem T_lifecycle_needsReset_blocks_forward
    {cur newS next : Nat} {acc suspNeg : Bool}
    (hNr : statusHasBit cur VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
    validateStatusWrite cur newS acc suspNeg ≠ .advanced next := by
  intro hAdv
  have ⟨hStep, _, _⟩ := T_lifecycle_status_monotonic hAdv
  rcases hStep with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
    simp [statusHasBit, STATUS_INIT_ACK, STATUS_INIT_DRIVER, STATUS_INIT_FEATURES_OK,
      VIRTIO_STATUS_ACKNOWLEDGE, VIRTIO_STATUS_DRIVER, VIRTIO_STATUS_FEATURES_OK,
      VIRTIO_STATUS_DEVICE_NEEDS_RESET] at hNr

/-- **Target Theorem 1b (Complete Lifecycle Reset)**:
    Writing `0` to status resets the transport-agnostic lifecycle FSM to `initLifecycleState`,
    clearing `status`, `driverFeatures`, `featuresLocked`, `configChangePending`,
    `suspendTransition`, and `deferredConfigChange`. -/
theorem T_lifecycle_reset_complete (cfg : LifecycleConfig) (st : LifecycleState) :
    stepLifecycle cfg st (.writeStatus 0) = .ok initLifecycleState := by
  simp [stepLifecycle, validateStatusWrite_zero_always_resets]

/-- Setting `DEVICE_NEEDS_RESET` while `DRIVER_OK` is set latches bit 6 AND sets
    `configChangePending = true` (§2.1.2). -/
theorem T_lifecycle_needsReset_notifies_when_driver_ok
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
  · simp only [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, nat_or_64_and_64]
    decide
  · simp [hDrvOk]

/-- **Feature Lock-In Invariant (§2.2, §3.1.1 step 5, §6)**:
    Inductive invariant of the lifecycle FSM asserting that whenever `featuresLocked` is true,
    the negotiated `driverFeatures` satisfy modern `VIRTIO_F_VERSION_1`, subset-of-offered,
    transport restrictions (including `cfg.sriovCap` PCI capability gating), and feature dependencies. -/
@[expose] def LifecycleInv (cfg : LifecycleConfig) (st : LifecycleState) : Prop :=
  (statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true → st.featuresLocked = true) ∧
  (st.featuresLocked = true →
    deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap = true ∧
    driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures cfg.featureDeps cfg.sriovCap = true)

theorem initLifecycleState_inv (cfg : LifecycleConfig) :
    LifecycleInv cfg initLifecycleState := by
  constructor
  · intro h; simp [initLifecycleState, statusHasBit, VIRTIO_STATUS_FEATURES_OK] at h
  · intro h; simp [initLifecycleState] at h

theorem stepLifecycle_preserves_inv (cfg : LifecycleConfig) {st : LifecycleState}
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
          simpa [statusHasBit, VIRTIO_STATUS_FAILED, VIRTIO_STATUS_FEATURES_OK, nat_or_128_and_8] using hF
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
        simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, nat_or_64_and_8] using hF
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
            simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, nat_or_64_and_8] using hF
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
            simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, nat_or_64_and_8] using hF
          exact hFeatLock hOldF
        · exact hValid
      · simp only [↓reduceIte, LifecycleOutcome.state]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        exact ⟨fun _ => hFeatLock hOldF, hValid⟩
    · exact ⟨hFeatLock, hValid⟩

/-- Trace-level preservation of `LifecycleInv` across any `runLifecycleTrace` sequence (§2.1–§3.4). -/
theorem T_lifecycle_trace_preserves_inv (cfg : LifecycleConfig) (acts : List LifecycleAction) :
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
theorem classifyStatus_init_ladder :
    classifyStatus 0 = .reset ∧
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
theorem T_lifecycle_features_immutable_once_locked
    (cfg : LifecycleConfig) (st : LifecycleState) (sel word : Nat)
    (hLocked : st.featuresLocked = true) :
    stepLifecycle cfg st (.writeDriverFeatureWord sel word) =
      .rejected (.featureWriteNotAllowed st.status) st := by
  simp [stepLifecycle, hLocked]

/-! ## 2b. Bidirectional `exec ↔ decl` Feature & Lifecycle Equivalences and `sriovCap` Proofs -/

/-- Exact `exec ↔ decl` equivalence for `featureDepsSatisfied` (§2.2.1, §2.2.2). -/
theorem featureDepsSatisfied_iff (mask : Nat) (deps : List FeatureDep) :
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
theorem deviceOfferedFeaturesValid_iff
    (kind : TransportKind) (offered : Nat) (deps : List FeatureDep) (sriovCap : Bool) :
    deviceOfferedFeaturesValid kind offered deps sriovCap = true ↔
      DeviceOfferedFeaturesProp kind offered deps sriovCap := by
  unfold deviceOfferedFeaturesValid featureMaskTransportValid
  simp only [Bool.and_eq_true, beq_iff_eq, featureDepsSatisfied_iff]
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

/-- Exact `exec ↔ decl` equivalence for `driverAcceptedFeaturesValid` (§2.2.1, §6.1). -/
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

/-- **PCI SR-IOV Capability Gate (§6)**:
    A PCI device WITHOUT a PCI SR-IOV capability structure (`sriovCap = false`) MUST NOT offer
    `VIRTIO_F_SR_IOV`, and a driver MUST NOT negotiate `VIRTIO_F_SR_IOV` on it. -/
theorem pci_without_sriov_cap_forbids_sriov (offered accepted : Nat) (deps : List FeatureDep) :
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

/-- Independent consequence theorem on `DeviceOfferedFeaturesProp` and `DriverAcceptedFeaturesProp`
    refuting missing `VIRTIO_F_VERSION_1`, unoffered feature acceptance, broken dependencies,
    MMIO PCI-only bits, and PCI `SR_IOV` without SR-IOV capability (§2.2, §6). -/
theorem feature_props_consequences :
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
theorem T_lifecycle_suspend_requires_feature (acc : Bool) :
    validateStatusWrite STATUS_INIT_DRIVER_OK STATUS_SUSPENDING acc false =
      .rejected (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING) ∧
    validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING acc false =
      .rejected (.suspendNotNegotiated STATUS_SUSPENDED STATUS_SUSPENDING) := by
  cases acc <;> decide

/-- §3.4.2 (`dev-device-suspend#967db59e`): Any driver attempt to set `SUSPEND` before
    the device has completed initialization (`DRIVER_OK`) is rejected/ignored regardless
    of feature acceptance or `VIRTIO_F_SUSPEND` negotiation. -/
theorem T_lifecycle_suspend_ignored_before_driver_ok
    {cur : Nat} (acc suspNeg : Bool)
    (hPre : cur = 0 ∨ cur = STATUS_INIT_ACK ∨ cur = STATUS_INIT_DRIVER ∨ cur = STATUS_INIT_FEATURES_OK) :
    ∃ err, validateStatusWrite cur (cur ||| VIRTIO_STATUS_SUSPEND) acc suspNeg = .rejected err := by
  rcases hPre with rfl | rfl | rfl | rfl <;> cases acc <;> cases suspNeg <;>
    exact ⟨_, rfl⟩

/-- §3.4: Complete Device Suspend & Resume lifecycle roundtrip:
    `DRIVER_OK` → write `SUSPEND` (`STATUS_SUSPENDING`) → `deviceCompleteSuspend true` (`STATUS_SUSPENDED`)
    → write `DRIVER_OK` (`STATUS_SUSPENDING`, resuming) → `deviceCompleteResume true` (`STATUS_INIT_DRIVER_OK`). -/
theorem T_lifecycle_suspend_resume_roundtrip
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hDok : st.status = STATUS_INIT_DRIVER_OK)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st (.writeStatus STATUS_SUSPENDING)
    let o2 := stepLifecycle cfg o1.state (.deviceCompleteSuspend true)
    let o3 := stepLifecycle cfg o2.state (.writeStatus STATUS_SUSPENDING)
    let o4 := stepLifecycle cfg o3.state (.deviceCompleteResume true)
    o1.state.status = STATUS_SUSPENDING ∧
    o1.state.suspendTransition = .suspending ∧
    o2.state.status = STATUS_SUSPENDED ∧
    o2.state.suspendTransition = .none ∧
    o3.state.status = STATUS_SUSPENDING ∧
    o3.state.suspendTransition = .resuming ∧
    o4.state.status = STATUS_INIT_DRIVER_OK ∧
    o4.state.suspendTransition = .none := by
  have hVal1 : ∀ b, validateStatusWrite STATUS_INIT_DRIVER_OK STATUS_SUSPENDING b true =
      .suspendRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  have hVal2 : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hDok, hLocked, hFeat, hVal1, hVal2]

/-- §3.4.2: Failing to suspend or failing to resume MUST set `DEVICE_NEEDS_RESET`
    and signal a configuration-change notification. -/
theorem T_lifecycle_suspend_resume_failure_sets_needs_reset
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

/-- §3.4.2 (`AMB-22`): A configuration change occurring while suspended (`STATUS_SUSPENDED`)
    MUST NOT raise `configChangePending` immediately; instead it is latched in
    `deferredConfigChange` and delivered upon successful resume. -/
theorem T_lifecycle_suspend_defers_config_change_until_resume
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hSusp : st.status = STATUS_SUSPENDED)
    (hClean : st.configChangePending = false)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st .deviceConfigChange
    let o2 := stepLifecycle cfg o1.state (.writeStatus STATUS_SUSPENDING)
    let o3 := stepLifecycle cfg o2.state (.deviceCompleteResume true)
    o1.state.configChangePending = false ∧
    o1.state.deferredConfigChange = true ∧
    o3.state.status = STATUS_INIT_DRIVER_OK ∧
    o3.state.configChangePending = true ∧
    o3.state.deferredConfigChange = false := by
  have hNotLive : isDeviceLive STATUS_SUSPENDED = false := by decide
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hSusp, hClean, hLocked, hFeat, hNotLive, hDef, hValRes]

/-- §3.4.2: A configuration change occurring during the `.suspending` drain window
    (`STATUS_SUSPENDING`, `suspendTransition = .suspending`) is NOT silently dropped; it is
    latched in `deferredConfigChange`, survives `deviceCompleteSuspend true`, and is delivered
    upon `deviceCompleteResume true`. -/
theorem T_lifecycle_suspending_defers_config_change_until_resume
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending)
    (hClean : st.configChangePending = false)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true) :
    let o1 := stepLifecycle cfg st .deviceConfigChange
    let o2 := stepLifecycle cfg o1.state (.deviceCompleteSuspend true)
    let o3 := stepLifecycle cfg o2.state (.writeStatus STATUS_SUSPENDING)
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
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp [stepLifecycle, LifecycleOutcome.state, hStatus, hTrans, hClean, hLocked, hFeat,
    hNotLive, hDef, hValRes]

/-- §3.4.1 / §3.4.2: Whenever `SUSPEND` is set (`STATUS_SUSPENDING` or `STATUS_SUSPENDED`),
    the device is NOT live (`isDeviceLive = false`) and driver Configuration Space writes
    and feature writes are blocked (`canWriteConfigSpace = false`, `canWriteDriverFeatures = false`). -/
theorem T_lifecycle_suspend_blocks_live_and_config_writes
    {s : Nat} (hSusp : statusHasBit s VIRTIO_STATUS_SUSPEND = true) :
    isDeviceLive s = false ∧
    canWriteConfigSpace s = false ∧
    canWriteDriverFeatures s = false := by
  simp [isDeviceLive, canWriteConfigSpace, canWriteDriverFeatures, hSusp]

/-- §2.1 / §3.4: `isDeviceLive` is always `false` whenever `FAILED` or `DEVICE_NEEDS_RESET` is set. -/
theorem T_isDeviceLive_false_of_failed_or_needs_reset {s : Nat}
    (h : statusHasBit s VIRTIO_STATUS_FAILED = true ∨
      statusHasBit s VIRTIO_STATUS_DEVICE_NEEDS_RESET = true) :
    isDeviceLive s = false := by
  rcases h with hF | hNR
  · simp [isDeviceLive, hF]
  · simp [isDeviceLive, hNR]

/-- §3.4: `classifyStatus` maps `STATUS_SUSPENDING` to `.suspending` and `STATUS_SUSPENDED` to `.suspended`. -/
theorem T_classifyStatus_suspend :
    classifyStatus STATUS_SUSPENDING = .suspending ∧
    classifyStatus STATUS_SUSPENDED = .suspended := by
  decide

/-- §3.4.2 (`dev-device-suspend#967db59e`): `stepLifecycle` rejects any `SUSPEND` status write
    when `VIRTIO_F_SUSPEND` is not negotiated or before `DRIVER_OK` is set. -/
theorem T_stepLifecycle_suspend_rejected_unnegotiated_or_preinit
    (cfg : LifecycleConfig) (st : LifecycleState)
    (hCase : (st.status = STATUS_INIT_DRIVER_OK ∧ hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = false) ∨
      (st.status = 0 ∨ st.status = STATUS_INIT_ACK ∨ st.status = STATUS_INIT_DRIVER ∨
        st.status = STATUS_INIT_FEATURES_OK)) :
    ∃ err, stepLifecycle cfg st (.writeStatus (st.status ||| VIRTIO_STATUS_SUSPEND)) = .rejected err st := by
  unfold stepLifecycle
  dsimp only
  rcases hCase with ⟨hDok, hNoF⟩ | hPre
  · have hVal : ∀ b, validateStatusWrite STATUS_INIT_DRIVER_OK
        (STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_SUSPEND) b false =
        .rejected (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING) := fun b => by
      cases b <;> decide
    simp [hDok, hNoF, hVal]
  · obtain ⟨err, hErr⟩ := T_lifecycle_suspend_ignored_before_driver_ok
      (deviceOfferedFeaturesValid cfg.kind cfg.offeredFeatures cfg.featureDeps cfg.sriovCap &&
        driverAcceptedFeaturesValid cfg.kind cfg.offeredFeatures st.driverFeatures
          cfg.featureDeps cfg.sriovCap)
      (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) hPre
    rw [hErr]
    exact ⟨.statusError err, rfl⟩

/-- §6: `VIRTIO_F_SUSPEND` (bit 43) is a transport-common modern feature allowed on BOTH
    PCI and MMIO transports alongside `VIRTIO_F_VERSION_1`. -/
theorem T_suspend_feature_allowed_on_pci_and_mmio :
    let feats := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_SUSPEND
    deviceOfferedFeaturesValid .pci feats [] false = true ∧
    driverAcceptedFeaturesValid .pci feats feats [] false = true ∧
    deviceOfferedFeaturesValid .mmio feats [] false = true ∧
    driverAcceptedFeaturesValid .mmio feats feats [] false = true := by
  decide

/-! ## 3. Device Configuration Space & Generation Counter Proofs (§2.5) -/

/-- Exact `exec ↔ decl` equivalence for `ConfigSpaceState.accessValid` (§4.1.3.1, §4.2.2.2). -/
theorem configAccessValid_iff (cs : ConfigSpaceState) (offset width : Nat) :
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
theorem configReadLE?_isSome_iff_accessValid (cs : ConfigSpaceState) (offset width : Nat) :
    (cs.readLE? offset width).isSome = true ↔ cs.AccessValidProp offset width := by
  rw [← configAccessValid_iff]
  unfold ConfigSpaceState.readLE?
  cases hv : cs.accessValid offset width with
  | false => simp
  | true =>
    have hp := (configAccessValid_iff cs offset width).mp hv
    rcases hp with ⟨hw, _, hbd⟩
    rcases hw with rfl | rfl | rfl
    · simp [List.getElem?_eq_getElem (by omega : offset < cs.bytes.length)]
    · simp [List.getElem?_eq_getElem (by omega : offset < cs.bytes.length),
        List.getElem?_eq_getElem (by omega : offset + 1 < cs.bytes.length)]
    · simp [List.getElem?_eq_getElem (by omega : offset < cs.bytes.length),
        List.getElem?_eq_getElem (by omega : offset + 1 < cs.bytes.length),
        List.getElem?_eq_getElem (by omega : offset + 2 < cs.bytes.length),
        List.getElem?_eq_getElem (by omega : offset + 3 < cs.bytes.length)]

/-- §4.1.3.1 / §4.2.2.2: `ConfigSpaceState.writeLE?` succeeds iff `AccessValidProp` holds. -/
theorem configWriteLE?_isSome_iff_accessValid (cs : ConfigSpaceState) (offset width val : Nat) :
    (cs.writeLE? offset width val).isSome = true ↔ cs.AccessValidProp offset width := by
  rw [← configAccessValid_iff]
  unfold ConfigSpaceState.writeLE?
  cases hv : cs.accessValid offset width with
  | false => simp
  | true =>
    have hp := (configAccessValid_iff cs offset width).mp hv
    rcases hp with ⟨hw, _, _⟩
    rcases hw with rfl | rfl | rfl <;> simp

/-- Independent consequence theorem on `ConfigSpaceState.AccessValidProp` rejecting unaligned,
    wrong-width, and out-of-bounds accesses (§4.1.3.1, §4.2.2.2). -/
theorem configAccessValid_rejects_misaligned_and_bad_width :
    let cs8 : ConfigSpaceState := ConfigSpaceState.init 8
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
theorem configSnapshotConsistentCheck_iff (genBefore genAfter : Nat) :
    configSnapshotConsistentCheck genBefore genAfter = true ↔
      ConfigSnapshotConsistent genBefore genAfter := by
  unfold configSnapshotConsistentCheck ConfigSnapshotConsistent
  simp [beq_iff_eq]

/-- Every successful `ConfigSpaceState.deviceUpdate?` strictly increments `generation`
    and preserves `bytes.length` (§2.5.1). -/
theorem T_config_deviceUpdate_bumps_generation
    {cs cs' : ConfigSpaceState} {offset : Nat} {newBytes : List UInt8}
    (h : cs.deviceUpdate? offset newBytes = some cs') :
    cs'.generation = cs.generation + 1 ∧ cs'.bytes.length = cs.bytes.length := by
  unfold ConfigSpaceState.deviceUpdate? at h
  split at h
  · rename_i hLen
    cases h
    refine ⟨rfl, ?_⟩
    simp only [ConfigSpaceState.writeBytesAt, List.length_append, List.length_take, List.length_drop]
    omega
  · cases h

/-- If a sequence of `deviceUpdate?` transitions leaves `generation` equal before and after,
    zero device updates occurred and `bytes` are identically unchanged (§2.5.1). -/
theorem T_config_generation_unchanged_implies_no_update
    {cs0 cs1 : ConfigSpaceState} {updates : List (Nat × List UInt8)}
    (hRun : updates.foldl (fun cur u => (cur.deviceUpdate? u.1 u.2).getD cur) cs0 = cs1)
    (hGen : ConfigSpaceState.atomicReadConsistent cs0 cs1 = true) :
    cs1.bytes = cs0.bytes := by
  have hMono : ∀ (us : List (Nat × List UInt8)) (c : ConfigSpaceState),
      c.generation ≤ (us.foldl (fun cur u => (cur.deviceUpdate? u.1 u.2).getD cur) c).generation ∧
      ((us.foldl (fun cur u => (cur.deviceUpdate? u.1 u.2).getD cur) c).generation = c.generation →
        (us.foldl (fun cur u => (cur.deviceUpdate? u.1 u.2).getD cur) c).bytes = c.bytes) := by
    intro us
    induction us with
    | nil => intro c; exact ⟨Nat.le_refl _, fun _ => rfl⟩
    | cons u rest ih =>
      intro c
      simp only [List.foldl_cons]
      cases hStep : c.deviceUpdate? u.1 u.2 with
      | none =>
        simp only [Option.getD_none]
        exact ih c
      | some c' =>
        simp only [Option.getD_some]
        have ⟨hBump, _⟩ := T_config_deviceUpdate_bumps_generation hStep
        have ⟨hRestLe, _⟩ := ih c'
        constructor
        · omega
        · intro hEq; omega
  have ⟨_, hEqBytes⟩ := hMono updates cs0
  rw [hRun] at hEqBytes
  unfold ConfigSpaceState.atomicReadConsistent at hGen
  simp only [beq_iff_eq] at hGen
  exact hEqBytes hGen.symm

/-- Monotonicity contract for a step-indexed configuration-space trace (§2.5.1, §4.1.4.3.1, §4.2.2):
    `generation` is non-decreasing over time, and any byte change strictly increments `generation`. -/
structure MonotonicConfigTrace (trace : StepIdx → ConfigSpaceState) : Prop where
  gen_mono : ∀ t1 t2, t1 ≤ t2 → (trace t1).generation ≤ (trace t2).generation
  change_increments_gen : ∀ t1 t2, t1 ≤ t2 →
    (trace t1).bytes ≠ (trace t2).bytes → (trace t1).generation < (trace t2).generation

private theorem readConfigSeqAt_const_step_irrel
    (snap : ConfigSpaceState) :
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
    (trace : StepIdx → ConfigSpaceState)
    (snap : ConfigSpaceState) :
    ∀ (reqs : List (Nat × Nat)) (t : StepIdx),
      (∀ i, i < reqs.length → (trace (t + i)).bytes = snap.bytes) →
      readConfigSeqAt trace t reqs = readConfigSeqAt (fun _ => snap) 0 reqs
  | [], _t, _h => rfl
  | (off, w) :: rest, t, h => by
    unfold readConfigSeqAt
    have h0 : (trace t).bytes = snap.bytes := by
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
    For any `MonotonicConfigTrace trace`, if `readConfigSnapshotLoop` returns
    `some (vals, tStart, tEnd)` and fewer than `256` (PCI `u8`) / `2^32` (MMIO `u32`) mutations
    occurred between `tStart` and `tEnd`, then:
    1. `(trace t).bytes = (trace tStart).bytes` at EVERY intermediate read step `t ∈ [tStart, tEnd]`, and
    2. `vals` is identical to reading `reqs` atomically from the single snapshot `trace tStart`. -/
theorem readConfigSnapshotLoop_atomic_snapshot_sound
    (kind : TransportKind)
    (trace : StepIdx → ConfigSpaceState)
    (reqs : List (Nat × Nat))
    (hMono : MonotonicConfigTrace trace) :
    ∀ (fuel : Nat) (t0 : StepIdx) (vals : List Nat) (tStart tEnd : StepIdx),
      readConfigSnapshotLoop kind trace reqs fuel t0 = some (vals, tStart, tEnd) →
      (trace tEnd).generation - (trace tStart).generation <
        (match kind with | .pci => PCI_CONFIG_GEN_MOD | .mmio => MMIO_CONFIG_GEN_MOD) →
      tEnd = tStart + 1 + reqs.length ∧
      (∀ t, tStart ≤ t ∧ t ≤ tEnd → (trace t).bytes = (trace tStart).bytes) ∧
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
          ((trace t0).exposedGeneration kind)
          ((trace (t0 + 1 + reqs.length)).exposedGeneration kind) with
      | false =>
        simp only [hcons, Bool.false_eq_true, ↓reduceIte] at hloop
        exact ih (t0 + 1 + reqs.length + 1) vals tStart tEnd hloop hnoWrap
      | true =>
        simp only [hcons, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hloop
        rcases hloop with ⟨hvals, htStart, htEnd⟩
        subst hvals htStart htEnd
        rw [configSnapshotConsistentCheck_iff] at hcons
        unfold ConfigSnapshotConsistent ConfigSpaceState.exposedGeneration at hcons
        have hle_end : (trace t0).generation ≤ (trace (t0 + 1 + reqs.length)).generation :=
          hMono.gen_mono t0 (t0 + 1 + reqs.length) (by rw [Nat.add_assoc]; exact Nat.le_add_right t0 _)
        have hgen_eq : (trace (t0 + 1 + reqs.length)).generation = (trace t0).generation := by
          cases kind with
          | pci =>
            dsimp [PCI_CONFIG_GEN_MOD] at hcons hnoWrap
            omega
          | mmio =>
            dsimp [MMIO_CONFIG_GEN_MOD, U32_MOD] at hcons hnoWrap
            omega
        have hbytes_const : ∀ t, t0 ≤ t ∧ t ≤ t0 + 1 + reqs.length →
            (trace t).bytes = (trace t0).bytes := by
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
    and advancing `generation` from `0` to `1`, then stabilizing),
    1. Single-pass `fuel = 1` REJECTS the torn hybrid read (`2 + 3 * 2^32`), returning `none`.
    2. Two-pass `fuel = 2` retries and returns the exact post-mutation atomic 64-bit value
       `4 + 3 * 2^32`. -/
theorem readConfigU64Snapshot_rejects_torn_pass_and_recovers_on_retry (kind : TransportKind) :
    let snapOld : ConfigSpaceState := { bytes := encodeU64LE (2 + 1 * U32_MOD), generation := 0 }
    let snapNew : ConfigSpaceState := { bytes := encodeU64LE (4 + 3 * U32_MOD), generation := 1 }
    let trace : StepIdx → ConfigSpaceState := fun t => if t ≤ 1 then snapOld else snapNew
    readConfigU64Snapshot kind trace 0 1 0 = none ∧
    readConfigU64Snapshot kind trace 0 2 0 = some (4 + 3 * U32_MOD, 4, 7) := by
  cases kind <;> decide

/-- **Sharpness of the 8-bit PCI `config_generation` `< 256` Non-Wrap Window (§4.1.4.3.1)**:
    `256` blind configuration mutations wrap PCI's 8-bit `exposedGeneration .pci` back to its
    initial value while MMIO's 32-bit `exposedGeneration .mmio` advances cleanly by `256`. -/
theorem pci_generation_wraps_at_256_while_mmio_distinguishes (cs : ConfigSpaceState) :
    let cs256 : ConfigSpaceState := { cs with generation := cs.generation + 256 }
    cs256.exposedGeneration .pci = cs.exposedGeneration .pci ∧
    cs256.exposedGeneration .mmio ≠ cs.exposedGeneration .mmio := by
  intro cs256
  constructor
  · simp [cs256, ConfigSpaceState.exposedGeneration, PCI_CONFIG_GEN_MOD]
  · simp [cs256, ConfigSpaceState.exposedGeneration, MMIO_CONFIG_GEN_MOD, U32_MOD]
    omega


/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.status.monotonic_init" refinement] validateStatusWrite_iff_rel
attribute [oasis "lifecycle.status.monotonic_init" refinement] stepLifecycle_iff_rel
attribute [oasis "lifecycle.status.monotonic_init" refinement] T_lifecycle_status_monotonic
attribute [oasis "lifecycle.status.monotonic_init" refinement] classifyStatus_init_ladder
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" refinement] validateStatusWrite_iff_rel
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" refinement] T_lifecycle_failed_blocks_progress
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" refinement] T_lifecycle_needsReset_blocks_forward
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" refinement] validateStatusWrite_failedLatched_eq
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" refinement] stepLifecycle_iff_rel
attribute [oasis "lifecycle.status.device_operational_and_needs_reset" refinement] T_lifecycle_needsReset_notifies_when_driver_ok
attribute [oasis "lifecycle.features.driver_subset_and_deps" refinement] driverAcceptedFeaturesValid_iff
attribute [oasis "lifecycle.features.driver_subset_and_deps" refinement] featureDepsSatisfied_iff
attribute [oasis "lifecycle.features.driver_subset_and_deps" refinement] T_mmio_forbids_pci_only_features
attribute [oasis "lifecycle.features.driver_subset_and_deps" refinement] feature_props_consequences
attribute [oasis "lifecycle.features.device_offered_and_features_ok" refinement] deviceOfferedFeaturesValid_iff
attribute [oasis "lifecycle.features.device_offered_and_features_ok" refinement] validateStatusWrite_iff_rel
attribute [oasis "lifecycle.features.device_offered_and_features_ok" refinement] validateStatusWrite_featuresOkRejected_eq
attribute [oasis "lifecycle.features.device_offered_and_features_ok" refinement] feature_props_consequences
attribute [oasis "lifecycle.features.immutable_after_features_ok" refinement] stepLifecycle_iff_rel
attribute [oasis "lifecycle.features.immutable_after_features_ok" refinement] T_lifecycle_features_immutable_once_locked
attribute [oasis "lifecycle.features.version_1_required" refinement] deviceOfferedFeaturesValid_iff
attribute [oasis "lifecycle.features.version_1_required" refinement] driverAcceptedFeaturesValid_iff
attribute [oasis "lifecycle.features.version_1_required" refinement] feature_props_consequences
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" refinement] deviceOfferedFeaturesValid_iff
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" refinement] driverAcceptedFeaturesValid_iff
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" refinement] pci_without_sriov_cap_forbids_sriov
attribute [oasis "lifecycle.features.sriov_pci_cap_gate" refinement] T_mmio_forbids_pci_only_features
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" refinement] decodeDriverNotify_ok_iff
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" refinement] decodeDriverNotify_mmio_forbids_notifConfigData
attribute [oasis "lifecycle.features.notif_config_data_transport_scope" refinement] T_mmio_forbids_pci_only_features
attribute [oasis "lifecycle.features.vq_feature_projection" refinement] driverAcceptedFeaturesValid_iff
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" refinement] validateStatusWrite_iff_rel
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" refinement] validateStatusWrite_zero_always_resets
attribute [oasis "lifecycle.reset.device_zero_and_quiesce" refinement] T_lifecycle_reset_complete
attribute [oasis "config.generation.atomic_snapshot_retry" refinement] configSnapshotConsistentCheck_iff
attribute [oasis "config.generation.atomic_snapshot_retry" refinement] readConfigSnapshotLoop_atomic_snapshot_sound
attribute [oasis "config.generation.atomic_snapshot_retry" refinement] readConfigU64Snapshot_rejects_torn_pass_and_recovers_on_retry
attribute [oasis "config.generation.device_bump_on_change" refinement] T_config_deviceUpdate_bumps_generation
attribute [oasis "config.generation.device_bump_on_change" refinement] T_config_generation_unchanged_implies_no_update
attribute [oasis "config.generation.device_bump_on_change" refinement] pci_generation_wraps_at_256_while_mmio_distinguishes
attribute [oasis "config.access.width_alignment_and_bounds" refinement] configAccessValid_iff
attribute [oasis "config.access.width_alignment_and_bounds" refinement] configReadLE?_isSome_iff_accessValid
attribute [oasis "config.access.width_alignment_and_bounds" refinement] configWriteLE?_isSome_iff_accessValid
attribute [oasis "config.access.width_alignment_and_bounds" witness] configAccessValid_rejects_misaligned_and_bad_width
attribute [oasis "lifecycle.status.failed_and_needs_reset_gates" refinement] T_isDeviceLive_false_of_failed_or_needs_reset
attribute [oasis "bridge.addr64.split_32bit_reassembly" refinement] assembleAddr64_lt_U64
attribute [oasis "bridge.addr64.split_32bit_reassembly" refinement] assembleAddr64_split_parts
attribute [oasis "pci.notify.width_and_payload_data" refinement] decodeDriverNotify_ok_iff
attribute [oasis "pci.notify.width_and_payload_data" refinement] decodeDriverNotify32_encodeDriverNotify32
attribute [oasis "pci.notify.width_and_payload_data" refinement] decodeDriverNotify_encodeSplitNotify32
attribute [oasis "pci.notify.width_and_payload_data" refinement] decodeDriverNotify_encodePackedNotify32
attribute [oasis "pci.notify.width_and_payload_data" witness] decodeDriverNotify_rejects_wrong_width_and_high_bits
attribute [oasis "pci.notify.notif_config_data_token" refinement] decodeDriverNotify_ok_iff
attribute [oasis "pci.notify.notif_config_data_token" refinement] decodeDriverNotify_vqOnly_roundtrip
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" refinement] validateStatusWrite_iff_rel
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" refinement] stepLifecycle_iff_rel
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" refinement] T_classifyStatus_suspend
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" refinement] T_lifecycle_suspend_requires_feature
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" refinement] T_lifecycle_suspend_resume_roundtrip
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" refinement] T_suspend_feature_allowed_on_pci_and_mmio
attribute [oasis "lifecycle.suspend.driver_quiescence" refinement] T_lifecycle_suspend_blocks_live_and_config_writes
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" refinement] validateStatusWrite_iff_rel
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" refinement] T_lifecycle_suspend_ignored_before_driver_ok
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" refinement] T_lifecycle_suspend_requires_feature
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" refinement] T_stepLifecycle_suspend_rejected_unnegotiated_or_preinit
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" refinement] stepLifecycle_iff_rel
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" refinement] T_lifecycle_suspend_defers_config_change_until_resume
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" refinement] T_lifecycle_suspending_defers_config_change_until_resume
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" refinement] T_lifecycle_suspend_blocks_live_and_config_writes
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" refinement] stepLifecycle_iff_rel
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" refinement] T_lifecycle_suspend_resume_roundtrip
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" refinement] T_lifecycle_suspend_resume_failure_sets_needs_reset

end LeanVirtio.Transport
