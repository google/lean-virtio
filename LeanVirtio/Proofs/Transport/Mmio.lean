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
# VirtIO 1.4 MMIO Transport Proofs (§4.2, §3.4)

Proves all Phase 2 target theorems for the VirtIO MMIO transport:
1. **Lifecycle monotonicity and complete reset** (`T_mmio_reset_complete`)
2. **Split-write, 32-bit truncation protection, and activation soundness**
   (`T_mmio_no_32bit_truncation_queue_size`, `T_mmio_no_32bit_truncation_status`,
   `T_mmio_no_32bit_truncation_queue_sel`, `T_mmio_split_write_order_independent`,
   `T_mmio_enable_implies_phase1a_layoutWF`)
3. **Post-enable immutability and resize safety** (`T_mmio_post_enable_immutable`,
   `T_mmio_trace_preserves_inv`, `T_mmio_resize_safety_bounds`)
-/

module

public import LeanVirtio.Proofs.Lifecycle
meta import LeanVirtio.Spec.Transport.Mmio
import LeanVirtio.Proofs.Virtqueue.Split.Layout
import LeanVirtio.Proofs.Virtqueue.Packed.Layout
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Transport

-- Literal §4.2.2 ABI check, also used to reduce concrete offsets in proofs.
private theorem mmioRegisterABI :
    mmioOffset .magicValue = 0x000 ∧
    mmioOffset .version = 0x004 ∧
    mmioOffset .deviceId = 0x008 ∧
    mmioOffset .vendorId = 0x00C ∧
    mmioOffset .deviceFeatures = 0x010 ∧
    mmioOffset .deviceFeaturesSel = 0x014 ∧
    mmioOffset .driverFeatures = 0x020 ∧
    mmioOffset .driverFeaturesSel = 0x024 ∧
    mmioOffset .queueSel = 0x030 ∧
    mmioOffset .queueSizeMax = 0x034 ∧
    mmioOffset .queueSize = 0x038 ∧
    mmioOffset .queueReady = 0x044 ∧
    mmioOffset .queueNotify = 0x050 ∧
    mmioOffset .interruptStatus = 0x060 ∧
    mmioOffset .interruptAck = 0x064 ∧
    mmioOffset .status = 0x070 ∧
    mmioOffset .queueDescLow = 0x080 ∧
    mmioOffset .queueDescHigh = 0x084 ∧
    mmioOffset .queueDriverLow = 0x090 ∧
    mmioOffset .queueDriverHigh = 0x094 ∧
    mmioOffset .queueDeviceLow = 0x0A0 ∧
    mmioOffset .queueDeviceHigh = 0x0A4 ∧
    mmioOffset .shmSel = 0x0AC ∧
    mmioOffset .shmLenLow = 0x0B0 ∧
    mmioOffset .shmLenHigh = 0x0B4 ∧
    mmioOffset .shmBaseLow = 0x0B8 ∧
    mmioOffset .shmBaseHigh = 0x0BC ∧
    mmioOffset .queueReset = 0x0C0 ∧
    mmioOffset .configGeneration = 0x0FC ∧
    mmioRegisterLayout.size = 0x100 := by decide

/-! ## 1. Inductive Safety & Conformance Invariant (`MmioInv`) -/

/-- Full inductive invariant for the VirtIO MMIO transport state machine (§4.2):
    1. Queue count remains fixed at `cfg.queueMaxSizes.length`.
    2. `FEATURES_OK` implies `featuresLocked = true` and valid modern MMIO features
       (including absence of PCI-only features `SR_IOV`, `NOTIF_CONFIG_DATA`, `ADMIN_VQ`).
    3. Every ready queue (`QueueReady = 1`) satisfies `q.sizeValueValid` and Phase 1a
       `VqConfig.layoutWF (q.toVqConfig st.driverFeatures) cfg.ram = true`. -/
@[expose] def MmioInv (cfg : MmioDeviceConfig) (st : MmioState) : Prop :=
  st.queues.length = cfg.queueMaxSizes.length ∧
  (statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true → st.featuresLocked = true) ∧
  (st.featuresLocked = true →
    deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps = true ∧
    driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps = true) ∧
  (∀ (i : Nat) (q : QueueSlotConfig), st.queues[i]? = some q → q.enabled = true →
    st.featuresLocked = true ∧
    q.sizeValueValid st.driverFeatures q.size = true ∧
    (q.toVqConfig st.driverFeatures).layoutWF cfg.ram = true)

theorem initMmioState_inv (cfg : MmioDeviceConfig) :
    MmioInv cfg (initMmioState cfg) := by
  refine ⟨initQueueSlots_length .mmio cfg.queueMaxSizes, ?_, ?_, ?_⟩
  · intro h; simp [initMmioState, statusHasBit, VIRTIO_STATUS_FEATURES_OK] at h
  · intro h; simp [initMmioState] at h
  · intro i q hq hEn
    have hDis := (initQueueSlots_all_disabled .mmio cfg.queueMaxSizes i hq).1
    simp [hDis] at hEn

theorem resetMmioState_inv (cfg : MmioDeviceConfig) (cs : ConfigSpaceState .mmio) :
    MmioInv cfg (resetMmioState cfg cs) := by
  simpa [resetMmioState, MmioInv] using initMmioState_inv cfg

/-! ## 2. Target Theorem 1: Complete Reset & 32-Bit Truncation Protection -/

/-- **Target Theorem 1 (MMIO Complete Reset, §2.4, §4.2.2.1)**:
    On any non-placeholder MMIO device (`cfg.deviceId ≠ 0`), writing `0` to `Status`
    (`0x070`, width 4) from ANY MMIO state restores status, feature negotiation, selectors,
    `SHMSel`, `InterruptStatus`, `queueSelect`, `activated`, and all queue
    `QueueReady`/`QueueReset`/size/ring addresses to clean initial defaults. -/
theorem T_mmio_reset_complete (cfg : MmioDeviceConfig) (st : MmioState)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER) :
    let out := stepMmio cfg st (.driver (.writeReg (mmioOffset .status) 4 0))
    out = .ok (resetMmioState cfg st.configSpace) ∧
    out.state.status = 0#8 ∧
    out.state.driverFeatures = 0 ∧
    out.state.featuresLocked = false ∧
    out.state.deviceFeaturesSelWritten = false ∧
    out.state.driverFeaturesSelWritten = false ∧
    out.state.shmSel = 0#32 ∧
    out.state.interruptStatus = 0#32 ∧
    out.state.queueSelect = 0#32 ∧
    out.state.activated = false ∧
    (∀ (i : Nat) (q : QueueSlotConfig), out.state.queues[i]? = some q →
      q.enabled = false ∧ q.resetting = false ∧ q.size = 0 ∧
      q.descAddr = 0#64 ∧ q.driverAreaAddr = 0#64 ∧ q.deviceAreaAddr = 0#64) := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hStep : stepMmio cfg st (.driver (.writeReg (mmioOffset .status) 4 0)) =
      .ok (resetMmioState cfg st.configSpace) := by
    simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF,
      validateStatusWrite_zero_always_resets]
  refine ⟨hStep, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · simp [hStep, MmioStepOutcome.state, resetMmioState, initMmioState]
  · intro i q hq
    simp only [hStep, MmioStepOutcome.state, resetMmioState, initMmioState] at hq
    have h := initQueueSlots_all_disabled .mmio cfg.queueMaxSizes i hq
    have hSz : q.size = 0 := by
      unfold initQueueSlots at hq
      rw [List.getElem?_zipWith] at hq
      cases hi1 : (List.range cfg.queueMaxSizes.length)[i]? with
      | none => simp [hi1] at hq
      | some idx =>
        cases hi2 : cfg.queueMaxSizes[i]? with
        | none => simp [hi1, hi2] at hq
        | some ms =>
          simp [hi1, hi2] at hq
          subst hq
          rfl
    refine ⟨h.1, h.2.1, hSz, ?_, ?_, ?_⟩
    · simp [QueueSlotConfig.descAddr, assembleAddr64, h.2.2.1, h.2.2.2.1]
    · simp [QueueSlotConfig.driverAreaAddr, assembleAddr64, h.2.2.2.2.1, h.2.2.2.2.2.1]
    · simp [QueueSlotConfig.deviceAreaAddr, assembleAddr64, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1]

/-- **32-Bit Truncation Protection on `QueueSize` (§4.2.2)**:
    Writing any 32-bit value `val` with `MAX_QUEUE_SIZE < val < 2^32` (for instance `0x10010`)
    to `QueueSize` is ALWAYS rejected rather than silently truncated to `val % 65536`. -/
theorem T_mmio_no_32bit_truncation_queue_size
    (cfg : MmioDeviceConfig) (st : MmioState) {q : QueueSlotConfig} {val : Nat}
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hq : st.queues[st.queueSelect.toNat]? = some q)
    (hMut : q.canMutateConfig st.status st.driverFeatures = true)
    (hHi : MAX_QUEUE_SIZE < val) (hU32 : val < U32_MOD) :
    stepMmio cfg st (.driver (.writeReg (mmioOffset .queueSize) 4 val)) =
      .rejected (.invalidQueueSize st.queueSelect.toNat val) st := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hNotEn : q.enabled = false := by
    unfold QueueSlotConfig.canMutateConfig at hMut
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hMut
    exact hMut.1.1.1.1.1.1.2
  have hWord : (BitVec.ofNat 32 val).toNat = val := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hU32
  have hBad : q.sizeValueValid st.driverFeatures val = false := by
    unfold QueueSlotConfig.sizeValueValid
    by_cases hMax : q.maxSize ≤ MAX_QUEUE_SIZE
    · have hGt : ¬ (val ≤ q.maxSize) := by omega
      simp [hGt]
    · simp [hMax]
  simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF, hq, hNotEn, hMut, hWord, hBad]

/-- **32-Bit Truncation Protection on `Status` (§4.2.2)**:
    Writing any non-zero 32-bit value `val` with `256 ≤ val < 2^32` (for instance `0x100`)
    to `Status` is rejected as `.undefinedBits` rather than silently truncating to `0` (reset). -/
theorem T_mmio_no_32bit_truncation_status
    (cfg : MmioDeviceConfig) (st : MmioState) {val : Nat}
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hGe : 256 ≤ val) (hU32 : val < U32_MOD) :
    stepMmio cfg st (.driver (.writeReg (mmioOffset .status) 4 val)) =
      .rejected (.statusError (.undefinedBits val)) st := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hWord : (BitVec.ofNat 32 val).toNat = val := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hU32
  have hNe0 : (val == 0) = false := beq_false_of_ne (by omega)
  simp [stepMmio, stepMmioWrite, mmioRegisterABI, validateStatusWrite,
    hDevF, hWord, hNe0, hGe]

/-- **32-Bit Truncation Protection on `QueueSel` (§4.2.2)**:
    Writing a 32-bit queue selector `sel ≥ st.queues.length` (such as `0x10000`) is stored
    untruncated so `QueueSizeMax` reads `0` instead of aliasing queue `0`. -/
theorem T_mmio_no_32bit_truncation_queue_sel
    (cfg : MmioDeviceConfig) (st : MmioState) {sel : Nat}
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hNotSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = false)
    (hOob : st.queues.length ≤ sel) (hU32 : sel < U32_MOD) :
    let r := runMmioTrace cfg st
      [.driver (.writeReg (mmioOffset .queueSel) 4 sel), .driver (.readReg (mmioOffset .queueSizeMax) 4)]
    r.1.queueSelect.toNat = sel ∧ r.2.getLast? = some (.readOk 0 r.1) := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hWord : (BitVec.ofNat 32 sel).toNat = sel := by
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hU32
  have hNone : st.queues[sel]? = none := List.getElem?_eq_none hOob
  dsimp only [runMmioTrace, List.foldl]
  simp [stepMmio, stepMmioWrite, stepMmioRead, mmioRegisterABI, MmioStepOutcome.state,
    hDevF, hNotSusp, hWord, hNone]

/-! ## 3. Target Theorem 2: Split-Write Order Independence & Activation Soundness -/

/-- **Target Theorem 2a (MMIO Split-Write Order Independence, §4.2.2)**:
    Writing `QueueDescLow` and `QueueDescHigh` in either order succeeds without premature
    validation and yields the exact same 64-bit physical address
    `assembleAddr64 (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi)`. -/
theorem T_mmio_split_write_order_independent
    (cfg : MmioDeviceConfig) (st : MmioState) {q : QueueSlotConfig} (lo hi : Nat)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hq : st.queues[st.queueSelect.toNat]? = some q)
    (hMut : q.canMutateConfig st.status st.driverFeatures = true) :
    let r1 := runMmioTrace cfg st
      [.driver (.writeReg (mmioOffset .queueDescLow) 4 lo), .driver (.writeReg (mmioOffset .queueDescHigh) 4 hi)]
    let r2 := runMmioTrace cfg st
      [.driver (.writeReg (mmioOffset .queueDescHigh) 4 hi), .driver (.writeReg (mmioOffset .queueDescLow) 4 lo)]
    r1.1 = r2.1 ∧
    ∃ q', r1.1.queues[st.queueSelect.toNat]? = some q' ∧
      q'.descAddr = assembleAddr64 (BitVec.ofNat 32 lo) (BitVec.ofNat 32 hi) := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hNotEn : q.enabled = false := by
    unfold QueueSlotConfig.canMutateConfig at hMut
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hMut
    exact hMut.1.1.1.1.1.1.2
  have hMutLo : ({ q with descLo := BitVec.ofNat 32 lo, enabled := false }).canMutateConfig st.status st.driverFeatures = true := by
    simpa [QueueSlotConfig.canMutateConfig, hNotEn] using hMut
  have hMutHi : ({ q with descHi := BitVec.ofNat 32 hi, enabled := false }).canMutateConfig st.status st.driverFeatures = true := by
    simpa [QueueSlotConfig.canMutateConfig, hNotEn] using hMut
  have hGet1 : (updateListAt st.queues st.queueSelect.toNat (fun slot => { slot with descLo := BitVec.ofNat 32 lo }))[st.queueSelect.toNat]? =
      some { q with descLo := BitVec.ofNat 32 lo } := by
    rw [updateListAt_getElem?_eq, hq]; rfl
  have hGet2 : (updateListAt st.queues st.queueSelect.toNat (fun slot => { slot with descHi := BitVec.ofNat 32 hi }))[st.queueSelect.toNat]? =
      some { q with descHi := BitVec.ofNat 32 hi } := by
    rw [updateListAt_getElem?_eq, hq]; rfl
  have hListComm : ∀ (xs : List QueueSlotConfig) (idx : Nat),
      updateListAt (updateListAt xs idx (fun s => { s with descLo := BitVec.ofNat 32 lo })) idx
        (fun s => { s with descHi := BitVec.ofNat 32 hi }) =
      updateListAt (updateListAt xs idx (fun s => { s with descHi := BitVec.ofNat 32 hi })) idx
        (fun s => { s with descLo := BitVec.ofNat 32 lo }) := by
    intro xs idx
    induction xs generalizing idx with
    | nil => simp [updateListAt]
    | cons x rest ih =>
      cases idx with
      | zero => simp [updateListAt]
      | succ n => simp [updateListAt, ih]
  dsimp only [runMmioTrace, List.foldl]
  simp only [stepMmio, stepMmioWrite, writeMmioQueueAddrHalf, mmioRegisterABI,
    MmioStepOutcome.state, hDevF,
    show ¬(128 ≥ 256) by decide, show ¬(132 ≥ 256) by decide,
    show (4 != 4 || 128 % 4 != 0) = false by decide,
    hq, hNotEn, hMut, hMutLo, hMutHi, hGet1, hGet2,
    Bool.false_eq_true, Bool.not_true, ↓reduceIte]
  refine ⟨?_, { q with descLo := BitVec.ofNat 32 lo, descHi := BitVec.ofNat 32 hi }, ?_, rfl⟩
  · congr 1
    exact hListComm st.queues st.queueSelect.toNat
  · rw [updateListAt_getElem?_eq, hGet1]; rfl

/-- **Target Theorem 2b (MMIO Activation Soundness → Phase 1a `layoutWF`, `splitWF`, `packedWF`)**:
    Any successful `QueueReady = 1` write guarantees that the enabled queue satisfies Phase 1a
    `VqConfig.layoutWF` (`splitWF` or `packedWF`) and `0 < q.size ≤ q.maxSize ≤ MAX_QUEUE_SIZE`. -/
theorem T_mmio_enable_implies_phase1a_layoutWF
    (cfg : MmioDeviceConfig) (st st' : MmioState)
    (hOk : stepMmio cfg st (.driver (.writeReg (mmioOffset .queueReady) 4 1)) = .ok st') :
    ∃ q,
      st'.queues[st.queueSelect.toNat]? = some q ∧
      q.enabled = true ∧
      0 < q.size ∧ q.size ≤ q.maxSize ∧ q.maxSize ≤ MAX_QUEUE_SIZE ∧
      (q.toVqConfig st'.driverFeatures).layoutWF cfg.ram = true ∧
      (if hasFeatureBit st'.driverFeatures VIRTIO_F_RING_PACKED then
        (q.toVqConfig st'.driverFeatures).packedWF cfg.ram = true
      else
        (q.toVqConfig st'.driverFeatures).splitWF cfg.ram = true) := by
  simp only [stepMmio, stepMmioWrite, mmioRegisterABI] at hOk
  by_cases hPh : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = true
  · simp [hPh] at hOk
  · simp only [hPh, Bool.false_eq_true, ↓reduceIte] at hOk
    cases hq : st.queues[st.queueSelect.toNat]? with
    | none => simp [hq] at hOk
    | some q0 =>
      simp only [hq] at hOk
      by_cases hEn : q0.enabled = true
      · simp [hEn] at hOk
      · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
        · by_cases hCan : q0.canEnable st.driverFeatures cfg.ram = true
          · simp only [hEn, hMut, hCan, Bool.false_eq_true, Bool.not_true, ↓reduceIte] at hOk
            cases hOk
            have hSz : q0.sizeValueValid st.driverFeatures q0.size = true := by
              unfold QueueSlotConfig.canEnable at hCan
              exact (Bool.and_eq_true _ _ |>.mp hCan).1
            have hLay : (q0.toVqConfig st.driverFeatures).layoutWF cfg.ram = true := by
              unfold QueueSlotConfig.canEnable at hCan
              exact (Bool.and_eq_true _ _ |>.mp hCan).2
            have hCfgEq :
                ({ q0 with enabled := true, resetting := false }).toVqConfig st.driverFeatures =
                  q0.toVqConfig st.driverFeatures := rfl
            unfold QueueSlotConfig.sizeValueValid at hSz
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hSz
            refine ⟨{ q0 with enabled := true, resetting := false }, ?_, rfl,
              hSz.1.1.1, hSz.1.1.2, hSz.1.2, ?_, ?_⟩
            · rw [updateListAt_getElem?_eq, hq]; rfl
            · rw [hCfgEq]; exact hLay
            · rw [hCfgEq]
              unfold VqConfig.layoutWF at hLay
              cases hP : hasFeatureBit st.driverFeatures VIRTIO_F_RING_PACKED <;>
                simpa [QueueSlotConfig.toVqConfig, toVqFeatures, hP] using hLay
          · simp [hEn, hMut, hCan] at hOk
        · simp [hEn, hMut] at hOk

/-- **Declarative Phase 1a Bridge Corollary (MMIO)**:
    Any successful MMIO `QueueReady = 1` directly yields the Phase 1a declarative
    `PackedQueueLayoutOk` (when `VIRTIO_F_RING_PACKED` is set) or `SplitQueueLayoutOk`
    (when unset) on `q.toVqConfig st'.driverFeatures`. -/
theorem T_mmio_enable_implies_declarative_layout
    (cfg : MmioDeviceConfig) (st st' : MmioState)
    (hOk : stepMmio cfg st (.driver (.writeReg (mmioOffset .queueReady) 4 1)) = .ok st') :
    ∃ q,
      st'.queues[st.queueSelect.toNat]? = some q ∧
      q.enabled = true ∧
      if hasFeatureBit st'.driverFeatures VIRTIO_F_RING_PACKED then
        PackedQueueLayoutOk (q.toVqConfig st'.driverFeatures) cfg.ram
      else
        SplitQueueLayoutOk (q.toVqConfig st'.driverFeatures) cfg.ram := by
  rcases T_mmio_enable_implies_phase1a_layoutWF cfg st st' hOk with
    ⟨q, hq, hEn, _, _, _, _, hMode⟩
  refine ⟨q, hq, hEn, ?_⟩
  cases hP : hasFeatureBit st'.driverFeatures VIRTIO_F_RING_PACKED
  · simp only [hP, Bool.false_eq_true, ↓reduceIte] at hMode ⊢
    exact (splitWF_iff_layoutOk _ _).mp hMode
  · simp only [hP, ↓reduceIte] at hMode ⊢
    exact (packedWF_iff_layoutOk _ _).mp hMode

/-! ## 4. Target Theorem 3: Post-Enable Immutability & Resize Safety -/

/-- Helper predicate identifying MMIO queue layout registers (`QueueSize`, `QueueDesc*`,
    `QueueDriver*`, `QueueDevice*`, §4.2.2.2). -/
def isMmioQueueLayoutReg (offset : Nat) : Prop :=
  offset = mmioOffset .queueSize ∨
  offset = mmioOffset .queueDescLow ∨
  offset = mmioOffset .queueDescHigh ∨
  offset = mmioOffset .queueDriverLow ∨
  offset = mmioOffset .queueDriverHigh ∨
  offset = mmioOffset .queueDeviceLow ∨
  offset = mmioOffset .queueDeviceHigh

/-- **Target Theorem 3a (MMIO Post-Enable Immutability, §4.2.2.2)**:
    While `QueueReady ≠ 0` (`q.enabled = true`), any write to `QueueSize`, `QueueDescLow/High`,
    `QueueDriverLow/High`, or `QueueDeviceLow/High` is rejected with `.queueAlreadyReady`
    and leaves the state unchanged. -/
theorem T_mmio_post_enable_immutable
    (cfg : MmioDeviceConfig) (st : MmioState) {q : QueueSlotConfig}
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hq : st.queues[st.queueSelect.toNat]? = some q)
    (hEn : q.enabled = true)
    {offset val : Nat} (hReg : isMmioQueueLayoutReg offset) :
    stepMmio cfg st (.driver (.writeReg offset 4 val)) =
      .rejected (.queueAlreadyReady st.queueSelect.toNat) st := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  rcases hReg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [stepMmio, stepMmioWrite, writeMmioQueueAddrHalf, hDevF,
      mmioRegisterABI, hq, hEn]

/-! ## 5. Trace-Level Inductive Preservation (`MmioInv`) & Resize Bounds -/

private theorem writeMmioQueueAddrHalf_preserves_inv
    (cfg : MmioDeviceConfig) {st : MmioState} (hInv : MmioInv cfg st)
    (upd : QueueSlotConfig → QueueSlotConfig)
    (hPresEn : ∀ q, (upd q).enabled = q.enabled) :
    MmioInv cfg (writeMmioQueueAddrHalf st upd).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ⟩
  unfold writeMmioQueueAddrHalf
  dsimp only
  cases hq0 : st.queues[st.queueSelect.toNat]? with
  | none => exact ⟨hLen, hFL, hFV, hQ⟩
  | some q0 =>
    by_cases hEn0 : q0.enabled = true
    · simp only [hEn0, ↓reduceIte, MmioStepOutcome.state]
      exact ⟨hLen, hFL, hFV, hQ⟩
    · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_true, ↓reduceIte, MmioStepOutcome.state]
        refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
        intro i q hqi hEn
        rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i upd hqi with
          ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
        · rw [hq0] at hPrev; cases hPrev
          rw [hPresEn] at hEn
          exact absurd hEn hEn0
        · exact hQ i q hOld hEn
      · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
        exact ⟨hLen, hFL, hFV, hQ⟩

private theorem stepMmioWrite_preserves_inv
    (cfg : MmioDeviceConfig) {st : MmioState} (hInv : MmioInv cfg st) (offset width val : Nat) :
    MmioInv cfg (stepMmioWrite cfg st offset width val).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ⟩
  have hInv0 : MmioInv cfg st := ⟨hLen, hFL, hFV, hQ⟩
  unfold stepMmioWrite
  split
  · exact hInv0
  · split
    · split
      · exact hInv0
      · split
        · exact ⟨hLen, hFL, hFV, hQ⟩
        · exact hInv0
    · split
      · exact hInv0
      · split
        all_goals try exact hInv0
        all_goals try exact ⟨hLen, hFL, hFV, hQ⟩
        all_goals try (split <;> exact ⟨hLen, hFL, hFV, hQ⟩)
        all_goals try exact writeMmioQueueAddrHalf_preserves_inv cfg hInv0 _ (fun _ => rfl)
        -- 0x020 DriverFeatures
        · by_cases hBlock : (!canWriteDriverFeatures st.status || st.featuresLocked) = true
          · simp only [hBlock, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
          · simp only [hBlock, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
            have hNotLock : st.featuresLocked = false := by
              cases hL : st.featuresLocked with
              | false => rfl
              | true => simp [hL] at hBlock
            refine ⟨hLen, ?_, ?_, ?_⟩
            · intro hF; exact absurd (hFL hF) (by simp [hNotLock])
            · intro hL; simp [hNotLock] at hL
            · intro i q hqi hEn
              exact absurd (hQ i q hqi hEn).1 (by simp [hNotLock])
        -- 0x038 QueueSize
        · dsimp only
          cases hq0 : st.queues[st.queueSelect.toNat]? with
          | none => exact hInv0
          | some q0 =>
            by_cases hEn0 : q0.enabled = true
            · simp only [hEn0, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
            · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
              · by_cases hSz : q0.sizeValueValid st.driverFeatures (BitVec.ofNat 32 val).toNat = true
                · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, ↓reduceIte, MmioStepOutcome.state]
                  refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
                  intro i q hqi hEn
                  rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                      (fun slot => { slot with size := (BitVec.ofNat 32 val).toNat }) hqi with
                    ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
                  · rw [hq0] at hPrev; cases hPrev
                    exact absurd hEn hEn0
                  · exact hQ i q hOld hEn
                · simp only [hEn0, hMut, hSz, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
                  exact hInv0
              · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
                exact hInv0
        -- 0x044 QueueReady
        · dsimp only
          cases hq0 : st.queues[st.queueSelect.toNat]? with
          | none => exact hInv0
          | some q0 =>
            by_cases hw0 : (BitVec.ofNat 32 val == 0#32) = true
            · simp only [hw0, ↓reduceIte]
              split
              · exact hInv0
              · simp only [MmioStepOutcome.state]
                refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
                intro i q hqi hEn
                rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                    (fun slot => { slot with enabled := false }) hqi with
                  ⟨rfl, _, _, rfl⟩ | ⟨_, hOld⟩
                · simp at hEn
                · exact hQ i q hOld hEn
            · simp only [hw0, Bool.false_eq_true, ↓reduceIte]
              by_cases hw1 : (BitVec.ofNat 32 val == 1#32) = true
              · simp only [hw1, ↓reduceIte]
                by_cases hEn0 : q0.enabled = true
                · simp only [hEn0, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
                · by_cases hMut : q0.canMutateConfig st.status st.driverFeatures = true
                  · by_cases hCan : q0.canEnable st.driverFeatures cfg.ram = true
                    · simp only [hEn0, hMut, hCan, Bool.false_eq_true, Bool.not_true, ↓reduceIte, MmioStepOutcome.state]
                      have hFStatus : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
                        unfold QueueSlotConfig.canMutateConfig at hMut
                        simp only [Bool.and_eq_true] at hMut
                        exact hMut.1.1.1.1.2
                      have hLocked : st.featuresLocked = true := hFL hFStatus
                      unfold QueueSlotConfig.canEnable at hCan
                      simp only [Bool.and_eq_true] at hCan
                      refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
                      intro i q hqi hEn
                      rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                          (fun slot => { slot with enabled := true, resetting := false }) hqi with
                        ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
                      · rw [hq0] at hPrev; cases hPrev
                        exact ⟨hLocked, hCan.1, hCan.2⟩
                      · exact hQ i q hOld hEn
                    · simp only [hEn0, hMut, hCan, Bool.false_eq_true, Bool.not_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
                      exact hInv0
                  · simp only [hEn0, hMut, Bool.false_eq_true, Bool.not_false, ↓reduceIte, MmioStepOutcome.state]
                    exact hInv0
              · simp only [hw1, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
        -- 0x050 QueueNotify
        · dsimp only
          split
          · exact hInv0
          · split
            · split
              · split <;> exact hInv0
              · exact hInv0
            · exact hInv0
        -- 0x064 InterruptACK
        · dsimp only
          split
          · exact hInv0
          · exact ⟨hLen, hFL, hFV, hQ⟩
        -- 0x070 Status
        · dsimp only
          cases hVal : validateStatusWrite st.status (BitVec.ofNat 32 val).toNat
              (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
               driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
              (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) with
          | reset => exact resetMmioState_inv cfg st.configSpace
          | advanced nextStatus =>
            dsimp only [MmioStepOutcome.state]
            have ⟨hStep, _, hAcc⟩ := T_lifecycle_status_monotonic hVal
            refine ⟨hLen, ?_, ?_, ?_⟩
            · intro hF; simp [hF]
            · intro hL
              simp only [Bool.or_eq_true] at hL
              rcases hL with hOld | hNewF
              · exact hFV hOld
              · rcases hStep with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hPrev, rfl⟩
                · simp [STATUS_INIT_ACK, statusHasBit, VIRTIO_STATUS_ACKNOWLEDGE, VIRTIO_STATUS_FEATURES_OK] at hNewF
                · simp [STATUS_INIT_DRIVER, statusHasBit, VIRTIO_STATUS_ACKNOWLEDGE, VIRTIO_STATUS_DRIVER, VIRTIO_STATUS_FEATURES_OK] at hNewF
                · have hA := hAcc rfl
                  simp only [Bool.and_eq_true] at hA
                  exact hA
                · have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
                    rw [hPrev]; decide
                  exact hFV (hFL hOldF)
            · intro i q hqi hEn
              have ⟨hL0, hSz0, hLay0⟩ := hQ i q hqi hEn
              exact ⟨by simp [hL0], hSz0, hLay0⟩
          | suspendRequested nextStatus =>
            dsimp only [MmioStepOutcome.state]
            have ⟨hCur, _, _⟩ := validateStatusWrite_suspendRequested_eq hVal
            have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
              rw [hCur]; decide
            exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ⟩
          | resumeRequested nextStatus =>
            dsimp only [MmioStepOutcome.state]
            have ⟨hCur, _, _⟩ := validateStatusWrite_resumeRequested_eq hVal
            have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
              rw [hCur]; decide
            exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ⟩
          | failedLatched nextStatus =>
            dsimp only [MmioStepOutcome.state]
            have hEq := validateStatusWrite_failedLatched_eq hVal
            refine ⟨hLen, ?_, hFV, hQ⟩
            intro hF
            rw [hEq] at hF
            have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
              simpa [statusHasBit, VIRTIO_STATUS_FAILED, VIRTIO_STATUS_FEATURES_OK, bv8_or_128_and_8] using hF
            exact hFL hOldF
          | featuresOkRejected nextStatus =>
            dsimp only [MmioStepOutcome.state]
            rw [validateStatusWrite_featuresOkRejected_eq hVal]
            exact ⟨hLen, hFL, hFV, hQ⟩
          | rejected err => exact hInv0
        -- 0x0C0 QueueReset
        · by_cases hNoRst : (!hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET || !st.featuresLocked) = true
          · simp only [hNoRst, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
          · by_cases hv1 : (BitVec.ofNat 32 val != 1#32) = true
            · simp only [hNoRst, hv1, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
            · by_cases hNoRstSt : (!canResetQueueStatus st.status) = true
              · simp only [hNoRst, hv1, hNoRstSt, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
              · simp only [hNoRst, hv1, hNoRstSt, Bool.false_eq_true, ↓reduceIte]
                cases hq0 : st.queues[st.queueSelect.toNat]? with
                | none => exact hInv0
                | some q0 =>
                  by_cases hZero : (q0.maxSize == 0) = true
                  · simp only [hZero, ↓reduceIte, MmioStepOutcome.state]; exact hInv0
                  · simp only [hZero, Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
                    refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
                    intro i q hqi hEn
                    rcases updateListAt_getElem?_cases st.queues st.queueSelect.toNat i
                        (fun slot => { slot with resetting := true }) hqi with
                      ⟨rfl, qPrev, hPrev, rfl⟩ | ⟨hne, hOld⟩
                    · have ⟨hL0, hSz0, hLay0⟩ := hQ st.queueSelect.toNat qPrev hPrev hEn
                      exact ⟨hL0, hSz0, hLay0⟩
                    · exact hQ i q hOld hEn

theorem stepMmio_preserves_inv (cfg : MmioDeviceConfig) {st : MmioState}
    (hInv : MmioInv cfg st) (act : MmioAction) :
    MmioInv cfg (stepMmio cfg st act).state := by
  rcases hInv with ⟨hLen, hFL, hFV, hQ⟩
  have hInv0 : MmioInv cfg st := ⟨hLen, hFL, hFV, hQ⟩
  rcases act with op | op <;> cases op
  case driver.readReg offset width =>
    simp only [stepMmio]
    unfold stepMmioRead
    repeat (first | exact hInv0 | split)
  case driver.writeReg offset width val =>
    exact stepMmioWrite_preserves_inv cfg hInv0 offset width val
  case device.signalUsed queueIdx =>
    simp only [stepMmio]
    repeat (first | exact ⟨hLen, hFL, hFV, hQ⟩ | split)
  case device.updateConfig offset newBytes =>
    simp only [stepMmio]
    repeat (first | exact ⟨hLen, hFL, hFV, hQ⟩ | split)
  case device.signalNeedsReset =>
    simp only [stepMmio]
    have hFL' : statusHasBit (st.status ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET) VIRTIO_STATUS_FEATURES_OK = true →
        st.featuresLocked = true := by
      intro hF
      have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
        simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
      exact hFL hOldF
    exact ⟨hLen, hFL', hFV, hQ⟩
  case device.completeQueueReset queueIdx =>
    simp only [stepMmio]
    split
    · exact hInv0
    · split
      · split
        · simp only [MmioStepOutcome.state]
          refine ⟨by rw [updateListAt_length]; exact hLen, hFL, hFV, ?_⟩
          intro i q hqi hEn
          rcases updateListAt_getElem?_cases st.queues queueIdx i (QueueSlotConfig.resetQueueOnly .mmio) hqi with
            ⟨rfl, _, _, rfl⟩ | ⟨_, hOld⟩
          · simp [QueueSlotConfig.resetQueueOnly] at hEn
          · exact hQ i q hOld hEn
        · exact hInv0
      · exact hInv0
  case device.completeSuspend succeeded =>
    simp only [stepMmio]
    split
    · rename_i hPend
      simp only [Bool.and_eq_true, beq_iff_eq] at hPend
      cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
        refine ⟨hLen, ?_, hFV, hQ⟩
        intro hF
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
        exact hFL hOldF
      · simp only [↓reduceIte, MmioStepOutcome.state]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ⟩
    · exact hInv0
  case device.completeResume succeeded =>
    simp only [stepMmio]
    split
    · rename_i hPend
      simp only [Bool.and_eq_true, beq_iff_eq] at hPend
      cases succeeded
      · simp only [Bool.false_eq_true, ↓reduceIte, MmioStepOutcome.state]
        refine ⟨hLen, ?_, hFV, hQ⟩
        intro hF
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          simpa [statusHasBit, VIRTIO_STATUS_DEVICE_NEEDS_RESET, VIRTIO_STATUS_FEATURES_OK, bv8_or_64_and_8] using hF
        exact hFL hOldF
      · simp only [↓reduceIte, MmioStepOutcome.state]
        have hOldF : statusHasBit st.status VIRTIO_STATUS_FEATURES_OK = true := by
          rw [hPend.2]; decide
        exact ⟨hLen, fun _ => hFL hOldF, hFV, hQ⟩
    · exact hInv0

/-- **Trace-Level MMIO Soundness & Resize Safety**:
    Across ANY sequence of MMIO register operations from `initMmioState cfg`, every ready
    queue satisfies Phase 1a `VqConfig.layoutWF` (`splitWF` or `packedWF`) and
    `0 < q.size ≤ q.maxSize ≤ MAX_QUEUE_SIZE`. -/
theorem T_mmio_trace_preserves_inv (cfg : MmioDeviceConfig) (acts : List MmioAction) :
    MmioInv cfg (runMmioTrace cfg (initMmioState cfg) acts).1 := by
  suffices h : ∀ (st : MmioState) (acc : List MmioStepOutcome),
      MmioInv cfg st →
      MmioInv cfg (acts.foldl (fun (cur, a) act =>
        let out := stepMmio cfg cur act
        (out.state, a ++ [out])) (st, acc)).1 from
    h (initMmioState cfg) [] (initMmioState_inv cfg)
  induction acts with
  | nil => intro st acc hInv; exact hInv
  | cons act rest ih =>
    intro st acc hInv
    exact ih (stepMmio cfg st act).state (acc ++ [stepMmio cfg st act]) (stepMmio_preserves_inv cfg hInv act)

/-- **Target Theorem 3b (MMIO Resize Safety Bounds)**:
    For every ready queue in any reachable MMIO state, `0 < q.size ≤ q.maxSize ≤ MAX_QUEUE_SIZE`
    and Phase 1a `VqConfig.layoutWF` holds (making OOB internal ring indexing unreachable). -/
theorem T_mmio_resize_safety_bounds
    (cfg : MmioDeviceConfig) (acts : List MmioAction) {i : Nat} {q : QueueSlotConfig}
    (hq : (runMmioTrace cfg (initMmioState cfg) acts).1.queues[i]? = some q)
    (hEn : q.enabled = true) :
    0 < q.size ∧ q.size ≤ q.maxSize ∧ q.maxSize ≤ MAX_QUEUE_SIZE ∧
    (q.toVqConfig (runMmioTrace cfg (initMmioState cfg) acts).1.driverFeatures).layoutWF cfg.ram = true := by
  have ⟨_, _, _, hQ⟩ := T_mmio_trace_preserves_inv cfg acts
  have ⟨_, hSz, hLay⟩ := hQ i q hq hEn
  unfold QueueSlotConfig.sizeValueValid at hSz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hSz
  exact ⟨hSz.1.1.1, hSz.1.1.2, hSz.1.2, hLay⟩

/-! ## 6. Bidirectional `exec ↔ decl` Equivalences & OASIS §4.2 Corner-Case Proofs -/

/-- Exact `exec ↔ decl` equivalence for MMIO discovery probing (`MagicValue`, `Version`, `DeviceID`, §4.2.2.2, §4.2.3.1). -/
theorem mmioProbeDevice_iff_spec (magic version deviceId : BitVec 32) (out : MmioProbeOutcome) :
    mmioProbeDevice magic version deviceId = out ↔ MmioProbeSpec magic version deviceId out := by
  unfold mmioProbeDevice
  constructor
  · intro h
    by_cases hm : magic = MMIO_MAGIC_VALUE_CONST
    · subst hm
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hv : version = MMIO_VERSION_MODERN
      · subst hv
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hid : deviceId = MMIO_DEVICE_ID_PLACEHOLDER
        · subst hid
          simp only [beq_self_eq_true, ↓reduceIte] at h
          subst h
          exact .placeholder_zero_id
        · have hidF : (deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hid
          rw [hidF] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          subst h
          exact .valid_id hid
      · have hvT : (version != MMIO_VERSION_MODERN) = true := bne_iff_ne.mpr hv
        rw [hvT] at h
        simp only [↓reduceIte] at h
        subst h
        exact .bad_version hv
    · have hmT : (magic != MMIO_MAGIC_VALUE_CONST) = true := bne_iff_ne.mpr hm
      rw [hmT] at h
      simp only [↓reduceIte] at h
      subst h
      exact .bad_magic hm
  · intro hspec
    cases hspec with
    | bad_magic hm =>
      have hmT : (magic != MMIO_MAGIC_VALUE_CONST) = true := bne_iff_ne.mpr hm
      simp [hmT]
    | bad_version hv =>
      have hvT : (version != MMIO_VERSION_MODERN) = true := bne_iff_ne.mpr hv
      simp [hvT]
    | placeholder_zero_id =>
      simp
    | valid_id hid =>
      have hidF : (deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hid
      simp [hidF]

/-- Exact `exec ↔ decl` equivalence for MMIO selector-before-access ordering (§4.2.2.2). -/
theorem mmioDriverSelectorWrittenOk_iff (st : MmioState) (isWrite : Bool) (offset : Nat) :
    mmioDriverSelectorWrittenOk st isWrite offset = true ↔
      MmioDriverSelectorWritten st isWrite offset := by
  unfold mmioDriverSelectorWrittenOk MmioDriverSelectorWritten
  cases isWrite
  · simp only [Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      true_implies, false_implies, and_true]
    by_cases hOff : offset = mmioOffset .deviceFeatures
    · subst hOff; simp
    · simp [beq_false_of_ne hOff, hOff]
  · simp only [Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false, false_implies, true_implies, true_and]
    by_cases hOff : offset = mmioOffset .driverFeatures
    · subst hOff; simp
    · simp [beq_false_of_ne hOff, hOff]

/-- Exact `exec ↔ decl` equivalence for `mmioQueueEnableCheck` (§4.2.2, §4.2.3.2). -/
theorem mmioQueueEnableCheck_iff (cfg : MmioDeviceConfig) (st : MmioState) :
    mmioQueueEnableCheck cfg st = true ↔ MmioQueueEnableOk cfg st := by
  unfold mmioQueueEnableCheck MmioQueueEnableOk
  simp only [Bool.and_eq_true, bne_iff_ne]
  cases hq : st.queues[st.queueSelect.toNat]? with
  | none => simp
  | some q =>
    simp only [Option.some.injEq, exists_eq_left', QueueSlotConfig.canMutateConfig,
      QueueSlotConfig.canEnable, QueueSlotConfig.sizeValueValid,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · rintro ⟨hDev, ⟨hEn, ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hRst⟩, hFok⟩, hSusp⟩, hFail⟩, hNr⟩, hDok⟩⟩, ⟨⟨⟨⟨hPos, hLeMax⟩, hArch⟩, hPow⟩, hLay⟩⟩
      exact ⟨hDev, hEn, hRst, hFok, hSusp, hFail, hNr, hDok, hPos, hLeMax, hArch, hPow, hLay⟩
    · rintro ⟨hDev, hEn, hRst, hFok, hSusp, hFail, hNr, hDok, hPos, hLeMax, hArch, hPow, hLay⟩
      exact ⟨hDev, ⟨hEn, ⟨⟨⟨⟨⟨⟨⟨Nat.lt_of_lt_of_le hPos hLeMax, hEn⟩, hRst⟩, hFok⟩, hSusp⟩, hFail⟩, hNr⟩, hDok⟩⟩, ⟨⟨⟨⟨hPos, hLeMax⟩, hArch⟩, hPow⟩, hLay⟩⟩

/-- Direct equivalence tying `stepMmio` `QueueReady = 1` acceptance to `MmioQueueEnableOk` (§4.2.2). -/
theorem stepMmio_queueReady_ok_iff (cfg : MmioDeviceConfig) (st : MmioState) :
    (∃ st', stepMmio cfg st (.driver (.writeReg (mmioOffset .queueReady) 4 1)) = .ok st') ↔
      MmioQueueEnableOk cfg st := by
  rw [← mmioQueueEnableCheck_iff]
  unfold stepMmio stepMmioWrite mmioQueueEnableCheck
  simp only [mmioRegisterABI]
  by_cases hPh : cfg.deviceId = MMIO_DEVICE_ID_PLACEHOLDER
  · simp [hPh]
  · have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hPh
    have hPhNe : (cfg.deviceId != MMIO_DEVICE_ID_PLACEHOLDER) = true := bne_iff_ne.mpr hPh
    simp only [hPhF, hPhNe, Bool.false_eq_true, Bool.true_and, ↓reduceIte,
      show ¬(68 ≥ 256) by decide, show (4 != 4 || 68 % 4 != 0) = false by decide]
    cases hq : st.queues[st.queueSelect.toNat]? with
    | none => simp
    | some q =>
      simp only
      cases hEn : q.enabled <;>
      cases hMut : q.canMutateConfig st.status st.driverFeatures <;>
      cases hCan : q.canEnable st.driverFeatures cfg.ram <;>
      simp

/-- Exact `exec ↔ decl` equivalence for `mmioDriverAccessCheck` (§4.2.2, §4.2.2.2, §4.2.3.1). -/
theorem mmioDriverAccessCheck_iff
    (cfg : MmioDeviceConfig) (st : MmioState) (isWrite : Bool) (offset width : Nat) :
    mmioDriverAccessCheck cfg st isWrite offset width = true ↔
      MmioDriverAccessOk cfg st isWrite offset width := by
  unfold mmioDriverAccessCheck MmioDriverAccessOk
  cases isWrite
  · by_cases hPh : cfg.deviceId = MMIO_DEVICE_ID_PLACEHOLDER
    · simp only [hPh, beq_self_eq_true, ↓reduceIte, Bool.not_false,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        mmioDriverSelectorWrittenOk_iff, and_assoc, or_assoc]
    · have hPhF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hPh
      simp only [hPh, hPhF, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
        Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
        mmioDriverSelectorWrittenOk_iff, and_assoc, or_assoc]
  · simp only [Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne,
      mmioDriverSelectorWrittenOk_iff, and_assoc, or_assoc]

/-- **MMIO Discovery Probe & `DeviceID == 0` Placeholder Consequences (§4.2.2.2, §4.2.3.1)**:
    1. `MmioProbeSpec` classifies magic mismatch, version mismatch, `DeviceID == 0` placeholder,
       and valid non-zero device IDs disjointly.
    2. When `cfg.deviceId = 0`, `stepMmioRead` permits ONLY `{MagicValue, Version, DeviceID}`
       (width 4), rejecting every other read (including `VendorID`, `Status`, and config space
       `0x100+`) with `.placeholderDevice`, and `stepMmioWrite` rejects EVERY write with
       `.placeholderDevice`.
    3. `MmioDriverAccessOk` and `MmioQueueEnableOk` independently forbid all non-header reads,
       all writes, and queue enabling on placeholder devices. -/
theorem mmioProbe_and_placeholder_consequences
    (cfg : MmioDeviceConfig) (st : MmioState) :
    (MmioProbeSpec 0#32 2#32 1#32 .invalidMagic ∧
     MmioProbeSpec MMIO_MAGIC_VALUE_CONST 1#32 1#32 .unsupportedVersion ∧
     MmioProbeSpec MMIO_MAGIC_VALUE_CONST MMIO_VERSION_MODERN 0#32 .placeholderAbortNoError ∧
     MmioProbeSpec MMIO_MAGIC_VALUE_CONST MMIO_VERSION_MODERN 2#32 (.validDevice 2#32)) ∧
    (cfg.deviceId = MMIO_DEVICE_ID_PLACEHOLDER →
      stepMmio cfg st (.driver (.readReg (mmioOffset .magicValue) 4)) = .readOk MMIO_MAGIC_VALUE_CONST.toNat st ∧
      stepMmio cfg st (.driver (.readReg (mmioOffset .version) 4)) = .readOk MMIO_VERSION_MODERN.toNat st ∧
      stepMmio cfg st (.driver (.readReg (mmioOffset .deviceId) 4)) = .readOk 0 st ∧
      (∀ off w, off ≠ mmioOffset .magicValue → off ≠ mmioOffset .version → off ≠ mmioOffset .deviceId →
        stepMmio cfg st (.driver (.readReg off w)) = .rejected .placeholderDevice st) ∧
      (∀ off w val, stepMmio cfg st (.driver (.writeReg off w val)) = .rejected .placeholderDevice st) ∧
      ¬ MmioDriverAccessOk cfg st false (mmioOffset .vendorId) 4 ∧
      ¬ MmioDriverAccessOk cfg st false (mmioOffset .status) 4 ∧
      (∀ off w, ¬ MmioDriverAccessOk cfg st true off w) ∧
      ¬ MmioQueueEnableOk cfg st) := by
  refine ⟨⟨.bad_magic (by decide), .bad_version (by decide), .placeholder_zero_id, .valid_id (by decide)⟩, ?_⟩
  intro hZero
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stepMmio, stepMmioRead, hZero, mmioRegisterABI]
  · simp [stepMmio, stepMmioRead, hZero, mmioRegisterABI]
  · simp [stepMmio, stepMmioRead, hZero, mmioRegisterABI, MMIO_DEVICE_ID_PLACEHOLDER]
  · intro off w h1 h2 h3
    simp [stepMmio, stepMmioRead, hZero, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3]
  · intro off w val
    simp [stepMmio, stepMmioWrite, hZero]
  · intro h; unfold MmioDriverAccessOk at h
    simp [hZero, mmioRegisterABI] at h
  · intro h; unfold MmioDriverAccessOk at h
    simp [hZero, mmioRegisterABI] at h
  · intro off w h; unfold MmioDriverAccessOk at h
    simp [hZero] at h
  · intro h; exact h.1 hZero

/-- **MMIO `SHM*` Shared-Memory Discovery & Sentinel Soundness (§4.2.2, §4.2.3.1)**:
    On any non-placeholder MMIO device:
    1. Writing `SHMSel` (`0x0AC`) latches `shmSel`; reading `SHMSel` fails as write-only.
    2. Writing `SHMLenLow`/`SHMLenHigh`/`SHMBaseLow`/`SHMBaseHigh` fails as read-only.
    3. Reading a valid region `(base, len)` (`< 2^64`) reassembles `base` and `len` exactly via `assembleAddr64`.
    4. Reading an unimplemented `shmSel` returns `0xFFFFFFFF` (`MMIO_SHM_UNIMPLEMENTED_WORD`) on all 4 registers. -/
theorem mmio_shm_discovery_and_sentinel_sound
    (cfg : MmioDeviceConfig) (st : MmioState)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hNotSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = false) :
    (∀ id, stepMmio cfg st (.driver (.writeReg (mmioOffset .shmSel) 4 id)) = .ok { st with shmSel := BitVec.ofNat 32 id }) ∧
    stepMmio cfg st (.driver (.readReg (mmioOffset .shmSel) 4)) = .rejected (.readFromWriteOnlyRegister (mmioOffset .shmSel)) st ∧
    (∀ val,
      stepMmio cfg st (.driver (.writeReg (mmioOffset .shmLenLow) 4 val)) = .rejected (.writeToReadOnlyRegister (mmioOffset .shmLenLow)) st ∧
      stepMmio cfg st (.driver (.writeReg (mmioOffset .shmLenHigh) 4 val)) = .rejected (.writeToReadOnlyRegister (mmioOffset .shmLenHigh)) st ∧
      stepMmio cfg st (.driver (.writeReg (mmioOffset .shmBaseLow) 4 val)) = .rejected (.writeToReadOnlyRegister (mmioOffset .shmBaseLow)) st ∧
      stepMmio cfg st (.driver (.writeReg (mmioOffset .shmBaseHigh) 4 val)) = .rejected (.writeToReadOnlyRegister (mmioOffset .shmBaseHigh)) st) ∧
    (∀ (base len : BitVec 64),
      cfg.shmRegions[st.shmSel.toNat]? = some (base, len) →
      ∃ (bLo bHi lLo lHi : BitVec 32),
        stepMmio cfg st (.driver (.readReg (mmioOffset .shmBaseLow) 4)) = .readOk bLo.toNat st ∧
        stepMmio cfg st (.driver (.readReg (mmioOffset .shmBaseHigh) 4)) = .readOk bHi.toNat st ∧
        stepMmio cfg st (.driver (.readReg (mmioOffset .shmLenLow) 4)) = .readOk lLo.toNat st ∧
        stepMmio cfg st (.driver (.readReg (mmioOffset .shmLenHigh) 4)) = .readOk lHi.toNat st ∧
        assembleAddr64 bLo bHi = base ∧
        assembleAddr64 lLo lHi = len) ∧
    (cfg.shmRegions[st.shmSel.toNat]? = none →
      stepMmio cfg st (.driver (.readReg (mmioOffset .shmLenLow) 4)) = .readOk MMIO_SHM_UNIMPLEMENTED_WORD.toNat st ∧
      stepMmio cfg st (.driver (.readReg (mmioOffset .shmLenHigh) 4)) = .readOk MMIO_SHM_UNIMPLEMENTED_WORD.toNat st ∧
      stepMmio cfg st (.driver (.readReg (mmioOffset .shmBaseLow) 4)) = .readOk MMIO_SHM_UNIMPLEMENTED_WORD.toNat st ∧
      stepMmio cfg st (.driver (.readReg (mmioOffset .shmBaseHigh) 4)) = .readOk MMIO_SHM_UNIMPLEMENTED_WORD.toNat st) := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hReassemble : ∀ (x : BitVec 64),
      assembleAddr64 (x.extractLsb' 0 32) (x.extractLsb' 32 32) = x := by
    intro x
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [assembleAddr64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases hlt : i < 32
    · simp [hlt]
    · simp [hlt, show i - 32 < 32 by omega, show 32 + (i - 32) = i by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro id
    simp [stepMmio, stepMmioWrite, hDevF, hNotSusp, mmioRegisterABI]
  · simp [stepMmio, stepMmioRead, hDevF, mmioRegisterABI]
  · intro val
    simp [stepMmio, stepMmioWrite, hDevF, mmioRegisterABI]
  · intro base len hSome
    refine ⟨base.extractLsb' 0 32, base.extractLsb' 32 32,
      len.extractLsb' 0 32, len.extractLsb' 32 32,
      ?_, ?_, ?_, ?_, hReassemble base, hReassemble len⟩
    · simp [stepMmio, stepMmioRead, hDevF, hSome, mmioRegisterABI]
    · simp [stepMmio, stepMmioRead, hDevF, hSome, mmioRegisterABI]
    · simp [stepMmio, stepMmioRead, hDevF, hSome, mmioRegisterABI]
    · simp [stepMmio, stepMmioRead, hDevF, hSome, mmioRegisterABI]
  · intro hNone
    simp [stepMmio, stepMmioRead, hDevF, hNone, mmioRegisterABI]

/-- **MMIO Selector-Before-Access, Directionality & Selective W1C `InterruptACK` Consequences (§4.2.2, §4.2.2.2, §4.2.3.4)**:
    1. `MmioDriverAccessOk` forbids reading `DeviceFeatures` before writing `DeviceFeaturesSel`,
       and forbids writing `DriverFeatures` before writing `DriverFeaturesSel`; writing the
       selector sets `*SelWritten = true` and satisfies `MmioDriverAccessOk`.
    2. `MmioDriverAccessOk` strictly enforces `R` vs. `W` directionality, 32-bit alignment, and
       `VIRTIO_F_RING_RESET` gating on `QueueReset`.
    3. Reading `InterruptStatus` is non-destructive, and `InterruptACK` clears ONLY the
       acknowledged bits (leaving unacknowledged active interrupt bits set). -/
theorem T_mmio_selector_direction_and_selective_w1c
    (cfg : MmioDeviceConfig) (st : MmioState)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hNotSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = false) :
    (st.deviceFeaturesSelWritten = false →
      ¬ MmioDriverAccessOk cfg st false (mmioOffset .deviceFeatures) 4) ∧
    (st.driverFeaturesSelWritten = false →
      ¬ MmioDriverAccessOk cfg st true (mmioOffset .driverFeatures) 4) ∧
    (∀ sel, ∃ st',
      stepMmio cfg st (.driver (.writeReg (mmioOffset .deviceFeaturesSel) 4 sel)) = .ok st' ∧
      st'.deviceFeaturesSelWritten = true ∧
      MmioDriverAccessOk cfg st' false (mmioOffset .deviceFeatures) 4) ∧
    (∀ sel, ∃ st',
      stepMmio cfg st (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 sel)) = .ok st' ∧
      st'.driverFeaturesSelWritten = true ∧
      MmioDriverAccessOk cfg st' true (mmioOffset .driverFeatures) 4) ∧
    (¬ MmioDriverAccessOk cfg st false (mmioOffset .queueSel) 4) ∧
    (¬ MmioDriverAccessOk cfg st false (mmioOffset .shmSel) 4) ∧
    (¬ MmioDriverAccessOk cfg st true (mmioOffset .magicValue) 4) ∧
    (¬ MmioDriverAccessOk cfg st true (mmioOffset .shmLenLow) 4) ∧
    (¬ MmioDriverAccessOk cfg st true (mmioOffset .configGeneration) 4) ∧
    (¬ MmioDriverAccessOk cfg st false (mmioOffset .magicValue) 2) ∧
    (hasFeatureBit st.driverFeatures VIRTIO_F_RING_RESET = false →
      ¬ MmioDriverAccessOk cfg st false (mmioOffset .queueReset) 4 ∧
      ¬ MmioDriverAccessOk cfg st true (mmioOffset .queueReset) 4) ∧
    (stepMmio cfg st (.driver (.readReg (mmioOffset .interruptStatus) 4)) = .readOk st.interruptStatus.toNat st) ∧
    (st.interruptStatus = (MMIO_INT_USED_BUFFER ||| MMIO_INT_CONFIG_CHANGE) →
      stepMmio cfg st (.driver (.writeReg (mmioOffset .interruptAck) 4 MMIO_INT_USED_BUFFER.toNat)) =
        .ok { st with interruptStatus := MMIO_INT_CONFIG_CHANGE } ∧
      stepMmio cfg st (.driver (.writeReg (mmioOffset .interruptAck) 4 MMIO_INT_CONFIG_CHANGE.toNat)) =
        .ok { st with interruptStatus := MMIO_INT_USED_BUFFER }) := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hF hOk; have := hOk.2.2.1.1 rfl rfl; simp [hF] at this
  · intro hF hOk; have := hOk.2.2.1.2 rfl rfl; simp [hF] at this
  · intro sel
    refine ⟨{ st with deviceFeatureSelect := BitVec.ofNat 32 sel, deviceFeaturesSelWritten := true }, ?_, rfl, ?_⟩
    · simp [stepMmio, stepMmioWrite, hDevF, hNotSusp, mmioRegisterABI]
    · unfold MmioDriverAccessOk MmioDriverSelectorWritten
      simp [hDev, mmioRegisterABI]
  · intro sel
    refine ⟨{ st with driverFeatureSelect := BitVec.ofNat 32 sel, driverFeaturesSelWritten := true }, ?_, rfl, ?_⟩
    · simp [stepMmio, stepMmioWrite, hDevF, hNotSusp, mmioRegisterABI]
    · unfold MmioDriverAccessOk MmioDriverSelectorWritten
      simp [hDev, hNotSusp, mmioRegisterABI]
  · intro h; unfold MmioDriverAccessOk at h
    simp [hDev, mmioRegisterABI] at h
  · intro h; unfold MmioDriverAccessOk at h
    simp [hDev, mmioRegisterABI] at h
  · intro h; unfold MmioDriverAccessOk at h
    simp [hDev, mmioRegisterABI] at h
  · intro h; unfold MmioDriverAccessOk at h
    simp [hDev, mmioRegisterABI] at h
  · intro h; unfold MmioDriverAccessOk at h
    simp [hDev, mmioRegisterABI] at h
  · intro h; have := h.1; omega
  · intro hNoRst
    constructor
    · intro h; unfold MmioDriverAccessOk at h
      simp [hDev, hNoRst, mmioRegisterABI] at h
    · intro h; unfold MmioDriverAccessOk at h
      simp [hDev, hNoRst, mmioRegisterABI] at h
  · simp [stepMmio, stepMmioRead, hDevF, mmioRegisterABI]
  · intro hBoth
    constructor
    · simp [stepMmio, stepMmioWrite, hDevF, hBoth, mmioRegisterABI,
        MMIO_INT_USED_BUFFER, MMIO_INT_CONFIG_CHANGE, MMIO_INT_KNOWN_MASK]
    · simp [stepMmio, stepMmioWrite, hDevF, hBoth, mmioRegisterABI,
        MMIO_INT_USED_BUFFER, MMIO_INT_CONFIG_CHANGE, MMIO_INT_KNOWN_MASK]


/-! ## 7. OASIS VIRTIO 1.4 MMIO Device Suspend & Resume Consequence Theorems (§3.4, §4.2) -/

/-- §3.4.1 / §3.4.2: On MMIO, whenever `SUSPEND` is set in `Status`:
    - Driver device-config writes, selector/`SHMSel` writes, `QueueNotify`, and
      `.completeQueueReset` are all rejected;
    - Device used-buffer notifications (`.deviceSignalUsed`) are rejected whenever NOT in the
      §3.4.2 `.suspending` drain phase (`isDeviceSuspendingDrain = false`, e.g. `STATUS_SUSPENDED`
      or `.resuming`). -/
theorem T_mmio_suspend_blocks_config_write_and_notify
    (cfg : MmioDeviceConfig) (st : MmioState)
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSusp : statusHasBit st.status VIRTIO_STATUS_SUSPEND = true)
    (cfgOffset width val notifyVal queueIdx : Nat) :
    stepMmio cfg st (.driver (.writeReg (mmioRegisterLayout.size + cfgOffset) width val)) =
      .rejected (.configAccessNotAllowed st.status) st ∧
    stepMmio cfg st (.driver (.writeReg (mmioOffset .queueNotify) 4 notifyVal)) =
      .rejected (.notifyBeforeDriverOk st.status) st ∧
    (isDeviceSuspendingDrain st.status st.suspendTransition = false →
      stepMmio cfg st (.device (.signalUsed queueIdx)) =
        .rejected (.notifyBeforeDriverOk st.status) st) ∧
    stepMmio cfg st (.driver (.writeReg (mmioOffset .deviceFeaturesSel) 4 val)) =
      .rejected (.configAccessNotAllowed st.status) st ∧
    stepMmio cfg st (.driver (.writeReg (mmioOffset .driverFeaturesSel) 4 val)) =
      .rejected (.configAccessNotAllowed st.status) st ∧
    stepMmio cfg st (.driver (.writeReg (mmioOffset .queueSel) 4 val)) =
      .rejected (.configAccessNotAllowed st.status) st ∧
    stepMmio cfg st (.driver (.writeReg (mmioOffset .shmSel) 4 val)) =
      .rejected (.configAccessNotAllowed st.status) st ∧
    stepMmio cfg st (.device (.completeQueueReset queueIdx)) =
      .rejected (.queueConfigNotAllowed queueIdx st.status) st := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have ⟨hNotLive, hNoCfg, _⟩ := T_lifecycle_suspend_blocks_live_and_config_writes hSusp
  have hNoRstSt : canResetQueueStatus st.status = false := by
    simp [canResetQueueStatus, hSusp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF, hNoCfg]
  · simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF, hNotLive]
  · intro hNotDrain; simp [stepMmio, hNotLive, hNotDrain]
  · simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF, hSusp]
  · simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF, hSusp]
  · simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF, hSusp]
  · simp [stepMmio, stepMmioWrite, mmioRegisterABI, hDevF, hSusp]
  · simp [stepMmio, hNoRstSt]

/-- §3.4.2 (`AMB-22`): On MMIO, a `deviceUpdateConfig` while suspended (`STATUS_SUSPENDED`)
    keeps driver-visible `configSpace` frozen, does NOT raise `MMIO_INT_CONFIG_CHANGE` immediately
    (preserving `interruptStatus`), stages `pendingConfigSpace = some cs'` with
    `deferredConfigChange = true`, and atomically exposes `cs'` + raises `MMIO_INT_CONFIG_CHANGE`
    upon resume. -/
theorem T_mmio_suspend_defers_config_irq_until_resume
    (cfg : MmioDeviceConfig) (st : MmioState) {offset : Nat} {newBytes : List UInt8} {cs' : ConfigSpaceState .mmio}
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hSusp : st.status = STATUS_SUSPENDED)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true)
    (hUpd : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes = some cs') :
    let o1 := stepMmio cfg st (.device (.updateConfig offset newBytes))
    let o2 := stepMmio cfg o1.state (.driver (.writeReg (mmioOffset .status) 4 STATUS_SUSPENDING.toNat))
    let o3 := stepMmio cfg o2.state (.device (.completeResume true))
    o1.state.configSpace = st.configSpace ∧
    o1.state.pendingConfigSpace = some cs' ∧
    o1.state.interruptStatus = st.interruptStatus ∧
    o1.state.deferredConfigChange = true ∧
    o3.state.status = STATUS_INIT_DRIVER_OK ∧
    o3.state.configSpace = cs' ∧
    o3.state.interruptStatus = (st.interruptStatus ||| MMIO_INT_CONFIG_CHANGE) ∧
    o3.state.deferredConfigChange = false ∧
    o3.state.pendingConfigSpace = none := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hDef : ∀ tr, isDeviceConfigChangeDeferred STATUS_SUSPENDED tr = true := by
    intro tr; cases tr <;> decide
  have hWord : (BitVec.ofNat 32 STATUS_SUSPENDING.toNat).toNat = STATUS_SUSPENDING.toNat := by decide
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp only [stepMmio, stepMmioWrite, mmioRegisterABI, MmioStepOutcome.state,
    hDevF, hSusp, hDef, hUpd, hWord, hLocked, hFeat, hValRes,
    show ¬(112 ≥ 256) by decide, show (4 != 4 || 112 % 4 != 0) = false by decide,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Option.getD_some]
  simp

/-- §3.4.2: On MMIO, a `deviceUpdateConfig` during the `.suspending` drain phase
    (`STATUS_SUSPENDING`, `suspendTransition = .suspending`) keeps driver-visible `configSpace`
    frozen, stages `pendingConfigSpace = some cs'` with `deferredConfigChange = true`,
    survives `deviceCompleteSuspend true`, and exposes `cs'` + raises `MMIO_INT_CONFIG_CHANGE`
    on resume. -/
theorem T_mmio_suspending_defers_config_irq_until_resume
    (cfg : MmioDeviceConfig) (st : MmioState) {offset : Nat} {newBytes : List UInt8} {cs' : ConfigSpaceState .mmio}
    (hDev : cfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hStatus : st.status = STATUS_SUSPENDING)
    (hTrans : st.suspendTransition = .suspending)
    (hLocked : st.featuresLocked = true)
    (hFeat : hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = true)
    (hUpd : (st.pendingConfigSpace.getD st.configSpace).deviceUpdate? offset newBytes = some cs') :
    let o1 := stepMmio cfg st (.device (.updateConfig offset newBytes))
    let o2 := stepMmio cfg o1.state (.device (.completeSuspend true))
    let o3 := stepMmio cfg o2.state (.driver (.writeReg (mmioOffset .status) 4 STATUS_SUSPENDING.toNat))
    let o4 := stepMmio cfg o3.state (.device (.completeResume true))
    o1.state.configSpace = st.configSpace ∧
    o1.state.pendingConfigSpace = some cs' ∧
    o1.state.interruptStatus = st.interruptStatus ∧
    o1.state.deferredConfigChange = true ∧
    o2.state.status = STATUS_SUSPENDED ∧
    o2.state.configSpace = st.configSpace ∧
    o2.state.deferredConfigChange = true ∧
    o4.state.status = STATUS_INIT_DRIVER_OK ∧
    o4.state.configSpace = cs' ∧
    o4.state.interruptStatus = (st.interruptStatus ||| MMIO_INT_CONFIG_CHANGE) ∧
    o4.state.deferredConfigChange = false ∧
    o4.state.pendingConfigSpace = none := by
  have hDevF : (cfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDev
  have hDef : isDeviceConfigChangeDeferred STATUS_SUSPENDING .suspending = true := by decide
  have hWord : (BitVec.ofNat 32 STATUS_SUSPENDING.toNat).toNat = STATUS_SUSPENDING.toNat := by decide
  have hValRes : ∀ b, validateStatusWrite STATUS_SUSPENDED STATUS_SUSPENDING.toNat b true =
      .resumeRequested STATUS_SUSPENDING := fun b => by cases b <;> decide
  simp only [stepMmio, stepMmioWrite, mmioRegisterABI, MmioStepOutcome.state,
    hDevF, hStatus, hTrans, hDef, hUpd, hWord, hLocked, hFeat, hValRes,
    show ¬(112 ≥ 256) by decide, show (4 != 4 || 112 % 4 != 0) = false by decide,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true,
    Option.getD_some]
  simp

/-- §3.4.2: MMIO suspend/resume completion either transitions cleanly (`STATUS_SUSPENDED` /
    `STATUS_INIT_DRIVER_OK`) or sets `DEVICE_NEEDS_RESET` (clearing `suspendTransition`,
    `deferredConfigChange`, and `pendingConfigSpace` and raising `MMIO_INT_CONFIG_CHANGE`) on
    failure, and rejects completion for ANY `ok : Bool` whenever the corresponding transition
    or `STATUS_SUSPENDING` is not active. -/
theorem T_mmio_suspend_resume_completion_or_needs_reset
    (cfg : MmioDeviceConfig) (st : MmioState) :
    (st.status = STATUS_SUSPENDING → st.suspendTransition = .suspending →
      (stepMmio cfg st (.device (.completeSuspend true))).state.status = STATUS_SUSPENDED ∧
      (stepMmio cfg st (.device (.completeSuspend true))).state.suspendTransition = .none ∧
      statusHasBit (stepMmio cfg st (.device (.completeSuspend false))).state.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      (stepMmio cfg st (.device (.completeSuspend false))).state.interruptStatus =
        (st.interruptStatus ||| MMIO_INT_CONFIG_CHANGE) ∧
      (stepMmio cfg st (.device (.completeSuspend false))).state.suspendTransition = .none ∧
      (stepMmio cfg st (.device (.completeSuspend false))).state.deferredConfigChange = false ∧
      (stepMmio cfg st (.device (.completeSuspend false))).state.pendingConfigSpace = none) ∧
    (st.status = STATUS_SUSPENDING → st.suspendTransition = .resuming →
      (stepMmio cfg st (.device (.completeResume true))).state.status = STATUS_INIT_DRIVER_OK ∧
      (stepMmio cfg st (.device (.completeResume true))).state.suspendTransition = .none ∧
      statusHasBit (stepMmio cfg st (.device (.completeResume false))).state.status
        VIRTIO_STATUS_DEVICE_NEEDS_RESET = true ∧
      (stepMmio cfg st (.device (.completeResume false))).state.interruptStatus =
        (st.interruptStatus ||| MMIO_INT_CONFIG_CHANGE) ∧
      (stepMmio cfg st (.device (.completeResume false))).state.suspendTransition = .none ∧
      (stepMmio cfg st (.device (.completeResume false))).state.deferredConfigChange = false ∧
      (stepMmio cfg st (.device (.completeResume false))).state.pendingConfigSpace = none) ∧
    (∀ ok : Bool, (st.suspendTransition ≠ .suspending ∨ st.status ≠ STATUS_SUSPENDING) →
      stepMmio cfg st (.device (.completeSuspend ok)) =
        .rejected (.suspendTransitionNotPending st.status) st) ∧
    (∀ ok : Bool, (st.suspendTransition ≠ .resuming ∨ st.status ≠ STATUS_SUSPENDING) →
      stepMmio cfg st (.device (.completeResume ok)) =
        .rejected (.suspendTransitionNotPending st.status) st) := by
  have hNR : statusHasBit (STATUS_SUSPENDING ||| VIRTIO_STATUS_DEVICE_NEEDS_RESET)
      VIRTIO_STATUS_DEVICE_NEEDS_RESET = true := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hSt hTr
    simp [stepMmio, MmioStepOutcome.state, hSt, hTr, hNR]
  · intro hSt hTr
    simp [stepMmio, MmioStepOutcome.state, hSt, hTr, hNR]
  · intro ok hNot
    rcases hNot with hNe | hStNe
    · have hNeB : (st.suspendTransition == .suspending) = false := beq_false_of_ne hNe
      simp [stepMmio, hNeB]
    · have hStB : (st.status == STATUS_SUSPENDING) = false := beq_false_of_ne hStNe
      simp [stepMmio, hStB]
  · intro ok hNot
    rcases hNot with hNe | hStNe
    · have hNeB : (st.suspendTransition == .resuming) = false := beq_false_of_ne hNe
      simp [stepMmio, hNeB]
    · have hStB : (st.status == STATUS_SUSPENDING) = false := beq_false_of_ne hStNe
      simp [stepMmio, hStB]


/-- §3.4.2 (`dev-device-suspend#967db59e`): `stepMmio` rejects writing `SUSPEND` to `Status`
    whenever `VIRTIO_F_SUSPEND` is unnegotiated or before `DRIVER_OK` is set. -/
theorem T_stepMmio_suspend_rejected_unnegotiated_or_preinit
    (cfg : MmioDeviceConfig) (st : MmioState)
    (hCase : (st.status = STATUS_INIT_DRIVER_OK ∧ hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND = false) ∨
      (st.status = 0#8 ∨ st.status = STATUS_INIT_ACK ∨ st.status = STATUS_INIT_DRIVER ∨
        st.status = STATUS_INIT_FEATURES_OK)) :
    ∃ err, stepMmio cfg st (.driver (.writeReg (mmioOffset .status) 4 (st.status ||| VIRTIO_STATUS_SUSPEND).toNat)) =
      .rejected err st := by
  unfold stepMmio stepMmioWrite
  simp only [mmioRegisterABI]
  rcases hCase with ⟨hDok, hNoF⟩ | hPre
  · have hWord : (BitVec.ofNat 32 (STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_SUSPEND).toNat).toNat =
        (STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_SUSPEND).toNat := by decide
    have hVal : ∀ b, validateStatusWrite STATUS_INIT_DRIVER_OK
        (STATUS_INIT_DRIVER_OK ||| VIRTIO_STATUS_SUSPEND).toNat b false =
        .rejected (.suspendNotNegotiated STATUS_INIT_DRIVER_OK STATUS_SUSPENDING) := fun b => by
      cases b <;> decide
    simp only [hDok, hNoF, hWord, hVal, Bool.and_false,
      show ¬(112 ≥ 256) by decide, show (4 != 4 || 112 % 4 != 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩
  · have hWord : (BitVec.ofNat 32 (st.status ||| VIRTIO_STATUS_SUSPEND).toNat).toNat =
        (st.status ||| VIRTIO_STATUS_SUSPEND).toNat := by
      rcases hPre with h | h | h | h <;> rw [h] <;> decide
    obtain ⟨err, hErr⟩ := T_lifecycle_suspend_ignored_before_driver_ok
      (deviceOfferedFeaturesValid .mmio cfg.offeredFeatures cfg.featureDeps &&
        driverAcceptedFeaturesValid .mmio cfg.offeredFeatures st.driverFeatures cfg.featureDeps)
      (st.featuresLocked && hasFeatureBit st.driverFeatures VIRTIO_F_SUSPEND) hPre
    simp only [hWord, hErr,
      show ¬(112 ≥ 256) by decide, show (4 != 4 || 112 % 4 != 0) = false by decide,
      Bool.false_eq_true, ↓reduceIte]
    split <;> exact ⟨_, rfl⟩

/-! ## MMIO ABI checks against the literal register table (§4.2.2) -/

private def mmioControlAddresses : List Nat :=
  [mmioOffset .magicValue, mmioOffset .version, mmioOffset .deviceId,
   mmioOffset .vendorId, mmioOffset .deviceFeatures, mmioOffset .deviceFeaturesSel,
   mmioOffset .driverFeatures, mmioOffset .driverFeaturesSel, mmioOffset .queueSel,
   mmioOffset .queueSizeMax, mmioOffset .queueSize, mmioOffset .queueReady,
   mmioOffset .queueNotify, mmioOffset .interruptStatus, mmioOffset .interruptAck,
   mmioOffset .status, mmioOffset .queueDescLow, mmioOffset .queueDescHigh,
   mmioOffset .queueDriverLow, mmioOffset .queueDriverHigh, mmioOffset .queueDeviceLow,
   mmioOffset .queueDeviceHigh, mmioOffset .shmSel, mmioOffset .shmLenLow,
   mmioOffset .shmLenHigh, mmioOffset .shmBaseLow, mmioOffset .shmBaseHigh,
   mmioOffset .queueReset, mmioOffset .configGeneration]

private def mmioAbiCfg : MmioDeviceConfig :=
  { offeredFeatures := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_F_RING_RESET
    queueMaxSizes := [8]
    configSpaceSize := 1
    ram := { ranges := [] } }

#guard
  let st := initMmioState mmioAbiCfg
  let addresses := mmioControlAddresses
  let holes := ((List.range 64).map (· * 4)).filter (fun off => !addresses.contains off)
  holes.all (fun off =>
    decide (stepMmioRead mmioAbiCfg st off 4 = .rejected (.unknownRegister off) st) &&
    decide (stepMmioWrite mmioAbiCfg st off 4 0 = .rejected (.unknownRegister off) st)) &&
  addresses.all (fun off => [1, 2, 8].all (fun width =>
    let rejected := MmioStepOutcome.rejected (.invalidControlWidthOrAlign off width) st
    decide (stepMmioRead mmioAbiCfg st off width = rejected) &&
    decide (stepMmioWrite mmioAbiCfg st off width 0 = rejected))) &&
  decide (stepMmioRead mmioAbiCfg st 0x091 4 = .rejected (.invalidControlWidthOrAlign 0x091 4) st) &&
  decide (stepMmioWrite mmioAbiCfg st 0x091 4 0 = .rejected (.invalidControlWidthOrAlign 0x091 4) st)

#guard
  let st := { (initMmioState mmioAbiCfg) with configSpace :=
    { deviceConfig := [0x5A], configGeneration := 7 } }
  decide (stepMmioRead mmioAbiCfg st 0x0FC 4 = .readOk 7 st) &&
  decide (stepMmioRead mmioAbiCfg st 0x100 1 = .readOk 0x5A st)

#guard
  let q := QueueSlotConfig.initFor .mmio 0 8
  let st := { (initMmioState mmioAbiCfg) with status := STATUS_INIT_FEATURES_OK, queues := [q] }
  decide (stepMmioWrite mmioAbiCfg st 0x080 4 11 = .ok { st with queues := [{ q with descLo := 11 }] }) &&
  decide (stepMmioWrite mmioAbiCfg st 0x084 4 22 = .ok { st with queues := [{ q with descHi := 22 }] }) &&
  decide (stepMmioWrite mmioAbiCfg st 0x090 4 33 = .ok { st with queues := [{ q with driverLo := 33 }] }) &&
  decide (stepMmioWrite mmioAbiCfg st 0x094 4 44 = .ok { st with queues := [{ q with driverHi := 44 }] }) &&
  decide (stepMmioWrite mmioAbiCfg st 0x0A0 4 55 = .ok { st with queues := [{ q with deviceLo := 55 }] }) &&
  decide (stepMmioWrite mmioAbiCfg st 0x0A4 4 66 = .ok { st with queues := [{ q with deviceHi := 66 }] })

#guard
  let initial := initMmioState mmioAbiCfg
  let selected := { initial with driverFeatures := mmioAbiCfg.offeredFeatures, status := STATUS_INIT_DRIVER }
  let accepted := { selected with featuresLocked := true, status := STATUS_INIT_FEATURES_OK }
  let reset := { accepted with queues := [{ QueueSlotConfig.initFor .mmio 0 8 with resetting := true }] }
  [initial, selected].all (fun st =>
    decide (stepMmioRead mmioAbiCfg st 0x0C0 4 = .rejected .ringResetNotNegotiated st) &&
    decide (stepMmioWrite mmioAbiCfg st 0x0C0 4 1 = .rejected .ringResetNotNegotiated st)) &&
  decide (stepMmioRead mmioAbiCfg accepted 0x0C0 4 = .readOk 0 accepted) &&
  decide (stepMmioWrite mmioAbiCfg accepted 0x0C0 4 1 = .ok reset) &&
  decide (stepMmioRead mmioAbiCfg reset 0x0C0 4 = .readOk 1 reset)

/-! ## OASIS Traceability Bindings -/

attribute [oasis "lifecycle.notify.no_before_driver_ok" refinement] stepMmio_preserves_inv
attribute [oasis "lifecycle.suspend.driver_preconditions_and_handshake" refinement] T_mmio_suspend_resume_completion_or_needs_reset
attribute [oasis "lifecycle.suspend.device_preinit_and_unnegotiated_ignore" refinement] T_stepMmio_suspend_rejected_unnegotiated_or_preinit
attribute [oasis "lifecycle.suspend.driver_quiescence" refinement] T_mmio_suspend_blocks_config_write_and_notify
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" refinement] T_mmio_suspend_blocks_config_write_and_notify
attribute [oasis "lifecycle.suspend.device_ignore_config_writes_while_suspended" refinement] T_mmio_suspend_blocks_config_write_and_notify
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" refinement] T_mmio_suspend_defers_config_irq_until_resume
attribute [oasis "lifecycle.suspend.device_quiescence_and_deferred_config_irq" refinement] T_mmio_suspending_defers_config_irq_until_resume
attribute [oasis "lifecycle.suspend.device_completion_or_needs_reset" refinement] T_mmio_suspend_resume_completion_or_needs_reset
attribute [oasis "config.access.pre_features_ok_read_only" refinement] stepMmio_preserves_inv
attribute [oasis "bridge.addr64.split_32bit_reassembly" refinement] T_mmio_split_write_order_independent
attribute [oasis "bridge.queue.reenable_new_config" refinement] T_mmio_enable_implies_phase1a_layoutWF
attribute [oasis "mmio.probe.magic_version_and_placeholder" refinement] mmioProbeDevice_iff_spec
attribute [oasis "mmio.probe.magic_version_and_placeholder" refinement] mmioDriverAccessCheck_iff
attribute [oasis "mmio.probe.magic_version_and_placeholder" refinement] mmioProbe_and_placeholder_consequences
attribute [oasis "mmio.regs.width_align_direction_and_selectors" refinement] mmioDriverAccessCheck_iff
attribute [oasis "mmio.regs.width_align_direction_and_selectors" refinement] mmioDriverSelectorWrittenOk_iff
attribute [oasis "mmio.regs.width_align_direction_and_selectors" refinement] T_mmio_selector_direction_and_selective_w1c
attribute [oasis "mmio.regs.width_align_direction_and_selectors" refinement] mmio_shm_discovery_and_sentinel_sound
attribute [oasis "mmio.regs.full_32bit_no_truncation" refinement] mmioQueueEnableCheck_iff
attribute [oasis "mmio.regs.full_32bit_no_truncation" refinement] T_mmio_no_32bit_truncation_queue_size
attribute [oasis "mmio.regs.full_32bit_no_truncation" refinement] T_mmio_no_32bit_truncation_status
attribute [oasis "mmio.regs.full_32bit_no_truncation" refinement] T_mmio_no_32bit_truncation_queue_sel
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" refinement] mmioQueueEnableCheck_iff
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" refinement] stepMmio_queueReady_ok_iff
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" refinement] T_mmio_enable_implies_phase1a_layoutWF
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" refinement] T_mmio_enable_implies_declarative_layout
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" refinement] T_mmio_post_enable_immutable
attribute [oasis "mmio.queue.size_ready_and_post_enable_immutability" refinement] T_mmio_resize_safety_bounds
attribute [oasis "mmio.queue.stop_vs_ring_reset" refinement] stepMmio_queueReady_ok_iff
attribute [oasis "mmio.queue.reset_and_reenable" refinement] mmioDriverAccessCheck_iff
attribute [oasis "mmio.queue.reset_and_reenable" refinement] stepMmio_queueReady_ok_iff
attribute [oasis "mmio.queue.reset_and_reenable" refinement] T_mmio_selector_direction_and_selective_w1c
attribute [oasis "mmio.irq.status_ack_and_reset_clear" refinement] T_mmio_reset_complete
attribute [oasis "mmio.irq.status_ack_and_reset_clear" refinement] T_mmio_selector_direction_and_selective_w1c
attribute [oasis "mmio.irq.status_ack_and_reset_clear" refinement] stepMmio_preserves_inv

end LeanVirtio.Transport
