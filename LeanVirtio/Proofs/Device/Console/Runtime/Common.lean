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
# Shared Helpers & Config/Chain Preservation Proofs for §5.3 Console Device Runtimes
-/

module

public import LeanVirtio.Spec.Device.Console.Runtime
public import LeanVirtio.Proofs.Device.Console.Protocol
public import LeanVirtio.Proofs.Device.Runtime.Common
import LeanVirtio.Proofs.Device.Framework
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

@[oasis_helper] theorem hasFeatureBit_or_true_right_con {a b idx : Nat}
    (h : hasFeatureBit b idx = true) :
    hasFeatureBit (a ||| b) idx = true := by
  rw [hasFeatureBit_iff_testBit] at h ⊢
  rw [Nat.testBit_or, h, Bool.or_true]

@[oasis_helper] theorem initConsoleConfigBytesPadded_length (conCfg : ConsoleConfig) (sz : Nat) :
    (initConsoleConfigBytesPadded conCfg sz).length = max CONSOLE_CONFIG_SPACE_SIZE sz := by
  unfold initConsoleConfigBytesPadded
  have hBase : (initConsoleConfigBytes conCfg).length = CONSOLE_CONFIG_SPACE_SIZE :=
    T_console_config_encode_length _
  dsimp only
  split
  · simp [hBase]; omega
  · rw [hBase]; omega

@[oasis_helper] theorem initConsoleConfigBytesPadded_take (conCfg : ConsoleConfig) (sz : Nat) :
    (initConsoleConfigBytesPadded conCfg sz).take CONSOLE_CONFIG_SPACE_SIZE =
      initConsoleConfigBytes conCfg := by
  unfold initConsoleConfigBytesPadded
  have hBase : (initConsoleConfigBytes conCfg).length = CONSOLE_CONFIG_SPACE_SIZE :=
    T_console_config_encode_length _
  dsimp only
  split
  · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  · exact List.take_of_length_le (by omega)

@[oasis_helper] theorem console_wire_layout_abi :
    consoleConfigLayout.offsetOf .cols (by decide) = 0 ∧
    consoleConfigLayout.offsetOf .rows (by decide) = 2 ∧
    consoleConfigLayout.offsetOf .maxNrPorts (by decide) = 4 ∧
    consoleConfigLayout.offsetOf .emergWr (by decide) = 8 ∧
    consoleConfigLayout.widthOf .emergWr (by decide) = 4 ∧
    CONSOLE_CONFIG_SPACE_SIZE = 12 ∧ CONSOLE_CONTROL_HEADER_SIZE = 8 ∧
    CONSOLE_RESIZE_PAYLOAD_SIZE = 4 := by
  decide

@[oasis_helper] theorem console_emerg_config_access_valid {kind : TransportKind} (cs : ConfigSpaceState kind)
    (width : Nat) (hLen : CONSOLE_CONFIG_SPACE_SIZE ≤ cs.deviceConfig.length)
    (hWidth : width = 4) :
    cs.accessValid (consoleConfigLayout.offsetOf .emergWr (by decide)) width = true := by
  unfold ConfigSpaceState.accessValid
  simp [hWidth, console_wire_layout_abi] at hLen ⊢
  omega

/-- **§5.3.3 + §5.3.5 Negotiated Multiport Fallback Soundness (`configureConsoleFeatures`)**:
    `configureConsoleFeatures` activates multiport iff BOTH `conCfg.multiport = true` and
    `VIRTIO_CONSOLE_F_MULTIPORT` is set in `driverFeatures`, falls back to open single-port `0`
    otherwise, preserves pre-init `emergLog`, and always preserves `ConsolePortLifecycleInv`. -/
@[model_check "console.multiport.device_add_unique_and_bounded",
  model_check "console.multiport.device_remove_existing_only",
  model_check "console.multiport.driver_device_ready",
  model_check "console.multiport.init_handshake_order",
  model_check "console.multiport.multiple_console_ports", oasis_helper]
theorem T_console_configureFeatures_sound
    (conCfg : ConsoleConfig) (driverFeatures : Nat) (st : ConsoleState) :
    let st' := configureConsoleFeatures conCfg driverFeatures st
    st'.multiport = (conCfg.multiport && hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT) ∧
    st'.emergLog = st.emergLog ∧
    ConsolePortLifecycleInv st' ∧
    (hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT = false →
      st'.multiport = false ∧
      consolePortDriverReady st'.ports 0 = true ∧
      (∀ q ≥ 2, consoleQueueValid st'.multiport st'.maxNrPorts q = false)) := by
  have hInv := initConsoleState_portLifecycleInv
    { conCfg with multiport := conCfg.multiport && hasFeatureBit driverFeatures VIRTIO_CONSOLE_F_MULTIPORT }
  refine ⟨rfl, rfl, ⟨hInv.ports_in_bounds, hInv.ports_unique⟩, ?_⟩
  intro hNoMp
  refine ⟨by simp [configureConsoleFeatures, initConsoleState, hNoMp],
          by simp [configureConsoleFeatures, initConsoleState, hNoMp, consolePortDriverReady, lookupConsolePort],
          ?_⟩
  intro q hq
  simp only [configureConsoleFeatures, initConsoleState, hNoMp, Bool.and_false,
    consoleQueueValid, consoleNumQueues, CONSOLE_MIN_QUEUES]
  exact decide_eq_false (by omega)

/-- Biconditional equivalence between executable `consoleConfigValid` and declarative `ConsoleConfigValid`. -/
@[oasis_helper] theorem consoleConfigValid_iff (conCfg : ConsoleConfig) :
    consoleConfigValid conCfg = true ↔ ConsoleConfigValid conCfg := by
  simp [consoleConfigValid, ConsoleConfigValid]

/-- Any valid `ConsoleConfig` (`1 ≤ maxNrPorts < 2^32`) encodes `max_nr_ports` without silent
    `BitVec 32` wrap and always exposes `≥ 4` queues (including control queues `2, 3`) in multiport mode. -/
@[oasis_helper] theorem T_console_configValid_no_u32_wrap (conCfg : ConsoleConfig)
    (hValid : consoleConfigValid conCfg = true) :
    (BitVec.ofNat 32 (max 1 conCfg.maxNrPorts)).toNat = conCfg.maxNrPorts ∧
    (conCfg.multiport = true →
      4 ≤ consoleNumQueues true conCfg.maxNrPorts ∧
      consoleQueueValid true conCfg.maxNrPorts CONSOLE_CONTROL_RXQ = true ∧
      consoleQueueValid true conCfg.maxNrPorts CONSOLE_CONTROL_TXQ = true) := by
  have ⟨hPos, hLt⟩ := (consoleConfigValid_iff conCfg).mp hValid
  have hMaxEq : max 1 conCfg.maxNrPorts = conCfg.maxNrPorts := Nat.max_eq_right (by omega)
  refine ⟨?_, ?_⟩
  · rw [hMaxEq]
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by unfold U32_MOD at hLt; omega)
  · intro _
    have hBounds := T_console_queue_indices_in_bounds conCfg.maxNrPorts 0 hPos
    refine ⟨?_, hBounds.2.2.1, hBounds.2.2.2.1⟩
    simp only [consoleNumQueues, ↓reduceIte, hMaxEq]
    omega

/-- Combined PCI/MMIO config validators reject `maxNrPorts = 0`, `maxNrPorts ≥ 2^32`, any
    multiport transport configuration lacking control virtqueues (`< 4` queues), and any
    single-port configuration (`multiport = false`) that spuriously offers `VIRTIO_CONSOLE_F_MULTIPORT`. -/
@[model_check "console.ports.one_or_more_and_queues", oasis_helper]
theorem T_console_bridged_config_valid_rejects_bad_ports
    (conCfg : ConsoleConfig) (pciCfg : PciDeviceConfig) (mmioCfg : MmioDeviceConfig) :
    (conCfg.maxNrPorts = 0 ∨ U32_MOD ≤ conCfg.maxNrPorts →
      consolePciConfigValid conCfg pciCfg = false ∧
      consoleMmioConfigValid conCfg mmioCfg = false) ∧
    (conCfg.multiport = true → pciCfg.queueMaxSizes.length < 4 →
      consolePciConfigValid conCfg pciCfg = false) ∧
    (conCfg.multiport = true → mmioCfg.queueMaxSizes.length < 4 →
      consoleMmioConfigValid conCfg mmioCfg = false) ∧
    (conCfg.multiport = false →
      hasFeatureBit pciCfg.offeredFeatures VIRTIO_CONSOLE_F_MULTIPORT = true →
      consolePciConfigValid conCfg pciCfg = false) ∧
    (conCfg.multiport = false →
      hasFeatureBit mmioCfg.offeredFeatures VIRTIO_CONSOLE_F_MULTIPORT = true →
      consoleMmioConfigValid conCfg mmioCfg = false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hBad
    have hCv : consoleConfigValid conCfg = false := by
      unfold consoleConfigValid
      rcases hBad with h0 | hGe
      · simp [h0]
      · have hF : decide (conCfg.maxNrPorts < U32_MOD) = false := decide_eq_false (by omega)
        simp [hF]
    simp [consolePciConfigValid, consoleMmioConfigValid, hCv]
  · intro hMp hLt
    have hGe : 4 ≤ consoleNumQueues true conCfg.maxNrPorts := by
      simp only [consoleNumQueues, ↓reduceIte]; omega
    have hNe : decide (pciCfg.queueMaxSizes.length = consoleNumQueues true conCfg.maxNrPorts) = false :=
      decide_eq_false (by omega)
    simp [consolePciConfigValid, hMp, hNe]
  · intro hMp hLt
    have hGe : 4 ≤ consoleNumQueues true conCfg.maxNrPorts := by
      simp only [consoleNumQueues, ↓reduceIte]; omega
    have hNe : decide (mmioCfg.queueMaxSizes.length = consoleNumQueues true conCfg.maxNrPorts) = false :=
      decide_eq_false (by omega)
    simp [consoleMmioConfigValid, hMp, hNe]
  · intro hSp hOff
    simp [consolePciConfigValid, hSp, hOff]
  · intro hSp hOff
    simp [consoleMmioConfigValid, hSp, hOff]

@[oasis_helper] theorem enqueueConsoleRxBytes?_preserves_portLifecycleInv
    {st st' : ConsoleState} {portId : Nat} {bs : List UInt8}
    (hPortInv : ConsolePortLifecycleInv st)
    (hEnq : enqueueConsoleRxBytes? st portId bs = some st') :
    ConsolePortLifecycleInv st' ∧ st'.multiport = st.multiport := by
  unfold enqueueConsoleRxBytes? at hEnq
  cases hLook : lookupConsolePort st.ports portId with
  | none => simp [hLook] at hEnq
  | some p =>
    simp only [hLook, Option.some.injEq] at hEnq
    subst hEnq
    refine ⟨⟨?_, ?_⟩, rfl⟩
    · intro q hq
      simp only [updateConsolePort, List.mem_map] at hq
      rcases hq with ⟨cur, hMem, rfl⟩
      split
      · exact hPortInv.ports_in_bounds cur hMem |> fun hLt => by
          have : (cur.portId == p.portId) = true := by assumption
          have hEq : cur.portId = p.portId := eq_of_beq this
          simpa [hEq] using hLt
      · exact hPortInv.ports_in_bounds cur hMem
    · have hMapEq : (updateConsolePort st.ports { p with rxPending := p.rxPending ++ bs }).map
          ConsolePortState.portId = st.ports.map ConsolePortState.portId := by
        unfold updateConsolePort
        rw [List.map_map]
        apply List.map_congr_left
        intro cur _
        dsimp only [Function.comp_apply]
        split
        · rename_i hBeq; exact (eq_of_beq hBeq).symm
        · rfl
      rw [hMapEq]
      exact hPortInv.ports_unique

@[oasis_helper] theorem resizeConsoleSinglePort_preserves_portLifecycleInv
    {st st' : ConsoleState} {cols rows : BitVec 16}
    (hPortInv : ConsolePortLifecycleInv st)
    (hRes : resizeConsoleSinglePort st cols rows = some st') :
    ConsolePortLifecycleInv st' ∧ st'.multiport = st.multiport := by
  unfold resizeConsoleSinglePort at hRes
  split at hRes
  · cases hRes
  · cases hLook : lookupConsolePort st.ports 0 with
    | none => simp [hLook] at hRes
    | some p =>
      simp only [hLook, Option.some.injEq] at hRes
      subst hRes
      refine ⟨⟨?_, ?_⟩, rfl⟩
      · intro q hq
        simp only [updateConsolePort, List.mem_map] at hq
        rcases hq with ⟨cur, hMem, rfl⟩
        split
        · exact hPortInv.ports_in_bounds cur hMem |> fun hLt => by
            have : (cur.portId == p.portId) = true := by assumption
            have hEq : cur.portId = p.portId := eq_of_beq this
            simpa [hEq] using hLt
        · exact hPortInv.ports_in_bounds cur hMem
      · have hMapEq : (updateConsolePort st.ports { p with cols := cols, rows := rows }).map
            ConsolePortState.portId = st.ports.map ConsolePortState.portId := by
          unfold updateConsolePort
          rw [List.map_map]
          apply List.map_congr_left
          intro cur _
          dsimp only [Function.comp_apply]
          split
          · rename_i hBeq; exact (eq_of_beq hBeq).symm
          · rfl
        rw [hMapEq]
        exact hPortInv.ports_unique

@[oasis_helper] theorem pendingRead_length {kind : TransportKind} {pending : Option (ConfigSpaceState kind)}
    (h : ∀ p, pending = some p → CONSOLE_CONFIG_SPACE_SIZE ≤ p.deviceConfig.length)
    (gen : BitVec kind.generationWidth) :
    ∀ p, pending.map (fun q => { q with configGeneration := gen }) = some p →
      CONSOLE_CONFIG_SPACE_SIZE ≤ p.deviceConfig.length := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp hp
  exact h q hq

@[oasis_helper] theorem ConfigSpaceState.writeBytesAt_length
    (bs vals : List UInt8) (offset : Nat) (hIn : offset + vals.length ≤ bs.length) :
    (ConfigSpaceState.writeBytesAt bs offset vals).length = bs.length := by
  simp only [ConfigSpaceState.writeBytesAt, List.length_append, List.length_take, List.length_drop]
  omega

@[oasis_helper] theorem ConfigSpaceState.deviceUpdate?_length
    {kind : TransportKind} {cs cs' : ConfigSpaceState kind} {offset : Nat} {vals : List UInt8}
    (h : cs.deviceUpdate? offset vals = some cs') :
    cs'.deviceConfig.length = cs.deviceConfig.length := by
  unfold ConfigSpaceState.deviceUpdate? at h
  split at h
  · rename_i hIn; cases h
    exact ConfigSpaceState.writeBytesAt_length cs.deviceConfig vals offset hIn
  · cases h

@[oasis_helper] theorem ConfigSpaceState.writeLE?_length
    {kind : TransportKind} {cs cs' : ConfigSpaceState kind} {offset width val : Nat}
    (h : cs.writeLE? offset width val = some cs') :
    cs'.deviceConfig.length = cs.deviceConfig.length := by
  unfold ConfigSpaceState.writeLE? at h
  split at h
  · cases h
  · rename_i hAcc
    have hAccT : cs.accessValid offset width = true := by
      cases hA : cs.accessValid offset width with
      | true => rfl
      | false => simp [hA] at hAcc
    unfold ConfigSpaceState.accessValid at hAccT
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAccT
    have hIn : offset + width ≤ cs.deviceConfig.length := hAccT.2
    dsimp only at h
    split at h
    · cases h
    · rename_i enc hEnc
      cases h
      have hEncLen : enc.length = width := by
        split at hEnc
        · cases hEnc; rfl
        · cases hEnc; rfl
        · cases hEnc; rfl
        · cases hEnc
      exact ConfigSpaceState.writeBytesAt_length cs.deviceConfig enc offset (by omega)

@[oasis_helper] theorem handleConsoleChain_preserves_multiport
    (conCfg : ConsoleConfig) (st st' : ConsoleState) (qIdx : Nat)
    (reqBytes : List UInt8) (hasR hasW : Bool) (wCap : Nat) (resp : List UInt8)
    (hRes : handleConsoleChain conCfg st qIdx reqBytes hasR hasW wCap = .complete st' resp) :
    st'.multiport = st.multiport := by
  have hApply : ∀ msg s', applyConsoleDriverControl st msg = some s' → s'.multiport = st.multiport := by
    intro msg s' hA
    cases msg <;> unfold applyConsoleDriverControl at hA <;> dsimp only at hA <;>
      repeat (first | contradiction | (focus (cases hA <;> rfl)) | split at hA)
  unfold handleConsoleChain at hRes
  by_cases hV : (!consoleQueueValid st.multiport st.maxNrPorts qIdx) = true
  · simp only [hV, ite_true] at hRes; cases hRes
  simp only [hV, Bool.false_eq_true, ite_false] at hRes
  cases hRole : consoleQueueRole qIdx with
  | receiveq portId =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hRB : (if conCfg.policy.zeroLenDirIsViolation = true then hasR else !reqBytes.isEmpty) = true
    · simp only [hRB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hRB, Bool.false_eq_true, ite_false] at hRes
      by_cases hZ : (wCap == 0 && conCfg.policy.rejectZeroWritableCap) = true
      · simp only [hZ, ite_true] at hRes; cases hRes
      · simp only [hZ, Bool.false_eq_true, ite_false] at hRes
        cases hP : lookupConsolePort st.ports portId with
        | none => simp only [hP] at hRes; cases hRes; rfl
        | some p =>
          simp only [hP] at hRes
          by_cases hOp : (!(p.driverReady && p.hostOpen)) = true
          · simp only [hOp, ite_true] at hRes; cases hRes; rfl
          · simp only [hOp, Bool.false_eq_true, ite_false] at hRes; cases hRes; rfl
  | transmitq portId =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hWB : (if conCfg.policy.zeroLenDirIsViolation = true then hasW else decide (wCap > 0)) = true
    · simp only [hWB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hWB, Bool.false_eq_true, ite_false] at hRes
      cases hP : lookupConsolePort st.ports portId with
      | none => simp only [hP] at hRes; cases hRes; rfl
      | some p =>
        simp only [hP] at hRes
        by_cases hOp : (!(p.driverReady && p.guestOpen)) = true
        · simp only [hOp, ite_true] at hRes; cases hRes; rfl
        · simp only [hOp, Bool.false_eq_true, ite_false] at hRes; cases hRes; rfl
  | controlRx =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hRB : (if conCfg.policy.zeroLenDirIsViolation = true then hasR else !reqBytes.isEmpty) = true
    · simp only [hRB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hRB, Bool.false_eq_true, ite_false] at hRes
      by_cases hZ : (wCap == 0 && conCfg.policy.rejectZeroWritableCap) = true
      · simp only [hZ, ite_true] at hRes; cases hRes
      · simp only [hZ, Bool.false_eq_true, ite_false] at hRes
        cases hPend : st.pendingControlRx with
        | nil => simp only [hPend] at hRes; cases hRes; rfl
        | cons m ms =>
          simp only [hPend] at hRes
          by_cases hGt : m.length > wCap
          · simp only [hGt, ite_true] at hRes; cases hRes
          · simp only [hGt, ite_false] at hRes
            by_cases hOv : m.length ≥ U32_MOD
            · simp only [hOv, ite_true] at hRes; cases hRes
            · simp only [hOv, ite_false] at hRes; cases hRes; rfl
  | controlTx =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hWB : (if conCfg.policy.zeroLenDirIsViolation = true then hasW else decide (wCap > 0)) = true
    · simp only [hWB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hWB, Bool.false_eq_true, ite_false] at hRes
      cases hDec : decodeConsoleControlMsg? reqBytes with
      | none => simp only [hDec] at hRes; cases hRes
      | some msg =>
        simp only [hDec] at hRes
        cases hA : applyConsoleDriverControl st msg with
        | none => simp only [hA] at hRes; cases hRes
        | some st1 => simp only [hA] at hRes; cases hRes; exact hApply msg st1 hA

@[oasis_helper] theorem handleConsoleChain_fault_state_eq
    (conCfg : ConsoleConfig) (st st' : ConsoleState) (qIdx : Nat)
    (reqBytes : List UInt8) (hasR hasW : Bool) (wCap : Nat) (reason : DeviceFaultReason)
    (hRes : handleConsoleChain conCfg st qIdx reqBytes hasR hasW wCap = .fault st' reason) :
    st' = st := by
  unfold handleConsoleChain at hRes
  by_cases hV : (!consoleQueueValid st.multiport st.maxNrPorts qIdx) = true
  · simp only [hV, ite_true] at hRes; cases hRes; rfl
  simp only [hV, Bool.false_eq_true, ite_false] at hRes
  cases hRole : consoleQueueRole qIdx with
  | receiveq portId =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hRB : (if conCfg.policy.zeroLenDirIsViolation = true then hasR else !reqBytes.isEmpty) = true
    · simp only [hRB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hRB, Bool.false_eq_true, ite_false] at hRes
      by_cases hZ : (wCap == 0 && conCfg.policy.rejectZeroWritableCap) = true
      · simp only [hZ, ite_true] at hRes; cases hRes; rfl
      · simp only [hZ, Bool.false_eq_true, ite_false] at hRes
        cases hP : lookupConsolePort st.ports portId with
        | none => simp only [hP] at hRes; cases hRes
        | some p =>
          simp only [hP] at hRes
          by_cases hOp : (!(p.driverReady && p.hostOpen)) = true
          · simp only [hOp, ite_true] at hRes; cases hRes
          · simp only [hOp, Bool.false_eq_true, ite_false] at hRes; cases hRes
  | transmitq portId =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hWB : (if conCfg.policy.zeroLenDirIsViolation = true then hasW else decide (wCap > 0)) = true
    · simp only [hWB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hWB, Bool.false_eq_true, ite_false] at hRes
      cases hP : lookupConsolePort st.ports portId with
      | none => simp only [hP] at hRes; cases hRes
      | some p =>
        simp only [hP] at hRes
        by_cases hOp : (!(p.driverReady && p.guestOpen)) = true
        · simp only [hOp, ite_true] at hRes; cases hRes
        · simp only [hOp, Bool.false_eq_true, ite_false] at hRes; cases hRes
  | controlRx =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hRB : (if conCfg.policy.zeroLenDirIsViolation = true then hasR else !reqBytes.isEmpty) = true
    · simp only [hRB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hRB, Bool.false_eq_true, ite_false] at hRes
      by_cases hZ : (wCap == 0 && conCfg.policy.rejectZeroWritableCap) = true
      · simp only [hZ, ite_true] at hRes; cases hRes; rfl
      · simp only [hZ, Bool.false_eq_true, ite_false] at hRes
        cases hPend : st.pendingControlRx with
        | nil => simp only [hPend] at hRes; cases hRes
        | cons m ms =>
          simp only [hPend] at hRes
          by_cases hGt : m.length > wCap
          · simp only [hGt, ite_true] at hRes; cases hRes; rfl
          · simp only [hGt, ite_false] at hRes
            by_cases hOv : m.length ≥ U32_MOD
            · simp only [hOv, ite_true] at hRes; cases hRes; rfl
            · simp only [hOv, ite_false] at hRes; cases hRes
  | controlTx =>
    rw [hRole] at hRes; dsimp only at hRes
    by_cases hWB : (if conCfg.policy.zeroLenDirIsViolation = true then hasW else decide (wCap > 0)) = true
    · simp only [hWB, ite_true] at hRes
      cases hPol : conCfg.policy.dirViolationPolicy <;> simp only [hPol] at hRes <;> cases hRes <;> rfl
    · simp only [hWB, Bool.false_eq_true, ite_false] at hRes
      cases hDec : decodeConsoleControlMsg? reqBytes with
      | none => simp only [hDec] at hRes; cases hRes; rfl
      | some msg =>
        simp only [hDec] at hRes
        cases hA : applyConsoleDriverControl st msg with
        | none => simp only [hA] at hRes; cases hRes; rfl
        | some st1 => simp only [hA] at hRes; cases hRes

@[oasis_helper] theorem execConsoleProtocolChain_fault_state_eq
    (conCfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem) (qIdx : Nat)
    (readable writable : List GuestRange) (dev' : ConsoleState) (mem' : ByteMem) (reason : DeviceFaultReason)
    (hExec : execDeviceProtocolChain (consoleProtocol conCfg) st mem qIdx readable writable =
      .faulted dev' mem' reason) :
    dev' = st := by
  unfold execDeviceProtocolChain consoleProtocol at hExec
  dsimp only at hExec
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hExec
  cases hH : handleConsoleChain conCfg st qIdx (readByteStream mem readable)
      (!readable.isEmpty) (!writable.isEmpty) (totalRangeBytes writable) with
  | complete _ _ =>
    simp only [hH] at hExec
    split at hExec
    · cases hExec; rfl
    · split at hExec <;> (cases hExec <;> rfl)
  | fault st' r =>
    simp only [hH] at hExec
    cases hExec
    exact handleConsoleChain_fault_state_eq conCfg st dev' qIdx _ _ _ _ reason hH

@[oasis_helper] theorem execConsoleProtocolChain_preserves_inv
    (conCfg : ConsoleConfig) (st : ConsoleState) (mem : ByteMem) (qIdx : Nat)
    (readable writable : List GuestRange) (st' : ConsoleState) (mem' : ByteMem) (usedLen : Nat)
    (hPortInv : ConsolePortLifecycleInv st)
    (hExec : execDeviceProtocolChain (consoleProtocol conCfg) st mem qIdx readable writable =
      .completed st' mem' usedLen) :
    ConsolePortLifecycleInv st' ∧ st'.multiport = st.multiport := by
  rcases execDeviceProtocolChain_usedLen_sound (consoleProtocol conCfg) st st' mem mem'
    qIdx readable writable usedLen hExec with ⟨resp, hHandle, _, _⟩
  exact ⟨T_console_handleChain_preserves_portLifecycleInv conCfg st st' qIdx _ _ _ _ resp hPortInv hHandle,
         handleConsoleChain_preserves_multiport conCfg st st' qIdx _ _ _ _ resp hHandle⟩

@[oasis_helper] theorem emitConsoleDeviceControl_preserves_multiport
    {st st' : ConsoleState} {msg : ConsoleControlMsg}
    (hEmit : emitConsoleDeviceControl st msg = some st') :
    st'.multiport = st.multiport := by
  cases msg <;> unfold emitConsoleDeviceControl at hEmit <;>
    repeat (first | contradiction | (cases hEmit; rfl) | split at hEmit)

@[oasis_helper] theorem ite_bool_imp {α : Type} (b : Bool) (t e : α) (P Q : α → Prop)
    (h : P (if b = true then t else e))
    (ht : P t → Q t) (hf : P e → Q e) :
    Q (if b = true then t else e) := by
  cases b
  · exact hf h
  · exact ht h

@[oasis_helper] theorem consoleForallSteps_of_inv {State Action Result : Type}
    (step : State → Action → State × Result)
    (Inv : State → Prop)
    (P : State → Action → State → Result → Prop)
    (hInvStep : ∀ s a, Inv s → Inv (step s a).1)
    (hStep : ∀ s a, Inv s → let (s', r) := step s a; P s a s' r) :
    ∀ s₀ acts, Inv s₀ → consoleForallSteps step P s₀ acts := by
  intro s₀ acts hInv
  induction acts generalizing s₀ with
  | nil => trivial
  | cons a rest ih => exact ⟨hStep s₀ a hInv, ih (step s₀ a).1 (hInvStep s₀ a hInv)⟩

@[oasis_helper] theorem emerg_allowed_fields {offered offset width : Nat}
    (hAllow : consoleEmergWriteAllowed offered offset width = true) :
    hasFeatureBit offered VIRTIO_CONSOLE_F_EMERG_WRITE = true ∧
    offset = consoleConfigLayout.offsetOf .emergWr (by decide) ∧
    width = 4 := by
  unfold consoleEmergWriteAllowed at hAllow
  simp only [Bool.and_eq_true, beq_iff_eq] at hAllow
  exact ⟨hAllow.1.1, hAllow.1.2, hAllow.2⟩

end LeanVirtio.Device
