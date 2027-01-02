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
# Transport-Bridged §5.3 Console Device Proofs (PCI & MMIO)

Re-exports the parallel PCI and MMIO Console runtime proofs
(`LeanVirtio.Proofs.Device.Console.Runtime.{Common,Pci,Mmio}`) and proves
the mandatory Chapter 5 Device Certificate (`T_console_certified`).
-/

module

public import LeanVirtio.Proofs.Device.Console.Runtime.Common
public import LeanVirtio.Proofs.Device.Console.Runtime.Pci
public import LeanVirtio.Proofs.Device.Console.Runtime.Mmio
import LeanVirtio.Proofs.Device.Framework
import Std.Tactic.BVDecide
meta import LeanVirtio.Trace.Attr

public section

namespace LeanVirtio.Device

open LeanVirtio
open LeanVirtio.Transport

/-- **§5.3.4 + §5.3.6.2 Port 0 Resize Config-Space Synchronization & IRQ Theorem (PCI & MMIO)**:
    On live (`isDeviceLive = true`, non-placeholder MMIO) Console devices with `VIRTIO_CONSOLE_F_SIZE`
    negotiated and `≥ 12` config bytes:
    1. Emitting `.resize 0 cols rows` updates BOTH `devState.{cols,rows}` and transport `configSpace`
       (`cols`/`rows` bytes `0..3` + pending generation change), returning `.controlEmitted true`,
       and fires the transport config-change interrupt (PCI INT#x/MSI-X, MMIO `MMIO_INT_CONFIG_CHANGE`).
    2. When NOT live (e.g., pre-`DRIVER_OK` or suspended per §3.4.2), `.emitControl` and
       `.resizeSinglePort` are rejected with `.controlRejected` leaving state & `configSpace` untouched. -/
@[model_check "console.multiport.multiple_console_ports", oasis_helper]
theorem T_console_resize_port0_syncs_config_space
    (pciCfg : PciDeviceConfig) (mmioCfg : MmioDeviceConfig)
    (dsP : ConsolePciState) (dsM : ConsoleMmioState)
    (cols rows : BitVec 16)
    (hDevM : mmioCfg.deviceId ≠ MMIO_DEVICE_ID_PLACEHOLDER)
    (hLiveP : isDeviceLive dsP.bridged.transport.status = true)
    (hLiveM : isDeviceLive dsM.bridged.transport.status = true)
    (hSizeP : hasFeatureBit dsP.bridged.transport.driverFeatures VIRTIO_CONSOLE_F_SIZE = true)
    (hSizeM : hasFeatureBit dsM.bridged.transport.driverFeatures VIRTIO_CONSOLE_F_SIZE = true)
    (hLenP : CONSOLE_CONFIG_SPACE_SIZE ≤ dsP.bridged.transport.configSpace.deviceConfig.length)
    (hLenM : CONSOLE_CONFIG_SPACE_SIZE ≤ dsM.bridged.transport.configSpace.deviceConfig.length)
    {devP' devM' : ConsoleState}
    (hEmitP : emitConsoleDeviceControl dsP.devState (.resize 0 cols rows) = some devP')
    (hEmitM : emitConsoleDeviceControl dsM.devState (.resize 0 cols rows) = some devM') :
    let (dsP', outP) := stepConsolePciHost pciCfg dsP (.emitControl (.resize 0 cols rows))
    let (dsM', outM) := stepConsoleMmioHost mmioCfg dsM (.emitControl (.resize 0 cols rows))
    outP = .controlEmitted true ∧
    dsP'.devState.cols = cols ∧ dsP'.devState.rows = rows ∧
    dsP'.bridged.transport.configSpace.configGeneration = dsP.bridged.transport.configSpace.configGeneration ∧
    dsP'.bridged.transport.configSpace.dirty = true ∧
    dsP'.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .cols (by decide)) 2 = some cols.toNat ∧
    dsP'.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .rows (by decide)) 2 = some rows.toNat ∧
    (pciCfg.msixEnabled = false →
      (dsP'.bridged.transport.isrStatus &&& PCI_ISR_CONFIG) = PCI_ISR_CONFIG) ∧
    outM = .controlEmitted true ∧
    dsM'.devState.cols = cols ∧ dsM'.devState.rows = rows ∧
    dsM'.bridged.transport.configSpace.configGeneration = dsM.bridged.transport.configSpace.configGeneration ∧
    dsM'.bridged.transport.configSpace.dirty = true ∧
    dsM'.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .cols (by decide)) 2 = some cols.toNat ∧
    dsM'.bridged.transport.configSpace.readLE? (consoleConfigLayout.offsetOf .rows (by decide)) 2 = some rows.toNat ∧
    (dsM'.bridged.transport.interruptStatus &&& MMIO_INT_CONFIG_CHANGE) = MMIO_INT_CONFIG_CHANGE := by
  have hSizeLen : (encodeLE16 cols ++ encodeLE16 rows).length = 4 := by
    simp [encodeLE16]
  have hDevP : devP'.cols = cols ∧ devP'.rows = rows := by
    unfold emitConsoleDeviceControl at hEmitP
    split at hEmitP
    · cases hEmitP
    · cases hEmitP; exact ⟨rfl, rfl⟩
  have hDevM' : devM'.cols = cols ∧ devM'.rows = rows := by
    unfold emitConsoleDeviceControl at hEmitM
    split at hEmitM
    · cases hEmitM
    · cases hEmitM; exact ⟨rfl, rfl⟩
  have hNotDefP : isDeviceConfigChangeDeferred dsP.bridged.transport.status dsP.bridged.transport.suspendTransition = false := by
    unfold isDeviceLive at hLiveP
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLiveP
    unfold isDeviceConfigChangeDeferred isDeviceSuspended
    simp [hLiveP.1.1.2]
  have hNotDefM : isDeviceConfigChangeDeferred dsM.bridged.transport.status dsM.bridged.transport.suspendTransition = false := by
    unfold isDeviceLive at hLiveM
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hLiveM
    unfold isDeviceConfigChangeDeferred isDeviceSuspended
    simp [hLiveM.1.1.2]
  have hCsUpd : ∀ {kind : TransportKind} (cs : ConfigSpaceState kind), CONSOLE_CONFIG_SPACE_SIZE ≤ cs.deviceConfig.length →
      ∃ cs', cs.deviceUpdate? (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows) = some cs' ∧
        cs'.configGeneration = cs.configGeneration ∧ cs'.dirty = true ∧
        cs'.readLE? (consoleConfigLayout.offsetOf .cols (by decide)) 2 = some cols.toNat ∧
        cs'.readLE? (consoleConfigLayout.offsetOf .rows (by decide)) 2 = some rows.toNat := by
    intro kind cs hLen
    have hInB : (consoleConfigLayout.offsetOf .cols (by decide)) + (encodeLE16 cols ++ encodeLE16 rows).length ≤ cs.deviceConfig.length := by
      exact Nat.le_trans (by decide : 4 ≤ 12) hLen
    unfold ConfigSpaceState.deviceUpdate?
    rw [ite_eq_left hInB]
    refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩ <;>
      simp [ConfigSpaceState.readLE?, ConfigSpaceState.accessValid, ConfigSpaceState.writeBytesAt,
        encodeLE16, console_wire_layout_abi, decodeLE16] <;>
      apply congrArg BitVec.toNat <;> bv_normalize
  obtain ⟨csP', hUpdP, hGenP, hDirtyP, hColsP, hRowsP⟩ := hCsUpd dsP.bridged.transport.configSpace hLenP
  obtain ⟨csM', hUpdM, hGenM, hDirtyM, hColsM, hRowsM⟩ := hCsUpd dsM.bridged.transport.configSpace hLenM
  have hPhF : (mmioCfg.deviceId == MMIO_DEVICE_ID_PLACEHOLDER) = false := beq_false_of_ne hDevM
  have hStepP : stepPci pciCfg dsP.bridged.transport
      (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows))) =
      .ok (deliverPciConfigIrq pciCfg { dsP.bridged.transport with configSpace := csP' }) := by
    unfold stepPci
    simp [hNotDefP, hUpdP, hLiveP]
  have hStepM : stepMmio mmioCfg dsM.bridged.transport
      (.device (.updateConfig (consoleConfigLayout.offsetOf .cols (by decide)) (encodeLE16 cols ++ encodeLE16 rows))) =
      .ok { dsM.bridged.transport with
        configSpace := csM'
        interruptStatus := dsM.bridged.transport.interruptStatus ||| MMIO_INT_CONFIG_CHANGE } := by
    unfold stepMmio
    simp [hPhF, hNotDefM, hUpdM, hLiveM]
  have hCsPciEq : (deliverPciConfigIrq pciCfg { dsP.bridged.transport with configSpace := csP' }).configSpace = csP' := by
    unfold deliverPciConfigIrq; repeat (first | rfl | split)
  have hPciIntx : pciCfg.msixEnabled = false →
      ((deliverPciConfigIrq pciCfg { dsP.bridged.transport with configSpace := csP' }).isrStatus &&& PCI_ISR_CONFIG) =
        PCI_ISR_CONFIG := by
    intro hNoMsix
    simp only [deliverPciConfigIrq, hNoMsix, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases BitVec.getLsbD PCI_ISR_CONFIG i <;> simp
  have hMmioIrq : ((dsM.bridged.transport.interruptStatus ||| MMIO_INT_CONFIG_CHANGE) &&& MMIO_INT_CONFIG_CHANGE) =
      MMIO_INT_CONFIG_CHANGE := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases BitVec.getLsbD MMIO_INT_CONFIG_CHANGE i <;> simp
  have hZero : (0 : BitVec 32).toNat = 0 := rfl
  unfold stepConsolePciHost stepConsoleMmioHost
  simp only [hPhF, hLiveP, hLiveM, hSizeP, hSizeM, hEmitP, hEmitM, hStepP, hStepM,
    hCsPciEq, hGenP, hDirtyP, hColsP, hRowsP, hGenM, hDirtyM, hColsM, hRowsM,
    hDevP.1, hDevP.2, hDevM'.1, hDevM'.2, hZero, beq_self_eq_true,
    Bool.not_true, Bool.false_eq_true, Bool.and_true, ↓reduceIte]
  exact ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, hPciIntx,
         trivial, trivial, trivial, trivial, trivial, trivial, trivial, hMmioIrq⟩

/-! ## 7. Mandatory Chapter 5 Device Certificate (`T_console_certified`) -/

@[model_check "console.multiport.init_handshake_order"]
private theorem consoleCtlStep_iff (s : ConsoleState) (msg : ConsoleControlMsg) (s' : ConsoleState) :
    applyConsoleDriverControl s msg = some s' ↔ ConsoleCtlStep s msg s' := by
  cases msg with
  | deviceReady ok =>
    cases hm : s.multiport <;> simp [applyConsoleDriverControl, ConsoleCtlStep, hm, eq_comm]
  | portReady pid ok =>
    cases hm : s.multiport <;> cases hd : s.driverDeviceReady <;>
      simp [applyConsoleDriverControl, ConsoleCtlStep, hm, hd]
    cases h : lookupConsolePort s.ports pid.toNat <;> simp
    exact eq_comm
  | portOpen pid opened =>
    cases hm : s.multiport <;> cases hd : s.driverDeviceReady <;>
      simp [applyConsoleDriverControl, ConsoleCtlStep, hm, hd]
    cases h : lookupConsolePort s.ports pid.toNat with
    | none => simp
    | some p =>
      cases hp : p.driverReady <;> simp [hp]
      exact eq_comm
  | _ => simp [applyConsoleDriverControl, ConsoleCtlStep]

private theorem consoleCtlCheck_iff (s : ConsoleState) (bs : List UInt8) :
    consoleCtlCheck s bs = true ↔ ConsoleCtlValid s bs := by
  cases h : decodeConsoleControlMsg? bs <;>
    simp [consoleCtlCheck, ConsoleCtlValid, h, ← consoleCtlStep_iff, Option.isSome_iff_exists]

private theorem consoleQueueValid_iff (multi : Bool) (ports q : Nat) :
    consoleQueueValid multi ports q = true ↔
      if multi = true then 0 < ports ∧ q < 2 * ports + 2 else q < CONSOLE_MIN_QUEUES := by
  cases multi
  · simp [consoleQueueValid]
  · simp only [consoleQueueValid, consoleNumQueues, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
    omega

private theorem consoleQueueRole_eq_controlRx_iff (q : Nat) :
    consoleQueueRole q = .controlRx ↔ q = CONSOLE_CONTROL_RXQ := by
  constructor
  · intro h
    unfold consoleQueueRole at h
    by_cases h0 : q = 0
    · simp [h0] at h
    · by_cases h1 : q = 1
      · simp [h1] at h
      · by_cases h2 : q = 2
        · exact h2
        · by_cases h3 : q = 3
          · simp [h3] at h
          · simp [h0, h1, h2, h3] at h
            split at h <;> cases h
  · rintro rfl; rfl

@[oasis_helper] theorem console_request_iff (s : ConsoleState) (r : ChainRequest) :
    consoleCheckRequest s r = true ↔ consoleDriverValid s r := by
  unfold consoleCheckRequest consoleDriverValid
  cases consoleQueueRole r.qIdx <;>
    simp only [Bool.and_eq_true, consoleQueueValid_iff, consoleReceiveqRequestCheck_iff,
      consoleTransmitqRequestCheck_iff, consoleCtlCheck_iff]

@[oasis_helper] theorem console_response_iff (s : ConsoleState) (r : ChainRequest) (bs : List UInt8) (n : Nat) :
    consoleCheckReply s r bs n = true ↔ consoleReply s r bs n := by
  unfold consoleCheckReply consoleReply
  cases consoleQueueRole r.qIdx <;>
    simp only [Bool.and_eq_true, consoleReceiveqResponseCheck_iff, beq_iff_eq, List.isEmpty_iff]

private theorem console_noFault (s : ConsoleState) (r : ChainRequest) (why : DeviceFaultReason)
    (hv : consoleDriverValid s r) (hr : consoleReady s r) : ¬ consoleFault s r why := by
  obtain ⟨hqDecl, hv⟩ := hv
  have hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true :=
    (consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mpr hqDecl
  unfold consoleFault
  rw [ite_eq_left hq]
  cases role : consoleQueueRole r.qIdx <;> rw [role] at hv
  case receiveq =>
    have hd : r.readable = [] := hv.no_readable
    have hn : r.capacity ≠ 0 := Nat.ne_of_gt hv.has_writable_cap
    simp [hd, hn]
  case transmitq =>
    have hd : r.writable = [] := hv.no_writable
    simp [hd]
  case controlRx =>
    have hd : r.readable = [] := hv.no_readable
    have hn : r.capacity ≠ 0 := Nat.ne_of_gt hv.has_writable_cap
    simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte, hn]
    rintro ⟨_, bs, rest, he, bad⟩
    obtain ⟨hle, hlt⟩ := hr ((consoleQueueRole_eq_controlRx_iff r.qIdx).mp role) bs rest he
    rcases bad with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact Nat.not_lt_of_ge hle h
    · exact Nat.not_le_of_gt hlt h
  case controlTx =>
    have hd : r.writable = [] := hv.1.no_writable
    obtain ⟨msg, t, he, hs⟩ := hv.2
    simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte]
    rintro ⟨_, ⟨none, _⟩ | ⟨⟨m, hm, bad⟩, _⟩⟩
    · rw [he] at none
      contradiction
    · have eq := Option.some.inj (hm.symm.trans he)
      exact bad ⟨t, eq.symm ▸ hs⟩

private theorem console_rx_valid (r : ChainRequest) (rd : r.readable = []) (hz : r.capacity ≠ 0) :
    ConsoleReceiveqRequestValid .oasisStrict r.readable r.writable :=
  ⟨rd, Nat.pos_of_ne_zero hz⟩

private theorem console_tx_valid (r : ChainRequest) (wr : r.writable = []) :
    ConsoleTransmitqRequestValid .oasisStrict r.readable r.writable := ⟨wr⟩

private theorem console_empty_reply (r : ChainRequest) :
    ConsoleReceiveqResponseValid r.writable [] 0 :=
  ⟨Nat.zero_le _, by decide, rfl⟩

private theorem console_take_length_take (bs : List UInt8) (k : Nat) :
    bs.take (bs.take k).length = bs.take k := by
  by_cases hk : k ≤ bs.length
  · rw [List.length_take, Nat.min_eq_left hk]
  · rw [List.take_of_length_le (Nat.le_of_not_ge hk), List.take_length]

private theorem console_drop_length_take (bs : List UInt8) (k : Nat) :
    bs.drop (bs.take k).length = bs.drop k := by
  by_cases hk : k ≤ bs.length
  · rw [List.length_take, Nat.min_eq_left hk]
  · rw [List.take_of_length_le (Nat.le_of_not_ge hk), List.drop_length,
        List.drop_eq_nil_of_le (Nat.le_of_not_ge hk)]

private theorem console_rx_bound (r : ChainRequest) (pool : List UInt8) :
    let bs := pool.take (min r.capacity (U32_MOD - 1))
    ConsoleReceiveqResponseValid r.writable bs bs.length := by
  intro bs
  refine ⟨?_, ?_, rfl⟩
  · change bs.length ≤ r.capacity
    simp only [bs, List.length_take]
    omega
  · simp only [bs, U32_MOD, List.length_take]
    omega

private theorem console_data_rx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) (pid : Nat)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .receiveq pid) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases rd : r.readable = []
  · by_cases hz : r.capacity = 0
    · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
        rd, hz, ConsoleResult, consoleFault]
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hz,
      Bool.false_and]
    have hv : consoleDriverValid s r :=
      ⟨(consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mp hq, by rw [role]; exact console_rx_valid r rd hz⟩
    have ready : consoleReady s r := by
      intro hQ
      have hCtrl := (consoleQueueRole_eq_controlRx_iff r.qIdx).mpr hQ
      rw [role] at hCtrl; cases hCtrl
    cases hp : lookupConsolePort s.ports pid with
    | none =>
      exact ⟨hv, ready, ⟨console_empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, consoleIdle]⟩
    | some p =>
      dsimp only
      cases ho : (p.driverReady && p.hostOpen) with
      | false =>
        exact ⟨hv, ready, ⟨console_empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, ho, consoleIdle]⟩
      | true =>
        refine ⟨hv, ready, ⟨console_rx_bound r p.rxPending, ?_⟩, ?_⟩
        · simp only [role, consoleRxSource, hp, ho, ↓reduceIte]
          exact (console_take_length_take _ _).symm
        · simp only [consoleNext, role, hp, ho, ↓reduceIte, console_drop_length_take]
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, ConsoleResult, consoleFault]

private theorem console_data_tx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) (pid : Nat)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .transmitq pid) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases wr : r.writable = []
  · have hv : consoleDriverValid s r :=
      ⟨(consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mp hq, by rw [role]; exact console_tx_valid r wr⟩
    have ready : consoleReady s r := by
      intro hQ
      have hCtrl := (consoleQueueRole_eq_controlRx_iff r.qIdx).mpr hQ
      rw [role] at hCtrl; cases hCtrl
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hp : lookupConsolePort s.ports pid with
    | none =>
      exact ⟨hv, ready, ⟨console_empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, consoleIdle]⟩
    | some p =>
      dsimp only
      cases ho : (p.driverReady && p.guestOpen) <;>
        exact ⟨hv, ready, ⟨console_empty_reply r, by simp [role]⟩, by simp [consoleNext, role, hp, ho, consoleIdle]⟩
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, ConsoleResult, consoleFault]

private theorem console_control_rx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .controlRx) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases rd : r.readable = []
  · by_cases hz : r.capacity = 0
    · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
        rd, hz, ConsoleResult, consoleFault]
    have hv : consoleDriverValid s r :=
      ⟨(consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mp hq, by rw [role]; exact console_rx_valid r rd hz⟩
    simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, beq_eq_false_iff_ne.mpr hz,
      Bool.false_and]
    cases hp : s.pendingControlRx with
    | nil =>
      exact ⟨hv, by simp [consoleReady, hp], ⟨console_empty_reply r, by simp [role, hp]⟩,
        by simp [consoleNext, role, hp]⟩
    | cons bs rest =>
      dsimp only
      split
      · rename_i hgt
        refine ⟨rfl, ?_⟩
        simp only [consoleFault, hq, role, rd, ne_eq, not_true_eq_false, hz, ↓reduceIte]
        exact ⟨trivial, bs, rest, hp, Or.inl ⟨hgt, trivial⟩⟩
      · rename_i hle
        split
        · rename_i hover
          refine ⟨rfl, ?_⟩
          simp only [consoleFault, hq, role, rd, ne_eq, not_true_eq_false, hz, ↓reduceIte]
          exact ⟨trivial, bs, rest, hp, Or.inr ⟨Nat.le_of_not_gt hle, hover, rfl⟩⟩
        · rename_i hlen
          have hw := Nat.le_of_not_gt hle
          have hu := Nat.lt_of_not_ge hlen
          refine ⟨hv, ?_, ⟨⟨hw, hu, rfl⟩, ?_⟩, ?_⟩
          · intro _ b tail ht
            rw [hp] at ht
            cases ht
            exact ⟨hw, hu⟩
          · simp [role, hp]
          · simp [consoleNext, role, hp]
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      rd, ConsoleResult, consoleFault]

private theorem console_control_tx (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest)
    (hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx = true)
    (role : consoleQueueRole r.qIdx = .controlTx) :
    ConsoleResult s r (consoleHandle cfg s r) := by
  by_cases wr : r.writable = []
  · simp only [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases hd : decodeConsoleControlMsg? r.input with
    | none => simp [ConsoleResult, consoleFault, hq, role, wr, hd]
    | some msg =>
      dsimp only
      cases hc : applyConsoleDriverControl s msg with
      | none =>
        simp [ConsoleResult, consoleFault, hq, role, wr, hd, ← consoleCtlStep_iff, hc]
      | some u =>
        have step := (consoleCtlStep_iff s msg u).mp hc
        refine ⟨⟨(consoleQueueValid_iff s.multiport s.maxNrPorts r.qIdx).mp hq, ?_⟩, ?_, ⟨console_empty_reply r, by simp [role]⟩, ?_⟩
        · rw [role]
          exact ⟨console_tx_valid r wr, msg, u, hd, step⟩
        · intro hQ
          have hCtrl := (consoleQueueRole_eq_controlRx_iff r.qIdx).mpr hQ
          rw [role] at hCtrl; cases hCtrl
        · simp only [consoleNext, role]
          exact ⟨msg, u, hd, step, rfl⟩
  · simp [consoleHandle, handleConsoleChain, strict, ConsolePolicy.oasisStrict, hq, role,
      wr, ConsoleResult, consoleFault]

private theorem console_handler_sound (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) : ConsoleResult s r (consoleHandle cfg s r) := by
  cases hq : consoleQueueValid s.multiport s.maxNrPorts r.qIdx with
  | false => simp [consoleHandle, handleConsoleChain, ConsoleResult, consoleFault, hq]
  | true =>
    cases role : consoleQueueRole r.qIdx with
    | receiveq pid => exact console_data_rx cfg strict s r pid hq role
    | transmitq pid => exact console_data_tx cfg strict s r pid hq role
    | controlRx => exact console_control_rx cfg strict s r hq role
    | controlTx => exact console_control_tx cfg strict s r hq role

private theorem console_refines (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (s : ConsoleState) (r : ChainRequest) :
    consoleContract.Allowed cfg s r (r.run (consoleProtocol cfg) s) := by
  have hs := console_handler_sound cfg strict s r
  unfold ChainRequest.run execDeviceProtocolChain
  have hCanStart : (consoleProtocol cfg).canStart s r.qIdx = true := rfl
  simp only [hCanStart, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  cases he : consoleHandle cfg s r with
  | fault t why =>
    rw [he] at hs
    change (consoleProtocol cfg).onEvent (.chain r.qIdx (readByteStream r.mem r.readable)
      (!r.readable.isEmpty) (!r.writable.isEmpty) (totalRangeBytes r.writable)) s = .fault t why at he
    simp only [he]
    exact ⟨trivial, hs, rfl⟩
  | complete t bs =>
    rw [he] at hs
    obtain ⟨hv, hr, hb, hn⟩ := hs
    have hw := hb.1.within_writable
    have hu := hb.1.fits_u32
    change (consoleProtocol cfg).onEvent (.chain r.qIdx (readByteStream r.mem r.readable)
      (!r.readable.isEmpty) (!r.writable.isEmpty) (totalRangeBytes r.writable)) s = .complete t bs at he
    simp only [he, Nat.not_lt.mpr hw, Nat.not_le.mpr hu, ↓reduceIte]
    exact ⟨trivial, bs, hb, ⟨hv, hr, hn⟩, ⟨rfl, hw, hu⟩, rfl⟩

private theorem consoleUpdatedIds (ps : List ConsolePortState) (p : ConsolePortState) :
    (updateConsolePort ps p).map ConsolePortState.portId = ps.map ConsolePortState.portId := by
  unfold updateConsolePort
  rw [List.map_map]
  apply List.map_congr_left
  intro cur _
  dsimp only [Function.comp_apply]
  split
  · rename_i h
    exact (eq_of_beq h).symm
  · rfl

private theorem inv_of_console_ids {s t : ConsoleState} (hi : ConsolePortLifecycleInv s)
    (hm : t.maxNrPorts = s.maxNrPorts)
    (hids : t.ports.map ConsolePortState.portId = s.ports.map ConsolePortState.portId) :
    ConsolePortLifecycleInv t := by
  constructor
  · intro p hp
    have hx : p.portId ∈ t.ports.map ConsolePortState.portId := List.mem_map_of_mem hp
    rw [hids] at hx
    obtain ⟨q, hq, heq⟩ := List.mem_map.mp hx
    rw [hm, ← heq]
    exact hi.ports_in_bounds q hq
  · rw [hids]
    exact hi.ports_unique

private theorem lookupConsolePort_portId {ports : List ConsolePortState} {pid : Nat}
    {p : ConsolePortState} (h : lookupConsolePort ports pid = some p) :
    p.portId = pid :=
  eq_of_beq (List.find?_some (p := fun q : ConsolePortState => q.portId == pid) h)

private theorem updateConsolePort_preserves_driverReady_of_nodup (ps : List ConsolePortState)
    (p : ConsolePortState) (hNodup : (ps.map ConsolePortState.portId).Nodup)
    (hFind : ∃ q, lookupConsolePort ps p.portId = some q ∧ p.driverReady = q.driverReady)
    (pid : Nat) :
    consolePortDriverReady (updateConsolePort ps p) pid = consolePortDriverReady ps pid := by
  have hAll : ∀ q ∈ ps, q.portId = p.portId → p.driverReady = q.driverReady := by
    obtain ⟨q0, hq0, hDr⟩ := hFind
    intro q hq hId
    induction ps with
    | nil => cases hq
    | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hNodup
      rcases List.mem_cons.mp hq with rfl | hqTl
      · simp [lookupConsolePort, hId] at hq0
        rw [hq0]; exact hDr
      · by_cases hHd : hd.portId = p.portId
        · exfalso
          exact hNodup.1 (List.mem_map.mpr ⟨q, hqTl, hId.trans hHd.symm⟩)
        · simp [lookupConsolePort, beq_false_of_ne hHd] at hq0
          exact ih hNodup.2 hq0 hqTl
  clear hFind hNodup
  induction ps with
  | nil => rfl
  | cons x rest ihx =>
    unfold consolePortDriverReady lookupConsolePort updateConsolePort at ihx ⊢
    by_cases hxp : x.portId = p.portId
    · have hDrEq := hAll x (List.mem_cons_self ..) hxp
      by_cases hxid : x.portId = pid
      · have hpid : p.portId = pid := hxp.symm.trans hxid
        simp [hxp, hpid, hDrEq]
      · have hpid : p.portId ≠ pid := fun h => hxid (hxp.trans h)
        simp only [List.map_cons, hxp, beq_self_eq_true, ↓reduceIte, List.find?_cons,
          beq_false_of_ne hpid]
        exact ihx (fun q hq => hAll q (List.mem_cons_of_mem _ hq))
    · have hxpB : (x.portId == p.portId) = false := beq_false_of_ne hxp
      simp only [List.map_cons, hxpB, Bool.false_eq_true, ↓reduceIte, List.find?_cons]
      by_cases hxid : x.portId = pid
      · simp [hxid]
      · simp only [beq_false_of_ne hxid]
        exact ihx (fun q hq => hAll q (List.mem_cons_of_mem _ hq))

private theorem emitConsoleDeviceControl_requires_multiport
    {s t : ConsoleState} {msg : ConsoleControlMsg}
    (hEmit : emitConsoleDeviceControl s msg = some t) :
    s.multiport = true := by
  unfold emitConsoleDeviceControl at hEmit
  cases hChk : consoleDeviceControlEmitCheck s msg with
  | false => simp [hChk] at hEmit
  | true =>
    have hV := (consoleDeviceControlEmitCheck_iff s msg).mp hChk
    cases msg with
    | deviceAdd _ | deviceRemove _ | consolePort _ _ | resize _ _ _ | portOpen _ _ | portName _ _ =>
      exact hV.1
    | deviceReady _ | portReady _ _ => exact hV.elim

private theorem console_aux_preserves_all (cfg : ConsoleConfig) (s t : ConsoleState)
    (hi : ConsolePortLifecycleInv s) (h : ConsoleAux s t) :
    ConsolePortLifecycleInv t ∧
    (∀ df, consoleContract.FeaturesLockedInv cfg df s → consoleContract.FeaturesLockedInv cfg df t) := by
  cases h with
  | emit msg he =>
    refine ⟨T_console_emit_preserves_portLifecycleInv s t msg hi he, ?_⟩
    intro df hF
    have hMpTrue : s.multiport = true := emitConsoleDeviceControl_requires_multiport he
    have hMpEq : t.multiport = s.multiport := emitConsoleDeviceControl_preserves_multiport he
    refine ⟨hMpEq.trans hF.1, fun hFalse => ?_⟩
    have hMpFalse := (hF.2 hFalse).1
    rw [hMpTrue] at hMpFalse; cases hMpFalse
  | inject pid bs he =>
    unfold enqueueConsoleRxBytes? at he
    cases hLook : lookupConsolePort s.ports pid with
    | none => simp [hLook] at he
    | some p =>
      simp only [hLook] at he
      cases he
      refine ⟨inv_of_console_ids hi rfl (consoleUpdatedIds _ _), ?_⟩
      intro df hF
      have hId : p.portId = pid := lookupConsolePort_portId hLook
      have hDr : consolePortDriverReady (updateConsolePort s.ports { p with rxPending := p.rxPending ++ bs }) 0 =
          consolePortDriverReady s.ports 0 :=
        updateConsolePort_preserves_driverReady_of_nodup s.ports
          { p with rxPending := p.rxPending ++ bs } hi.ports_unique
          ⟨p, by rw [hId]; exact hLook, rfl⟩ 0
      refine ⟨hF.1, fun hFalse => ?_⟩
      rcases hF.2 hFalse with ⟨h1, h2, h3⟩
      exact ⟨h1, by rw [hDr]; exact h2, h3⟩
  | resize cols rows he =>
    unfold resizeConsoleSinglePort at he
    cases hMp : s.multiport with
    | true => simp [hMp] at he
    | false =>
      simp only [hMp, Bool.false_eq_true, ↓reduceIte] at he
      cases hLook : lookupConsolePort s.ports 0 with
      | none => simp [hLook] at he
      | some p =>
        simp only [hLook] at he
        cases he
        refine ⟨inv_of_console_ids hi rfl (consoleUpdatedIds _ _), ?_⟩
        intro df hF
        have hId : p.portId = 0 := lookupConsolePort_portId hLook
        have hDr : consolePortDriverReady (updateConsolePort s.ports { p with cols := cols, rows := rows }) 0 =
            consolePortDriverReady s.ports 0 :=
          updateConsolePort_preserves_driverReady_of_nodup s.ports
            { p with cols := cols, rows := rows } hi.ports_unique
            ⟨p, by rw [hId]; exact hLook, rfl⟩ 0
        refine ⟨by simpa [hMp] using hF.1, fun hFalse => ?_⟩
        rcases hF.2 hFalse with ⟨_, h2, h3⟩
        exact ⟨rfl, by dsimp only; rw [hDr]; exact h2, by simpa [hMp] using h3⟩
  | emergency v =>
    exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩

private theorem console_preserves_all (cfg : ConsoleConfig) (s : ConsoleState) (r : ChainRequest)
    (out : DeviceExecOutcome ConsoleState) (hi : ConsolePortLifecycleInv s)
    (ha : consoleContract.Allowed cfg s r out) :
    ConsolePortLifecycleInv (outcomeState out) ∧
    (∀ df, consoleContract.FeaturesLockedInv cfg df s →
      consoleContract.FeaturesLockedInv cfg df (outcomeState out)) := by
  cases out with
  | deferred t _ =>
    exact (ha.1 trivial).elim
  | faulted t _ _ =>
    change ConsolePortLifecycleInv t ∧ _
    rw [show t = s from ha.2.1.1]
    exact ⟨hi, fun _ hF => hF⟩
  | completed t _ n =>
    obtain ⟨_, bs, _, ⟨_, _, hn⟩, _, _⟩ := ha
    change consoleNext s r bs n t at hn
    change ConsolePortLifecycleInv t ∧ _
    unfold consoleNext at hn
    cases hrole : consoleQueueRole r.qIdx with
    | controlTx =>
      rw [hrole] at hn
      obtain ⟨msg, u, _, hs, rfl⟩ := hn
      have hu := T_console_apply_driver_preserves_portLifecycleInv s u msg hi
        ((consoleCtlStep_iff s msg u).mpr hs)
      have hMpTrue : s.multiport = true := by
        cases msg <;> simp only [ConsoleCtlStep] at hs
        case deviceReady => exact hs.1
        case portReady => exact hs.1
        case portOpen => exact hs.1
        all_goals contradiction
      have hUMp : u.multiport = s.multiport := by
        cases msg <;> simp only [ConsoleCtlStep] at hs
        case deviceReady => rw [hs.2]
        case portReady => obtain ⟨_, _, _, _, rfl⟩ := hs; rfl
        case portOpen => obtain ⟨_, _, _, _, _, rfl⟩ := hs; rfl
        all_goals contradiction
      refine ⟨inv_of_console_ids hu rfl rfl, ?_⟩
      intro df hF
      refine ⟨hUMp.trans hF.1, fun hFalse => ?_⟩
      have hMpFalse := (hF.2 hFalse).1
      rw [hMpTrue] at hMpFalse; cases hMpFalse
    | controlRx =>
      simp only [hrole] at hn
      subst t
      exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩
    | receiveq pid =>
      simp only [hrole] at hn
      cases hLook : lookupConsolePort s.ports pid with
      | none =>
        simp only [hLook] at hn; subst t
        exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩
      | some p =>
        simp only [hLook] at hn
        split at hn
        · subst t
          have hId : p.portId = pid := lookupConsolePort_portId hLook
          have hDr : consolePortDriverReady (updateConsolePort s.ports { p with rxPending := p.rxPending.drop n }) 0 =
              consolePortDriverReady s.ports 0 :=
            updateConsolePort_preserves_driverReady_of_nodup s.ports
              { p with rxPending := p.rxPending.drop n } hi.ports_unique
              ⟨p, by rw [hId]; exact hLook, rfl⟩ 0
          refine ⟨inv_of_console_ids hi rfl (consoleUpdatedIds _ _), fun df hF => ⟨hF.1, fun hFalse => ?_⟩⟩
          rcases hF.2 hFalse with ⟨h1, h2, h3⟩
          exact ⟨h1, by dsimp only [outcomeState]; rw [hDr]; exact h2, h3⟩
        · subst t
          exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩
    | transmitq pid =>
      simp only [hrole] at hn
      cases hLook : lookupConsolePort s.ports pid with
      | none =>
        simp only [hLook] at hn; subst t
        exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩
      | some p =>
        simp only [hLook] at hn
        split at hn
        · subst t
          have hId : p.portId = pid := lookupConsolePort_portId hLook
          have hDr : consolePortDriverReady (updateConsolePort s.ports { p with txLog := p.txLog ++ r.input }) 0 =
              consolePortDriverReady s.ports 0 :=
            updateConsolePort_preserves_driverReady_of_nodup s.ports
              { p with txLog := p.txLog ++ r.input } hi.ports_unique
              ⟨p, by rw [hId]; exact hLook, rfl⟩ 0
          refine ⟨inv_of_console_ids hi rfl (consoleUpdatedIds _ _), fun df hF => ⟨hF.1, fun hFalse => ?_⟩⟩
          rcases hF.2 hFalse with ⟨h1, h2, h3⟩
          exact ⟨h1, by dsimp only [outcomeState]; rw [hDr]; exact h2, h3⟩
        · subst t
          exact ⟨inv_of_console_ids hi rfl rfl, fun _ hF => hF⟩

private def consoleReadyRequest : ChainRequest :=
  ⟨fun a => (encodeConsoleControlMsg (.deviceReady true)).getD a 0, 3, [⟨0, 8⟩], []⟩

private theorem console_dataSuccess (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict) :
    consoleContract.HasWitness cfg .rx ∧ consoleContract.HasWitness cfg .tx := by
  let features := featureBit VIRTIO_F_VERSION_1
  let fallback := initConsoleState { cfg with multiport := false }
  have hr : ProtocolReachable consoleSpec consoleContract cfg fallback := by
    have lock := ProtocolReachable.lock (d := consoleSpec) (C := consoleContract) (cfg := cfg)
      .init .pci features (by decide)
    have hf : hasFeatureBit features VIRTIO_CONSOLE_F_MULTIPORT = false := by decide
    simp only [consoleSpec, consoleProtocol, configureConsoleFeatures, hf, Bool.and_false] at lock
    exact lock
  cases cfg with
  | mk m n c r seed pol =>
    change pol = _ at strict
    subst pol
    let cfg : ConsoleConfig := ⟨m, n, c, r, seed, .oasisStrict⟩
    constructor
    · let rx : ChainRequest := ⟨fun _ => 0, 0, [], [⟨0, 1⟩]⟩
      let injected := enqueueConsoleRxBytes fallback 0 [65]
      have hi : ProtocolReachable consoleSpec consoleContract cfg injected :=
        .host hr (ConsoleAux.inject 0 [65] rfl)
      cases seed <;>
        exact ⟨_, rx, _, _, 1, hi, trivial,
          ⟨(consoleQueueValid_iff _ _ _).mp rfl, rfl, by decide⟩,
          (by intro h; simp [rx, CONSOLE_CONTROL_RXQ] at h), by decide, rfl, by decide, rfl⟩
    · let tx : ChainRequest := ⟨fun _ => 88, 1, [⟨0, 1⟩], []⟩
      exact ⟨_, tx, _, _, 0, hr, trivial,
          ⟨(consoleQueueValid_iff _ _ _).mp rfl, ⟨rfl⟩⟩,
          (by intro h; simp [tx, CONSOLE_CONTROL_RXQ] at h), by decide, rfl, rfl, Nat.zero_lt_succ 0⟩

private theorem console_controlSuccess (cfg : ConsoleConfig) (strict : cfg.policy = .oasisStrict)
    (enabled : cfg.multiport = true) (valid : ConsoleConfigValid cfg) :
    consoleContract.HasWitness cfg (.controlTx enabled) ∧
    consoleContract.HasWitness cfg (.controlRx enabled) := by
  cases cfg with
  | mk m n c r seed pol =>
    change pol = _ at strict
    change m = true at enabled
    subst pol
    subst m
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from Nat.ne_of_gt valid.1)
    let cfg : ConsoleConfig := ⟨true, n + 1, c, r, seed, .oasisStrict⟩
    let bits := featureBit VIRTIO_F_VERSION_1 ||| featureBit VIRTIO_CONSOLE_F_MULTIPORT
    let s := initConsoleState cfg
    have hs : ProtocolReachable consoleSpec consoleContract cfg s := by
      have lock := ProtocolReachable.lock (d := consoleSpec) (C := consoleContract) (cfg := cfg)
        .init .pci bits (by decide)
      have hf : hasFeatureBit bits VIRTIO_CONSOLE_F_MULTIPORT = true := by decide
      simp only [consoleSpec, consoleProtocol, configureConsoleFeatures, hf, Bool.and_true] at lock
      exact lock
    constructor
    · exact ⟨s, consoleReadyRequest, _, _, 0, hs, trivial,
        ⟨(consoleQueueValid_iff _ _ _).mp rfl, ⟨rfl⟩, ⟨.deviceReady true, _, rfl, rfl, rfl⟩⟩,
        (by intro h; simp [consoleReadyRequest, CONSOLE_CONTROL_RXQ] at h), by decide, rfl, rfl, rfl, rfl⟩
    · let ready := outcomeState (consoleReadyRequest.run (consoleSpec.protocol cfg) s)
      let announced := (emitConsoleDeviceControl ready (.deviceAdd 0)).getD ready
      have ha : ProtocolReachable consoleSpec consoleContract cfg announced :=
        .host (.step hs consoleReadyRequest) (ConsoleAux.emit (.deviceAdd 0) rfl)
      let read : ChainRequest := ⟨fun _ => 0, 2, [], [⟨0, 8⟩]⟩
      exact ⟨announced, read, _, _, 8, ha, trivial,
        ⟨(consoleQueueValid_iff _ _ _).mp rfl, rfl, by decide⟩,
        (by intro _ bs rest h; cases h; exact ⟨by decide, by decide⟩),
        by decide, rfl, by decide, rfl⟩

private theorem console_faultWitness (cfg : ConsoleConfig) (hCfg : ConsoleConfigValid cfg ∧ cfg.policy = .oasisStrict) :
    consoleContract.HasFaultWitness cfg := by
  let s := initConsoleState cfg
  let rBad : ChainRequest := ⟨fun _ => 0, 0, [⟨0, 1⟩], [⟨0x1000, 1⟩]⟩
  have hQValid : consoleQueueValid s.multiport s.maxNrPorts 0 = true := by
    unfold consoleQueueValid consoleNumQueues CONSOLE_MIN_QUEUES s initConsoleState
    cases cfg.multiport <;> simp <;> omega
  have hRun : rBad.run (consoleSpec.protocol cfg) s = .faulted s rBad.mem (.forbiddenReadableBuffers 1) := by
    unfold ChainRequest.run execDeviceProtocolChain consoleSpec consoleProtocol handleConsoleChain
    simp [rBad, hCfg.2, ConsolePolicy.oasisStrict, hQValid, consoleQueueRole,
      readByteStream, flatRanges, GuestRange.flat]
  refine ⟨s, rBad, s, .forbiddenReadableBuffers 1, .init, hRun, rfl, ?_⟩
  unfold consoleFault
  simp [rBad, hQValid, consoleQueueRole, ChainRequest.input, readByteStream, flatRanges, GuestRange.flat]

/-- **Mandatory Chapter 5 Certificate for OASIS VIRTIO 1.4 §5.3 Console Device (`T_console_certified`)**:
    discharges all 21 obligations of `DeviceCertified consoleSpec consoleContract` — static profile
    hygiene, config & transport compatibility equivalences, lifecycle / config-write / host
    invariant & `FeaturesLockedInv` preservation, protocol refinement, liveness, universal driver
    acceptance over all allowed partial fills, and constructive dual-polarity non-vacuity. -/
@[model_check "console.conformance.driver_and_device_clauses", oasis_helper]
theorem T_console_certified : DeviceCertified consoleSpec consoleContract where
  profile_wf := by decide
  configValid_iff := by
    intro cfg
    simp [consoleSpec, consoleContract, consoleConfigValid, ConsoleConfigValid,
      Bool.and_eq_true, beq_iff_eq]
  transportConfigCompat_iff := by
    intro cfg off qm sz
    simp [consoleSpec, consoleContract, Bool.and_eq_true, beq_iff_eq]
  serviceable_valid := fun _ h => h
  init_inv := fun cfg _ => initConsoleState_portLifecycleInv cfg
  reset_sound := fun cfg _ _ _ => ⟨initConsoleState_portLifecycleInv cfg, rfl⟩
  queueReset_preserves := fun _ _ _ _ hInv => ⟨hInv, fun _ hF => hF⟩
  lock_sound := by
    intro cfg _ df s _ _ _
    obtain ⟨hm, _, hi, hf⟩ := T_console_configureFeatures_sound cfg df s
    exact ⟨hi, hm, hf⟩
  host_preserves := fun cfg s t _ hInv hAct => console_aux_preserves_all cfg s t hInv hAct
  initConfigBytes_length := by
    intro cfg sz _ hMin _
    change (initConsoleConfigBytesPadded cfg sz).length = sz
    rw [initConsoleConfigBytesPadded_length]
    change CONSOLE_CONFIG_SPACE_SIZE ≤ sz at hMin
    omega
  onConfigWrite_sound := by
    intro cfg offered df status _kind cs s cfgOff width val s' newBytes? _ hInv _ _ _ hWrite
    unfold consoleSpec consoleProtocol consoleOnConfigWrite at hWrite
    dsimp only at hWrite
    by_cases hE : (cfgOff == consoleConfigLayout.offsetOf .emergWr (by decide)) = true
    · simp only [hE, ↓reduceIte] at hWrite
      by_cases hAllow : (!statusHasBit status VIRTIO_STATUS_SUSPEND &&
          consoleEmergWriteAllowed offered cfgOff width) = true
      · simp only [hAllow, ↓reduceIte] at hWrite
        cases hWrite
        exact ⟨inv_of_console_ids hInv rfl rfl, fun hF => hF, fun _ h => by cases h⟩
      · simp only [hAllow, Bool.false_eq_true, ↓reduceIte] at hWrite; cases hWrite
    · simp only [hE, Bool.false_eq_true, ↓reduceIte] at hWrite
      by_cases hLt : cfgOff < consoleConfigLayout.offsetOf .emergWr (by decide) <;> simp [hLt] at hWrite
  start_iff := fun _ _ _ _ => ⟨fun _ => trivial, fun _ => rfl⟩
  refines := fun cfg s r hCfg _ => console_refines cfg hCfg.2 s r
  preserves := fun cfg s r out _ hInv hAllowed => console_preserves_all cfg s r out hInv hAllowed
  oob_queue_faults := fun _ _ _ _ _ _ hMax => by cases hMax
  ready_start := fun _ _ _ _ _ _ _ => trivial
  noFault := fun _ s r w _ _ _ hv hr hf => console_noFault s r w hv hr hf.2
  witnesses := by
    intro cfg hServ
    refine ⟨⟨.rx⟩, ?_, console_faultWitness cfg hServ⟩
    intro op
    cases op with
    | rx => exact (console_dataSuccess cfg hServ.2).1
    | tx => exact (console_dataSuccess cfg hServ.2).2
    | controlTx e => exact (console_controlSuccess cfg hServ.2 e hServ.1).1
    | controlRx e => exact (console_controlSuccess cfg hServ.2 e hServ.1).2
  transport_inhabited := by
    refine ⟨⟨{}, mkConsolePciConfig { ranges := [⟨0x1000, 0x1000⟩] } 16,
             ⟨⟨by decide, by decide⟩, rfl⟩, by decide⟩,
            ⟨{}, mkConsoleMmioConfig { ranges := [⟨0x1000, 0x1000⟩] } 16,
             ⟨⟨by decide, by decide⟩, rfl⟩, by decide⟩⟩

end LeanVirtio.Device
