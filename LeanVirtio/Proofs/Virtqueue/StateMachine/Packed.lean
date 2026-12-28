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
Closed-Loop Driver ↔ Device Compatibility, Chain Acceptance, Publish Completeness,
Multi-Lap Wrap-Counter Lockstep, Circular Slot-Ownership, Round-Trip, & Dekker
Drain-Recheck Theorems for the Packed Virtqueue Driver & Device State Machines (§2.8, §2.8.1, §2.8.10–§2.8.22):
1. Genuine Driver-to-Device Chain Acceptance (`packedDrvDirectChain_accepted`,
   `packedDrvIndirectChain_accepted`): proves by induction that direct scatter-gather lists
   (`packedDrvBuildDirectListAux`) and 1-level indirect tables (`packedDrvBuildIndirectEntries`)
   formatted by the Packed Driver are accepted by `packedChainSpecWithIndirect`
   across every `pol : QueuePolicy`, arbitrary non-power-of-two ring sizes, and wrap-spanning chains.
2. `PackedCoupledInv` & Driver Publish Completeness (`packedDrvPublishDirect_complete`,
   `packedDrvPublishIndirect_complete`): couples `PackedDriverState`, `PackedDevState`, and
   `PackedSharedRing` (including both Driver and Device Event Suppression validity) and proves
   that every valid Driver submission with free ring space succeeds (`some`).
3. `stepPackedCoupled_preserves_inv_and_never_faults` &
   `runPackedCoupledTrace_no_spurious_needsReset_and_cursor_sync`: proves universally across
   **all** `pol : QueuePolicy` (including `QueuePolicy.oasisStrict` with
   `checkPackedNotifyPayload = true`) and **all** interleaved Driver/Device traces that
   `dev.needsReset` is never triggered, `0 ≤ C ≤ U ≤ A ≤ P ≤ C + cfg.size` holds in lockstep,
   and `dev.deviceOwnedSlots` equals `[U .. A) mod cfg.size`.
4. `packedCoupled_consumeUsed_isSome_iff`, `packedCoupled_complete_then_consume_roundtrip`,
   `packedCoupled_drainAllUsed_drains_to_empty`, &
   `packedCoupled_drainUsedWithRecheck_complete_and_wakeup`: proves exact 1-bit wrap-counter
   polling completeness, end-to-end payload prefix conservation (both `0`-byte and `> 0`-byte
   writes), and §2.8.22 Dekker disable-drain-enable-recheck completeness without lost wakeups.
5. `witness_packed_coupled_non_pow2_multilap_ooo`: constructive closed-loop witness on a
   non-power-of-two ring (`size = 3`) spanning `7 > 2 * 3` slots (3 wrap-counter laps) with
   wrap-boundary scatter-gather chains, 1-level indirect descriptors, and out-of-order completion.
-/

module

public import LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
import all LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice
import all LeanVirtio.Proofs.Virtqueue.Packed.Indirect
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.StateMachine.Queue
import all LeanVirtio.Spec.Virtqueue.StateMachine.Driver
import all LeanVirtio.Spec.Virtqueue.StateMachine.Device
import all LeanVirtio.Spec.Virtqueue.StateMachine.ClosedLoop
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed

@[expose] public section

namespace LeanVirtio.Strong

open LeanVirtio

/-! ## 1. Monotonic Packed Cursor & Bit-Level Descriptor Flag Helpers -/

/-- Canonical monotonic Packed cursor after advancing `k` slots from initial `(0, true)` (§2.8.1). -/
def packedPos (size k : Nat) : PackedIndex :=
  (PackedIndex.mk 0 true).advance size k

@[oasis_helper] theorem packedPos_wf {size : Nat} (hs : 0 < size) (k : Nat) : (packedPos size k).WF size :=
  PackedIndex.advance_wf ⟨hs, hs⟩ k

@[oasis_helper] theorem packedPos_stepOne (size k : Nat) :
    (packedPos size k).stepOne size = packedPos size (k + 1) :=
  rfl

@[oasis_helper] theorem packedPos_advance (size k d : Nat) :
    (packedPos size k).advance size d = packedPos size (k + d) :=
  (PackedIndex.advance_add (PackedIndex.mk 0 true) size k d).symm

@[oasis_helper] theorem packedPos_index {size : Nat} (hs : 0 < size) (k : Nat) :
    (packedPos size k).index = k % size := by
  unfold packedPos
  rw [PackedIndex.advance_closed_form true hs k]
  simp

@[oasis_helper] theorem packedPos_wrap_lt_size {size k : Nat} (hk : k < size) :
    (packedPos size k).wrapCounter = true := by
  have hs : 0 < size := by omega
  unfold packedPos
  rw [PackedIndex.advance_closed_form true hs k]
  simp [Nat.div_eq_of_lt hk]

@[oasis_helper] theorem packedPos_wrap_shift_size {size : Nat} (hs : 0 < size) (q : Nat) :
    (packedPos size (q + size)).wrapCounter = !(packedPos size q).wrapCounter := by
  rw [← packedPos_advance size q size, PackedIndex.advance_size_flips_wrap (packedPos_wf hs q)]

@[oasis_helper] theorem packedWF_size_bounds {cfg : VqConfig} {ram : RamLayout}
    (hwf : cfg.packedWF ram = true) :
    0 < cfg.size ∧ cfg.size ≤ MAX_QUEUE_SIZE := by
  have hok := (packedWF_iff_layoutOk cfg ram).mp hwf
  exact ⟨hok.size_pos, hok.size_le_max⟩

/-- Bit-level `availBit` and `usedBit` of `packedEncodeAvailFlags`. -/
@[oasis_helper] theorem packedEncodeAvailFlags_bits (addr : BitVec 64) (len : BitVec 32) (id : BitVec 16)
    (baseFlags : BitVec 16) (w : Bool) :
    ({ addr := addr, len := len, id := id, flags := packedEncodeAvailFlags baseFlags w } : PackedDesc).availBit = w ∧
    ({ addr := addr, len := len, id := id, flags := packedEncodeAvailFlags baseFlags w } : PackedDesc).usedBit = !w := by
  rw [packedEncodeAvailFlags_eq_markAvailFlags]
  have h7 := PackedIndexAux.testBit_markAvailFlags baseFlags w 7 (by decide)
  have h15 := PackedIndexAux.testBit_markAvailFlags baseFlags w 15 (by decide)
  simp only [PackedIndexAux.availBit_eq, PackedIndexAux.usedBit_eq, h7, h15]
  cases w <;> simp

/-- Bit-level `availBit`, `usedBit`, and `isWrite` of the used descriptor committed by
    `stepPackedDevice` (§2.8.1, §2.8.3, §2.8.4). -/
@[oasis_helper] theorem packedEncodeUsedFlags_bits_and_write (bid written : Nat) (w : Bool)
    (hbid : bid < U16_MOD) (hwr : written < U32_MOD) :
    let writeFlag := if written > 0 then VIRTQ_DESC_F_WRITE else 0#16
    let ud : PackedDesc := {
      addr  := 0#64
      len   := BitVec.ofNat 32 written
      id    := BitVec.ofNat 16 bid
      flags := packedEncodeUsedFlags writeFlag w
    }
    ud.availBit = w ∧
    ud.usedBit = w ∧
    packedDescIsUsed ud w = true ∧
    packedDrvConsumeUsedDesc w ud = some (bid, written) := by
  intro writeFlag ud
  have h7 := PackedIndexAux.testBit_markUsedFlags writeFlag w 7 (by decide)
  have h15 := PackedIndexAux.testBit_markUsedFlags writeFlag w 15 (by decide)
  have ha : ud.availBit = w := by
    dsimp only [ud]
    rw [packedEncodeUsedFlags_eq_markUsedFlags, PackedIndexAux.availBit_eq]
    dsimp only
    rw [h7]; simp
  have hu : ud.usedBit = w := by
    dsimp only [ud]
    rw [packedEncodeUsedFlags_eq_markUsedFlags, PackedIndexAux.usedBit_eq]
    dsimp only
    rw [h15]; simp
  have hus : packedDescIsUsed ud w = true := by
    unfold packedDescIsUsed
    rw [ha, hu]; simp
  refine ⟨ha, hu, hus, ?_⟩
  have ⟨hw_san, _, _, hus_san⟩ := packedDrvIgnoreUsedNextFlag_preserves_status ud w
  unfold packedDrvConsumeUsedDesc
  dsimp only at hw_san hus_san ⊢
  rw [hus_san, hus, ite_eq_left rfl, hw_san]
  have hisW : ud.isWrite = decide (written > 0) := by
    dsimp only [ud, writeFlag, PackedDesc.isWrite]
    rw [packedEncodeUsedFlags_eq_markUsedFlags]
    have h1 := PackedIndexAux.testBit_markUsedFlags (if written > 0 then VIRTQ_DESC_F_WRITE else 0#16) w 1 (by decide)
    have hbit : (markUsedFlags (if written > 0 then VIRTQ_DESC_F_WRITE else 0#16) w &&&
        VIRTQ_DESC_F_WRITE != 0#16) =
        (markUsedFlags (if written > 0 then VIRTQ_DESC_F_WRITE else 0#16) w).getLsbD 1 :=
      PackedIndexAux.and_shiftLeft_ne_zero _ 1 (by decide)
    rw [hbit, h1]
    by_cases hpos : written > 0
    · simp [hpos, VIRTQ_DESC_F_WRITE]
    · simp [hpos]
  have hid_eq : ud.id.toNat = bid :=
    Nat.mod_eq_of_lt hbid
  have hlen_eq : ud.len.toNat = written :=
    Nat.mod_eq_of_lt hwr
  rw [hisW, hid_eq, hlen_eq]
  by_cases hpos : written > 0
  · simp [hpos]
  · have hz : written = 0 := by omega
    subst hz; simp

/-! ## 2. Genuine Driver-to-Device Packed Chain Acceptance Theorems (§2.8.6, §2.8.7, §2.8.19, §2.8.21) -/

@[oasis_helper] theorem packedDrvBuildDirectListAux_slots {size bid : Nat} (hs : 0 < size)
    (k : Nat) (segs : List (GuestRange × Bool)) :
    (packedDrvBuildDirectListAux size bid (packedPos size k) segs).map Prod.fst =
      packedChainSlots size (k % size) segs.length := by
  induction segs generalizing k with
  | nil =>
    unfold packedDrvBuildDirectListAux packedChainSlots
    have hne : (size == 0) = false := by simp; omega
    simp [hne]
  | cons seg rest ih =>
    rcases seg with ⟨reg, isW⟩
    cases rest with
    | nil =>
      unfold packedDrvBuildDirectListAux packedChainSlots
      have hne : (size == 0) = false := by simp; omega
      simp [hne, List.range_succ, packedPos_index hs k]
    | cons seg2 tl =>
      unfold packedDrvBuildDirectListAux
      simp only [List.map_cons, packedPos_stepOne, ih (k + 1)]
      unfold packedChainSlots
      have hne : (size == 0) = false := by simp; omega
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.length_cons, packedPos_index hs k]
      rw [@List.range_succ_eq_map (tl.length + 1), List.map_cons, List.map_map]
      simp only [Nat.add_zero, Nat.mod_mod]
      congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      calc
        ((k + 1) % size + i) % size
          = (k + 1 + i) % size := Nat.mod_add_mod (k + 1) size i
        _ = (k + (i + 1)) % size := by
            have : k + 1 + i = k + (i + 1) := by omega
            rw [this]
        _ = (k % size + (i + 1)) % size := (Nat.mod_add_mod k size (i + 1)).symm

@[oasis_helper] theorem packedDrvBuildDirectListAux_entry_props {size bid : Nat} (hs : 0 < size)
    (k : Nat) (segs : List (GuestRange × Bool)) :
    ∀ p ∈ packedDrvBuildDirectListAux size bid (packedPos size k) segs,
      ∃ i < segs.length,
        p.1 = (k + i) % size ∧
        p.2.availBit = (packedPos size (k + i)).wrapCounter ∧
        p.2.usedBit = !(packedPos size (k + i)).wrapCounter := by
  induction segs generalizing k with
  | nil => intro p hp; cases hp
  | cons seg rest ih =>
    rcases seg with ⟨reg, isW⟩
    cases rest with
    | nil =>
      intro p hp
      unfold packedDrvBuildDirectListAux at hp
      simp only [List.mem_singleton] at hp
      subst hp
      have hbits := packedEncodeAvailFlags_bits (BitVec.ofNat 64 reg.addr) (BitVec.ofNat 32 reg.len)
        (BitVec.ofNat 16 bid) (if isW then VIRTQ_DESC_F_WRITE else 0#16)
        (packedPos size k).wrapCounter
      exact ⟨0, by simp, by simp [packedPos_index hs k], hbits.1, hbits.2⟩
    | cons seg2 tl =>
      intro p hp
      unfold packedDrvBuildDirectListAux at hp
      rcases List.mem_cons.mp hp with rfl | htail
      · have hbits := packedEncodeAvailFlags_bits (BitVec.ofNat 64 reg.addr) (BitVec.ofNat 32 reg.len)
          0#16 ((if isW then VIRTQ_DESC_F_WRITE else 0#16) ||| VIRTQ_DESC_F_NEXT)
          (packedPos size k).wrapCounter
        exact ⟨0, by simp, by simp [packedPos_index hs k], hbits.1, hbits.2⟩
      · rw [packedPos_stepOne] at htail
        obtain ⟨i, hi, hp1, ha, hu⟩ := ih (k + 1) p htail
        refine ⟨i + 1, by simp only [List.length_cons] at hi ⊢; omega, ?_, ?_, ?_⟩
        · have : k + 1 + i = k + (i + 1) := by omega
          rw [← this]; exact hp1
        · have : k + 1 + i = k + (i + 1) := by omega
          rw [← this]; exact ha
        · have : k + 1 + i = k + (i + 1) := by omega
          rw [← this]; exact hu

@[oasis_helper] theorem packedEncodeAvailFlags_last_props (addr : BitVec 64) (len : BitVec 32) (bid : BitVec 16)
    (isW w : Bool) :
    let d : PackedDesc := {
      addr  := addr
      len   := len
      id    := bid
      flags := packedEncodeAvailFlags (if isW then VIRTQ_DESC_F_WRITE else 0#16) w
    }
    d.isAvailable w = true ∧
    d.isIndirect = false ∧
    d.hasNext = false ∧
    d.isWrite = isW := by
  dsimp only [PackedDesc.isAvailable, PackedDesc.availBit, PackedDesc.usedBit,
    PackedDesc.isIndirect, PackedDesc.hasNext, PackedDesc.isWrite]
  cases isW <;> cases w <;> decide

@[oasis_helper] theorem packedEncodeAvailFlags_mid_props (addr : BitVec 64) (len : BitVec 32) (isW w : Bool) :
    let d : PackedDesc := {
      addr  := addr
      len   := len
      id    := 0#16
      flags := packedEncodeAvailFlags
        ((if isW then VIRTQ_DESC_F_WRITE else 0#16) ||| VIRTQ_DESC_F_NEXT) w
    }
    d.isAvailable w = true ∧
    d.isIndirect = false ∧
    d.hasNext = true ∧
    d.isWrite = isW := by
  dsimp only [PackedDesc.isAvailable, PackedDesc.availBit, PackedDesc.usedBit,
    PackedDesc.isIndirect, PackedDesc.hasNext, PackedDesc.isWrite]
  cases isW <;> cases w <;> decide

@[oasis_helper] theorem packedEncodeAvailFlags_indirect_props (addr : BitVec 64) (len : BitVec 32) (bid : BitVec 16)
    (w : Bool) :
    let d : PackedDesc := {
      addr  := addr
      len   := len
      id    := bid
      flags := packedEncodeAvailFlags (VIRTQ_DESC_F_INDIRECT) w
    }
    d.isAvailable w = true ∧
    d.isIndirect = true ∧
    d.hasNext = false := by
  dsimp only [PackedDesc.isAvailable, PackedDesc.availBit, PackedDesc.usedBit,
    PackedDesc.isIndirect, PackedDesc.hasNext]
  cases w <;> decide

@[oasis_helper] theorem packedDrvBuildDirectListAux_walk_accepted
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (allPairs : List (Nat × PackedDesc)) (bid : Nat)
    (k : Nat) (segs : List (GuestRange × Bool))
    (fuel : Nat) (step : StepIdx) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat)
    (hsz : 0 < cfg.size)
    (hbid : bid < U16_MOD)
    (hne : segs ≠ [])
    (hfuel : segs.length ≤ fuel)
    (hnd_all : (allPairs.map Prod.fst).Nodup)
    (hsub : ∀ p ∈ packedDrvBuildDirectListAux cfg.size bid (packedPos cfg.size k) segs, p ∈ allPairs)
    (hbounds : ∀ sg ∈ segs, sg.1.addr < U64_MOD ∧ sg.1.len < U32_MOD)
    (hram : ∀ sg ∈ segs, sg.1.len > 0 → ram.validRange sg.1 = true)
    (hsw : seenWrite = true → ∀ sg ∈ segs, sg.2 = true)
    (hord : segs.Pairwise (fun a b => a.2 = true → b.2 = true)) :
    walkPackedDirectChainNoIndirect pol cfg ram (oracleOfPackedList allPairs)
      fuel step (packedPos cfg.size k) seenWrite readAcc writeAcc totalBytes =
      .ok (some {
        wireId              := BitVec.ofNat 16 bid
        readable            := readAcc ++ (segs.filter (fun sg => !sg.2 && decide (sg.1.len > 0))).map Prod.fst
        writable            := writeAcc ++ (segs.filter (fun sg => sg.2 && decide (sg.1.len > 0))).map Prod.fst
        totalBytes          := totalBytes + (segs.map (fun sg => sg.1.len)).sum
        nextAvail           := packedPos cfg.size (k + segs.length)
        stepsVisited        := step + segs.length
        indirectTableRange := none
      }) := by
  induction segs generalizing k fuel step seenWrite readAcc writeAcc totalBytes with
  | nil => exact absurd rfl hne
  | cons sg restSegs ih =>
    rcases sg with ⟨reg, isW⟩
    have ⟨haddr_lt, hlen_lt⟩ := hbounds (reg, isW) List.mem_cons_self
    have hreg_addr : (BitVec.ofNat 64 reg.addr).toNat = reg.addr :=
      Nat.mod_eq_of_lt haddr_lt
    have hreg_len : (BitVec.ofNat 32 reg.len).toNat = reg.len :=
      Nat.mod_eq_of_lt hlen_lt
    have hbid_nat : (BitVec.ofNat 16 bid).toNat = bid :=
      Nat.mod_eq_of_lt hbid
    cases fuel with
    | zero => simp at hfuel
    | succ fuel' =>
      have hidx_lt : (packedPos cfg.size k).index < cfg.size := by
        rw [packedPos_index hsz]; exact Nat.mod_lt _ hsz
      cases restSegs with
      | nil =>
        let d : PackedDesc := {
          addr  := BitVec.ofNat 64 reg.addr
          len   := BitVec.ofNat 32 reg.len
          id    := BitVec.ofNat 16 bid
          flags := packedEncodeAvailFlags (if isW then VIRTQ_DESC_F_WRITE else 0#16)
                     (packedPos cfg.size k).wrapCounter
        }
        have hd_in : ((packedPos cfg.size k).index, d) ∈ allPairs :=
          hsub ((packedPos cfg.size k).index, d) List.mem_cons_self
        have hrd := oracleOfPackedList_of_nodup_mem hnd_all hd_in step
        obtain ⟨hd_av, hd_ind, hd_next, hd_isW⟩ :=
          packedEncodeAvailFlags_last_props (BitVec.ofNat 64 reg.addr) (BitVec.ofNat 32 reg.len)
            (BitVec.ofNat 16 bid) isW (packedPos cfg.size k).wrapCounter
        change d.isAvailable _ = true at hd_av
        change d.isIndirect = false at hd_ind
        change d.hasNext = false at hd_next
        change d.isWrite = isW at hd_isW
        have hdl : d.len.toNat = reg.len := hreg_len
        have hdid : d.id.toNat = bid := hbid_nat
        have hreg_eq : d.toRange = reg := by
          cases reg; simp [PackedDesc.toRange, d, hreg_addr, hreg_len]
        unfold walkPackedDirectChainNoIndirect
        rw [ite_eq_right (by omega), hrd]
        dsimp only
        rw [hd_av]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hd_ind, ite_eq_right Bool.false_ne_true]
        have hseg_ok : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true := by
          rw [hdl]
          by_cases hpos : reg.len > 0
          · rw [ite_eq_left hpos, hreg_eq]; exact hram (reg, isW) List.mem_cons_self hpos
          · exact ite_eq_right hpos
        rw [hseg_ok]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hraw_f : (seenWrite && !d.isWrite &&
            (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false := by
          rw [hd_isW]
          cases hsw_b : seenWrite
          · simp
          · have hw_t : isW = true := hsw hsw_b (reg, isW) List.mem_cons_self
            simp [hw_t]
        rw [hraw_f, ite_eq_right Bool.false_ne_true, packedPos_stepOne]
        simp only [hd_next, Bool.false_eq_true, ↓reduceIte]
        congr 2
        rw [hd_isW, hreg_eq, hdl]
        cases isW <;> by_cases hp : reg.len > 0 <;> simp [hp, d]
      | cons sg2 tlSegs =>
        let d : PackedDesc := {
          addr  := BitVec.ofNat 64 reg.addr
          len   := BitVec.ofNat 32 reg.len
          id    := 0#16
          flags := packedEncodeAvailFlags
                     ((if isW then VIRTQ_DESC_F_WRITE else 0#16) ||| VIRTQ_DESC_F_NEXT)
                     (packedPos cfg.size k).wrapCounter
        }
        have hd_in : ((packedPos cfg.size k).index, d) ∈ allPairs :=
          hsub ((packedPos cfg.size k).index, d) List.mem_cons_self
        have hrd := oracleOfPackedList_of_nodup_mem hnd_all hd_in step
        obtain ⟨hd_av, hd_ind, hd_next, hd_isW⟩ :=
          packedEncodeAvailFlags_mid_props (BitVec.ofNat 64 reg.addr) (BitVec.ofNat 32 reg.len)
            isW (packedPos cfg.size k).wrapCounter
        change d.isAvailable _ = true at hd_av
        change d.isIndirect = false at hd_ind
        change d.hasNext = true at hd_next
        change d.isWrite = isW at hd_isW
        have hdl : d.len.toNat = reg.len := hreg_len
        have hreg_eq : d.toRange = reg := by
          cases reg; simp [PackedDesc.toRange, d, hreg_addr, hreg_len]
        unfold walkPackedDirectChainNoIndirect
        rw [ite_eq_right (by omega), hrd]
        dsimp only
        rw [hd_av]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [hd_ind, ite_eq_right Bool.false_ne_true]
        have hseg_ok : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true := by
          rw [hdl]
          by_cases hpos : reg.len > 0
          · rw [ite_eq_left hpos, hreg_eq]; exact hram (reg, isW) List.mem_cons_self hpos
          · exact ite_eq_right hpos
        rw [hseg_ok]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hraw_f : (seenWrite && !d.isWrite &&
            (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false := by
          rw [hd_isW]
          cases hsw_b : seenWrite
          · simp
          · have hw_t : isW = true := hsw hsw_b (reg, isW) List.mem_cons_self
            simp [hw_t]
        rw [hraw_f, ite_eq_right Bool.false_ne_true, packedPos_stepOne, hd_next, ite_eq_left rfl]
        rcases List.pairwise_cons.mp hord with ⟨hord_hd, hord_tl⟩
        have hih := ih (k + 1) fuel' (step + 1)
          (seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
          (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc)
          (if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc)
          (totalBytes + d.len.toNat)
          (by simp)
          (by simp at hfuel; omega)
          (fun p hp => by
            unfold packedDrvBuildDirectListAux at hsub
            rw [packedPos_stepOne] at hsub
            exact hsub p (List.mem_cons_of_mem _ hp))
          (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
          (fun x hx => hram x (List.mem_cons_of_mem _ hx))
          (fun hsw' x hx => by
            rcases Bool.or_eq_true_iff.mp hsw' with hsw0 | hw_now
            · exact hsw hsw0 x (List.mem_cons_of_mem _ hx)
            · have hisW_t : isW = true := by
                rw [← hd_isW]; exact (Bool.and_eq_true_iff.mp hw_now).1
              exact hord_hd x hx hisW_t)
          hord_tl
        rw [hih]
        congr 2
        rw [hd_isW, hreg_eq, hdl]
        have hk_eq : k + 1 + (sg2 :: tlSegs).length = k + ((reg, isW) :: sg2 :: tlSegs).length := by
          simp only [List.length_cons]; omega
        rw [hk_eq]
        cases isW <;> by_cases hp : reg.len > 0 <;>
          simp [hp, List.filter_cons, List.map_cons, List.sum_cons, List.length_cons,
                List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- **Genuine Packed Driver → Device Direct Chain Acceptance (§2.8.6, §2.8.15, §2.8.21.1, §2.8.21.3)**:
    Every direct scatter-gather Packed chain constructed by `packedDrvBuildDirectListAux` from
    valid Driver parameters is accepted by `packedChainSpecWithIndirect` across every
    `pol : QueuePolicy`, arbitrary non-power-of-two ring sizes, and wrap-boundary chains. -/
@[oasis_helper] theorem packedDrvDirectChain_accepted
    (pol : QueuePolicy) (cfg : VqConfig) (ram : RamLayout)
    (bufferId k : Nat) (readable writable : List GuestRange)
    (hsz : 0 < cfg.size)
    (hbid : bufferId < U16_MOD)
    (hne : readable.length + writable.length > 0)
    (hfits : readable.length + writable.length ≤ cfg.size)
    (hbounds_r : ∀ r ∈ readable, r.addr < U64_MOD ∧ r.len < U32_MOD)
    (hbounds_w : ∀ w ∈ writable, w.addr < U64_MOD ∧ w.len < U32_MOD)
    (hram_r : ∀ r ∈ readable, r.len > 0 → ram.validRange r = true)
    (hram_w : ∀ w ∈ writable, w.len > 0 → ram.validRange w = true) :
    let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
    let pairs := packedDrvBuildDirectListAux cfg.size bufferId (packedPos cfg.size k) segs
    packedChainSpecWithIndirect pol.chainPolicy cfg ram
      (oracleOfPackedList pairs) (oracleOfPackedList []) (packedPos cfg.size k) =
      .ok (some {
        wireId              := BitVec.ofNat 16 bufferId
        readable            := readable.filter (fun r => r.len > 0)
        writable            := writable.filter (fun w => w.len > 0)
        totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
        nextAvail           := packedPos cfg.size (k + (readable.length + writable.length))
        stepsVisited        := readable.length + writable.length
        indirectTableRange := none
      }) := by
  intro segs pairs
  obtain ⟨hslen, hflt_r, hflt_w, hsum, hpai⟩ := taggedSegs_props readable writable
  change segs.length = _ at hslen
  have hpairs_nd : (pairs.map Prod.fst).Nodup := by
    rw [packedDrvBuildDirectListAux_slots hsz k segs]
    exact packedChainSlots_nodup hsz (by rw [hslen]; exact hfits)
  have hwalk := packedDrvBuildDirectListAux_walk_accepted
    pol.chainPolicy cfg ram pairs bufferId k segs cfg.size 0 false [] [] 0
    hsz hbid
    (by intro hnil; rw [hnil] at hslen; simp at hslen; omega)
    (by rw [hslen]; exact hfits)
    hpairs_nd
    (fun _ hp => hp)
    (fun sg hsg => by
      rcases List.mem_append.mp hsg with hr | hw
      · rcases List.mem_map.mp hr with ⟨r, hr_m, rfl⟩; exact hbounds_r r hr_m
      · rcases List.mem_map.mp hw with ⟨w, hw_m, rfl⟩; exact hbounds_w w hw_m)
    (fun sg hsg hpos => by
      rcases List.mem_append.mp hsg with hr | hw
      · rcases List.mem_map.mp hr with ⟨r, hr_m, rfl⟩; exact hram_r r hr_m hpos
      · rcases List.mem_map.mp hw with ⟨w, hw_m, rfl⟩; exact hram_w w hw_m hpos)
    (fun h => False.elim (Bool.noConfusion h))
    hpai
  unfold packedChainSpecWithIndirect
  have hsz0 : (cfg.size == 0) = false := by simp; omega
  have hav_lt : ¬ ((packedPos cfg.size k).index ≥ cfg.size) := by
    rw [packedPos_index hsz]; exact Nat.not_le_of_gt (Nat.mod_lt _ hsz)
  rw [ite_eq_right (by simp [hsz0]), ite_eq_right hav_lt]
  -- Unfold step 0 of `hwalk` so `packedChainSpecWithIndirect`'s head pre-checks match `hwalk`
  cases hsgs : segs with
  | nil => rw [hsgs] at hslen; simp at hslen; omega
  | cons sg0 restSegs =>
    rcases sg0 with ⟨reg0, isW0⟩
    cases restSegs with
    | nil =>
      let d0 : PackedDesc := {
        addr  := BitVec.ofNat 64 reg0.addr
        len   := BitVec.ofNat 32 reg0.len
        id    := BitVec.ofNat 16 bufferId
        flags := packedEncodeAvailFlags (if isW0 then VIRTQ_DESC_F_WRITE else 0#16)
                   (packedPos cfg.size k).wrapCounter
      }
      have hd0_in : ((packedPos cfg.size k).index, d0) ∈ pairs := by
        dsimp only [pairs]; rw [hsgs]; exact List.mem_cons_self
      have hrd0 := oracleOfPackedList_of_nodup_mem hpairs_nd hd0_in 0
      obtain ⟨hd0_av, hd0_ind, _, _⟩ :=
        packedEncodeAvailFlags_last_props (BitVec.ofNat 64 reg0.addr) (BitVec.ofNat 32 reg0.len)
          (BitVec.ofNat 16 bufferId) isW0 (packedPos cfg.size k).wrapCounter
      change d0.isAvailable _ = true at hd0_av
      change d0.isIndirect = false at hd0_ind
      rw [hrd0]
      dsimp only
      rw [hd0_av]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hd0_ind, ite_eq_right Bool.false_ne_true]
      rw [hwalk, hflt_r, hflt_w, hsum, hslen]
      simp
    | cons sg1 tl =>
      let d0 : PackedDesc := {
        addr  := BitVec.ofNat 64 reg0.addr
        len   := BitVec.ofNat 32 reg0.len
        id    := 0#16
        flags := packedEncodeAvailFlags
                   ((if isW0 then VIRTQ_DESC_F_WRITE else 0#16) ||| VIRTQ_DESC_F_NEXT)
                   (packedPos cfg.size k).wrapCounter
      }
      have hd0_in : ((packedPos cfg.size k).index, d0) ∈ pairs := by
        dsimp only [pairs]; rw [hsgs]; exact List.mem_cons_self
      have hrd0 := oracleOfPackedList_of_nodup_mem hpairs_nd hd0_in 0
      obtain ⟨hd0_av, hd0_ind, _, _⟩ :=
        packedEncodeAvailFlags_mid_props (BitVec.ofNat 64 reg0.addr) (BitVec.ofNat 32 reg0.len)
          isW0 (packedPos cfg.size k).wrapCounter
      change d0.isAvailable _ = true at hd0_av
      change d0.isIndirect = false at hd0_ind
      rw [hrd0]
      dsimp only
      rw [hd0_av]
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [hd0_ind, ite_eq_right Bool.false_ne_true]
      rw [hwalk, hflt_r, hflt_w, hsum, hslen]
      simp

def mkPackedIndEntry (sg : GuestRange × Bool) : PackedDesc :=
  { addr  := BitVec.ofNat 64 sg.1.addr
    len   := BitVec.ofNat 32 sg.1.len
    id    := 0#16
    flags := if sg.2 then VIRTQ_DESC_F_WRITE else 0#16 }

private theorem mkPackedIndEntry_flags_aux (isW : Bool) :
    ((if isW then VIRTQ_DESC_F_WRITE else 0#16) &&& VIRTQ_DESC_F_WRITE != 0#16) = isW ∧
    (!((if isW then VIRTQ_DESC_F_WRITE else 0#16) &&& VIRTQ_DESC_F_NEXT != 0#16) &&
     !((if isW then VIRTQ_DESC_F_WRITE else 0#16) &&& VIRTQ_DESC_F_INDIRECT != 0#16)) = true := by
  cases isW <;> decide

@[oasis_helper] theorem packedDrvBuildIndirectEntries_eq_map (readable writable : List GuestRange) :
    packedDrvBuildIndirectEntries readable writable =
      (readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))).map mkPackedIndEntry := by
  unfold packedDrvBuildIndirectEntries mkPackedIndEntry
  rw [List.map_append, List.map_map, List.map_map]
  rfl

@[oasis_helper] theorem packedDrvIndirectTable_walk_accepted
    (pol : ChainPolicy) (ram : RamLayout)
    (pre : List PackedDesc) (segs : List (GuestRange × Bool))
    (headBid : BitVec 16) (nextAvail : PackedIndex) (ptrReg : GuestRange)
    (step : StepIdx) (seenWrite : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat)
    (hbounds : ∀ sg ∈ segs, sg.1.addr < U64_MOD ∧ sg.1.len < U32_MOD)
    (hram : ∀ sg ∈ segs, sg.1.len > 0 → ram.validRange sg.1 = true)
    (hsw : seenWrite = true → ∀ sg ∈ segs, sg.2 = true)
    (hord : segs.Pairwise (fun a b => a.2 = true → b.2 = true)) :
    let allEntries := pre ++ segs.map mkPackedIndEntry
    walkPackedIndirectTable pol ram allEntries.length
      (oracleOfPackedList (indexedDescs allEntries)) headBid nextAvail ptrReg
      step pre.length segs.length seenWrite readAcc writeAcc totalBytes =
      .ok {
        wireId              := headBid
        readable            := readAcc ++ (segs.filter (fun sg => !sg.2 && decide (sg.1.len > 0))).map Prod.fst
        writable            := writeAcc ++ (segs.filter (fun sg => sg.2 && decide (sg.1.len > 0))).map Prod.fst
        totalBytes          := totalBytes + (segs.map (fun sg => sg.1.len)).sum
        nextAvail           := nextAvail
        stepsVisited        := allEntries.length
        indirectTableRange := some ptrReg
      } := by
  induction segs generalizing pre step seenWrite readAcc writeAcc totalBytes with
  | nil =>
    unfold walkPackedIndirectTable
    simp
  | cons sg restSegs ih =>
    rcases sg with ⟨reg, isW⟩
    have ⟨haddr_lt, hlen_lt⟩ := hbounds (reg, isW) List.mem_cons_self
    have hreg_addr : (BitVec.ofNat 64 reg.addr).toNat = reg.addr :=
      Nat.mod_eq_of_lt haddr_lt
    have hreg_len : (BitVec.ofNat 32 reg.len).toNat = reg.len :=
      Nat.mod_eq_of_lt hlen_lt
    intro allEntries
    have hall_len : allEntries.length = pre.length + (restSegs.length + 1) := by
      dsimp only [allEntries]; simp
    let d := mkPackedIndEntry (reg, isW)
    have hget : allEntries[pre.length]? = some d := by
      dsimp only [allEntries]
      simp only [List.map_cons]
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have hflags_ok : packedIndirectEntryDeviceFlagsOk d = true :=
      (mkPackedIndEntry_flags_aux isW).2
    have hd_isW : d.isWrite = isW :=
      (mkPackedIndEntry_flags_aux isW).1
    have hdl : d.len.toNat = reg.len := hreg_len
    have hreg_eq : d.toRange = reg := by
      cases reg; simp [PackedDesc.toRange, d, mkPackedIndEntry, hreg_addr, hreg_len]
    unfold walkPackedIndirectTable
    simp only [List.length_cons]
    rw [ite_eq_right (by omega), oracleOfPackedList_indexedDescs, hget]
    dsimp only
    rw [hflags_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hseg_ok : (if d.len.toNat > 0 then ram.validRange d.toRange else true) = true := by
      rw [hdl]
      by_cases hpos : reg.len > 0
      · rw [ite_eq_left hpos, hreg_eq]; exact hram (reg, isW) List.mem_cons_self hpos
      · exact ite_eq_right hpos
    rw [hseg_ok]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hraw_f : (seenWrite && !d.isWrite &&
        (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))) = false := by
      rw [hd_isW]
      cases hsw_b : seenWrite
      · simp
      · have hw_t : isW = true := hsw hsw_b (reg, isW) List.mem_cons_self
        simp [hw_t]
    rw [hraw_f, ite_eq_right Bool.false_ne_true]
    rcases List.pairwise_cons.mp hord with ⟨hord_hd, hord_tl⟩
    have hpre_app : allEntries = (pre ++ [d]) ++ restSegs.map mkPackedIndEntry := by
      dsimp only [allEntries, d]; simp [List.append_assoc]
    have hpre_len : (pre ++ [d]).length = pre.length + 1 := by simp
    have hih := ih (pre ++ [d]) (step + 1)
      (seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
      (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc)
      (if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc)
      (totalBytes + d.len.toNat)
      (fun x hx => hbounds x (List.mem_cons_of_mem _ hx))
      (fun x hx => hram x (List.mem_cons_of_mem _ hx))
      (fun hsw' x hx => by
        rcases Bool.or_eq_true_iff.mp hsw' with hsw0 | hw_now
        · exact hsw hsw0 x (List.mem_cons_of_mem _ hx)
        · have hisW_t : isW = true := by
            rw [← hd_isW]; exact (Bool.and_eq_true_iff.mp hw_now).1
          exact hord_hd x hx hisW_t)
      hord_tl
    dsimp only at hih
    rw [← hpre_app, hpre_len] at hih
    rw [hih]
    congr 1
    rw [hd_isW, hreg_eq, hdl]
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases isW <;> by_cases hp : reg.len > 0 <;>
      simp [hp, List.append_assoc, Nat.add_assoc]

/-- **Genuine Packed Driver → Device 1-Level Indirect Chain Acceptance (§2.8.7, §2.8.19)**:
    Every 1-level `VIRTIO_F_INDIRECT_DESC` Packed table constructed by
    `packedDrvBuildIndirectEntries` is accepted by `packedChainSpecWithIndirect` across every
    `pol : QueuePolicy`. -/
@[oasis_helper] theorem packedDrvIndirectChain_accepted
    (pol : QueuePolicy) (cfg : VqConfig) (ram : RamLayout)
    (bufferId k : Nat) (indTableAddr : Addr) (readable writable : List GuestRange)
    (hfeat : cfg.features.indirectDesc = true)
    (hsz : 0 < cfg.size)
    (hsz_le : cfg.size ≤ MAX_QUEUE_SIZE)
    (hbid : bufferId < U16_MOD)
    (hind_addr : indTableAddr < U64_MOD)
    (hcnt_pos : readable.length + writable.length > 0)
    (hcnt_le : readable.length + writable.length ≤ cfg.size)
    (hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true)
    (hbounds_r : ∀ r ∈ readable, r.addr < U64_MOD ∧ r.len < U32_MOD)
    (hbounds_w : ∀ w ∈ writable, w.addr < U64_MOD ∧ w.len < U32_MOD)
    (hram_r : ∀ r ∈ readable, r.len > 0 → ram.validRange r = true)
    (hram_w : ∀ w ∈ writable, w.len > 0 → ram.validRange w = true) :
    let indEntries := packedDrvBuildIndirectEntries readable writable
    let ptrDesc : PackedDesc := {
      addr  := BitVec.ofNat 64 indTableAddr
      len   := BitVec.ofNat 32 (16 * indEntries.length)
      id    := BitVec.ofNat 16 bufferId
      flags := packedEncodeAvailFlags (VIRTQ_DESC_F_INDIRECT) (packedPos cfg.size k).wrapCounter
    }
    packedChainSpecWithIndirect pol.chainPolicy cfg ram
      (oracleOfPackedList [((packedPos cfg.size k).index, ptrDesc)])
      (oracleOfPackedList (indexedDescs indEntries))
      (packedPos cfg.size k) =
      .ok (some {
        wireId              := BitVec.ofNat 16 bufferId
        readable            := readable.filter (fun r => r.len > 0)
        writable            := writable.filter (fun w => w.len > 0)
        totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
        nextAvail           := packedPos cfg.size (k + 1)
        stepsVisited        := readable.length + writable.length
        indirectTableRange := some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩
      }) := by
  intro indEntries ptrDesc
  obtain ⟨hslen, hflt_r, hflt_w, hsum, hpai⟩ := taggedSegs_props readable writable
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  change segs.length = readable.length + writable.length at hslen
  have hind_eq : indEntries = segs.map mkPackedIndEntry :=
    packedDrvBuildIndirectEntries_eq_map readable writable
  have hind_len : indEntries.length = readable.length + writable.length := by
    rw [hind_eq, List.length_map, hslen]
  have hp_addr : ptrDesc.addr.toNat = indTableAddr :=
    Nat.mod_eq_of_lt hind_addr
  have hp_len : ptrDesc.len.toNat = 16 * indEntries.length := by
    dsimp only [ptrDesc]; simp [BitVec.toNat_ofNat]; unfold MAX_QUEUE_SIZE at hsz_le; omega
  have hp_id : ptrDesc.id.toNat = bufferId :=
    Nat.mod_eq_of_lt hbid
  unfold packedChainSpecWithIndirect
  dsimp +instances only [packedDescStride_eq]
  have hsz0 : (cfg.size == 0) = false := by simp; omega
  have hav_lt : ¬ ((packedPos cfg.size k).index ≥ cfg.size) := by
    rw [packedPos_index hsz]; exact Nat.not_le_of_gt (Nat.mod_lt _ hsz)
  rw [ite_eq_right (by simp [hsz0]), ite_eq_right hav_lt]
  have hrd0 : oracleOfPackedList [((packedPos cfg.size k).index, ptrDesc)] 0
      (packedPos cfg.size k).index = some ptrDesc := by
    unfold oracleOfPackedList; simp [List.find?]
  rw [hrd0]
  dsimp only
  obtain ⟨hp_av, hp_ind, hp_next⟩ :=
    packedEncodeAvailFlags_indirect_props (BitVec.ofNat 64 indTableAddr)
      (BitVec.ofNat 32 (16 * indEntries.length)) (BitVec.ofNat 16 bufferId)
      (packedPos cfg.size k).wrapCounter
  change ptrDesc.isAvailable _ = true at hp_av
  change ptrDesc.isIndirect = true at hp_ind
  change ptrDesc.hasNext = false at hp_next
  rw [hp_av]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hp_ind, ite_eq_left rfl, hfeat]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hp_next, ite_eq_right Bool.false_ne_true]
  have hlen_bad : (ptrDesc.len.toNat == 0 || ptrDesc.len.toNat % 16 != 0) = false := by
    rw [hp_len, hind_len]; simp; omega
  rw [hlen_bad, ite_eq_right Bool.false_ne_true]
  have hdiv : ptrDesc.len.toNat / 16 = indEntries.length := by rw [hp_len]; omega
  rw [hdiv, ite_eq_right (by rw [hind_len]; omega)]
  have hptr_reg : ptrDesc.toRange = ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ := by
    simp [PackedDesc.toRange, hp_addr, hp_len, hind_len]
  rw [hptr_reg, hind_ram]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  have hwalk := packedDrvIndirectTable_walk_accepted
    pol.chainPolicy ram [] segs (BitVec.ofNat 16 bufferId) (packedPos cfg.size (k + 1))
    ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ 1 false [] [] 0
    (fun sg hsg => by
      rcases List.mem_append.mp hsg with hr | hw
      · rcases List.mem_map.mp hr with ⟨r, hr_m, rfl⟩; exact hbounds_r r hr_m
      · rcases List.mem_map.mp hw with ⟨w, hw_m, rfl⟩; exact hbounds_w w hw_m)
    (fun sg hsg hpos => by
      rcases List.mem_append.mp hsg with hr | hw
      · rcases List.mem_map.mp hr with ⟨r, hr_m, rfl⟩; exact hram_r r hr_m hpos
      · rcases List.mem_map.mp hw with ⟨w, hw_m, rfl⟩; exact hram_w w hw_m hpos)
    (fun h => False.elim (Bool.noConfusion h))
    hpai
  dsimp only [List.nil_append, List.length_nil] at hwalk
  have hrem_eq : segs.length = indEntries.length := hslen.trans hind_len.symm
  rw [← hind_eq, hrem_eq] at hwalk
  rw [packedPos_stepOne, hwalk]
  dsimp only
  rw [hflt_r, hflt_w, hsum, hind_len]
  simp

private theorem mem_sum_len_le {rs : List GuestRange} {r : GuestRange} (hr : r ∈ rs) :
    r.len ≤ (rs.map GuestRange.len).sum := by
  induction rs with
  | nil => cases hr
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hr with rfl | htl
    · omega
    · have := ih htl; omega

@[oasis_helper] theorem packedDrvBufferPolicyOk_unpack
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    {active : List PackedDrvActiveReq} {descCount : Nat}
    {readable writable : List GuestRange} {indRegOpt : Option GuestRange}
    (h : packedDrvBufferPolicyOk pol ram cfg active descCount readable writable indRegOpt = true) :
    let effRead := readable.filter (fun r => r.len > 0)
    let effWrite := writable.filter (fun w => w.len > 0)
    let writableCap := (effWrite.map GuestRange.len).sum
    (∀ r ∈ readable, r.len > 0 → ram.validRange r = true) ∧
    (∀ w ∈ writable, w.len > 0 → ram.validRange w = true) ∧
    (∀ r ∈ readable, r.addr < U64_MOD ∧ r.len < U32_MOD) ∧
    (∀ w ∈ writable, w.addr < U64_MOD ∧ w.len < U32_MOD) ∧
    writableCap < U32_MOD ∧
    deviceChainLimitOk pol.maxChainDescriptors descCount = true ∧
    (pol.forbidBufferRingAliasing = true →
      allDisjointFrom (effRead ++ effWrite) cfg.packedDescArea = true ∧
      allDisjointFrom (effRead ++ effWrite) cfg.packedDriverArea = true ∧
      allDisjointFrom (effRead ++ effWrite) cfg.packedDeviceArea = true ∧
      packedIndirectTableRingDisjoint cfg indRegOpt = true) ∧
    (pol.forbidBufferSelfAliasing = true →
      chainWritableNoSelfAlias effRead effWrite = true ∧
      indirectTableWritableDisjoint effWrite indRegOpt = true ∧
      packedDrvCrossActiveNoAlias active effRead effWrite indRegOpt = true) := by
  unfold packedDrvBufferPolicyOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hr_all, hw_all⟩, hr_b⟩, hw_b⟩, hcap⟩, hlim⟩, hring⟩, hself⟩
  refine ⟨?_, ?_, ?_, ?_, hcap, hlim, ?_, ?_⟩
  · intro r hr hpos
    exact List.all_eq_true.mp hr_all r (List.mem_filter.mpr ⟨hr, decide_eq_true hpos⟩)
  · intro w hw hpos
    exact List.all_eq_true.mp hw_all w (List.mem_filter.mpr ⟨hw, decide_eq_true hpos⟩)
  · intro r hr
    simpa [Bool.and_eq_true, decide_eq_true_eq] using List.all_eq_true.mp hr_b r hr
  · intro w hw
    have ha : w.addr < U64_MOD := by
      simpa [decide_eq_true_eq] using List.all_eq_true.mp hw_b w hw
    refine ⟨ha, ?_⟩
    by_cases hpos : w.len > 0
    · have hw_flt : w ∈ writable.filter (fun w => decide (w.len > 0)) :=
        List.mem_filter.mpr ⟨hw, decide_eq_true hpos⟩
      have hle := mem_sum_len_le hw_flt
      omega
    · unfold U32_MOD; omega
  · intro hrb
    rw [hrb] at hring
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hring
    exact ⟨hring.1.1.1, hring.1.1.2, hring.1.2, hring.2⟩
  · intro hsb
    rw [hsb] at hself
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true] at hself
    exact ⟨hself.1.1, hself.1.2, hself.2⟩

/-! ### `cfg` Preservation Across `stepPackedQueue` / `stepPackedCoupled` -/

@[oasis_helper] theorem stepPackedQueue_cfg (pol : QueuePolicy) (ram : RamLayout)
    (st : PackedDevState) (act : PackedQueueAction) :
    (stepPackedQueue pol ram st act).1.cfg = st.cfg := by
  unfold stepPackedQueue
  split
  · rfl
  · cases act with
    | resetQueue => rfl
    | kick _ _ =>
      dsimp only
      split
      · simp [applyPackedFault_cfg]
      · split <;> simp [applyPackedFault_cfg]
    | checkUsedNotify _ _ => dsimp only; split <;> simp [applyPackedFault_cfg]
    | completeUsed _ _ =>
      dsimp only
      split
      · simp [applyPackedFault_cfg]
      · split
        · simp [applyPackedFault_cfg]
        · split
          · simp [applyPackedFault_cfg]
          · split <;> simp [applyPackedFault_cfg]
    | popAvail _ _ =>
      dsimp only
      split
      · simp [applyPackedFault_cfg]
      · rfl
      · split
        · simp [applyPackedFault_cfg]
        · split
          · simp [applyPackedFault_cfg]
          · split
            · simp [applyPackedFault_cfg]
            · split
              · simp [applyPackedFault_cfg]
              · split
                · simp [applyPackedFault_cfg]
                · split <;> simp [applyPackedFault_cfg]

@[oasis_helper] theorem stepPackedDevice_cfg (pol : QueuePolicy) (ram : RamLayout)
    (ring : PackedSharedRing) (dev : PackedDevState) (act : PackedDeviceAction) :
    (stepPackedDevice pol ram ring dev act).2.1.cfg = dev.cfg := by
  cases act with
  | kick o w => exact stepPackedQueue_cfg pol ram dev _
  | popAvail => exact stepPackedQueue_cfg pol ram dev _
  | completeUsed bid bw =>
    dsimp only [stepPackedDevice]
    have h := stepPackedQueue_cfg pol ram dev (.completeUsed bid bw)
    cases hsq : stepPackedQueue pol ram dev (.completeUsed bid bw) with
    | mk dev' out =>
      rw [hsq] at h
      cases out <;> exact h
  | checkUsedNotify => exact stepPackedQueue_cfg pol ram dev _
  | updateDeviceEvent m eo =>
    dsimp only [stepPackedDevice]
    split
    · rfl
    · split <;> rfl

@[oasis_helper] theorem stepPackedCoupled_cfg (pol : QueuePolicy) (ram : RamLayout)
    (w : PackedCoupledWorld) (act : PackedCoupledAction) :
    (stepPackedCoupled pol ram w act).1.dev.cfg = w.dev.cfg := by
  cases act with
  | drvPublishDirect bid rd wr =>
    dsimp only [stepPackedCoupled]
    cases packedDrvPublishDirect pol ram w.ring w.drv bid rd wr <;> rfl
  | drvPublishIndirect bid ia rd wr =>
    dsimp only [stepPackedCoupled]
    cases packedDrvPublishIndirect pol ram w.ring w.drv bid ia rd wr <;> rfl
  | drvCheckAndKick f =>
    dsimp only [stepPackedCoupled]
    cases (packedDrvCheckAvailNotify w.ring w.drv).2.1 || f <;>
      simp [stepPackedDevice_cfg]
  | drvConsumeUsed =>
    dsimp only [stepPackedCoupled]
    cases packedDrvConsumeUsed w.ring w.drv <;> rfl
  | drvSetEventSuppression m eo =>
    dsimp only [stepPackedCoupled]
    cases packedDrvSetEventSuppression w.ring w.drv m eo <;> rfl
  | devPopAvail =>
    exact stepPackedDevice_cfg pol ram w.ring w.dev .popAvail
  | devCompleteHead bw =>
    dsimp only [stepPackedCoupled]
    cases w.dev.inFlight with
    | nil => rfl
    | cons r _ => exact stepPackedDevice_cfg pol ram w.ring w.dev _
  | devCompleteById bid bw =>
    dsimp only [stepPackedCoupled]
    by_cases hio : w.dev.cfg.features.inOrder = true
    · simp only [hio, ↓reduceIte]
      cases w.dev.inFlight with
      | nil => rfl
      | cons r _ =>
        by_cases hc : (r.bufferId == bid && decide (bw ≤ r.writableCap) && decide (bw < U32_MOD)) = true
        · simp only [hc, ↓reduceIte]
          exact stepPackedDevice_cfg pol ram w.ring w.dev _
        · have hcf := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
    · have hiof := Bool.eq_false_iff.mpr hio
      simp only [hiof, Bool.false_eq_true, ↓reduceIte]
      cases w.dev.inFlight.find? (fun r => r.bufferId == bid) with
      | none => rfl
      | some r =>
        by_cases hc : (decide (bw ≤ r.writableCap) && decide (bw < U32_MOD)) = true
        · simp only [hc, ↓reduceIte]
          exact stepPackedDevice_cfg pol ram w.ring w.dev _
        · have hcf := Bool.eq_false_iff.mpr hc
          simp only [hcf, Bool.false_eq_true, ↓reduceIte]
  | devCheckUsedNotify =>
    exact stepPackedDevice_cfg pol ram w.ring w.dev .checkUsedNotify
  | devUpdateDeviceEvent m eo =>
    dsimp only [stepPackedCoupled]
    exact stepPackedDevice_cfg pol ram w.ring w.dev _
  | resetAll => rfl

/-! ## 3. Closed-Loop Packed specification Inductive Invariant (`PackedCoupledInv`) -/

/-- Ghost record for an unconsumed completed Packed request at the Driver's `[C .. U)` window. -/
structure PackedCompletedEntry where
  req          : PackedDrvActiveReq
  writtenBytes : Nat

/-- Ghost record for an unpopped available Packed request at the Device's `[A .. P)` window. -/
structure PackedUnpoppedEntry where
  req        : PackedDrvActiveReq
  vc         : ValidatedPackedChain
  chainDescs : List (Nat × PackedDesc)
  indDescs   : List (Nat × PackedDesc)

def packedCompletedSpan (cs : List PackedCompletedEntry) : Nat :=
  (cs.map (fun c => c.req.slotCount)).sum

def packedInFlightSpan (ps : List (PackedDrvActiveReq × PackedInFlightReq)) : Nat :=
  (ps.map (fun p => p.1.slotCount)).sum

def packedUnpoppedSpan (us : List PackedUnpoppedEntry) : Nat :=
  (us.map (fun e => e.req.slotCount)).sum

/-- Pairwise buffer/indirect-table non-aliasing between an active Packed request `r` and `vc` (`AMB-07`). -/
def packedPairNoAlias (r : PackedDrvActiveReq) (vc : ValidatedPackedChain) : Prop :=
  vc.writable.all (fun w => allDisjointFrom (r.readable ++ r.writable) w) = true ∧
  r.writable.all (fun w =>
    allDisjointFrom (vc.readable ++ vc.writable) w &&
    indirectTableWritableDisjoint [w] vc.indirectTableRange) = true

@[oasis_helper] theorem packedDrvCrossActiveNoAlias_unpack {active : List PackedDrvActiveReq} {vc : ValidatedPackedChain}
    (h : packedDrvCrossActiveNoAlias active vc.readable vc.writable vc.indirectTableRange = true) :
    indirectTableWritableDisjoint vc.readable vc.indirectTableRange = true ∧
    ∀ r ∈ active, packedPairNoAlias r vc := by
  unfold packedDrvCrossActiveNoAlias at h
  rcases Bool.and_eq_true_iff.mp h with ⟨h1, h2⟩
  refine ⟨h1, ?_⟩
  intro r hr
  have hr' := List.all_eq_true.mp h2 r hr
  rcases Bool.and_eq_true_iff.mp hr' with ⟨hr1, hr2⟩
  refine ⟨?_, hr2⟩
  rw [List.all_eq_true]
  intro w hw
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hr1 w hw)).1

@[oasis_helper] theorem packedCrossReqNoAlias_of_pairs
    {inFlightPairs : List (PackedDrvActiveReq × PackedInFlightReq)} {vc : ValidatedPackedChain}
    (hind : indirectTableWritableDisjoint vc.readable vc.indirectTableRange = true)
    (hmatch : ∀ p ∈ inFlightPairs, p.1.readable = p.2.readable ∧ p.1.writable = p.2.writable)
    (hpairs : ∀ p ∈ inFlightPairs, packedPairNoAlias p.1 vc) :
    packedCrossReqNoAlias (inFlightPairs.map Prod.snd) vc = true := by
  unfold packedCrossReqNoAlias
  simp only [Bool.and_eq_true, hind, true_and, List.all_map, List.all_eq_true]
  intro p hp
  have ⟨hrd, hwr⟩ := hmatch p hp
  have ⟨hp1, hp2⟩ := hpairs p hp
  simp only [Function.comp_apply, Bool.and_eq_true, ← hrd, ← hwr]
  exact ⟨hp1, hp2⟩

/-- Recursive ring-content invariant for unconsumed completed Packed entries across `[cur .. U)`.
    Notice that each completed entry `c` writes ONLY its head slot `cur % size` and skips
    `c.req.slotCount - 1` tail slots (§2.8.2, §2.8.6)! -/
def PackedCompletedListOk (size : Nat) (ring : List PackedDesc) :
    Nat → List PackedCompletedEntry → Prop
  | _, [] => True
  | cur, c :: rest =>
    0 < c.req.slotCount ∧
    c.writtenBytes ≤ c.req.writableCap ∧
    ring[cur % size]? = some {
      addr  := 0#64
      len   := BitVec.ofNat 32 c.writtenBytes
      id    := BitVec.ofNat 16 c.req.bufferId
      flags := packedEncodeUsedFlags (if c.writtenBytes > 0 then VIRTQ_DESC_F_WRITE else 0#16)
                 (packedPos size cur).wrapCounter
    } ∧
    PackedCompletedListOk size ring (cur + c.req.slotCount) rest

@[oasis_helper] theorem PackedCompletedListOk_congr {size : Nat} {ring1 ring2 : List PackedDesc}
    {cur : Nat} {cs : List PackedCompletedEntry}
    (hok : PackedCompletedListOk size ring1 cur cs)
    (heq : ∀ q, cur ≤ q → q < cur + packedCompletedSpan cs → ring2[q % size]? = ring1[q % size]?) :
    PackedCompletedListOk size ring2 cur cs := by
  induction cs generalizing cur with
  | nil => trivial
  | cons c rest ih =>
    rcases hok with ⟨hsc, hbw, hget, hrest⟩
    have hspan : cur + packedCompletedSpan (c :: rest) =
        cur + c.req.slotCount + packedCompletedSpan rest := by
      unfold packedCompletedSpan; simp; omega
    refine ⟨hsc, hbw, ?_, ih hrest ?_⟩
    · rw [heq cur (Nat.le_refl cur) (by rw [hspan]; omega)]
      exact hget
    · intro q hlo hhi
      exact heq q (by omega) (by rw [hspan]; omega)

@[oasis_helper] theorem PackedCompletedListOk_snoc {size : Nat} {ring : List PackedDesc}
    {cur : Nat} {cs : List PackedCompletedEntry} {cNew : PackedCompletedEntry}
    (hsz : 0 < size)
    (hring_len : ring.length = size)
    (hok : PackedCompletedListOk size ring cur cs)
    (hsc : 0 < cNew.req.slotCount)
    (hbw : cNew.writtenBytes ≤ cNew.req.writableCap)
    (hwin : packedCompletedSpan cs + cNew.req.slotCount ≤ size) :
    PackedCompletedListOk size
      (ring.set ((cur + packedCompletedSpan cs) % size)
        { addr  := 0#64
          len   := BitVec.ofNat 32 cNew.writtenBytes
          id    := BitVec.ofNat 16 cNew.req.bufferId
          flags := packedEncodeUsedFlags (if cNew.writtenBytes > 0 then VIRTQ_DESC_F_WRITE else 0#16)
                     (packedPos size (cur + packedCompletedSpan cs)).wrapCounter })
      cur (cs ++ [cNew]) := by
  induction cs generalizing cur with
  | nil =>
    have hu : cur + packedCompletedSpan [] = cur := by unfold packedCompletedSpan; simp
    rw [hu]
    refine ⟨hsc, hbw, ?_, trivial⟩
    exact List.getElem?_set_self (by rw [hring_len]; exact Nat.mod_lt _ hsz)
  | cons c rest ih =>
    rcases hok with ⟨hc_pos, hc_bw, hc_get, hrest⟩
    have hspan_cons : packedCompletedSpan (c :: rest) = c.req.slotCount + packedCompletedSpan rest := by
      unfold packedCompletedSpan; simp
    have hu_gt : cur < cur + packedCompletedSpan (c :: rest) := by rw [hspan_cons]; omega
    have hu_diff : (cur + packedCompletedSpan (c :: rest)) - cur < size := by
      rw [hspan_cons] at hwin ⊢; omega
    have hne : (cur + packedCompletedSpan (c :: rest)) % size ≠ cur % size :=
      (mod_ne_of_lt_sub hu_gt hu_diff).symm
    refine ⟨hc_pos, hc_bw, ?_, ?_⟩
    · rw [List.getElem?_set_ne hne]
      exact hc_get
    · have hu_eq : cur + packedCompletedSpan (c :: rest) =
          (cur + c.req.slotCount) + packedCompletedSpan rest := by
        rw [hspan_cons]; omega
      rw [hu_eq]
      exact ih hrest (by rw [hspan_cons] at hwin; omega)

/-- Recursive ring-content & policy invariant for unpopped available Packed entries across `[cur .. P)`. -/
def PackedUnpoppedListOk (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (inFlight : List (PackedDrvActiveReq × PackedInFlightReq))
    (ring : PackedSharedRing) : Nat → List PackedUnpoppedEntry → Prop
  | _, [] => True
  | cur, e :: rest =>
    0 < e.req.slotCount ∧
    e.chainDescs.map Prod.fst = packedChainSlots cfg.size (cur % cfg.size) e.req.slotCount ∧
    (∀ p ∈ e.chainDescs, ring.descRing[p.1]? = some p.2) ∧
    lookupIndTable ring.indTables (cur % cfg.size) = e.indDescs ∧
    packedChainSpecWithIndirect pol.chainPolicy cfg ram
      (oracleOfPackedList e.chainDescs) (oracleOfPackedList e.indDescs) (packedPos cfg.size cur)
        = .ok (some e.vc) ∧
    e.vc.bufferId = e.req.bufferId ∧
    e.vc.nextAvail = packedPos cfg.size (cur + e.req.slotCount) ∧
    e.req.readable = e.vc.readable ∧
    e.req.writable = e.vc.writable ∧
    e.req.writableCap = (e.vc.writable.map GuestRange.len).sum ∧
    e.req.indirectTableRange = e.vc.indirectTableRange ∧
    deviceChainLimitOk pol.maxChainDescriptors e.vc.stepsVisited = true ∧
    (pol.forbidBufferRingAliasing = true →
      packedChainRingDisjoint cfg e.vc = true ∧
      packedIndirectTableRingDisjoint cfg e.vc.indirectTableRange = true) ∧
    (pol.forbidBufferSelfAliasing = true →
      chainWritableNoSelfAlias e.vc.readable e.vc.writable = true ∧
      indirectTableWritableDisjoint e.vc.writable e.vc.indirectTableRange = true ∧
      indirectTableWritableDisjoint e.vc.readable e.vc.indirectTableRange = true ∧
      (∀ p ∈ inFlight, packedPairNoAlias p.1 e.vc) ∧
      (∀ e2 ∈ rest, packedPairNoAlias e.req e2.vc)) ∧
    PackedUnpoppedListOk pol ram cfg inFlight ring (cur + e.req.slotCount) rest

@[oasis_helper] theorem PackedUnpoppedListOk_ring_congr
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    {inFlight1 inFlight2 : List (PackedDrvActiveReq × PackedInFlightReq)}
    {ring1 ring2 : PackedSharedRing} {cur : Nat} {us : List PackedUnpoppedEntry}
    (hsz : 0 < cfg.size)
    (hok : PackedUnpoppedListOk pol ram cfg inFlight1 ring1 cur us)
    (hinF_sub : ∀ p ∈ inFlight2, p ∈ inFlight1)
    (hdesc : ∀ q, cur ≤ q → q < cur + packedUnpoppedSpan us →
      ring2.descRing[q % cfg.size]? = ring1.descRing[q % cfg.size]?)
    (hind : ∀ q, cur ≤ q → q < cur + packedUnpoppedSpan us →
      lookupIndTable ring2.indTables (q % cfg.size) =
        lookupIndTable ring1.indTables (q % cfg.size)) :
    PackedUnpoppedListOk pol ram cfg inFlight2 ring2 cur us := by
  induction us generalizing cur with
  | nil => trivial
  | cons e rest ih =>
    rcases hok with ⟨hsc, hslots, htbl, hind0, hspec, hbid, hna, hrd, hwr, hcap, hireg,
      hlim, hring_d, hself_d, hrest⟩
    have hspan : cur + packedUnpoppedSpan (e :: rest) =
        cur + e.req.slotCount + packedUnpoppedSpan rest := by
      unfold packedUnpoppedSpan; simp; omega
    refine ⟨hsc, hslots, ?_, ?_, hspec, hbid, hna, hrd, hwr, hcap, hireg, hlim, hring_d, ?_,
      ih hrest
        (fun q hlo hhi => hdesc q (by omega) (by rw [hspan]; omega))
        (fun q hlo hhi => hind q (by omega) (by rw [hspan]; omega))⟩
    · intro p hp
      have hp1_mem : p.1 ∈ packedChainSlots cfg.size (cur % cfg.size) e.req.slotCount := by
        rw [← hslots]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨i, hi, hp1_eq⟩ := (mem_packedChainSlots_iff hsz).mp hp1_mem
      have hp1_mod : p.1 = (cur + i) % cfg.size := by
        rw [hp1_eq, Nat.mod_add_mod]
      rw [hp1_mod, hdesc (cur + i) (by omega) (by rw [hspan]; omega), ← hp1_mod]
      exact htbl p hp
    · rw [hind cur (Nat.le_refl cur) (by rw [hspan]; omega)]
      exact hind0
    · intro hspol
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hself_d hspol
      exact ⟨hs1, hs2, hs3, fun p hp => hs4 p (hinF_sub p hp), hs5⟩

@[oasis_helper] theorem PackedUnpoppedListOk_append_singleton
    {pol : QueuePolicy} {ram : RamLayout} {cfg : VqConfig}
    {inFlight : List (PackedDrvActiveReq × PackedInFlightReq)}
    {ring1 ring2 : PackedSharedRing} {cur : Nat}
    {us : List PackedUnpoppedEntry} {eNew : PackedUnpoppedEntry}
    (hsz : 0 < cfg.size)
    (hok : PackedUnpoppedListOk pol ram cfg inFlight ring1 cur us)
    (hdesc_keep : ∀ q, cur ≤ q → q < cur + packedUnpoppedSpan us →
      ring2.descRing[q % cfg.size]? = ring1.descRing[q % cfg.size]?)
    (hind_keep : ∀ q, cur ≤ q → q < cur + packedUnpoppedSpan us →
      lookupIndTable ring2.indTables (q % cfg.size) =
        lookupIndTable ring1.indTables (q % cfg.size))
    (hcross_old : pol.forbidBufferSelfAliasing = true →
      ∀ e ∈ us, packedPairNoAlias e.req eNew.vc)
    (hnew : PackedUnpoppedListOk pol ram cfg inFlight ring2 (cur + packedUnpoppedSpan us) [eNew]) :
    PackedUnpoppedListOk pol ram cfg inFlight ring2 cur (us ++ [eNew]) := by
  induction us generalizing cur with
  | nil =>
    have h0 : cur + packedUnpoppedSpan [] = cur := by unfold packedUnpoppedSpan; simp
    rw [h0] at hnew
    exact hnew
  | cons e rest ih =>
    rcases hok with ⟨hsc, hslots, htbl, hind0, hspec, hbid, hna, hrd, hwr, hcap, hireg,
      hlim, hring_d, hself_d, hrest⟩
    have hspan : cur + packedUnpoppedSpan (e :: rest) =
        cur + e.req.slotCount + packedUnpoppedSpan rest := by
      unfold packedUnpoppedSpan; simp; omega
    refine ⟨hsc, hslots, ?_, ?_, hspec, hbid, hna, hrd, hwr, hcap, hireg, hlim, hring_d, ?_, ?_⟩
    · intro p hp
      have hp1_mem : p.1 ∈ packedChainSlots cfg.size (cur % cfg.size) e.req.slotCount := by
        rw [← hslots]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
      obtain ⟨i, hi, hp1_eq⟩ := (mem_packedChainSlots_iff hsz).mp hp1_mem
      have hp1_mod : p.1 = (cur + i) % cfg.size := by rw [hp1_eq, Nat.mod_add_mod]
      rw [hp1_mod, hdesc_keep (cur + i) (by omega) (by rw [hspan]; omega), ← hp1_mod]
      exact htbl p hp
    · rw [hind_keep cur (Nat.le_refl cur) (by rw [hspan]; omega)]
      exact hind0
    · intro hspol
      obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := hself_d hspol
      refine ⟨hs1, hs2, hs3, hs4, ?_⟩
      intro e2 he2
      rcases List.mem_append.mp he2 with he2_old | he2_new
      · exact hs5 e2 he2_old
      · simp only [List.mem_singleton] at he2_new
        subst he2_new
        exact hcross_old hspol e List.mem_cons_self
    · apply ih hrest
      · intro q hlo hhi
        exact hdesc_keep q (by omega) (by rw [hspan]; omega)
      · intro q hlo hhi
        exact hind_keep q (by omega) (by rw [hspan]; omega)
      · intro hspol e' he'
        exact hcross_old hspol e' (List.mem_cons_of_mem _ he')
      · rw [← hspan]
        exact hnew

/-- Witnessed 3-stage pipeline state `(completedEntries, inFlightPairs, unpopped)` underlying
    `PackedCoupledInv`. -/
structure PackedCoupledWitness (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld) where
  completedEntries : List PackedCompletedEntry
  inFlightPairs    : List (PackedDrvActiveReq × PackedInFlightReq)
  unpopped         : List PackedUnpoppedEntry
  comp_span        : packedCompletedSpan completedEntries = w.completedSlots - w.consumedSlots
  inflight_eq      : w.dev.inFlight = inFlightPairs.map Prod.snd
  inflight_span    : packedInFlightSpan inFlightPairs = w.poppedSlots - w.completedSlots
  unpopped_span    : packedUnpoppedSpan unpopped = w.publishedSlots - w.poppedSlots
  inflight_match   : ∀ p ∈ inFlightPairs,
    p.1.bufferId = p.2.bufferId ∧
    p.1.slotCount = p.2.slotCount ∧
    p.1.readable = p.2.readable ∧
    p.1.writable = p.2.writable ∧
    p.1.writableCap = p.2.writableCap
  all_nodup :
    (((completedEntries.map (·.req) ++ inFlightPairs.map Prod.fst ++ unpopped.map (·.req)).map
      (fun r => r.bufferId))).Nodup
  active_nodup : (w.drv.activeReqs.map (fun r => r.bufferId)).Nodup
  active_len   :
    w.drv.activeReqs.length =
      (completedEntries.map (·.req) ++ inFlightPairs.map Prod.fst ++ unpopped.map (·.req)).length
  active_mem   :
    ∀ r, r ∈ w.drv.activeReqs ↔
      r ∈ (completedEntries.map (·.req) ++ inFlightPairs.map Prod.fst ++ unpopped.map (·.req))
  reqs_valid :
    ∀ r ∈ w.drv.activeReqs,
      0 < r.slotCount ∧ r.bufferId < U16_MOD ∧ r.writableCap < U32_MOD
  completed_ok :
    PackedCompletedListOk w.dev.cfg.size w.ring.descRing w.consumedSlots completedEntries
  unpopped_ok  :
    PackedUnpoppedListOk pol ram w.dev.cfg inFlightPairs w.ring w.poppedSlots unpopped

/-- Global closed-loop inductive invariant of the Packed Virtqueue specification system. -/
structure PackedCoupledInv (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld) : Prop where
  cfg_eq          : w.drv.cfg = w.dev.cfg
  wf              : w.dev.cfg.packedWF ram = true
  ring_len        : w.ring.descRing.length = w.dev.cfg.size
  no_fault        : w.dev.needsReset = false ∧ w.dev.faultReason = none
  drv_event_ok    : packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size
                      w.ring.driverEventMode w.ring.driverEventOff = true
  dev_event_ok    : packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size
                      w.ring.deviceEventMode w.ring.deviceEventOff = true
  c_le_u          : w.consumedSlots ≤ w.completedSlots
  u_le_a          : w.completedSlots ≤ w.poppedSlots
  a_le_p          : w.poppedSlots ≤ w.publishedSlots
  p_le_cap        : w.publishedSlots ≤ w.consumedSlots + w.dev.cfg.size
  drv_avail_eq    : w.drv.availCursor = packedPos w.dev.cfg.size w.publishedSlots
  dev_avail_eq    : w.dev.availCursor = packedPos w.dev.cfg.size w.poppedSlots
  dev_used_eq     : w.dev.usedCursor = packedPos w.dev.cfg.size w.completedSlots
  drv_used_eq     : w.drv.usedCursor = packedPos w.dev.cfg.size w.consumedSlots
  drv_slots_eq    : w.drv.usedSlotsInRing = w.publishedSlots - w.consumedSlots
  owned_slots_iff : ∀ s, s ∈ w.dev.deviceOwnedSlots ↔
                      ∃ j < w.poppedSlots - w.completedSlots, s = (w.completedSlots + j) % w.dev.cfg.size
  untouched_avail : ∀ s, w.publishedSlots ≤ s → s < w.dev.cfg.size →
                      (w.ring.descRing[s]?).map PackedDesc.availBit = some false
  window_avail    : ∀ q, w.publishedSlots ≤ q + w.dev.cfg.size → q < w.dev.cfg.size + w.publishedSlots →
                      q < w.publishedSlots →
                      (w.ring.descRing[q % w.dev.cfg.size]?).map PackedDesc.availBit =
                        some (packedPos w.dev.cfg.size q).wrapCounter
  uncompleted_used : ∀ q, w.completedSlots ≤ q → q < w.publishedSlots →
                      (w.ring.descRing[q % w.dev.cfg.size]?).map PackedDesc.usedBit =
                        some (!(packedPos w.dev.cfg.size q).wrapCounter)
  witness         : Nonempty (PackedCoupledWitness pol ram w)

/-- Key derived boundary lemma: at the Driver's next publish position `P = w.publishedSlots`,
    across arbitrary multi-lap wraparounds and non-power-of-two sizes, the slot `P % size`
    ALWAYS has `availBit = !(packedPos size P).wrapCounter` (hence `isAvailable = false` and
    `packedDescIsUsed = false` under `(packedPos size P).wrapCounter`!). -/
@[oasis_helper] theorem PackedCoupledInv.availBit_at_published {pol : QueuePolicy} {ram : RamLayout}
    {w : PackedCoupledWorld} (hinv : PackedCoupledInv pol ram w) :
    ∃ d, w.ring.descRing[w.publishedSlots % w.dev.cfg.size]? = some d ∧
      d.availBit = !(packedPos w.dev.cfg.size w.publishedSlots).wrapCounter := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hmod_lt : w.publishedSlots % w.dev.cfg.size < w.ring.descRing.length := by
    rw [hinv.ring_len]; exact Nat.mod_lt _ hsz
  refine ⟨w.ring.descRing[w.publishedSlots % w.dev.cfg.size]'hmod_lt, List.getElem?_eq_getElem hmod_lt, ?_⟩
  by_cases hp_lt : w.publishedSlots < w.dev.cfg.size
  · have hunt := hinv.untouched_avail w.publishedSlots (Nat.le_refl _) hp_lt
    have hmod_eq : w.publishedSlots % w.dev.cfg.size = w.publishedSlots := Nat.mod_eq_of_lt hp_lt
    rw [← hmod_eq, List.getElem?_eq_getElem hmod_lt] at hunt
    dsimp only [Option.map] at hunt
    injection hunt with hab
    rw [hab, packedPos_wrap_lt_size hp_lt]
    rfl
  · have hq_lt : w.publishedSlots - w.dev.cfg.size < w.publishedSlots := by omega
    have hwin := hinv.window_avail (w.publishedSlots - w.dev.cfg.size) (by omega) (by omega) hq_lt
    have hp_split : w.publishedSlots = (w.publishedSlots - w.dev.cfg.size) + w.dev.cfg.size := by omega
    have hmod_eq : (w.publishedSlots - w.dev.cfg.size) % w.dev.cfg.size =
        w.publishedSlots % w.dev.cfg.size := by
      conv => rhs; rw [hp_split, Nat.add_mod_right]
    rw [hmod_eq, List.getElem?_eq_getElem hmod_lt] at hwin
    dsimp only [Option.map] at hwin
    injection hwin with hab
    rw [hab]
    conv => rhs; rw [hp_split, packedPos_wrap_shift_size hsz (w.publishedSlots - w.dev.cfg.size)]
    simp only [Bool.not_not]

/-- Initial Packed Virtqueue world satisfies `PackedCoupledInv` for every `pol : QueuePolicy`. -/
@[oasis_helper] theorem initPackedCoupledWorld_inv (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (hwf : cfg.packedWF ram = true) :
    PackedCoupledInv pol ram (initPackedCoupledWorld cfg) := by
  refine {
    cfg_eq := rfl
    wf := hwf
    ring_len := by simp [initPackedCoupledWorld, initPackedSharedRing, initPackedDevState]
    no_fault := ⟨rfl, rfl⟩
    drv_event_ok := by
      simp [initPackedCoupledWorld, initPackedSharedRing, initPackedDevState,
        packedDevCheckEventParamsOk, packedEventModeCheck]
    dev_event_ok := by
      simp [initPackedCoupledWorld, initPackedSharedRing, initPackedDevState,
        packedDevCheckEventParamsOk, packedEventModeCheck]
    c_le_u := Nat.le_refl 0
    u_le_a := Nat.le_refl 0
    a_le_p := Nat.le_refl 0
    p_le_cap := Nat.zero_le _
    drv_avail_eq := rfl
    dev_avail_eq := rfl
    dev_used_eq := rfl
    drv_used_eq := rfl
    drv_slots_eq := rfl
    owned_slots_iff := by
      intro s
      simp [initPackedCoupledWorld, initPackedDevState]
    untouched_avail := by
      intro s _ hs
      dsimp only [initPackedCoupledWorld, initPackedSharedRing, initPackedDevState] at hs ⊢
      rw [List.getElem?_replicate, ite_eq_left hs]
      rfl
    window_avail := by intro q _ _ hq; cases hq
    uncompleted_used := by intro q _ hq; cases hq
    witness := ⟨{
      completedEntries := []
      inFlightPairs := []
      unpopped := []
      comp_span := rfl
      inflight_eq := rfl
      inflight_span := rfl
      unpopped_span := rfl
      inflight_match := by intro p hp; cases hp
      all_nodup := List.nodup_nil
      active_nodup := List.nodup_nil
      active_len := rfl
      active_mem := by intro r; simp [initPackedCoupledWorld, initPackedDriverState]
      reqs_valid := by intro r hr; cases hr
      completed_ok := trivial
      unpopped_ok := trivial
    }⟩
  }

/-! ## 4. Exact Polling Completeness & Driver Publish Completeness (§2.8.17, §2.8.21, §2.8.22) -/

/-- **Exact Packed 1-Bit Wrap-Counter Polling Theorem (§2.8.1, §2.8.4, §2.8.6, §2.8.22)**:
    In any reachable `PackedCoupledInv` state (across arbitrary multi-lap wraparounds, non-power-of-two
    ring sizes, skipped tail slots of multi-descriptor chains, and out-of-order completions),
    `packedDrvConsumeUsed w.ring w.drv` returns `some (drv', bid, writtenLen, req)` if and only if
    `w.consumedSlots < w.completedSlots`! -/
@[oasis_helper] theorem packedCoupled_consumeUsed_isSome_iff
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (hinv : PackedCoupledInv pol ram w) :
    (packedDrvConsumeUsed w.ring w.drv).isSome = true ↔ w.consumedSlots < w.completedSlots := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  by_cases hlt : w.consumedSlots < w.completedSlots
  · constructor
    · intro _; exact hlt
    · intro _
      cases hcs : wit.completedEntries with
      | nil =>
        have hsp := wit.comp_span
        rw [hcs] at hsp; unfold packedCompletedSpan at hsp; simp at hsp; omega
      | cons c0 restC =>
        have hcomp := wit.completed_ok
        rw [hcs] at hcomp
        rcases hcomp with ⟨hc0_pos, hc0_bw, hc0_ring, _⟩
        have hc0_act : c0.req ∈ w.drv.activeReqs := by
          apply (wit.active_mem c0.req).mpr
          rw [hcs]; simp
        have hfind := find?_key_eq_some_of_mem (fun r => r.bufferId) wit.active_nodup hc0_act
        have ⟨_, _, _, hcons_desc⟩ := packedEncodeUsedFlags_bits_and_write
          c0.req.bufferId c0.writtenBytes (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
          (wit.reqs_valid c0.req hc0_act).2.1
          (by have := (wit.reqs_valid c0.req hc0_act).2.2; omega)
        unfold packedDrvConsumeUsed
        have hsz0 : (w.drv.cfg.size == 0) = false := by rw [hinv.cfg_eq]; simp; omega
        rw [ite_eq_right (by simp [hsz0]), hinv.drv_used_eq, packedPos_index hsz w.consumedSlots, hc0_ring]
        dsimp only
        rw [hcons_desc]
        dsimp only
        rw [hfind]
        rfl
  · have hcu : w.consumedSlots = w.completedSlots := by have := hinv.c_le_u; omega
    constructor
    · intro hsome
      exfalso
      unfold packedDrvConsumeUsed at hsome
      have hsz0 : (w.drv.cfg.size == 0) = false := by rw [hinv.cfg_eq]; simp; omega
      rw [ite_eq_right (by simp [hsz0]), hinv.drv_used_eq, packedPos_index hsz w.consumedSlots] at hsome
      by_cases hup : w.completedSlots < w.publishedSlots
      · have huncomp := hinv.uncompleted_used w.completedSlots (Nat.le_refl _) hup
        rw [← hcu] at huncomp
        cases hd : w.ring.descRing[w.consumedSlots % w.dev.cfg.size]? with
        | none => rw [hd] at hsome; simp at hsome
        | some d =>
          rw [hd] at huncomp hsome
          dsimp only [Option.map] at huncomp
          injection huncomp with hused_b
          have ⟨_, _, _, hus_san⟩ := packedDrvIgnoreUsedNextFlag_preserves_status
            d (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
          unfold packedDrvConsumeUsedDesc at hsome
          dsimp only at hus_san hsome
          have hnot_used : packedDescIsUsed d (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter = false := by
            unfold packedDescIsUsed
            rw [hused_b]
            cases (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter <;> simp
          rw [hus_san, hnot_used] at hsome
          simp at hsome
      · have hup_eq : w.completedSlots = w.publishedSlots := by have := hinv.u_le_a; have := hinv.a_le_p; omega
        obtain ⟨d, hd_get, hd_ab⟩ := hinv.availBit_at_published
        rw [← hup_eq, ← hcu] at hd_get hd_ab
        rw [hd_get] at hsome
        dsimp only at hsome
        have ⟨_, _, _, hus_san⟩ := packedDrvIgnoreUsedNextFlag_preserves_status
          d (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
        unfold packedDrvConsumeUsedDesc at hsome
        dsimp only at hus_san hsome
        have hnot_used : packedDescIsUsed d (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter = false := by
          unfold packedDescIsUsed
          rw [hd_ab]
          cases (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter <;> simp
        rw [hus_san, hnot_used] at hsome
        simp at hsome
    · intro hc; exact absurd hc hlt

/-- Whenever at least `1` ring slot is free (`w.drv.usedSlotsInRing < w.dev.cfg.size`), the number
    of active requests `w.drv.activeReqs.length` is strictly less than `w.dev.cfg.size`. -/
@[oasis_helper] theorem packedCoupled_activeReqs_lt_size_of_free_slot
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (hinv : PackedCoupledInv pol ram w)
    (hfree : w.drv.usedSlotsInRing < w.dev.cfg.size) :
    w.drv.activeReqs.length < w.dev.cfg.size := by
  rcases hinv.witness with ⟨wit⟩
  let allReqs := wit.completedEntries.map (·.req) ++ wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req)
  have hlen_le : allReqs.length ≤ (allReqs.map (fun r => r.slotCount)).sum :=
    sum_pos_length_le (fun r => r.slotCount) allReqs
      (fun r hr => (wit.reqs_valid r ((wit.active_mem r).mpr hr)).1)
  have hsum_eq : (allReqs.map (fun r => r.slotCount)).sum = w.publishedSlots - w.consumedSlots := by
    dsimp only [allReqs]
    simp only [List.map_append, List.sum_append, List.map_map]
    have hc : (wit.completedEntries.map (Function.comp PackedDrvActiveReq.slotCount PackedCompletedEntry.req)).sum =
        packedCompletedSpan wit.completedEntries := rfl
    have hi : (wit.inFlightPairs.map (Function.comp PackedDrvActiveReq.slotCount Prod.fst)).sum =
        packedInFlightSpan wit.inFlightPairs := rfl
    have hu : (wit.unpopped.map (Function.comp PackedDrvActiveReq.slotCount PackedUnpoppedEntry.req)).sum =
        packedUnpoppedSpan wit.unpopped := rfl
    rw [hc, hi, hu, wit.comp_span, wit.inflight_span, wit.unpopped_span]
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  rw [wit.active_len]
  change allReqs.length < w.dev.cfg.size
  rw [hinv.drv_slots_eq] at hfree
  omega

/-- **Packed Driver Direct Scatter-Gather Publish Completeness (§2.8.17, §2.8.21.1, §2.8.21.3)**:
    In any reachable `PackedCoupledInv` world `w`, for any fresh `bufferId < U16_MOD` and non-empty
    `(readable, writable)` buffer list fitting in free ring space (`usedSlotsInRing + slotCount ≤ size`)
    and satisfying `packedDrvBufferPolicyOk`, `packedDrvPublishDirect` succeeds (`some`)! -/
@[oasis_helper] theorem packedDrvPublishDirect_complete
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (bufferId : Nat) (readable writable : List GuestRange)
    (hinv : PackedCoupledInv pol ram w)
    (hbid_u16 : bufferId < U16_MOD)
    (hbid_fresh : bufferId ∉ w.drv.activeReqs.map (fun r => r.bufferId))
    (hne : 0 < readable.length + writable.length)
    (hspace : w.drv.usedSlotsInRing + (readable.length + writable.length) ≤ w.drv.cfg.size)
    (hbuf : packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable none = true) :
    ∃ ring' drv' req,
      packedDrvPublishDirect pol ram w.ring w.drv bufferId readable writable =
        some (ring', drv', req) ∧
      req.bufferId = bufferId ∧
      req.slotCount = readable.length + writable.length ∧
      req.readable = readable.filter (fun r => r.len > 0) ∧
      req.writable = writable.filter (fun w => w.len > 0) := by
  have ⟨hsz, hsz_max⟩ := packedWF_size_bounds hinv.wf
  rw [hinv.cfg_eq] at hspace
  have hact_lt : w.drv.activeReqs.length < w.dev.cfg.size :=
    packedCoupled_activeReqs_lt_size_of_free_slot hinv (by omega)
  have hav_lt : w.drv.availCursor.index < w.dev.cfg.size := by
    rw [hinv.drv_avail_eq, packedPos_index hsz]; exact Nat.mod_lt _ hsz
  unfold packedDrvPublishDirect
  dsimp only
  have hseg_len : (readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))).length =
      readable.length + writable.length := by simp
  have hg1_f : ¬ ((w.drv.cfg.size == 0 || decide (w.drv.cfg.size > MAX_QUEUE_SIZE) ||
      decide (w.drv.availCursor.index ≥ w.drv.cfg.size) || decide (bufferId ≥ U16_MOD)) = true) := by
    rw [hinv.cfg_eq]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  rw [ite_eq_right hg1_f]
  have hg2_f : ¬ ((!packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing
      (readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))).length) = true) := by
    rw [hseg_len, hinv.cfg_eq]
    unfold packedDrvSpaceBeforePublishOk
    simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  rw [ite_eq_right hg2_f]
  have hg3_f : ¬ ((decide (w.drv.activeReqs.length ≥ w.drv.cfg.size) ||
      w.drv.activeReqs.any (fun r => r.bufferId == bufferId)) = true) := by
    rw [hinv.cfg_eq]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rintro (hge | hany)
    · omega
    · rcases List.any_eq_true.mp hany with ⟨r, hr, hbeq⟩
      exact hbid_fresh (List.mem_map.mpr ⟨r, hr, beq_iff_eq.mp hbeq⟩)
  rw [ite_eq_right hg3_f]
  have hg4_f : ¬ ((!packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
      (readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))).length
      readable writable none) = true) := by
    rw [hseg_len, hbuf]; decide
  rw [ite_eq_right hg4_f]
  exact ⟨_, _, _, rfl, rfl, hseg_len, rfl, rfl⟩

/-- **Packed Driver 1-Level Indirect Publish Completeness (§2.8.7, §2.8.19)**:
    In any reachable `PackedCoupledInv` world `w` with `VIRTIO_F_INDIRECT_DESC` negotiated and at
    least `1` free direct descriptor slot, every valid `(bufferId, indTableAddr, readable, writable)`
    request satisfying `packedDrvBufferPolicyOk` succeeds (`some`)! -/
@[oasis_helper] theorem packedDrvPublishIndirect_complete
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (bufferId : Nat) (indTableAddr : Addr) (readable writable : List GuestRange)
    (hinv : PackedCoupledInv pol ram w)
    (hfeat : w.drv.cfg.features.indirectDesc = true)
    (hbid_u16 : bufferId < U16_MOD)
    (hbid_fresh : bufferId ∉ w.drv.activeReqs.map (fun r => r.bufferId))
    (hcnt_pos : 0 < readable.length + writable.length)
    (hcnt_le : readable.length + writable.length ≤ w.drv.cfg.size)
    (hspace : w.drv.usedSlotsInRing + 1 ≤ w.drv.cfg.size)
    (hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true)
    (hbuf : packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable
              (some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩) = true) :
    ∃ ring' drv' req,
      packedDrvPublishIndirect pol ram w.ring w.drv bufferId indTableAddr readable writable =
        some (ring', drv', req) ∧
      req.bufferId = bufferId ∧
      req.slotCount = 1 ∧
      req.readable = readable.filter (fun r => r.len > 0) ∧
      req.writable = writable.filter (fun w => w.len > 0) ∧
      req.indirectTableRange = some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ := by
  have ⟨hsz, hsz_max⟩ := packedWF_size_bounds hinv.wf
  rw [hinv.cfg_eq] at hspace hcnt_le
  have hact_lt : w.drv.activeReqs.length < w.dev.cfg.size :=
    packedCoupled_activeReqs_lt_size_of_free_slot hinv (by omega)
  have hav_lt : w.drv.availCursor.index < w.dev.cfg.size := by
    rw [hinv.drv_avail_eq, packedPos_index hsz]; exact Nat.mod_lt _ hsz
  unfold packedDrvPublishIndirect
  dsimp +instances only [packedDescStride_eq]
  have hind_len : (packedDrvBuildIndirectEntries readable writable).length =
      readable.length + writable.length := by
    unfold packedDrvBuildIndirectEntries; simp
  have hg1_f : ¬ ((!w.drv.cfg.features.indirectDesc || w.drv.cfg.size == 0 ||
      decide (w.drv.cfg.size > MAX_QUEUE_SIZE) ||
      decide (w.drv.availCursor.index ≥ w.drv.cfg.size)) = true) := by
    rw [hfeat, hinv.cfg_eq]
    simp only [Bool.or_eq_true, Bool.not_true, Bool.false_eq_true, false_or, beq_iff_eq, decide_eq_true_eq]
    omega
  rw [ite_eq_right hg1_f]
  have hg2_f : ¬ ((decide (bufferId ≥ U16_MOD) ||
      (packedDrvBuildIndirectEntries readable writable).length == 0 ||
      decide ((packedDrvBuildIndirectEntries readable writable).length > w.drv.cfg.size)) = true) := by
    rw [hind_len, hinv.cfg_eq]
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
    omega
  rw [ite_eq_right hg2_f]
  have hg3_f : ¬ ((!packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing 1) = true) := by
    rw [hinv.cfg_eq]
    unfold packedDrvSpaceBeforePublishOk
    simp only [Bool.not_eq_true', Bool.and_eq_false_imp, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  rw [ite_eq_right hg3_f]
  have hg4_f : ¬ ((decide (w.drv.activeReqs.length ≥ w.drv.cfg.size) ||
      w.drv.activeReqs.any (fun r => r.bufferId == bufferId)) = true) := by
    rw [hinv.cfg_eq]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rintro (hge | hany)
    · omega
    · rcases List.any_eq_true.mp hany with ⟨r, hr, hbeq⟩
      exact hbid_fresh (List.mem_map.mpr ⟨r, hr, beq_iff_eq.mp hbeq⟩)
  rw [ite_eq_right hg4_f]
  have hg5_f : ¬ ((!ram.validRange ⟨indTableAddr, 16 * (packedDrvBuildIndirectEntries readable writable).length⟩ ||
      !packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
        (packedDrvBuildIndirectEntries readable writable).length readable writable
        (some ⟨indTableAddr, 16 * (packedDrvBuildIndirectEntries readable writable).length⟩)) = true) := by
    rw [hind_len, hind_ram, hbuf]; decide
  rw [ite_eq_right hg5_f]
  refine ⟨_, _, _, rfl, rfl, rfl, rfl, rfl, ?_⟩
  rw [hind_len]

/-! ## 5. Step Preservation Lemmas for `PackedCoupledInv` -/

private theorem packedPublishCore_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {pairs indDescs : List (Nat × PackedDesc)}
    {req : PackedDrvActiveReq} {vc : ValidatedPackedChain}
    (hinv : PackedCoupledInv pol ram w)
    (hsc_pos : 0 < req.slotCount)
    (hspace : w.drv.usedSlotsInRing + req.slotCount ≤ w.dev.cfg.size)
    (hbid_u16 : req.bufferId < U16_MOD)
    (hbid_fresh : req.bufferId ∉ w.drv.activeReqs.map (fun r => r.bufferId))
    (hpairs_slots : pairs.map Prod.fst =
      packedChainSlots w.dev.cfg.size (w.publishedSlots % w.dev.cfg.size) req.slotCount)
    (hpairs_bits : ∀ p ∈ pairs, ∃ i < req.slotCount,
      p.1 = (w.publishedSlots + i) % w.dev.cfg.size ∧
      p.2.availBit = (packedPos w.dev.cfg.size (w.publishedSlots + i)).wrapCounter ∧
      p.2.usedBit = !(packedPos w.dev.cfg.size (w.publishedSlots + i)).wrapCounter)
    (hspec : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
      (oracleOfPackedList pairs) (oracleOfPackedList indDescs)
      (packedPos w.dev.cfg.size w.publishedSlots) = .ok (some vc))
    (hvc_bid : vc.bufferId = req.bufferId)
    (hvc_next : vc.nextAvail = packedPos w.dev.cfg.size (w.publishedSlots + req.slotCount))
    (hreq_rd : req.readable = vc.readable)
    (hreq_wr : req.writable = vc.writable)
    (hreq_cap : req.writableCap = (vc.writable.map GuestRange.len).sum)
    (hreq_ireg : req.indirectTableRange = vc.indirectTableRange)
    (hcap_u32 : req.writableCap < U32_MOD)
    (hlim : deviceChainLimitOk pol.maxChainDescriptors vc.stepsVisited = true)
    (hring_disj : pol.forbidBufferRingAliasing = true →
      packedChainRingDisjoint w.dev.cfg vc = true ∧
      packedIndirectTableRingDisjoint w.dev.cfg vc.indirectTableRange = true)
    (hself_disj : pol.forbidBufferSelfAliasing = true →
      chainWritableNoSelfAlias vc.readable vc.writable = true ∧
      indirectTableWritableDisjoint vc.writable vc.indirectTableRange = true ∧
      packedDrvCrossActiveNoAlias w.drv.activeReqs vc.readable vc.writable vc.indirectTableRange = true) :
    let ring' : PackedSharedRing := {
      w.ring with
      descRing  := writeIndexedEntries w.ring.descRing pairs
      indTables := setIndTable w.ring.indTables (w.publishedSlots % w.dev.cfg.size) indDescs
    }
    let drv' : PackedDriverState := {
      w.drv with
      availCursor          := packedPos w.dev.cfg.size (w.publishedSlots + req.slotCount)
      publishedSlotsSinceNotify := w.drv.publishedSlotsSinceNotify + req.slotCount
      usedSlotsInRing      := w.drv.usedSlotsInRing + req.slotCount
      activeReqs           := w.drv.activeReqs ++ [req]
    }
    PackedCoupledInv pol ram
      { w with ring := ring', drv := drv', publishedSlots := w.publishedSlots + req.slotCount } := by
  intro ring' drv'
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  rcases hinv.witness with ⟨wit⟩
  rw [hinv.drv_slots_eq] at hspace
  have hp_cap : w.publishedSlots + req.slotCount ≤ w.consumedSlots + w.dev.cfg.size := by
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  have hsc_le : req.slotCount ≤ w.dev.cfg.size := by
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
  have hpairs_nodup : (pairs.map Prod.fst).Nodup := by
    rw [hpairs_slots]
    exact packedChainSlots_nodup hsz hsc_le
  have hpairs_bnd : ∀ p ∈ pairs, p.1 < w.ring.descRing.length := by
    intro p hp
    rw [hinv.ring_len]
    obtain ⟨i, _, hp1, _, _⟩ := hpairs_bits p hp
    rw [hp1]
    exact Nat.mod_lt _ hsz
  have hnew_slot_get : ∀ i < req.slotCount, ∃ d,
      ring'.descRing[(w.publishedSlots + i) % w.dev.cfg.size]? = some d ∧
      d.availBit = (packedPos w.dev.cfg.size (w.publishedSlots + i)).wrapCounter ∧
      d.usedBit = !(packedPos w.dev.cfg.size (w.publishedSlots + i)).wrapCounter := by
    intro i hi
    have hmem_slot : (w.publishedSlots + i) % w.dev.cfg.size ∈ pairs.map Prod.fst := by
      rw [hpairs_slots, mem_packedChainSlots_iff hsz]
      exact ⟨i, hi, (Nat.mod_add_mod w.publishedSlots w.dev.cfg.size i).symm⟩
    rcases List.mem_map.mp hmem_slot with ⟨p, hp_mem, hp_fst⟩
    have hget_p := writeIndexedEntries_getElem?_of_nodup w.ring.descRing pairs hpairs_nodup hpairs_bnd p hp_mem
    obtain ⟨i', hi', hp1', ha', hu'⟩ := hpairs_bits p hp_mem
    have hii' : w.publishedSlots + i' = w.publishedSlots + i :=
      eq_of_mod_eq_in_window (size := w.dev.cfg.size) (base := w.publishedSlots)
        (by omega) (by omega) (by omega) (by omega) (hp1'.symm.trans hp_fst)
    have ieq : i' = i := by omega
    subst ieq
    refine ⟨p.2, ?_, ha', hu'⟩
    dsimp only [ring']
    rw [← hp_fst]
    exact hget_p
  have hold_not_in_pairs : ∀ q, w.publishedSlots + req.slotCount ≤ q + w.dev.cfg.size →
      q < w.publishedSlots → q % w.dev.cfg.size ∉ pairs.map Prod.fst := by
    intro q hq_lo hq_hi hmem
    rw [hpairs_slots, mem_packedChainSlots_iff hsz] at hmem
    rcases hmem with ⟨i, hi, hmod⟩
    rw [Nat.mod_add_mod] at hmod
    exact mod_ne_of_lt_sub (a := q) (b := w.publishedSlots + i) (by omega) (by omega) hmod
  let newEntry : PackedUnpoppedEntry := {
    req := req
    vc := vc
    chainDescs := pairs
    indDescs := indDescs
  }
  refine {
    cfg_eq := hinv.cfg_eq
    wf := hinv.wf
    ring_len := by dsimp only [ring']; rw [writeIndexedEntries_length]; exact hinv.ring_len
    no_fault := hinv.no_fault
    drv_event_ok := hinv.drv_event_ok
    dev_event_ok := hinv.dev_event_ok
    c_le_u := hinv.c_le_u
    u_le_a := hinv.u_le_a
    a_le_p := by dsimp only; have := hinv.a_le_p; omega
    p_le_cap := by dsimp only; exact hp_cap
    drv_avail_eq := rfl
    dev_avail_eq := hinv.dev_avail_eq
    dev_used_eq := hinv.dev_used_eq
    drv_used_eq := hinv.drv_used_eq
    drv_slots_eq := by
      dsimp only [drv']
      rw [hinv.drv_slots_eq]
      have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
    owned_slots_iff := hinv.owned_slots_iff
    untouched_avail := by
      intro s hs_lo hs_hi
      dsimp only [ring', drv'] at *
      have hs_not : s ∉ pairs.map Prod.fst := by
        intro hmem
        rw [hpairs_slots, mem_packedChainSlots_iff hsz] at hmem
        rcases hmem with ⟨i, hi, hmod⟩
        have hlt_sz : w.publishedSlots + i < w.dev.cfg.size := by omega
        rw [Nat.mod_add_mod, Nat.mod_eq_of_lt hlt_sz] at hmod
        omega
      rw [writeIndexedEntries_getElem?_not_mem _ _ s hs_not]
      exact hinv.untouched_avail s (by omega) hs_hi
    window_avail := by
      intro q hq_lo _ hq_hi
      dsimp only [ring', drv'] at *
      by_cases hqp : q < w.publishedSlots
      · have hnot := hold_not_in_pairs q hq_lo hqp
        rw [writeIndexedEntries_getElem?_not_mem _ _ (q % w.dev.cfg.size) hnot]
        exact hinv.window_avail q (by omega) (by omega) hqp
      · have hi_lt : q - w.publishedSlots < req.slotCount := by omega
        have hq_eq : w.publishedSlots + (q - w.publishedSlots) = q := by omega
        obtain ⟨d, hd_get, hd_ab, _⟩ := hnew_slot_get (q - w.publishedSlots) hi_lt
        rw [hq_eq] at hd_get hd_ab
        rw [hd_get]
        simp [hd_ab]
    uncompleted_used := by
      intro q hq_lo hq_hi
      dsimp only [ring', drv'] at *
      by_cases hqp : q < w.publishedSlots
      · have hnot := hold_not_in_pairs q (by have := hinv.c_le_u; omega) hqp
        rw [writeIndexedEntries_getElem?_not_mem _ _ (q % w.dev.cfg.size) hnot]
        exact hinv.uncompleted_used q hq_lo hqp
      · have hi_lt : q - w.publishedSlots < req.slotCount := by omega
        have hq_eq : w.publishedSlots + (q - w.publishedSlots) = q := by omega
        obtain ⟨d, hd_get, _, hd_ub⟩ := hnew_slot_get (q - w.publishedSlots) hi_lt
        rw [hq_eq] at hd_get hd_ub
        rw [hd_get]
        simp [hd_ub]
    witness := ⟨{
      completedEntries := wit.completedEntries
      inFlightPairs := wit.inFlightPairs
      unpopped := wit.unpopped ++ [newEntry]
      comp_span := wit.comp_span
      inflight_eq := wit.inflight_eq
      inflight_span := wit.inflight_span
      unpopped_span := by
        have hsp := wit.unpopped_span
        unfold packedUnpoppedSpan at hsp ⊢
        dsimp only [newEntry]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
        have := hsc_pos; have := hinv.a_le_p; omega
      inflight_match := wit.inflight_match
      all_nodup := by
        have hall := wit.all_nodup
        simp only [List.map_append, List.map_singleton, ← List.append_assoc] at hall ⊢
        rw [List.nodup_append]
        refine ⟨hall, by simp [List.Nodup], ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        dsimp only [newEntry] at hx
        have ⟨r, hr, hrx⟩ : ∃ r ∈ (wit.completedEntries.map (·.req) ++ wit.inFlightPairs.map Prod.fst ++ wit.unpopped.map (·.req)),
            r.bufferId = req.bufferId := by
          simp only [List.mem_append] at hx ⊢
          rcases hx with (hx1 | hx2) | hx3
          · rcases List.mem_map.mp hx1 with ⟨r, hr, hrx⟩; exact ⟨r, Or.inl (Or.inl hr), hrx⟩
          · rcases List.mem_map.mp hx2 with ⟨r, hr, hrx⟩; exact ⟨r, Or.inl (Or.inr hr), hrx⟩
          · rcases List.mem_map.mp hx3 with ⟨r, hr, hrx⟩; exact ⟨r, Or.inr hr, hrx⟩
        have hr_act : r ∈ w.drv.activeReqs := (wit.active_mem r).mpr hr
        exact hbid_fresh (List.mem_map.mpr ⟨r, hr_act, hrx⟩)
      active_nodup := by
        dsimp only [drv']
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨wit.active_nodup, by simp [List.Nodup], ?_⟩
        intro x hx y hy hxy
        simp only [List.mem_singleton] at hy
        subst hy; subst hxy
        exact hbid_fresh hx
      active_len := by
        dsimp only [drv', newEntry]
        simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
          ← List.append_assoc, wit.active_len]
      active_mem := by
        intro r
        dsimp only [drv', newEntry]
        simp only [List.mem_append, List.mem_singleton, List.map_append, List.map_singleton,
          ← List.append_assoc, wit.active_mem r, or_assoc]
      reqs_valid := by
        dsimp only [drv']
        intro r hr
        rcases List.mem_append.mp hr with hr_old | hr_new
        · exact wit.reqs_valid r hr_old
        · simp only [List.mem_singleton] at hr_new
          subst hr_new
          exact ⟨hsc_pos, hbid_u16, hcap_u32⟩
      completed_ok := by
        apply PackedCompletedListOk_congr wit.completed_ok
        intro q hq_lo hq_hi
        rw [wit.comp_span] at hq_hi
        have hqp : q < w.publishedSlots := by
          have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega
        have hnot := hold_not_in_pairs q (by omega) hqp
        dsimp only [ring']
        exact writeIndexedEntries_getElem?_not_mem w.ring.descRing pairs (q % w.dev.cfg.size) hnot
      unpopped_ok := by
        have hspan_eq : w.poppedSlots + packedUnpoppedSpan wit.unpopped = w.publishedSlots := by
          rw [wit.unpopped_span]; have := hinv.a_le_p; omega
        apply PackedUnpoppedListOk_append_singleton hsz wit.unpopped_ok
        · intro q hq_lo hq_hi
          rw [hspan_eq] at hq_hi
          have hnot := hold_not_in_pairs q (by have := hinv.c_le_u; have := hinv.u_le_a; omega) hq_hi
          dsimp only [ring']
          exact writeIndexedEntries_getElem?_not_mem w.ring.descRing pairs (q % w.dev.cfg.size) hnot
        · intro q hq_lo hq_hi
          rw [hspan_eq] at hq_hi
          have hne_slot : w.publishedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size :=
            (mod_ne_of_lt_sub hq_hi (by have := hinv.c_le_u; have := hinv.u_le_a; omega)).symm
          dsimp only [ring']
          exact setIndTable_lookup_ne w.ring.indTables _ _ indDescs hne_slot
        · intro hspol e he
          obtain ⟨_, _, hcross⟩ := hself_disj hspol
          obtain ⟨_, hall_act⟩ := packedDrvCrossActiveNoAlias_unpack (vc := vc) hcross
          apply hall_act
          apply (wit.active_mem e.req).mpr
          apply List.mem_append_right
          exact List.mem_map.mpr ⟨e, he, rfl⟩
        · rw [hspan_eq]
          dsimp only [newEntry]
          refine ⟨hsc_pos, hpairs_slots, ?_, ?_, hspec, hvc_bid, hvc_next,
            hreq_rd, hreq_wr, hreq_cap, hreq_ireg, hlim, hring_disj, ?_, trivial⟩
          · intro p hp
            dsimp only [ring']
            exact writeIndexedEntries_getElem?_of_nodup w.ring.descRing pairs hpairs_nodup hpairs_bnd p hp
          · dsimp only [ring']
            exact setIndTable_lookup_self w.ring.indTables _ indDescs
          · intro hspol
            obtain ⟨hs1, hs2, hcross⟩ := hself_disj hspol
            obtain ⟨hind_rd, hall_act⟩ := packedDrvCrossActiveNoAlias_unpack (vc := vc) hcross
            refine ⟨hs1, hs2, hind_rd, ?_, fun _ h => False.elim (List.not_mem_nil h)⟩
            intro p hp
            apply hall_act
            apply (wit.active_mem p.1).mpr
            apply List.mem_append_left
            apply List.mem_append_right
            exact List.mem_map.mpr ⟨p, hp, rfl⟩
    }⟩
  }

private theorem packedPublishDirect_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {bufferId : Nat} {readable writable : List GuestRange}
    {ring' : PackedSharedRing} {drv' : PackedDriverState} {req : PackedDrvActiveReq}
    (hinv : PackedCoupledInv pol ram w)
    (h : packedDrvPublishDirect pol ram w.ring w.drv bufferId readable writable =
      some (ring', drv', req)) :
    PackedCoupledInv pol ram
      { w with ring := ring', drv := drv', publishedSlots := w.publishedSlots + req.slotCount } := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  unfold packedDrvPublishDirect at h
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  let slotCount := segs.length
  have hslen : slotCount = readable.length + writable.length := by simp [slotCount, segs]
  dsimp only at h
  by_cases hg1 : (w.drv.cfg.size == 0 || decide (w.drv.cfg.size > MAX_QUEUE_SIZE) ||
      decide (w.drv.availCursor.index ≥ w.drv.cfg.size) || decide (bufferId ≥ U16_MOD)) = true
  · rw [ite_eq_left hg1] at h; cases h
  · rw [ite_eq_right hg1] at h
    by_cases hg2 : (!packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing slotCount) = true
    · rw [ite_eq_left hg2] at h; cases h
    · rw [ite_eq_right hg2] at h
      by_cases hg3 : (decide (w.drv.activeReqs.length ≥ w.drv.cfg.size) ||
          w.drv.activeReqs.any (fun r => r.bufferId == bufferId)) = true
      · rw [ite_eq_left hg3] at h; cases h
      · rw [ite_eq_right hg3] at h
        by_cases hg4 : (!packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs slotCount
            readable writable none) = true
        · rw [ite_eq_left hg4] at h; cases h
        · rw [ite_eq_right hg4] at h
          injection h with hp1
          injection hp1 with hring' hp2
          injection hp2 with hdrv' hreq'
          have hsp_ok : w.drv.usedSlotsInRing + slotCount ≤ w.dev.cfg.size ∧ 0 < slotCount := by
            have hok : packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing slotCount = true := by
              revert hg2
              cases packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing slotCount <;> simp
            unfold packedDrvSpaceBeforePublishOk at hok
            rw [hinv.cfg_eq] at hok
            simpa [Bool.and_eq_true, decide_eq_true_eq] using hok
          have hbid_u16 : bufferId < U16_MOD := by revert hg1; simp
          have hbid_fresh : bufferId ∉ w.drv.activeReqs.map (fun r => r.bufferId) := by
            simp only [List.mem_map]
            rintro ⟨r, hr, rfl⟩
            apply hg3
            apply Bool.or_eq_true_iff.mpr; right
            exact List.any_eq_true.mpr ⟨r, hr, beq_self_eq_true _⟩
          have hbuf : packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
              (readable.length + writable.length) readable writable none = true := by
            rw [← hslen]
            revert hg4
            cases packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs slotCount readable writable none <;> simp
          obtain ⟨hram_r, hram_w, hbounds_r, hbounds_w, hcap_u32, hlim, hring_pol, hself_pol⟩ :=
            packedDrvBufferPolicyOk_unpack hbuf
          let pairs := packedDrvBuildDirectListAux w.dev.cfg.size bufferId
            (packedPos w.dev.cfg.size w.publishedSlots) segs
          have hpairs_slots : pairs.map Prod.fst =
              packedChainSlots w.dev.cfg.size (w.publishedSlots % w.dev.cfg.size) slotCount :=
            packedDrvBuildDirectListAux_slots hsz w.publishedSlots segs
          have hpairs_nd : (pairs.map Prod.fst).Nodup := by
            rw [hpairs_slots]
            exact packedChainSlots_nodup hsz (by omega)
          have hacc := packedDrvDirectChain_accepted pol w.dev.cfg ram bufferId w.publishedSlots
            readable writable hsz hbid_u16 (by rw [← hslen]; exact hsp_ok.2) (by rw [← hslen]; omega)
            hbounds_r hbounds_w hram_r hram_w
          dsimp only at hacc
          let vc : ValidatedPackedChain := {
            wireId              := BitVec.ofNat 16 bufferId
            readable            := readable.filter (fun r => r.len > 0)
            writable            := writable.filter (fun w => w.len > 0)
            totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
            nextAvail           := packedPos w.dev.cfg.size (w.publishedSlots + (readable.length + writable.length))
            stepsVisited        := readable.length + writable.length
            indirectTableRange := none
          }
          have hsc_req : slotCount = req.slotCount := by rw [← hreq']
          have hring_eq : ring' = {
              w.ring with
              descRing := writeIndexedEntries w.ring.descRing pairs
              indTables := setIndTable w.ring.indTables (w.publishedSlots % w.dev.cfg.size) [] } := by
            rw [← hring']
            dsimp only [pairs]
            rw [hinv.cfg_eq, hinv.drv_avail_eq]
            rw [packedDrvWriteTailThenHead_eq_writeIndexedEntries _ _ hpairs_nd, packedPos_index hsz]
          have hdrv_eq : drv' = {
              w.drv with
              availCursor := packedPos w.dev.cfg.size (w.publishedSlots + req.slotCount)
              publishedSlotsSinceNotify := w.drv.publishedSlotsSinceNotify + req.slotCount
              usedSlotsInRing := w.drv.usedSlotsInRing + req.slotCount
              activeReqs := w.drv.activeReqs ++ [req] } := by
            rw [← hdrv', ← hreq']
            dsimp only
            rw [hinv.cfg_eq, hinv.drv_avail_eq, packedPos_advance]
          rw [hring_eq, hdrv_eq]
          exact packedPublishCore_preserves_inv hinv (pairs := pairs) (indDescs := [])
            (req := req) (vc := vc)
            (by rw [← hsc_req]; exact hsp_ok.2)
            (by rw [← hsc_req]; exact hsp_ok.1)
            (by rw [← hreq']; exact hbid_u16)
            (by rw [← hreq']; exact hbid_fresh)
            (by rw [← hsc_req]; exact hpairs_slots)
            (by
              intro p hp
              rw [← hsc_req]
              exact packedDrvBuildDirectListAux_entry_props hsz w.publishedSlots segs p hp)
            hacc
            (by rw [← hreq']; dsimp only [vc, ValidatedPackedChain.bufferId]; simp [BitVec.toNat_ofNat]; unfold U16_MOD at hbid_u16; omega)
            (by dsimp only [vc]; rw [← hslen, hsc_req])
            (by rw [← hreq'])
            (by rw [← hreq'])
            (by rw [← hreq'])
            (by rw [← hreq'])
            (by rw [← hreq']; exact hcap_u32)
            hlim
            (fun hrb => by
              obtain ⟨hd1, hd2, hd3, hd4⟩ := hring_pol hrb
              rw [hinv.cfg_eq] at hd1 hd2 hd3 hd4
              refine ⟨?_, hd4⟩
              unfold packedChainRingDisjoint
              dsimp only [vc]
              simp [hd1, hd2, hd3])
            (fun hsb => hself_pol hsb)

private theorem packedPublishIndirect_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {bufferId : Nat} {indTableAddr : Addr} {readable writable : List GuestRange}
    {ring' : PackedSharedRing} {drv' : PackedDriverState} {req : PackedDrvActiveReq}
    (hinv : PackedCoupledInv pol ram w)
    (h : packedDrvPublishIndirect pol ram w.ring w.drv bufferId indTableAddr readable writable =
      some (ring', drv', req)) :
    PackedCoupledInv pol ram
      { w with ring := ring', drv := drv', publishedSlots := w.publishedSlots + req.slotCount } := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  unfold packedDrvPublishIndirect at h
  let indEntries := packedDrvBuildIndirectEntries readable writable
  let entryCount := indEntries.length
  let indReg : GuestRange := ⟨indTableAddr, 16 * entryCount⟩
  have hind_len : entryCount = readable.length + writable.length := by
    dsimp only [entryCount, indEntries, packedDrvBuildIndirectEntries]; simp
  dsimp +instances only [packedDescStride_eq] at h
  by_cases hg1 : (!w.drv.cfg.features.indirectDesc || w.drv.cfg.size == 0 ||
      decide (w.drv.cfg.size > MAX_QUEUE_SIZE) || decide (w.drv.availCursor.index ≥ w.drv.cfg.size)) = true
  · rw [ite_eq_left hg1] at h; cases h
  · rw [ite_eq_right hg1] at h
    by_cases hg2 : (decide (bufferId ≥ U16_MOD) || entryCount == 0 ||
        decide (entryCount > w.drv.cfg.size)) = true
    · rw [ite_eq_left hg2] at h; cases h
    · rw [ite_eq_right hg2] at h
      by_cases hg3 : (!packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing 1) = true
      · rw [ite_eq_left hg3] at h; cases h
      · rw [ite_eq_right hg3] at h
        by_cases hg4 : (decide (w.drv.activeReqs.length ≥ w.drv.cfg.size) ||
            w.drv.activeReqs.any (fun r => r.bufferId == bufferId)) = true
        · rw [ite_eq_left hg4] at h; cases h
        · rw [ite_eq_right hg4] at h
          by_cases hg5 : (!ram.validRange indReg ||
              !packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs entryCount
                readable writable (some indReg)) = true
          · rw [ite_eq_left hg5] at h; cases h
          · rw [ite_eq_right hg5] at h
            injection h with hp1
            injection hp1 with hring' hp2
            injection hp2 with hdrv' hreq'
            have hfeat : w.dev.cfg.features.indirectDesc = true := by
              rw [← hinv.cfg_eq]
              cases hf : w.drv.cfg.features.indirectDesc
              · exfalso; apply hg1; simp [hf]
              · rfl
            have hbid_u16 : bufferId < U16_MOD := by
              revert hg2; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
            have hcnt_pos : readable.length + writable.length > 0 := by
              rw [← hind_len]
              revert hg2; simp only [Bool.or_eq_true, beq_iff_eq]; omega
            have hcnt_le : readable.length + writable.length ≤ w.dev.cfg.size := by
              rw [← hind_len, ← hinv.cfg_eq]
              revert hg2; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
            have hsp_ok : w.drv.usedSlotsInRing + 1 ≤ w.dev.cfg.size := by
              have hok : packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing 1 = true := by
                revert hg3
                cases packedDrvSpaceBeforePublishOk w.drv.cfg.size w.drv.usedSlotsInRing 1 <;> simp
              unfold packedDrvSpaceBeforePublishOk at hok
              rw [hinv.cfg_eq] at hok
              exact (Bool.and_eq_true_iff.mp hok |>.1 |> decide_eq_true_eq.mp)
            have hbid_fresh : bufferId ∉ w.drv.activeReqs.map (fun r => r.bufferId) := by
              simp only [List.mem_map]
              rintro ⟨r, hr, rfl⟩
              apply hg4
              apply Bool.or_eq_true_iff.mpr; right
              exact List.any_eq_true.mpr ⟨r, hr, beq_self_eq_true _⟩
            have hind_ram : ram.validRange ⟨indTableAddr, 16 * (readable.length + writable.length)⟩ = true := by
              rw [← hind_len]
              cases hvr : ram.validRange indReg
              · exfalso; apply hg5; rw [Bool.or_eq_true]; left; rw [hvr]; rfl
              · rfl
            have hbuf : packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs
                (readable.length + writable.length) readable writable
                (some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩) = true := by
              rw [← hind_len]
              cases hb : packedDrvBufferPolicyOk pol ram w.drv.cfg w.drv.activeReqs entryCount
                  readable writable (some indReg)
              · exfalso; apply hg5; rw [Bool.or_eq_true]; right; rw [hb]; rfl
              · rfl
            obtain ⟨hram_r, hram_w, hbounds_r, hbounds_w, hcap_u32, hlim, hring_pol, hself_pol⟩ :=
              packedDrvBufferPolicyOk_unpack hbuf
            have hind_addr : indTableAddr < U64_MOD := by
              have hwf_ind := covers_wf_of_pos ((RamLayout.validRange_iff _ _).mp hind_ram) (by dsimp; omega)
              exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos (by decide) hcnt_pos)) hwf_ind
            have hsz_le := (packedWF_size_bounds hinv.wf).2
            have hacc := packedDrvIndirectChain_accepted pol w.dev.cfg ram bufferId w.publishedSlots
              indTableAddr readable writable hfeat hsz hsz_le hbid_u16 hind_addr
              hcnt_pos hcnt_le hind_ram hbounds_r hbounds_w hram_r hram_w
            dsimp only at hacc
            let ptrDesc : PackedDesc := {
              addr  := BitVec.ofNat 64 indTableAddr
              len   := BitVec.ofNat 32 (16 * indEntries.length)
              id    := BitVec.ofNat 16 bufferId
              flags := packedEncodeAvailFlags (VIRTQ_DESC_F_INDIRECT)
                         (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter
            }
            let vc : ValidatedPackedChain := {
              wireId              := BitVec.ofNat 16 bufferId
              readable            := readable.filter (fun r => r.len > 0)
              writable            := writable.filter (fun w => w.len > 0)
              totalBytes          := (readable.map GuestRange.len).sum + (writable.map GuestRange.len).sum
              nextAvail           := packedPos w.dev.cfg.size (w.publishedSlots + 1)
              stepsVisited        := readable.length + writable.length
              indirectTableRange := some ⟨indTableAddr, 16 * (readable.length + writable.length)⟩
            }
            have hsc_req : 1 = req.slotCount := by rw [← hreq']
            have hidx_eq : w.drv.availCursor.index = w.publishedSlots % w.dev.cfg.size := by
              rw [hinv.drv_avail_eq, packedPos_index hsz]
            have hring_eq : ring' = {
                w.ring with
                descRing := writeIndexedEntries w.ring.descRing [((packedPos w.dev.cfg.size w.publishedSlots).index, ptrDesc)]
                indTables := setIndTable w.ring.indTables (w.publishedSlots % w.dev.cfg.size) (indexedDescs indEntries) } := by
              rw [← hring']
              dsimp only [ptrDesc]
              rw [hinv.drv_avail_eq, packedPos_index hsz]
              rfl
            have hdrv_eq : drv' = {
                w.drv with
                availCursor := packedPos w.dev.cfg.size (w.publishedSlots + req.slotCount)
                publishedSlotsSinceNotify := w.drv.publishedSlotsSinceNotify + req.slotCount
                usedSlotsInRing := w.drv.usedSlotsInRing + req.slotCount
                activeReqs := w.drv.activeReqs ++ [req] } := by
              rw [← hdrv', ← hreq']
              dsimp only
              rw [hinv.cfg_eq, hinv.drv_avail_eq, packedPos_stepOne]
            rw [hring_eq, hdrv_eq]
            have hptr_bits := packedEncodeAvailFlags_bits (BitVec.ofNat 64 indTableAddr)
              (BitVec.ofNat 32 (16 * indEntries.length)) (BitVec.ofNat 16 bufferId)
              (VIRTQ_DESC_F_INDIRECT) (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter
            exact packedPublishCore_preserves_inv hinv
              (pairs := [((packedPos w.dev.cfg.size w.publishedSlots).index, ptrDesc)])
              (indDescs := indexedDescs indEntries)
              (req := req) (vc := vc)
              (by rw [← hsc_req]; decide)
              (by rw [← hsc_req]; exact hsp_ok)
              (by rw [← hreq']; exact hbid_u16)
              (by rw [← hreq']; exact hbid_fresh)
              (by
                rw [← hsc_req, packedPos_index hsz]
                unfold packedChainSlots
                have hne : (w.dev.cfg.size == 0) = false := by simp; omega
                simp [hne, List.range_succ])
              (by
                intro p hp
                simp only [List.mem_singleton] at hp; subst hp
                rw [← hsc_req]
                refine ⟨0, by decide, ?_, hptr_bits.1, hptr_bits.2⟩
                simp [packedPos_index hsz])
              hacc
              (by rw [← hreq']; dsimp only [vc, ValidatedPackedChain.bufferId]; simp [BitVec.toNat_ofNat]; unfold U16_MOD at hbid_u16; omega)
              (by rw [← hsc_req])
              (by rw [← hreq'])
              (by rw [← hreq'])
              (by rw [← hreq'])
              (by rw [← hreq']; dsimp only [vc, indReg]; dsimp only [entryCount, indEntries] at hind_len; rw [hind_len])
              (by rw [← hreq']; exact hcap_u32)
              hlim
              (fun hrb => by
                obtain ⟨hd1, hd2, hd3, hd4⟩ := hring_pol hrb
                rw [hinv.cfg_eq] at hd1 hd2 hd3 hd4
                refine ⟨?_, hd4⟩
                unfold packedChainRingDisjoint
                dsimp only [vc]
                simp [hd1, hd2, hd3])
              (fun hsb => hself_pol hsb)

private theorem packedComplete_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {wit : PackedCoupledWitness pol ram w}
    {pair : PackedDrvActiveReq × PackedInFlightReq} {bytesWritten : Nat}
    (hinv : PackedCoupledInv pol ram w)
    (hp_mem : pair ∈ wit.inFlightPairs)
    (hinOrd : w.dev.cfg.features.inOrder = true → wit.inFlightPairs.head? = some pair)
    (hbw_cap : bytesWritten ≤ pair.2.writableCap)
    (hbw_u32 : bytesWritten < U32_MOD) :
    ∃ ring' dev',
      stepPackedDevice pol ram w.ring w.dev (.completeUsed pair.2.bufferId bytesWritten) =
        (ring', dev', .completed pair.2.bufferId bytesWritten (packedPos w.dev.cfg.size w.completedSlots)) ∧
      PackedCoupledInv pol ram
        { w with ring := ring', dev := dev', completedSlots := w.completedSlots + pair.2.slotCount } := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hinF1_nodup : (wit.inFlightPairs.map (fun p => p.1.bufferId)).Nodup := by
    have hall := wit.all_nodup
    simp only [List.map_append, List.map_map] at hall
    exact (List.nodup_append.mp (List.nodup_append.mp hall).1).2.1
  have hinF_nodup : (w.dev.inFlight.map (fun r => r.bufferId)).Nodup := by
    rw [wit.inflight_eq, List.map_map]
    have hsub : wit.inFlightPairs.map (Function.comp (fun r => r.bufferId) Prod.snd) =
        wit.inFlightPairs.map (fun p => p.1.bufferId) := by
      apply List.map_congr_left
      intro p hp
      simp [Function.comp, (wit.inflight_match p hp).1]
    rw [hsub]
    exact hinF1_nodup
  have hp2_mem : pair.2 ∈ w.dev.inFlight := by
    rw [wit.inflight_eq]
    exact List.mem_map.mpr ⟨pair, hp_mem, rfl⟩
  have hfind_eq : w.dev.inFlight.find? (fun r => r.bufferId == pair.2.bufferId) = some pair.2 :=
    find?_key_eq_some_of_mem (fun r => r.bufferId) hinF_nodup hp2_mem
  have hinOrd_chk : (w.dev.cfg.features.inOrder &&
      (w.dev.inFlight.head?.map PackedInFlightReq.bufferId != some pair.2.bufferId)) = false := by
    cases hio : w.dev.cfg.features.inOrder
    · simp
    · have hh := hinOrd hio
      rw [wit.inflight_eq]
      cases hps : wit.inFlightPairs with
      | nil => rw [hps] at hh; cases hh
      | cons first rest =>
        rw [hps] at hh
        injection hh with hfeq
        subst hfeq
        simp
  have hp_match := wit.inflight_match pair hp_mem
  have hp1_act : pair.1 ∈ w.drv.activeReqs := by
    apply (wit.active_mem pair.1).mpr
    apply List.mem_append_left
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨pair, hp_mem, rfl⟩
  have ⟨hsc_pos1, _, _⟩ := wit.reqs_valid pair.1 hp1_act
  have hsc_pos : 0 < pair.2.slotCount := by rw [← hp_match.2.1]; exact hsc_pos1
  have hsc_le_inF : pair.2.slotCount ≤ w.poppedSlots - w.completedSlots := by
    rw [← hp_match.2.1, ← wit.inflight_span]
    unfold packedInFlightSpan
    have hmem_sum : ∀ {xs : List (PackedDrvActiveReq × PackedInFlightReq)}, pair ∈ xs →
        pair.1.slotCount ≤ (xs.map (fun p => p.1.slotCount)).sum := by
      intro xs hmx
      induction xs with
      | nil => cases hmx
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hmx with rfl | htl
        · omega
        · have := ih htl; omega
    exact hmem_sum hp_mem
  let usedAt := packedPos w.dev.cfg.size w.completedSlots
  let nextUsed := packedPos w.dev.cfg.size (w.completedSlots + pair.2.slotCount)
  let releasedSlots := packedChainSlots w.dev.cfg.size (w.completedSlots % w.dev.cfg.size) pair.2.slotCount
  let dev' : PackedDevState := {
    w.dev with
    usedCursor          := nextUsed
    completedSinceCheck := w.dev.completedSinceCheck + pair.2.slotCount
    inFlight            := w.dev.inFlight.erase pair.2
    deviceOwnedSlots    := w.dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
  }
  let writeFlag := if bytesWritten > 0 then VIRTQ_DESC_F_WRITE else 0#16
  let usedDesc : PackedDesc := {
    addr  := 0#64
    len   := BitVec.ofNat 32 bytesWritten
    id    := BitVec.ofNat 16 pair.2.bufferId
    flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
  }
  let ring' : PackedSharedRing := {
    w.ring with
    descRing := w.ring.descRing.set (w.completedSlots % w.dev.cfg.size) usedDesc
  }
  have hstep_eq : stepPackedQueue pol ram w.dev (.completeUsed pair.2.bufferId bytesWritten) =
      (dev', .completed pair.2.bufferId bytesWritten usedAt) := by
    unfold stepPackedQueue
    have hnr : (PackedQueueAction.completeUsed pair.2.bufferId bytesWritten != .resetQueue &&
        w.dev.needsReset) = false := by simp [hinv.no_fault.1]
    rw [ite_eq_right (by simp [hnr])]
    dsimp only
    rw [hfind_eq]
    dsimp only
    rw [ite_eq_right (by simp [hinOrd_chk])]
    rw [ite_eq_right (by omega)]
    rw [ite_eq_right (by omega)]
    dsimp only [dev', usedAt, nextUsed, releasedSlots]
    rw [hinv.dev_used_eq, packedPos_advance, packedPos_index hsz w.completedSlots]
  have hdev_eq : stepPackedDevice pol ram w.ring w.dev (.completeUsed pair.2.bufferId bytesWritten) =
      (ring', dev', .completed pair.2.bufferId bytesWritten usedAt) := by
    dsimp only [stepPackedDevice]
    rw [hstep_eq]
    dsimp only [ring', usedDesc, writeFlag, usedAt]
    rw [packedPos_index hsz w.completedSlots]
  refine ⟨ring', dev', hdev_eq, ?_⟩
  let newComp : PackedCompletedEntry := {
    req := pair.1
    writtenBytes := bytesWritten
  }
  have hus_bits := packedEncodeUsedFlags_bits_and_write pair.2.bufferId bytesWritten usedAt.wrapCounter
    (by rw [← hp_match.1]; exact (wit.reqs_valid pair.1 hp1_act).2.1) hbw_u32
  refine {
    cfg_eq := hinv.cfg_eq
    wf := hinv.wf
    ring_len := by dsimp only [ring', dev']; simp [hinv.ring_len]
    no_fault := hinv.no_fault
    drv_event_ok := hinv.drv_event_ok
    dev_event_ok := hinv.dev_event_ok
    c_le_u := by dsimp only; have := hinv.c_le_u; omega
    u_le_a := by dsimp only; omega
    a_le_p := hinv.a_le_p
    p_le_cap := hinv.p_le_cap
    drv_avail_eq := hinv.drv_avail_eq
    dev_avail_eq := hinv.dev_avail_eq
    dev_used_eq := rfl
    drv_used_eq := hinv.drv_used_eq
    drv_slots_eq := hinv.drv_slots_eq
    owned_slots_iff := by
      intro s
      dsimp only [dev']
      simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not]
      constructor
      · rintro ⟨hmem_old, hs_not_rel⟩
        obtain ⟨j, hj, rfl⟩ := (hinv.owned_slots_iff s).mp hmem_old
        by_cases hj_lt : j < pair.2.slotCount
        · exfalso
          apply hs_not_rel
          dsimp only [releasedSlots]
          rw [mem_packedChainSlots_iff hsz]
          exact ⟨j, hj_lt, (Nat.mod_add_mod w.completedSlots w.dev.cfg.size j).symm⟩
        · refine ⟨j - pair.2.slotCount, by omega, ?_⟩
          have : w.completedSlots + pair.2.slotCount + (j - pair.2.slotCount) = w.completedSlots + j := by omega
          rw [this]
      · rintro ⟨k, hk, rfl⟩
        refine ⟨(hinv.owned_slots_iff _).mpr ⟨pair.2.slotCount + k, by omega, ?_⟩, ?_⟩
        · have : w.completedSlots + pair.2.slotCount + k = w.completedSlots + (pair.2.slotCount + k) := by omega
          rw [this]
        · dsimp only [releasedSlots]
          rw [mem_packedChainSlots_iff hsz]
          rintro ⟨i, hi, hmod⟩
          rw [Nat.mod_add_mod] at hmod
          exact mod_ne_of_lt_sub (a := w.completedSlots + i)
            (b := w.completedSlots + pair.2.slotCount + k)
            (by omega)
            (by have := hinv.c_le_u; have := hinv.a_le_p; have := hinv.p_le_cap; omega)
            hmod.symm
    untouched_avail := by
      intro s hs_lo hs_hi
      dsimp only [ring', dev'] at *
      have hu_lt_p : w.completedSlots < w.publishedSlots := by
        have := hinv.a_le_p; omega
      have hne : w.completedSlots % w.dev.cfg.size ≠ s := by
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [List.getElem?_set_ne hne]
      exact hinv.untouched_avail s hs_lo hs_hi
    window_avail := by
      intro q hq_lo _ hq_hi
      dsimp only [ring', dev'] at *
      by_cases hqu : q = w.completedSlots
      · subst hqu
        have hlt_len : w.completedSlots % w.dev.cfg.size < w.ring.descRing.length := by
          rw [hinv.ring_len]; exact Nat.mod_lt _ hsz
        rw [List.getElem?_set_self hlt_len]
        dsimp only [Option.map]
        exact congrArg some hus_bits.1
      · have hne_mod : w.completedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size := by
          intro hmod
          by_cases hlt : w.completedSlots < q
          · exact mod_ne_of_lt_sub hlt
              (by have := hinv.c_le_u; have := hinv.p_le_cap; omega) hmod
          · have hgt : q < w.completedSlots := by omega
            exact mod_ne_of_lt_sub hgt
              (by have := hinv.a_le_p; omega) hmod.symm
        rw [List.getElem?_set_ne hne_mod]
        exact hinv.window_avail q hq_lo (by omega) hq_hi
    uncompleted_used := by
      intro q hq_lo hq_hi
      dsimp only [ring', dev'] at *
      have hne_mod : w.completedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size :=
        mod_ne_of_lt_sub (by omega)
          (by have := hinv.c_le_u; have := hinv.p_le_cap; omega)
      rw [List.getElem?_set_ne hne_mod]
      exact hinv.uncompleted_used q (by omega) hq_hi
    witness := ⟨{
      completedEntries := wit.completedEntries ++ [newComp]
      inFlightPairs := wit.inFlightPairs.erase pair
      unpopped := wit.unpopped
      comp_span := by
        have hsp := wit.comp_span
        unfold packedCompletedSpan at hsp ⊢
        dsimp only [newComp]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
        rw [hp_match.2.1]
        have := hsc_pos; have := hinv.c_le_u; omega
      inflight_eq := by
        dsimp only [dev']
        rw [wit.inflight_eq]
        exact (map_snd_erase_of_nodup_pair
          (fun r => r.bufferId) (fun r => r.bufferId)
          (fun p hp => (wit.inflight_match p hp).1)
          hinF1_nodup hp_mem).symm
      inflight_span := by
        dsimp only
        have her_sum : packedInFlightSpan (wit.inFlightPairs.erase pair) + pair.1.slotCount =
            packedInFlightSpan wit.inFlightPairs :=
          sum_erase_of_nodup_key (fun p => p.1.bufferId) (fun p => p.1.slotCount) hinF1_nodup hp_mem
        rw [wit.inflight_span] at her_sum
        rw [← hp_match.2.1] at hsc_le_inF ⊢
        omega
      unpopped_span := wit.unpopped_span
      inflight_match := by
        intro p hp
        have hp' := (mem_erase_iff_of_nodup_key (fun q => q.1.bufferId) hinF1_nodup pair p).mp hp
        exact wit.inflight_match p hp'.1
      all_nodup := by
        have hall := wit.all_nodup
        simp only [List.map_append, List.map_singleton] at hall ⊢
        have hc_nd := (List.nodup_append.mp (List.nodup_append.mp hall).1).1
        have hu_nd := (List.nodup_append.mp hall).2.1
        have hci_disj := (List.nodup_append.mp (List.nodup_append.mp hall).1).2.2
        have hciu_disj := (List.nodup_append.mp hall).2.2
        have hp1_in_i : pair.1.bufferId ∈ (wit.inFlightPairs.map Prod.fst).map (fun r => r.bufferId) :=
          List.mem_map.mpr ⟨pair.1, List.mem_map.mpr ⟨pair, hp_mem, rfl⟩, rfl⟩
        have her_nd : (((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.bufferId)).Nodup := by
          rw [List.map_map]
          exact nodup_key_erase (fun q => q.1.bufferId) hinF1_nodup pair
        have her_sub : ∀ x ∈ ((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.bufferId),
            x ∈ (wit.inFlightPairs.map Prod.fst).map (fun r => r.bufferId) ∧ x ≠ pair.1.bufferId := by
          intro x hx
          simp only [List.mem_map] at hx
          rcases hx with ⟨r, ⟨q, hq_er, rfl⟩, rfl⟩
          have ⟨hq_in, hq_ne⟩ := (mem_erase_iff_of_nodup_key (fun z => z.1.bufferId) hinF1_nodup pair q).mp hq_er
          refine ⟨List.mem_map.mpr ⟨q.1, List.mem_map.mpr ⟨q, hq_in, rfl⟩, rfl⟩, ?_⟩
          intro hkeq
          exact hq_ne (eq_of_mem_nodup_key (fun z => z.1.bufferId) hinF1_nodup hq_in hp_mem hkeq)
        have h1 : ((wit.completedEntries.map (·.req)).map (fun r => r.bufferId) ++ [pair.1.bufferId]).Nodup := by
          rw [List.nodup_append]
          refine ⟨hc_nd, by simp [List.Nodup], ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy
          subst hy; subst hxy
          exact hci_disj _ hx _ hp1_in_i rfl
        have h2 : (((wit.completedEntries.map (·.req)).map (fun r => r.bufferId) ++ [pair.1.bufferId]) ++
            ((wit.inFlightPairs.erase pair).map Prod.fst).map (fun r => r.bufferId)).Nodup := by
          rw [List.nodup_append]
          refine ⟨h1, her_nd, ?_⟩
          intro x hx y hy hxy
          subst hxy
          have ⟨hy_in, hy_ne⟩ := her_sub x hy
          rcases List.mem_append.mp hx with hx_c | hx_p
          · exact hci_disj x hx_c x hy_in rfl
          · simp only [List.mem_singleton] at hx_p
            exact hy_ne hx_p
        rw [List.nodup_append]
        refine ⟨h2, hu_nd, ?_⟩
        intro x hx y hy hxy
        subst hxy
        rcases List.mem_append.mp hx with hx_cp | hx_er
        · rcases List.mem_append.mp hx_cp with hx_c | hx_p
          · exact hciu_disj x (List.mem_append_left _ hx_c) x hy rfl
          · simp only [List.mem_singleton] at hx_p
            subst hx_p
            exact hciu_disj _ (List.mem_append_right _ hp1_in_i) _ hy rfl
        · have ⟨hx_in, _⟩ := her_sub x hx_er
          exact hciu_disj x (List.mem_append_right _ hx_in) x hy rfl
      active_nodup := wit.active_nodup
      active_len := by
        rw [wit.active_len]
        simp only [List.length_append, List.length_map, List.length_singleton,
          List.length_erase_of_mem hp_mem]
        have hpos : wit.inFlightPairs.length ≥ 1 := by
          cases hps : wit.inFlightPairs with
          | nil => rw [hps] at hp_mem; cases hp_mem
          | cons _ _ => simp
        omega
      active_mem := by
        intro r
        rw [wit.active_mem r]
        simp only [List.mem_append, List.map_append, List.map_singleton, List.mem_singleton]
        constructor
        · rintro ((hr_c | hr_i) | hr_u)
          · exact Or.inl (Or.inl (Or.inl hr_c))
          · by_cases hrp : r = pair.1
            · subst hrp; exact Or.inl (Or.inl (Or.inr rfl))
            · refine Or.inl (Or.inr ?_)
              simp only [List.mem_map] at hr_i ⊢
              rcases hr_i with ⟨q, hq_in, rfl⟩
              refine ⟨q, ?_, rfl⟩
              exact (mem_erase_iff_of_nodup_key (fun z => z.1.bufferId) hinF1_nodup pair q).mpr
                ⟨hq_in, fun hqe => hrp (congrArg Prod.fst hqe)⟩
          · exact Or.inr hr_u
        · rintro (((hr_c | rfl) | hr_er) | hr_u)
          · exact Or.inl (Or.inl hr_c)
          · exact Or.inl (Or.inr (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩))
          · simp only [List.mem_map] at hr_er
            rcases hr_er with ⟨q, hq_er, rfl⟩
            have ⟨hq_in, _⟩ := (mem_erase_iff_of_nodup_key (fun z => z.1.bufferId) hinF1_nodup pair q).mp hq_er
            exact Or.inl (Or.inr (List.mem_map.mpr ⟨q, hq_in, rfl⟩))
          · exact Or.inr hr_u
      reqs_valid := wit.reqs_valid
      completed_ok := by
        dsimp only [ring', dev', usedDesc, writeFlag, usedAt, newComp]
        have hcu_eq : w.consumedSlots + packedCompletedSpan wit.completedEntries = w.completedSlots := by
          rw [wit.comp_span]; have := hinv.c_le_u; omega
        have hwin : packedCompletedSpan wit.completedEntries + pair.1.slotCount ≤ w.dev.cfg.size := by
          rw [wit.comp_span, hp_match.2.1]
          have := hinv.c_le_u; have := hinv.a_le_p; have := hinv.p_le_cap; omega
        have hsnoc := PackedCompletedListOk_snoc (cNew := newComp) hsz hinv.ring_len wit.completed_ok
          hsc_pos1 (by dsimp only [newComp]; rw [hp_match.2.2.2.2]; exact hbw_cap) hwin
        dsimp only [newComp] at hsnoc
        rw [hcu_eq, hp_match.1] at hsnoc
        exact hsnoc
      unpopped_ok := by
        dsimp only [ring', dev']
        apply PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok
        · intro q hq
          exact ((mem_erase_iff_of_nodup_key (fun z => z.1.bufferId) hinF1_nodup pair q).mp hq).1
        · intro q hq_lo hq_hi
          rw [wit.unpopped_span] at hq_hi
          have hqp : q < w.publishedSlots := by have := hinv.a_le_p; omega
          have hne_mod : w.completedSlots % w.dev.cfg.size ≠ q % w.dev.cfg.size :=
            mod_ne_of_lt_sub (by omega)
              (by have := hinv.c_le_u; have := hinv.p_le_cap; omega)
          exact List.getElem?_set_ne hne_mod
        · intro _ _ _; rfl
    }⟩
  }

private theorem packedPopAvail_preserves_inv
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (hinv : PackedCoupledInv pol ram w) :
    let (w', out) := stepPackedCoupled pol ram w .devPopAvail
    PackedCoupledInv pol ram w' ∧
    (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
    out ≠ .devStep .haltedNeedsReset ∧
    (∀ nOff nWrap r, out ≠ .drvKickChecked true nOff nWrap (some (.faultTriggered r))) ∧
    (∀ nOff nWrap, out ≠ .drvKickChecked true nOff nWrap (some .haltedNeedsReset)) := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  dsimp only [stepPackedCoupled, stepPackedDevice]
  rcases hinv.witness with ⟨wit⟩
  by_cases hap : w.poppedSlots = w.publishedSlots
  · obtain ⟨d, hd_get, hd_ab⟩ := hinv.availBit_at_published
    have hspec_none : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
        (oracleOfPackedList (indexedDescs w.ring.descRing))
        (oracleOfPackedList (lookupIndTable w.ring.indTables w.dev.availCursor.index))
        w.dev.availCursor = .ok none := by
      unfold packedChainSpecWithIndirect
      have hsz0 : (w.dev.cfg.size == 0) = false := by simp; omega
      have hav_lt : ¬ (w.dev.availCursor.index ≥ w.dev.cfg.size) := by
        rw [hinv.dev_avail_eq, packedPos_index hsz]; exact Nat.not_le_of_gt (Nat.mod_lt _ hsz)
      rw [ite_eq_right (by simp [hsz0]), ite_eq_right hav_lt]
      rw [oracleOfPackedList_indexedDescs, hinv.dev_avail_eq, hap, packedPos_index hsz, hd_get]
      dsimp only
      have hnot_av : (!d.isAvailable (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter) = true := by
        unfold PackedDesc.isAvailable
        rw [hd_ab]
        cases (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter <;> simp
      rw [ite_eq_left hnot_av]
    have hstep0 : stepPackedQueue pol ram w.dev
        (.popAvail (indexedDescs w.ring.descRing)
          (lookupIndTable w.ring.indTables w.dev.availCursor.index)) =
        (w.dev, .noAvail) := by
      unfold stepPackedQueue
      have hnr : (PackedQueueAction.popAvail (indexedDescs w.ring.descRing)
          (lookupIndTable w.ring.indTables w.dev.availCursor.index) != .resetQueue &&
          w.dev.needsReset) = false := by simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]
      dsimp only
      rw [hspec_none]
    rw [hstep0]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa using hinv
    · intro _ hc; cases hc
    · intro hc; cases hc
    · intro _ _ _ hc; cases hc
    · intro _ _ hc; cases hc
  · have ha_lt_p : w.poppedSlots < w.publishedSlots := by have := hinv.a_le_p; omega
    cases hunp : wit.unpopped with
    | nil =>
      have hsp := wit.unpopped_span
      rw [hunp] at hsp; unfold packedUnpoppedSpan at hsp; simp at hsp; omega
    | cons e0 restU =>
      have hunp_ok := wit.unpopped_ok
      rw [hunp] at hunp_ok
      rcases hunp_ok with ⟨he0_pos, he0_slots, he0_tbl, he0_ind, he0_spec,
        he0_bid, he0_na, he0_rd, he0_wr, he0_cap, he0_ireg, he0_lim,
        he0_ring_d, he0_self_d, hrest_unp⟩
      have hspan_u : packedUnpoppedSpan (e0 :: restU) =
          e0.req.slotCount + packedUnpoppedSpan restU := by
        unfold packedUnpoppedSpan; simp
      have hsc_le_pa : e0.req.slotCount ≤ w.publishedSlots - w.poppedSlots := by
        have hsp := wit.unpopped_span
        rw [hunp, hspan_u] at hsp; omega
      have hspec_tbl : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
          (oracleOfPackedList (indexedDescs w.ring.descRing))
          (oracleOfPackedList (lookupIndTable w.ring.indTables w.dev.availCursor.index))
          w.dev.availCursor = .ok (some e0.vc) := by
        rw [hinv.dev_avail_eq, packedPos_index hsz, he0_ind]
        apply packedChainSpecWithIndirect_mono_ok_some _ _ _ _ _ _ _ _ _ he0_spec
        intro s idx d hrd1
        rw [oracleOfPackedList_indexedDescs]
        exact he0_tbl (idx, d) (oracleOfPackedList_mem hrd1)
      have hdist_eq : packedRingDistance w.dev.cfg.size w.dev.availCursor e0.vc.nextAvail =
          e0.req.slotCount := by
        rw [hinv.dev_avail_eq, he0_na, ← packedPos_advance]
        exact packedRingDistance_advance_eq (packedPos_wf hsz w.poppedSlots)
          (by have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega)
      have hinF_lt : w.dev.inFlight.length < w.dev.cfg.size := by
        rw [wit.inflight_eq, List.length_map]
        have hlen_le := sum_pos_length_le (fun p => p.1.slotCount) wit.inFlightPairs
          (fun p hp => (wit.reqs_valid p.1 ((wit.active_mem p.1).mpr
            (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))))).1)
        have hsp_i : (wit.inFlightPairs.map (fun p => p.1.slotCount)).sum =
            w.poppedSlots - w.completedSlots := wit.inflight_span
        have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.p_le_cap; omega
      have he0_not_inF : (w.dev.inFlight.any (fun r => r.bufferId == e0.vc.bufferId)) = false := by
        rw [Bool.eq_false_iff]
        intro hany
        rw [List.any_eq_true] at hany
        rcases hany with ⟨ireq, hireq_mem, hbeq_b⟩
        rw [wit.inflight_eq, List.mem_map] at hireq_mem
        rcases hireq_mem with ⟨p, hp_in, rfl⟩
        have heq_b : p.1.bufferId = e0.req.bufferId := by
          rw [(wit.inflight_match p hp_in).1, beq_iff_eq.mp hbeq_b, he0_bid]
        have hall := wit.all_nodup
        rw [hunp] at hall
        simp only [List.map_append, List.map_cons, List.nodup_append] at hall
        have hp_in_l : p.1.bufferId ∈
            ((wit.completedEntries.map (·.req)).map (fun r => r.bufferId) ++
             (wit.inFlightPairs.map Prod.fst).map (fun r => r.bufferId)) :=
          List.mem_append_right _ (List.mem_map.mpr ⟨p.1, List.mem_map.mpr ⟨p, hp_in, rfl⟩, rfl⟩)
        exact hall.2.2 _ hp_in_l _ List.mem_cons_self heq_b
      have hfind_owned_none :
          (packedChainSlots w.dev.cfg.size w.dev.availCursor.index e0.req.slotCount).find?
            (fun s => w.dev.deviceOwnedSlots.contains s) = none := by
        cases hf : (packedChainSlots w.dev.cfg.size w.dev.availCursor.index e0.req.slotCount).find?
            (fun s => w.dev.deviceOwnedSlots.contains s) with
        | none => rfl
        | some bad =>
          exfalso
          have hmem_new := List.mem_of_find?_eq_some hf
          have hcont : w.dev.deviceOwnedSlots.contains bad = true :=
            List.find?_some (p := fun s => w.dev.deviceOwnedSlots.contains s) hf
          rw [hinv.dev_avail_eq, packedPos_index hsz, mem_packedChainSlots_iff hsz] at hmem_new
          rcases hmem_new with ⟨i, hi, rfl⟩
          obtain ⟨j, hj, hmod⟩ := (hinv.owned_slots_iff _).mp (List.contains_iff_mem.mp hcont)
          rw [Nat.mod_add_mod] at hmod
          exact mod_ne_of_lt_sub (a := w.completedSlots + j) (b := w.poppedSlots + i)
            (by omega)
            (by have := hinv.c_le_u; have := hinv.p_le_cap; omega)
            hmod.symm
      let ireq0 : PackedInFlightReq := {
        wireId      := e0.vc.wireId
        headSlot    := w.dev.availCursor.index
        slotCount   := e0.req.slotCount
        readable    := e0.vc.readable
        writable    := e0.vc.writable
        writableCap := (e0.vc.writable.map GuestRange.len).sum
      }
      let newSlots := packedChainSlots w.dev.cfg.size w.dev.availCursor.index e0.req.slotCount
      have hpop_eq : stepPackedQueue pol ram w.dev
          (.popAvail (indexedDescs w.ring.descRing)
            (lookupIndTable w.ring.indTables w.dev.availCursor.index)) =
          ({ w.dev with
             availCursor := e0.vc.nextAvail
             inFlight := w.dev.inFlight ++ [ireq0]
             deviceOwnedSlots := w.dev.deviceOwnedSlots ++ newSlots }, .popped ireq0) := by
        unfold stepPackedQueue
        have hnr : (PackedQueueAction.popAvail (indexedDescs w.ring.descRing)
            (lookupIndTable w.ring.indTables w.dev.availCursor.index) != .resetQueue &&
            w.dev.needsReset) = false := by simp [hinv.no_fault.1]
        rw [ite_eq_right (by simp [hnr])]
        dsimp only
        rw [hspec_tbl]
        dsimp only
        rw [hdist_eq, he0_lim]
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hcap_f : (pol.forbidInFlightCollision && decide (w.dev.inFlight.length ≥ w.dev.cfg.size)) = false := by
          cases pol.forbidInFlightCollision <;> simp <;> omega
        rw [ite_eq_right (by simp [hcap_f])]
        have hdup_f : (pol.forbidInFlightCollision &&
            w.dev.inFlight.any (fun r => r.bufferId == e0.vc.bufferId)) = false := by
          rw [he0_not_inF]; simp
        rw [ite_eq_right (by simp [hdup_f])]
        have hown_opt : (if pol.forbidInFlightCollision then
            newSlots.find? (fun s => w.dev.deviceOwnedSlots.contains s) else none) = none := by
          cases pol.forbidInFlightCollision
          · rfl
          · exact hfind_owned_none
        rw [hown_opt]
        dsimp only
        have hring_f : (pol.forbidBufferRingAliasing &&
            (!packedChainRingDisjoint w.dev.cfg e0.vc ||
             !packedIndirectTableRingDisjoint w.dev.cfg e0.vc.indirectTableRange)) = false := by
          cases hrb : pol.forbidBufferRingAliasing
          · simp
          · obtain ⟨hr1, hr2⟩ := he0_ring_d hrb; simp [hr1, hr2]
        rw [ite_eq_right (by simp [hring_f])]
        have hself_f : (pol.forbidBufferSelfAliasing &&
            (!chainWritableNoSelfAlias e0.vc.readable e0.vc.writable ||
             !indirectTableWritableDisjoint e0.vc.writable e0.vc.indirectTableRange ||
             !packedCrossReqNoAlias w.dev.inFlight e0.vc)) = false := by
          cases hsb : pol.forbidBufferSelfAliasing
          · simp
          · obtain ⟨hs1, hs2, hs3, hs4, _⟩ := he0_self_d hsb
            have hcross : packedCrossReqNoAlias w.dev.inFlight e0.vc = true := by
              rw [wit.inflight_eq]
              exact packedCrossReqNoAlias_of_pairs hs3
                (fun p hp => ⟨(wit.inflight_match p hp).2.2.1, (wit.inflight_match p hp).2.2.2.1⟩)
                hs4
            simp [hs1, hs2, hcross]
        rw [ite_eq_right (by simp [hself_f])]
      rw [hpop_eq]
      dsimp only [ireq0]
      have hall_eq :
          wit.completedEntries.map (·.req) ++ (wit.inFlightPairs ++ [(e0.req, ireq0)]).map Prod.fst ++
            restU.map (·.req) =
          wit.completedEntries.map (·.req) ++ wit.inFlightPairs.map Prod.fst ++
            wit.unpopped.map (·.req) := by
        rw [hunp]
        simp [List.append_assoc]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · refine {
          cfg_eq := hinv.cfg_eq
          wf := hinv.wf
          ring_len := hinv.ring_len
          no_fault := hinv.no_fault
          drv_event_ok := hinv.drv_event_ok
          dev_event_ok := hinv.dev_event_ok
          c_le_u := hinv.c_le_u
          u_le_a := by dsimp only; have := hinv.u_le_a; omega
          a_le_p := by dsimp only; omega
          p_le_cap := hinv.p_le_cap
          drv_avail_eq := hinv.drv_avail_eq
          dev_avail_eq := he0_na
          dev_used_eq := hinv.dev_used_eq
          drv_used_eq := hinv.drv_used_eq
          drv_slots_eq := hinv.drv_slots_eq
          owned_slots_iff := by
            intro s
            have := hinv.u_le_a
            dsimp only [newSlots]
            rw [List.mem_append, hinv.owned_slots_iff s, hinv.dev_avail_eq,
                packedPos_index hsz, mem_packedChainSlots_iff hsz]
            constructor
            · rintro (⟨j, hj, rfl⟩ | ⟨i, hi, rfl⟩)
              · exact ⟨j, by omega, rfl⟩
              · refine ⟨(w.poppedSlots - w.completedSlots) + i, by omega, ?_⟩
                rw [Nat.mod_add_mod]
                have : w.completedSlots + (w.poppedSlots - w.completedSlots + i) = w.poppedSlots + i := by
                  omega
                rw [this]
            · rintro ⟨j, hj, rfl⟩
              by_cases hj_lt : j < w.poppedSlots - w.completedSlots
              · exact Or.inl ⟨j, hj_lt, rfl⟩
              · refine Or.inr ⟨j - (w.poppedSlots - w.completedSlots), by omega, ?_⟩
                rw [Nat.mod_add_mod]
                have : w.poppedSlots + (j - (w.poppedSlots - w.completedSlots)) = w.completedSlots + j := by
                  omega
                rw [this]
          untouched_avail := hinv.untouched_avail
          window_avail := hinv.window_avail
          uncompleted_used := hinv.uncompleted_used
          witness := ⟨{
            completedEntries := wit.completedEntries
            inFlightPairs := wit.inFlightPairs ++ [(e0.req, ireq0)]
            unpopped := restU
            comp_span := wit.comp_span
            inflight_eq := by
              dsimp only
              rw [wit.inflight_eq, List.map_append, List.map_singleton]
            inflight_span := by
              have hsp := wit.inflight_span
              unfold packedInFlightSpan at hsp ⊢
              dsimp only
              simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_cons, List.sum_nil]
              have := he0_pos; have := hinv.u_le_a; omega
            unpopped_span := by
              dsimp only
              have hsp := wit.unpopped_span
              rw [hunp, hspan_u] at hsp
              omega
            inflight_match := by
              intro p hp
              rcases List.mem_append.mp hp with hp_old | hp_new
              · exact wit.inflight_match p hp_old
              · simp only [List.mem_singleton] at hp_new
                subst hp_new
                exact ⟨he0_bid.symm, rfl, he0_rd, he0_wr, he0_cap⟩
            all_nodup := by rw [hall_eq]; exact wit.all_nodup
            active_nodup := wit.active_nodup
            active_len := by rw [hall_eq]; exact wit.active_len
            active_mem := by intro r; rw [hall_eq]; exact wit.active_mem r
            reqs_valid := wit.reqs_valid
            completed_ok := wit.completed_ok
            unpopped_ok := by
              dsimp only
              have hlift : ∀ (cur : Nat) (us : List PackedUnpoppedEntry),
                  (pol.forbidBufferSelfAliasing = true → ∀ e2 ∈ us, packedPairNoAlias e0.req e2.vc) →
                  PackedUnpoppedListOk pol ram w.dev.cfg wit.inFlightPairs w.ring cur us →
                  PackedUnpoppedListOk pol ram w.dev.cfg (wit.inFlightPairs ++ [(e0.req, ireq0)]) w.ring cur us := by
                intro cur us hp_e0 hus
                induction us generalizing cur with
                | nil => trivial
                | cons eu rsu ihu =>
                  rcases hus with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩
                  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, ?_,
                    ihu _ (fun hsp e2 he2 => hp_e0 hsp e2 (List.mem_cons_of_mem _ he2)) h15⟩
                  intro hsp
                  obtain ⟨s1, s2, s3, s4, s5⟩ := h14 hsp
                  refine ⟨s1, s2, s3, ?_, s5⟩
                  intro p hp
                  rcases List.mem_append.mp hp with hp_old | hp_new
                  · exact s4 p hp_old
                  · simp only [List.mem_singleton] at hp_new
                    subst hp_new
                    exact hp_e0 hsp eu List.mem_cons_self
              exact hlift _ restU (fun hsp => (he0_self_d hsp).2.2.2.2) hrest_unp
          }⟩
        }
      · intro _ hc; cases hc
      · intro hc; cases hc
      · intro _ _ _ hc; cases hc
      · intro _ _ hc; cases hc

private theorem packedCoupled_kick_spurious
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (hinv : PackedCoupledInv pol ram w) :
    stepPackedQueue pol ram w.dev
      (.kick w.drv.availCursor.index w.drv.availCursor.wrapCounter) = (w.dev, .spuriousKick) := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hoff_lt : w.drv.availCursor.index < w.dev.cfg.size := by
    rw [hinv.drv_avail_eq, packedPos_index hsz]; exact Nat.mod_lt _ hsz
  have hreach : packedKickPayloadReachable w.dev.cfg.size w.dev.usedCursor
      w.drv.availCursor.index w.drv.availCursor.wrapCounter = true := by
    unfold packedKickPayloadReachable
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff]
    refine ⟨hoff_lt, ?_⟩
    have hav_mk : (PackedIndex.mk w.drv.availCursor.index w.drv.availCursor.wrapCounter) =
        (packedPos w.dev.cfg.size w.completedSlots).advance w.dev.cfg.size
          (w.publishedSlots - w.completedSlots) := by
      rw [packedPos_advance]
      have := hinv.u_le_a; have := hinv.a_le_p
      rw [show w.completedSlots + (w.publishedSlots - w.completedSlots) = w.publishedSlots by omega,
          ← hinv.drv_avail_eq]
    rw [hinv.dev_used_eq, hav_mk,
        packedRingDistance_advance_eq (packedPos_wf hsz w.completedSlots)
          (by have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; have := hinv.p_le_cap; omega)]
    have := hinv.c_le_u; have := hinv.p_le_cap; omega
  unfold stepPackedQueue
  simp only [hinv.no_fault.1, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
  have hc1 : (pol.checkAvailIdxBounds && decide (w.drv.availCursor.index ≥ w.dev.cfg.size)) = false := by
    cases pol.checkAvailIdxBounds <;> simp <;> omega
  simp [hc1, hreach]

/-- **Single-Step Packed Closed-Loop Invariant Preservation & Fault Freedom (§2.8)**:
    Every Driver or Device transition in `stepPackedCoupled` preserves `PackedCoupledInv` and never
    emits `.faultTriggered` or `.haltedNeedsReset`, for **every** `pol : QueuePolicy`
    (including `QueuePolicy.oasisStrict` with `checkPackedNotifyPayload = true`). -/
@[oasis_helper] theorem stepPackedCoupled_preserves_inv_and_never_faults
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld) (act : PackedCoupledAction)
    (hinv : PackedCoupledInv pol ram w) :
    let (w', out) := stepPackedCoupled pol ram w act
    PackedCoupledInv pol ram w' ∧
    (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
    out ≠ .devStep .haltedNeedsReset ∧
    (∀ nOff nWrap r, out ≠ .drvKickChecked true nOff nWrap (some (.faultTriggered r))) ∧
    (∀ nOff nWrap, out ≠ .drvKickChecked true nOff nWrap (some .haltedNeedsReset)) := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  cases act with
  | drvPublishDirect bufferId readable writable =>
    dsimp only [stepPackedCoupled]
    cases h : packedDrvPublishDirect pol ram w.ring w.drv bufferId readable writable with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some val =>
      rcases val with ⟨ring', drv', req⟩
      refine ⟨packedPublishDirect_preserves_inv hinv h, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
  | drvPublishIndirect bufferId indTableAddr readable writable =>
    dsimp only [stepPackedCoupled]
    cases h : packedDrvPublishIndirect pol ram w.ring w.drv bufferId indTableAddr readable writable with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some val =>
      rcases val with ⟨ring', drv', req⟩
      refine ⟨packedPublishIndirect_preserves_inv hinv h, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
  | drvCheckAndKick forceSpurious =>
    dsimp only [stepPackedCoupled, packedDrvCheckAvailNotify, stepPackedDevice]
    have hkick_eq := packedCoupled_kick_spurious hinv
    rcases hinv.witness with ⟨wit⟩
    by_cases hsend : (packedDrvStatefulShouldNotify w.drv w.ring.deviceEventMode w.ring.deviceEventOff ||
        forceSpurious) = true
    · simp only [hsend, ↓reduceIte, hkick_eq]
      refine ⟨{ hinv with witness := ⟨{ wit with
        active_nodup := wit.active_nodup
        active_len := wit.active_len
        active_mem := wit.active_mem
        reqs_valid := wit.reqs_valid }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
    · have hsend_f := Bool.eq_false_iff.mpr hsend
      simp only [hsend_f, Bool.false_eq_true, ↓reduceIte]
      refine ⟨{ hinv with witness := ⟨{ wit with
        active_nodup := wit.active_nodup
        active_len := wit.active_len
        active_mem := wit.active_mem
        reqs_valid := wit.reqs_valid }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
        intros <;> intro hc <;> cases hc
  | drvConsumeUsed =>
    dsimp only [stepPackedCoupled]
    rcases hinv.witness with ⟨wit⟩
    by_cases hlt : w.consumedSlots < w.completedSlots
    · cases hcs : wit.completedEntries with
      | nil =>
        have hsp := wit.comp_span
        rw [hcs] at hsp; unfold packedCompletedSpan at hsp; simp at hsp; omega
      | cons c0 restC =>
        have hcomp := wit.completed_ok
        rw [hcs] at hcomp
        rcases hcomp with ⟨hc0_pos, hc0_bw, hc0_ring, hrest_comp⟩
        have hc0_act : c0.req ∈ w.drv.activeReqs := by
          apply (wit.active_mem c0.req).mpr; rw [hcs]; simp
        have hfind := find?_key_eq_some_of_mem (fun r => r.bufferId) wit.active_nodup hc0_act
        have ⟨_, _, _, hcons_desc⟩ := packedEncodeUsedFlags_bits_and_write
          c0.req.bufferId c0.writtenBytes (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
          (wit.reqs_valid c0.req hc0_act).2.1
          (by have := (wit.reqs_valid c0.req hc0_act).2.2; omega)
        have hcons_eq : packedDrvConsumeUsed w.ring w.drv =
            some ({ w.drv with
                    usedCursor := w.drv.usedCursor.advance w.drv.cfg.size c0.req.slotCount
                    usedSlotsInRing := w.drv.usedSlotsInRing - c0.req.slotCount
                    activeReqs := w.drv.activeReqs.erase c0.req },
                  c0.req.bufferId, c0.writtenBytes, c0.req) := by
          unfold packedDrvConsumeUsed
          have hsz0 : (w.drv.cfg.size == 0) = false := by rw [hinv.cfg_eq]; simp; omega
          rw [ite_eq_right (by simp [hsz0]), hinv.drv_used_eq, packedPos_index hsz w.consumedSlots, hc0_ring]
          dsimp only
          rw [hcons_desc]
          dsimp only
          rw [hfind]
        rw [hcons_eq]
        dsimp only
        have hspan_cons : packedCompletedSpan (c0 :: restC) =
            c0.req.slotCount + packedCompletedSpan restC := by
          unfold packedCompletedSpan; simp
        have hcu_span := wit.comp_span
        rw [hcs, hspan_cons] at hcu_span
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · refine {
            cfg_eq := hinv.cfg_eq
            wf := hinv.wf
            ring_len := hinv.ring_len
            no_fault := hinv.no_fault
            drv_event_ok := hinv.drv_event_ok
            dev_event_ok := hinv.dev_event_ok
            c_le_u := by dsimp only; omega
            u_le_a := hinv.u_le_a
            a_le_p := hinv.a_le_p
            p_le_cap := by dsimp only; have := hinv.p_le_cap; omega
            drv_avail_eq := hinv.drv_avail_eq
            dev_avail_eq := hinv.dev_avail_eq
            dev_used_eq := hinv.dev_used_eq
            drv_used_eq := by
              dsimp only
              rw [hinv.cfg_eq, hinv.drv_used_eq, packedPos_advance]
            drv_slots_eq := by
              dsimp only
              rw [hinv.drv_slots_eq]
              have := hinv.u_le_a; have := hinv.a_le_p; omega
            owned_slots_iff := hinv.owned_slots_iff
            untouched_avail := hinv.untouched_avail
            window_avail := hinv.window_avail
            uncompleted_used := hinv.uncompleted_used
            witness := ⟨{
              completedEntries := restC
              inFlightPairs := wit.inFlightPairs
              unpopped := wit.unpopped
              comp_span := by dsimp only; omega
              inflight_eq := wit.inflight_eq
              inflight_span := wit.inflight_span
              unpopped_span := wit.unpopped_span
              inflight_match := wit.inflight_match
              all_nodup := by
                have hall := wit.all_nodup
                rw [hcs] at hall
                simp only [List.map_cons, List.cons_append] at hall
                exact (List.nodup_cons.mp hall).2
              active_nodup := nodup_key_erase (fun r => r.bufferId) wit.active_nodup c0.req
              active_len := by
                dsimp only
                rw [List.length_erase_of_mem hc0_act, wit.active_len, hcs]
                simp
              active_mem := by
                intro r
                dsimp only
                rw [mem_erase_iff_of_nodup_key (fun q => q.bufferId) wit.active_nodup c0.req r,
                    wit.active_mem r, hcs]
                simp only [List.map_cons, List.cons_append, List.mem_cons]
                have hall := wit.all_nodup
                rw [hcs] at hall
                simp only [List.map_cons, List.cons_append, List.nodup_cons, List.mem_map] at hall
                constructor
                · rintro ⟨(rfl | hr_tail), hne⟩
                  · exact absurd rfl hne
                  · exact hr_tail
                · intro hr_tail
                  refine ⟨Or.inr hr_tail, ?_⟩
                  intro heq; subst heq
                  exact hall.1 ⟨c0.req, hr_tail, rfl⟩
              reqs_valid := by
                dsimp only
                intro r hr
                have ⟨hr_old, _⟩ := (mem_erase_iff_of_nodup_key (fun q => q.bufferId)
                  wit.active_nodup c0.req r).mp hr
                exact wit.reqs_valid r hr_old
              completed_ok := hrest_comp
              unpopped_ok := wit.unpopped_ok
            }⟩
          }
        · intro _ hc; cases hc
        · intro hc; cases hc
        · intro _ _ _ hc; cases hc
        · intro _ _ hc; cases hc
    · have hnone : packedDrvConsumeUsed w.ring w.drv = none := by
        cases hres : packedDrvConsumeUsed w.ring w.drv with
        | none => rfl
        | some _ =>
          have hsome : (packedDrvConsumeUsed w.ring w.drv).isSome = true := by simp [hres]
          exact absurd ((packedCoupled_consumeUsed_isSome_iff hinv).mp hsome) hlt
      rw [hnone]
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | drvSetEventSuppression mode eventOff =>
    dsimp only [stepPackedCoupled]
    cases h : packedDrvSetEventSuppression w.ring w.drv mode eventOff with
    | none =>
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | some ring' =>
      unfold packedDrvSetEventSuppression at h
      by_cases hbad : (!packedDevCheckEventParamsOk w.drv.cfg.features w.drv.cfg.size mode eventOff) = true
      · rw [ite_eq_left hbad] at h; cases h
      · rw [ite_eq_right hbad] at h
        injection h with hring'
        subst hring'
        have hok : packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size mode eventOff = true := by
          rw [← hinv.cfg_eq]
          revert hbad; cases packedDevCheckEventParamsOk w.drv.cfg.features w.drv.cfg.size mode eventOff <;> simp
        rcases hinv.witness with ⟨wit⟩
        refine ⟨{ hinv with
          ring_len := hinv.ring_len
          drv_event_ok := hok
          dev_event_ok := hinv.dev_event_ok
          untouched_avail := hinv.untouched_avail
          window_avail := hinv.window_avail
          uncompleted_used := hinv.uncompleted_used
          witness := ⟨{ wit with
            completed_ok := wit.completed_ok
            unpopped_ok := by
              apply PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok
              · intro p hp; exact hp
              · intro _ _ _; rfl
              · intro _ _ _; rfl }⟩
        }, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devPopAvail =>
    exact packedPopAvail_preserves_inv hinv
  | devCompleteHead bytesWritten =>
    dsimp only [stepPackedCoupled]
    rcases hinv.witness with ⟨wit⟩
    cases hps : wit.inFlightPairs with
    | nil =>
      have hinF_nil : w.dev.inFlight = [] := by rw [wit.inflight_eq, hps]; rfl
      rw [hinF_nil]
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    | cons first rest =>
      have hinF_cons : w.dev.inFlight = first.2 :: rest.map Prod.snd := by
        rw [wit.inflight_eq, hps]; rfl
      rw [hinF_cons]
      dsimp only
      have hfirst_act : first.1 ∈ w.drv.activeReqs := by
        apply (wit.active_mem first.1).mpr; rw [hps]; simp
      have ⟨_, _, hcap_u32⟩ := wit.reqs_valid first.1 hfirst_act
      have hmatch := wit.inflight_match first (by rw [hps]; simp)
      have hcapped_cap : min bytesWritten first.2.writableCap ≤ first.2.writableCap := Nat.min_le_right _ _
      have hcapped_u32 : min bytesWritten first.2.writableCap < U32_MOD := by
        rw [← hmatch.2.2.2.2] at hcapped_cap; omega
      rcases packedComplete_preserves_inv hinv (wit := wit)
        (pair := first) (bytesWritten := min bytesWritten first.2.writableCap)
        (by rw [hps]; simp) (fun _ => by rw [hps]; rfl) hcapped_cap hcapped_u32 with ⟨ring', dev', hdev, hinv'⟩
      rw [hdev]
      dsimp only
      refine ⟨hinv', ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devCompleteById bufferId bytesWritten =>
    dsimp only [stepPackedCoupled]
    rcases hinv.witness with ⟨wit⟩
    by_cases hio : w.dev.cfg.features.inOrder = true
    · rw [ite_eq_left hio]
      cases hps : wit.inFlightPairs with
      | nil =>
        have hinF_nil : w.dev.inFlight = [] := by rw [wit.inflight_eq, hps]; rfl
        rw [hinF_nil]
        refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
      | cons first rest =>
        have hinF_cons : w.dev.inFlight = first.2 :: rest.map Prod.snd := by
          rw [wit.inflight_eq, hps]; rfl
        rw [hinF_cons]
        dsimp only
        by_cases hcond : (first.2.bufferId == bufferId && decide (bytesWritten ≤ first.2.writableCap) &&
            decide (bytesWritten < U32_MOD)) = true
        · rw [ite_eq_left hcond]
          have hcond' := hcond
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond'
          rcases hcond' with ⟨⟨rfl, hbw_cap⟩, hbw_u32⟩
          rcases packedComplete_preserves_inv hinv (wit := wit)
            (pair := first) (bytesWritten := bytesWritten)
            (by rw [hps]; simp) (fun _ => by rw [hps]; rfl) hbw_cap hbw_u32 with ⟨ring', dev', hdev, hinv'⟩
          rw [hdev]
          dsimp only
          refine ⟨hinv', ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
        · rw [ite_eq_right hcond]
          refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · rw [ite_eq_right hio]
      cases hf : w.dev.inFlight.find? (fun r => r.bufferId == bufferId) with
      | none =>
        refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
      | some ireq =>
        dsimp only
        by_cases hcond : (decide (bytesWritten ≤ ireq.writableCap) && decide (bytesWritten < U32_MOD)) = true
        · rw [ite_eq_left hcond]
          have hcond' := hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond'
          have hireq_mem : ireq ∈ w.dev.inFlight := List.mem_of_find?_eq_some hf
          have hbeq : (ireq.bufferId == bufferId) = true :=
            List.find?_some (p := fun r : PackedInFlightReq => r.bufferId == bufferId) hf
          have hbid_eq : ireq.bufferId = bufferId := beq_iff_eq.mp hbeq
          subst hbid_eq
          rw [wit.inflight_eq, List.mem_map] at hireq_mem
          rcases hireq_mem with ⟨pair, hp_mem, hp2_eq⟩
          subst hp2_eq
          rcases packedComplete_preserves_inv hinv (wit := wit)
            (pair := pair) (bytesWritten := bytesWritten)
            hp_mem (fun h => absurd h hio) hcond'.1 hcond'.2 with ⟨ring', dev', hdev, hinv'⟩
          rw [hdev]
          dsimp only
          refine ⟨hinv', ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
        · rw [ite_eq_right hcond]
          refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | devCheckUsedNotify =>
    dsimp only [stepPackedCoupled, stepPackedDevice]
    have hstep_n : stepPackedQueue pol ram w.dev
        (.checkUsedNotify w.ring.driverEventMode w.ring.driverEventOff) =
        ({ w.dev with lastCheckedUsed := w.dev.usedCursor, completedSinceCheck := 0 },
         .notified (packedStatefulShouldNotify w.dev w.ring.driverEventMode w.ring.driverEventOff)) := by
      unfold stepPackedQueue
      have hnr : (PackedQueueAction.checkUsedNotify w.ring.driverEventMode w.ring.driverEventOff != .resetQueue &&
          w.dev.needsReset) = false := by simp [hinv.no_fault.1]
      rw [ite_eq_right (by simp [hnr])]
      dsimp only
      rw [hinv.drv_event_ok]; simp
    rw [hstep_n]
    rcases hinv.witness with ⟨wit⟩
    refine ⟨{ hinv with witness := ⟨{ wit with
      inflight_eq := wit.inflight_eq }⟩ }, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> intro hc <;> cases hc
  | devUpdateDeviceEvent mode eventOff =>
    dsimp only [stepPackedCoupled, stepPackedDevice]
    rw [ite_eq_right (by simp [hinv.no_fault.1])]
    by_cases hbad : (!packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size mode eventOff) = true
    · simp only [hbad, ↓reduceIte]
      refine ⟨hinv, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
    · have hbad_f := Bool.eq_false_iff.mpr hbad
      have hok : packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size mode eventOff = true := by
        revert hbad; cases packedDevCheckEventParamsOk w.dev.cfg.features w.dev.cfg.size mode eventOff <;> simp
      simp only [hbad_f, Bool.false_eq_true, ↓reduceIte]
      rcases hinv.witness with ⟨wit⟩
      refine ⟨{ hinv with
        ring_len := hinv.ring_len
        drv_event_ok := hinv.drv_event_ok
        dev_event_ok := hok
        untouched_avail := hinv.untouched_avail
        window_avail := hinv.window_avail
        uncompleted_used := hinv.uncompleted_used
        witness := ⟨{ wit with
          completed_ok := wit.completed_ok
          unpopped_ok := by
            apply PackedUnpoppedListOk_ring_congr hsz wit.unpopped_ok
            · intro p hp; exact hp
            · intro _ _ _; rfl
            · intro _ _ _; rfl }⟩
      }, ?_, ?_, ?_, ?_⟩ <;> intros <;> intro hc <;> cases hc
  | resetAll =>
    dsimp only [stepPackedCoupled]
    refine ⟨initPackedCoupledWorld_inv pol ram w.dev.cfg hinv.wf, ?_, ?_, ?_, ?_⟩ <;>
      intros <;> intro hc <;> cases hc

/-! ## 6. Headline Closed-Loop, Round-Trip, & §2.8.22 Dekker Drain-Recheck Theorems -/

/-- **Headline Packed Closed-Loop Compatibility, Multi-Lap Wrap-Counter Lockstep, &
    Slot-Ownership Theorem (§2.8, §2.8.1, §2.8.12, §2.8.15, §2.8.16, §2.8.22)**:
    Starting from `initPackedCoupledWorld cfg` (`cfg.packedWF ram = true`, including arbitrary
    non-power-of-two ring sizes), across **every** `pol : QueuePolicy` (including
    `QueuePolicy.oasisStrict` with `checkPackedNotifyPayload = true`) and **every** finite trace `tr`
    of interleaved Driver and Device actions:
    1. **Zero Spurious `DEVICE_NEEDS_RESET` (`needsReset = false`, `faultReason = none`)**.
    2. **Exact 4-Cursor Monotonic Lockstep (`0 ≤ C ≤ U ≤ A ≤ P ≤ C + cfg.size`)**.
    3. **Circular Slot-Ownership Exactness (`dev.deviceOwnedSlots`)**.
    4. **Driver & Device Event Suppression Validity (`drv_event_ok`, `dev_event_ok`)**.
    5. **Exact 1-Bit Wrap-Counter Polling (`packedDrvConsumeUsed`)**. -/
@[oasis_helper] theorem runPackedCoupledTrace_no_spurious_needsReset_and_cursor_sync
    (pol : QueuePolicy) (ram : RamLayout) (cfg : VqConfig)
    (hwf : cfg.packedWF ram = true)
    (tr : List PackedCoupledAction) :
    let (wFinal, outs) := runPackedCoupledTrace pol ram (initPackedCoupledWorld cfg) tr
    PackedCoupledInv pol ram wFinal ∧
    wFinal.dev.needsReset = false ∧
    wFinal.dev.faultReason = none ∧
    wFinal.consumedSlots ≤ wFinal.completedSlots ∧
    wFinal.completedSlots ≤ wFinal.poppedSlots ∧
    wFinal.poppedSlots ≤ wFinal.publishedSlots ∧
    wFinal.publishedSlots ≤ wFinal.consumedSlots + cfg.size ∧
    wFinal.drv.availCursor = packedPos cfg.size wFinal.publishedSlots ∧
    wFinal.dev.availCursor = packedPos cfg.size wFinal.poppedSlots ∧
    wFinal.dev.usedCursor  = packedPos cfg.size wFinal.completedSlots ∧
    wFinal.drv.usedCursor  = packedPos cfg.size wFinal.consumedSlots ∧
    packedDevCheckEventParamsOk cfg.features cfg.size
      wFinal.ring.driverEventMode wFinal.ring.driverEventOff = true ∧
    packedDevCheckEventParamsOk cfg.features cfg.size
      wFinal.ring.deviceEventMode wFinal.ring.deviceEventOff = true ∧
    (∀ s, s ∈ wFinal.dev.deviceOwnedSlots ↔
      ∃ j < wFinal.poppedSlots - wFinal.completedSlots, s = (wFinal.completedSlots + j) % cfg.size) ∧
    ((packedDrvConsumeUsed wFinal.ring wFinal.drv).isSome = true ↔
      wFinal.consumedSlots < wFinal.completedSlots) ∧
    (∀ out ∈ outs,
      (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
      out ≠ .devStep .haltedNeedsReset ∧
      (∀ nOff nWrap r, out ≠ .drvKickChecked true nOff nWrap (some (.faultTriggered r))) ∧
      (∀ nOff nWrap, out ≠ .drvKickChecked true nOff nWrap (some .haltedNeedsReset))) := by
  have htrace : ∀ (w0 : PackedCoupledWorld), PackedCoupledInv pol ram w0 →
      let (wf_st, outs) := runPackedCoupledTrace pol ram w0 tr
      PackedCoupledInv pol ram wf_st ∧
      wf_st.dev.cfg = w0.dev.cfg ∧
      (∀ out ∈ outs,
        (∀ r, out ≠ .devStep (.faultTriggered r)) ∧
        out ≠ .devStep .haltedNeedsReset ∧
        (∀ nOff nWrap r, out ≠ .drvKickChecked true nOff nWrap (some (.faultTriggered r))) ∧
        (∀ nOff nWrap, out ≠ .drvKickChecked true nOff nWrap (some .haltedNeedsReset))) := by
    induction tr with
    | nil =>
      intro w0 hw0
      exact ⟨hw0, rfl, fun _ h => False.elim (List.not_mem_nil h)⟩
    | cons act rest ih =>
      intro w0 hw0
      unfold runPackedCoupledTrace
      have hcfg1 := stepPackedCoupled_cfg pol ram w0 act
      have hstep1 := stepPackedCoupled_preserves_inv_and_never_faults pol ram w0 act hw0
      cases hs : stepPackedCoupled pol ram w0 act with
      | mk w1 out1 =>
        rw [hs] at hstep1 hcfg1
        dsimp only
        rcases hstep1 with ⟨hw1, hf1, hf2, hf3, hf4⟩
        have hih := ih w1 hw1
        cases hr : runPackedCoupledTrace pol ram w1 rest with
        | mk wf_st outs =>
          rw [hr] at hih
          dsimp only
          rcases hih with ⟨hwFinal, hcfgF, houts⟩
          refine ⟨hwFinal, hcfgF.trans hcfg1, ?_⟩
          intro o ho
          rcases List.mem_cons.mp ho with rfl | hrest
          · exact ⟨hf1, hf2, hf3, hf4⟩
          · exact houts o hrest
  have hres := htrace (initPackedCoupledWorld cfg) (initPackedCoupledWorld_inv pol ram cfg hwf)
  cases hrun : runPackedCoupledTrace pol ram (initPackedCoupledWorld cfg) tr with
  | mk wFinal outs =>
    rw [hrun] at hres
    dsimp only
    rcases hres with ⟨hinvF, hcfg_dev, houtsF⟩
    dsimp only [initPackedCoupledWorld, initPackedDevState] at hcfg_dev
    have hpoll := packedCoupled_consumeUsed_isSome_iff hinvF
    refine ⟨hinvF, hinvF.no_fault.1, hinvF.no_fault.2, hinvF.c_le_u, hinvF.u_le_a,
      hinvF.a_le_p, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpoll, houtsF⟩
    · rw [← hcfg_dev]; exact hinvF.p_le_cap
    · rw [← hcfg_dev]; exact hinvF.drv_avail_eq
    · rw [← hcfg_dev]; exact hinvF.dev_avail_eq
    · rw [← hcfg_dev]; exact hinvF.dev_used_eq
    · rw [← hcfg_dev]; exact hinvF.drv_used_eq
    · rw [← hcfg_dev]; exact hinvF.drv_event_ok
    · rw [← hcfg_dev]; exact hinvF.dev_event_ok
    · intro s; rw [← hcfg_dev]; exact hinvF.owned_slots_iff s

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`):
    Under `PackedCoupledInv`, issuing `k` repeated `.drvCheckAndKick true` notifications without
    publishing any new descriptors preserves `ring`, `dev`, `publishedSlots`, and
    `drv.availCursor`, maintains `PackedCoupledInv`, and delivers `.spuriousKick` on every kick
    with payload `(w.drv.availCursor.index, w.drv.availCursor.wrapCounter)`. -/
@[model_check "packed.notify.drv_notification_payload_and_repeats", oasis_helper]
theorem runPackedCoupledTrace_repeated_kicks_ok
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (hinv : PackedCoupledInv pol ram w) (k : Nat) :
    let (w', outs) := runPackedCoupledTrace pol ram w (List.replicate k (.drvCheckAndKick true))
    w'.ring = w.ring ∧
    w'.dev = w.dev ∧
    w'.drv.availCursor = w.drv.availCursor ∧
    w'.publishedSlots = w.publishedSlots ∧
    PackedCoupledInv pol ram w' ∧
    outs = List.replicate k
      (.drvKickChecked true
        (packedDrvCheckAvailNotify w.ring w.drv).2.2.1
        (packedDrvCheckAvailNotify w.ring w.drv).2.2.2
        (some .spuriousKick)) := by
  have hstep : ∀ {w0 : PackedCoupledWorld}, PackedCoupledInv pol ram w0 →
      let w1 : PackedCoupledWorld :=
        { w0 with
          drv := { w0.drv with
            lastNotifiedAvail := w0.drv.availCursor
            publishedSlotsSinceNotify := 0 } }
      stepPackedCoupled pol ram w0 (.drvCheckAndKick true) =
        (w1, .drvKickChecked true w0.drv.availCursor.index w0.drv.availCursor.wrapCounter
          (some .spuriousKick)) ∧
      PackedCoupledInv pol ram w1 := by
    intro w0 h0 w1
    have heq : stepPackedCoupled pol ram w0 (.drvCheckAndKick true) =
        (w1, .drvKickChecked true w0.drv.availCursor.index w0.drv.availCursor.wrapCounter
          (some .spuriousKick)) := by
      simp [stepPackedCoupled, packedDrvCheckAvailNotify, stepPackedDevice,
        packedCoupled_kick_spurious h0, w1]
    have hpres : PackedCoupledInv pol ram (stepPackedCoupled pol ram w0 (.drvCheckAndKick true)).1 :=
      (stepPackedCoupled_preserves_inv_and_never_faults pol ram w0 (.drvCheckAndKick true) h0).1
    rw [heq] at hpres
    exact ⟨heq, hpres⟩
  induction k generalizing w with
  | zero => simp [runPackedCoupledTrace, hinv]
  | succ k' ih =>
    obtain ⟨heq, hinv1⟩ := hstep hinv
    rw [List.replicate_succ, runPackedCoupledTrace, heq]
    dsimp only
    have htail := ih hinv1
    cases hr : runPackedCoupledTrace pol ram _ (List.replicate k' (.drvCheckAndKick true)) with
    | mk wf outs =>
      rw [hr] at htail
      dsimp only at htail ⊢
      rcases htail with ⟨hr_eq, hd_eq, ha_eq, hp_eq, hi_eq, ho_eq⟩
      exact ⟨hr_eq, hd_eq, ha_eq, hp_eq, hi_eq, by simp [List.replicate_succ, ho_eq, packedDrvCheckAvailNotify]⟩

/-- §2.8.16 (`packed.notify.drv_notification_payload_and_repeats`, MAY): Sending `k` repeated
    available-buffer notifications without making any new descriptors available is permitted and
    delivers `.spuriousKick` with the current cursor payload on every notification. -/
@[oasis "packed.notify.drv_notification_payload_and_repeats" obligation]
theorem runPackedCoupledTrace_repeated_kicks_permitted
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    (hnr : w.dev.needsReset = false)
    (hreach : packedKickPayloadReachable w.dev.cfg.size w.dev.usedCursor
      w.drv.availCursor.index w.drv.availCursor.wrapCounter = true)
    (k : Nat) :
    (runPackedCoupledTrace pol ram w (List.replicate k (.drvCheckAndKick true))).2 =
      List.replicate k
        (.drvKickChecked true
          (packedDrvCheckAvailNotify w.ring w.drv).2.2.1
          (packedDrvCheckAvailNotify w.ring w.drv).2.2.2
          (some .spuriousKick)) := by
  have hstep : ∀ {w0 : PackedCoupledWorld},
      w0.dev.needsReset = false →
      packedKickPayloadReachable w0.dev.cfg.size w0.dev.usedCursor
        w0.drv.availCursor.index w0.drv.availCursor.wrapCounter = true →
      stepPackedCoupled pol ram w0 (.drvCheckAndKick true) =
        ({ w0 with
           drv := { w0.drv with
             lastNotifiedAvail := w0.drv.availCursor
             publishedSlotsSinceNotify := 0 } },
         .drvKickChecked true w0.drv.availCursor.index w0.drv.availCursor.wrapCounter
           (some .spuriousKick)) := by
    intro w0 hnr0 hreach0
    have hoff_lt : w0.drv.availCursor.index < w0.dev.cfg.size := by
      unfold packedKickPayloadReachable at hreach0
      exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hreach0).1
    have hkick : stepPackedDevice pol ram w0.ring w0.dev
        (.kick w0.drv.availCursor.index w0.drv.availCursor.wrapCounter) =
        (w0.ring, w0.dev, .spuriousKick) := by
      unfold stepPackedDevice stepPackedQueue
      simp [hnr0, Nat.not_le.mpr hoff_lt, hreach0]
    simp [stepPackedCoupled, packedDrvCheckAvailNotify, hkick]
  induction k generalizing w with
  | zero => simp [runPackedCoupledTrace]
  | succ k' ih =>
    rw [List.replicate_succ, runPackedCoupledTrace, hstep hnr hreach]
    dsimp only
    rw [List.replicate_succ, ih (w := { w with drv := { w.drv with lastNotifiedAvail := w.drv.availCursor, publishedSlotsSinceNotify := 0 } }) hnr hreach]
    simp [packedDrvCheckAvailNotify]

/-- **Packed End-to-End Completion → Consumption Round-Trip & Payload Prefix Conservation
    (§2.8.2, §2.8.3, §2.8.4, §2.8.6, §2.8.22)**:
    In any reachable `PackedCoupledInv` world `w` with no prior unconsumed completions
    (`w.completedSlots = w.consumedSlots`) and `w.dev.inFlight = ireq :: restInFlight`,
    completing the head request with `payload.length ≤ ireq.writableCap` bytes (`0`-byte or
    `> 0`-byte) followed by `.drvConsumeUsed`:
    1. Preserves `PackedCoupledInv`,
    2. Emits `.drvConsumed (some (ireq.bufferId, payload.length))` (checking both `VIRTQ_DESC_F_WRITE`
       suppression at `payload.length = 0` and exact length recovery at `payload.length > 0`),
    3. Recovers the exact payload prefix `(payload ++ trailing).take writtenLen = payload`, and
    4. Reclaims all `ireq.slotCount` descriptor slots (`w2.drv.usedSlotsInRing + ireq.slotCount = w.drv.usedSlotsInRing`)! -/
@[oasis_helper] theorem packedCoupled_complete_then_consume_roundtrip
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (ireq : PackedInFlightReq) (restInFlight : List PackedInFlightReq)
    (payload trailing : List UInt8)
    (hinv : PackedCoupledInv pol ram w)
    (hcu : w.completedSlots = w.consumedSlots)
    (hinF : w.dev.inFlight = ireq :: restInFlight)
    (hcap : payload.length ≤ ireq.writableCap) :
    let (w1, out1) := stepPackedCoupled pol ram w (.devCompleteHead payload.length)
    let (w2, out2) := stepPackedCoupled pol ram w1 .drvConsumeUsed
    PackedCoupledInv pol ram w2 ∧
    out1 = .devStep (.completed ireq.bufferId payload.length (packedPos w.dev.cfg.size w.completedSlots)) ∧
    out2 = .drvConsumed (some (ireq.bufferId, payload.length)) ∧
    (payload ++ trailing).take payload.length = payload ∧
    w2.drv.usedSlotsInRing + ireq.slotCount = w.drv.usedSlotsInRing := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hstep1 := stepPackedCoupled_preserves_inv_and_never_faults pol ram w (.devCompleteHead payload.length) hinv
  have hstep2_gen := fun (w1 : PackedCoupledWorld) (h1 : PackedCoupledInv pol ram w1) =>
    stepPackedCoupled_preserves_inv_and_never_faults pol ram w1 .drvConsumeUsed h1
  rcases hinv.witness with ⟨wit⟩
  have hcp_nil : wit.completedEntries = [] := by
    cases hce : wit.completedEntries with
    | nil => rfl
    | cons c0 rc =>
      have hc0_act : c0.req ∈ w.drv.activeReqs := (wit.active_mem c0.req).mpr (by rw [hce]; simp)
      have ⟨hsc0, _, _⟩ := wit.reqs_valid c0.req hc0_act
      have hsp := wit.comp_span
      rw [hce] at hsp; unfold packedCompletedSpan at hsp; simp at hsp; omega
  cases hps : wit.inFlightPairs with
  | nil =>
    have hnil : w.dev.inFlight = [] := by rw [wit.inflight_eq, hps]; rfl
    rw [hinF] at hnil; cases hnil
  | cons first restPairs =>
    have hinF_eq : w.dev.inFlight = first.2 :: restPairs.map Prod.snd := by
      rw [wit.inflight_eq, hps]; rfl
    rw [hinF] at hinF_eq
    injection hinF_eq with hfirst2 _
    have hfirst2_sym : first.2 = ireq := hfirst2.symm
    have hfirst_act : first.1 ∈ w.drv.activeReqs := by
      apply (wit.active_mem first.1).mpr; rw [hps]; simp
    have ⟨hsc_pos1, _, hcap_u32⟩ := wit.reqs_valid first.1 hfirst_act
    have hmatch := wit.inflight_match first (by rw [hps]; simp)
    have hbw_cap : payload.length ≤ first.2.writableCap := by rw [hfirst2_sym]; exact hcap
    have hlen_u32 : payload.length < U32_MOD := by
      rw [← hmatch.2.2.2.2] at hbw_cap; omega
    have hmin_eq : min payload.length ireq.writableCap = payload.length := Nat.min_eq_left hcap
    rcases packedComplete_preserves_inv hinv (wit := wit)
      (pair := first) (bytesWritten := payload.length)
      (by rw [hps]; simp) (fun _ => by rw [hps]; rfl) hbw_cap hlen_u32 with ⟨ring1, dev1, hdev1, hinv1'⟩
    have hw1_eq : stepPackedCoupled pol ram w (.devCompleteHead payload.length) =
        ({ w with ring := ring1, dev := dev1, completedSlots := w.completedSlots + ireq.slotCount },
         .devStep (.completed ireq.bufferId payload.length (packedPos w.dev.cfg.size w.completedSlots))) := by
      dsimp only [stepPackedCoupled]
      rw [hinF]
      dsimp only
      rw [hmin_eq, ← hfirst2_sym, hdev1]
    rw [hw1_eq] at hstep1 ⊢
    dsimp only at hstep1 ⊢
    have hinv1 : PackedCoupledInv pol ram
        { w with ring := ring1, dev := dev1, completedSlots := w.completedSlots + ireq.slotCount } := hstep1.1
    have hinv2 := (hstep2_gen _ hinv1).1
    -- Inspect exact `ring1` write at `w.consumedSlots % size`
    have hw1_ring : ring1.descRing[w.consumedSlots % w.dev.cfg.size]? =
        some { addr := 0#64
               len := BitVec.ofNat 32 payload.length
               id := BitVec.ofNat 16 ireq.bufferId
               flags := packedEncodeUsedFlags (if payload.length > 0 then VIRTQ_DESC_F_WRITE else 0#16)
                          (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter } := by
      dsimp only [stepPackedDevice] at hdev1
      cases hsq : stepPackedQueue pol ram w.dev (.completeUsed first.2.bufferId payload.length) with
      | mk d_st d_out =>
        rw [hsq] at hdev1
        dsimp only at hdev1
        cases d_out with
        | completed bid written usedAt =>
          rcases Prod.mk.inj hdev1 with ⟨hr1, hrest1⟩
          rcases Prod.mk.inj hrest1 with ⟨_, hout⟩
          injection hout with hbid hwr hus
          subst hr1; subst hbid; subst hwr; subst hus
          dsimp only
          rw [hfirst2_sym, hcu, packedPos_index hsz]
          exact List.getElem?_set_self (by rw [hinv.ring_len]; exact Nat.mod_lt _ hsz)
        | _ =>
          rcases Prod.mk.inj hdev1 with ⟨_, hrest1⟩
          rcases Prod.mk.inj hrest1 with ⟨_, hout⟩
          cases hout
    have hbid1 : first.1.bufferId = ireq.bufferId := by rw [hmatch.1, hfirst2_sym]
    have ⟨_, _, _, hcons_desc⟩ := packedEncodeUsedFlags_bits_and_write
      ireq.bufferId payload.length (packedPos w.dev.cfg.size w.consumedSlots).wrapCounter
      (by rw [← hbid1]; exact (wit.reqs_valid first.1 hfirst_act).2.1) hlen_u32
    have hsc1 : first.1.slotCount = ireq.slotCount := by rw [hmatch.2.1, hfirst2_sym]
    have hfind := find?_key_eq_some_of_mem (fun r => r.bufferId) wit.active_nodup hfirst_act
    rw [hbid1] at hfind
    have hcons_eq : packedDrvConsumeUsed ring1 w.drv =
        some ({ w.drv with
                usedCursor      := w.drv.usedCursor.advance w.drv.cfg.size first.1.slotCount
                usedSlotsInRing := w.drv.usedSlotsInRing - first.1.slotCount
                activeReqs      := w.drv.activeReqs.erase first.1 },
              ireq.bufferId, payload.length, first.1) := by
      unfold packedDrvConsumeUsed
      have hsz0 : (w.drv.cfg.size == 0) = false := by rw [hinv.cfg_eq]; simp; omega
      rw [ite_eq_right (by simp [hsz0]), hinv.drv_used_eq, packedPos_index hsz w.consumedSlots, hw1_ring]
      dsimp only
      rw [hcons_desc]
      dsimp only
      rw [hfind]
    dsimp only [stepPackedCoupled] at hinv2 ⊢
    rw [hcons_eq] at hinv2 ⊢
    dsimp only at hinv2 ⊢
    refine ⟨hinv2, rfl, rfl, List.take_left, ?_⟩
    rw [hsc1, hinv.drv_slots_eq]
    have hsc_le_pa : ireq.slotCount ≤ w.poppedSlots - w.completedSlots := by
      rw [← hsc1, ← wit.inflight_span, hps]
      unfold packedInFlightSpan; simp
    have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega

/-- **Packed §2.8.22 Drain-All-Used Completeness Theorem**:
    In any reachable `PackedCoupledInv` world `w` and any `fuel ≥ w.completedSlots - w.consumedSlots`
    (in particular `fuel = w.drv.cfg.size`), `packedDrvDrainAllUsed fuel w.ring w.drv` drains all
    pending completed entries, synchronizes `drv'.usedCursor = w.dev.usedCursor`, leaves
    `packedDrvConsumeUsed w.ring drv' = none`, and preserves `PackedCoupledInv` at
    `consumedSlots = w.completedSlots`! -/
@[oasis_helper] theorem packedCoupled_drainAllUsed_drains_to_empty
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld} {fuel : Nat}
    (hinv : PackedCoupledInv pol ram w)
    (hfuel : w.completedSlots - w.consumedSlots ≤ fuel) :
    let (drv', _) := packedDrvDrainAllUsed fuel w.ring w.drv
    drv'.cfg = w.drv.cfg ∧
    drv'.usedCursor = w.dev.usedCursor ∧
    packedDrvConsumeUsed w.ring drv' = none ∧
    PackedCoupledInv pol ram { w with drv := drv', consumedSlots := w.completedSlots } := by
  induction fuel generalizing w with
  | zero =>
    have hcu : w.completedSlots = w.consumedSlots := by have := hinv.c_le_u; omega
    unfold packedDrvDrainAllUsed
    dsimp only
    have hnone : packedDrvConsumeUsed w.ring w.drv = none := by
      cases hc : packedDrvConsumeUsed w.ring w.drv with
      | none => rfl
      | some _ =>
        have hs : (packedDrvConsumeUsed w.ring w.drv).isSome = true := by simp [hc]
        have hlt := (packedCoupled_consumeUsed_isSome_iff hinv).mp hs
        omega
    refine ⟨rfl, ?_, hnone, ?_⟩
    · rw [hinv.drv_used_eq, hinv.dev_used_eq, hcu]
    · have hw_eq : ({ w with drv := w.drv, consumedSlots := w.completedSlots } : PackedCoupledWorld) = w := by
        cases w; dsimp only at hcu ⊢; subst hcu; rfl
      rw [hw_eq]; exact hinv
  | succ fuel' ih =>
    unfold packedDrvDrainAllUsed
    by_cases hcu : w.completedSlots = w.consumedSlots
    · have hnone : packedDrvConsumeUsed w.ring w.drv = none := by
        cases hc : packedDrvConsumeUsed w.ring w.drv with
        | none => rfl
        | some _ =>
          have hs : (packedDrvConsumeUsed w.ring w.drv).isSome = true := by simp [hc]
          have hlt := (packedCoupled_consumeUsed_isSome_iff hinv).mp hs
          omega
      rw [hnone]
      dsimp only
      refine ⟨rfl, ?_, hnone, ?_⟩
      · rw [hinv.drv_used_eq, hinv.dev_used_eq, hcu]
      · have hw_eq : ({ w with drv := w.drv, consumedSlots := w.completedSlots } : PackedCoupledWorld) = w := by
          cases w; dsimp only at hcu ⊢; subst hcu; rfl
        rw [hw_eq]; exact hinv
    · have hc_lt_u : w.consumedSlots < w.completedSlots := by have := hinv.c_le_u; omega
      have hstep0 := stepPackedCoupled_preserves_inv_and_never_faults pol ram w .drvConsumeUsed hinv
      dsimp only [stepPackedCoupled] at hstep0
      have hstep := hstep0.1
      cases hcons : packedDrvConsumeUsed w.ring w.drv with
      | none =>
        have hs := (packedCoupled_consumeUsed_isSome_iff hinv).mpr hc_lt_u
        rw [hcons] at hs; simp at hs
      | some val =>
        rcases val with ⟨drv1, bid1, len1, req1⟩
        rw [hcons] at hstep
        have hsc1_pos : 0 < req1.slotCount := by
          rcases hinv.witness with ⟨wit⟩
          unfold packedDrvConsumeUsed at hcons
          by_cases hz : (w.drv.cfg.size == 0) = true
          · rw [ite_eq_left hz] at hcons; cases hcons
          · rw [ite_eq_right hz] at hcons
            cases hd : w.ring.descRing[w.drv.usedCursor.index]? with
            | none => rw [hd] at hcons; cases hcons
            | some d =>
              rw [hd] at hcons; dsimp only at hcons
              cases hcd : packedDrvConsumeUsedDesc w.drv.usedCursor.wrapCounter d with
              | none => rw [hcd] at hcons; cases hcons
              | some pair =>
                rcases pair with ⟨b0, l0⟩
                rw [hcd] at hcons; dsimp only at hcons
                cases hf : w.drv.activeReqs.find? (fun r => r.bufferId == b0) with
                | none => rw [hf] at hcons; cases hcons
                | some r0 =>
                  rw [hf] at hcons
                  injection hcons with hp1
                  injection hp1 with _ hp2
                  injection hp2 with _ hp3
                  injection hp3 with _ hr_eq
                  subst hr_eq
                  exact (wit.reqs_valid r0 (List.mem_of_find?_eq_some hf)).1
        have hih := ih hstep (by dsimp only; omega)
        dsimp only at hih ⊢
        cases hd : packedDrvDrainAllUsed fuel' w.ring drv1 with
        | mk drvFinal rest =>
          rw [hd] at hih
          dsimp only at hih ⊢
          rcases hih with ⟨hcfg_r, hcur_r, hnone_r, hinv_r⟩
          refine ⟨?_, hcur_r, hnone_r, hinv_r⟩
          rw [hcfg_r, hstep.cfg_eq, ← hinv.cfg_eq]

/-- Predicate characterizing pure Device-side actions in `PackedCoupledAction`. -/
def isPackedDevAction : PackedCoupledAction → Bool
  | .devPopAvail | .devCompleteHead _ | .devCompleteById _ _
  | .devCheckUsedNotify | .devUpdateDeviceEvent _ _ => true
  | _ => false

@[oasis_helper] theorem runPackedCoupledTrace_dev_preserves_drv
    (pol : QueuePolicy) (ram : RamLayout) (w : PackedCoupledWorld)
    (acts : List PackedCoupledAction) (hdev : ∀ a ∈ acts, isPackedDevAction a = true)
    (hinv : PackedCoupledInv pol ram w) :
    let w' := (runPackedCoupledTrace pol ram w acts).1
    PackedCoupledInv pol ram w' ∧
    w'.drv = w.drv ∧
    w'.consumedSlots = w.consumedSlots ∧
    w.completedSlots ≤ w'.completedSlots := by
  induction acts generalizing w with
  | nil => exact ⟨hinv, rfl, rfl, Nat.le_refl _⟩
  | cons a rest ih =>
    have ha := hdev a List.mem_cons_self
    have hstep0 := stepPackedCoupled_preserves_inv_and_never_faults pol ram w a hinv
    have hstep : PackedCoupledInv pol ram (stepPackedCoupled pol ram w a).1 := hstep0.1
    have ⟨hdrv1, hcons1, hcomp1⟩ :
        (stepPackedCoupled pol ram w a).1.drv = w.drv ∧
        (stepPackedCoupled pol ram w a).1.consumedSlots = w.consumedSlots ∧
        w.completedSlots ≤ (stepPackedCoupled pol ram w a).1.completedSlots := by
      cases a <;> simp [isPackedDevAction] at ha
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
      · dsimp only [stepPackedCoupled]
        cases w.dev.inFlight with
        | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
        | cons _ _ => exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
      · dsimp only [stepPackedCoupled]
        by_cases hio : w.dev.cfg.features.inOrder = true
        · simp only [hio, ↓reduceIte]
          cases w.dev.inFlight with
          | nil => exact ⟨rfl, rfl, Nat.le_refl _⟩
          | cons r _ =>
            dsimp only
            rename_i bid bw _
            by_cases hc : (r.bufferId == bid && decide (bw ≤ r.writableCap) && decide (bw < U32_MOD)) = true
            · rw [ite_eq_left hc]; exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
            · rw [ite_eq_right hc]; exact ⟨rfl, rfl, Nat.le_refl _⟩
        · have hiof := Bool.eq_false_iff.mpr hio
          simp only [hiof, Bool.false_eq_true, ↓reduceIte]
          cases w.dev.inFlight.find? _ with
          | none => exact ⟨rfl, rfl, Nat.le_refl _⟩
          | some r =>
            dsimp only
            rename_i bid bw
            by_cases hc : (decide (bw ≤ r.writableCap) && decide (bw < U32_MOD)) = true
            · rw [ite_eq_left hc]; exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
            · rw [ite_eq_right hc]; exact ⟨rfl, rfl, Nat.le_refl _⟩
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
      · exact ⟨rfl, rfl, Nat.le_refl _⟩
    unfold runPackedCoupledTrace
    cases hs : stepPackedCoupled pol ram w a with
    | mk w1 out1 =>
      rw [hs] at hstep hdrv1 hcons1 hcomp1
      dsimp only at hstep hdrv1 hcons1 hcomp1 ⊢
      obtain ⟨hinvF, hdrvF, hconsF, hcompF⟩ :=
        ih w1 (fun x hx => hdev x (List.mem_cons_of_mem _ hx)) hstep
      exact ⟨hinvF, hdrvF.trans hdrv1, hconsF.trans hcons1, Nat.le_trans hcomp1 hcompF⟩

/-- **Packed §2.8.22 Dekker Disable-Drain-Enable-Recheck Completeness & Wakeup Theorem**:
    Starting from any reachable `PackedCoupledInv` world `w0`, suppose Phase 1 drains `w0.ring` while
    the Device concurrently executes **any** finite sequence of Device actions `raceActs`
    (completing additional descriptors during the race window before `DriverEventSuppression` is
    re-enabled). Then `packedDrvDrainUsedWithRecheck w0.ring wRace.ring w0.drv`:
    1. Drains **both** the initial pending entries and any concurrent race-window entries,
       synchronizing `drvFinal.usedCursor = wRace.dev.usedCursor` (`packedDrvConsumeUsed finalRing drvFinal = none`),
    2. Re-arms `finalRing.driverEventMode` (`.Desc` under `VIRTIO_F_EVENT_IDX`, `.Enable` otherwise)
       and `finalRing.driverEventOff = wRace.dev.usedCursor` while preserving `PackedCoupledInv`, and
    3. Guarantees that after the Device synchronizes `lastCheckedUsed` (via `.checkUsedNotify`), any
       subsequent `k > 0` completed slots fire `.notified true` with **zero** post-state assumptions! -/
@[oasis_helper] theorem packedCoupled_drainUsedWithRecheck_complete_and_wakeup
    (pol : QueuePolicy) (ram : RamLayout) (w0 : PackedCoupledWorld)
    (raceActs : List PackedCoupledAction)
    (hinv0 : PackedCoupledInv pol ram w0)
    (hrace_dev : ∀ a ∈ raceActs, isPackedDevAction a = true) :
    let (drv1, _) := packedDrvDrainAllUsed w0.drv.cfg.size w0.ring w0.drv
    let w1 : PackedCoupledWorld := { w0 with drv := drv1, consumedSlots := w0.completedSlots }
    let wRace := (runPackedCoupledTrace pol ram w1 raceActs).1
    let (finalRing, drvFinal, _) := packedDrvDrainUsedWithRecheck w0.ring wRace.ring w0.drv
    drvFinal.usedCursor = wRace.dev.usedCursor ∧
    packedDrvConsumeUsed finalRing drvFinal = none ∧
    finalRing.driverEventMode = (if w0.drv.cfg.features.eventIdx then .Desc else .Enable) ∧
    finalRing.driverEventOff = wRace.dev.usedCursor ∧
    PackedCoupledInv pol ram
      { wRace with ring := finalRing, drv := drvFinal, consumedSlots := wRace.completedSlots } ∧
    (∀ (devAfter : PackedDevState),
      let devSync := (stepPackedDevice pol ram finalRing wRace.dev .checkUsedNotify).2.1
      devAfter.needsReset = false →
      devAfter.cfg = devSync.cfg →
      devAfter.lastCheckedUsed = devSync.lastCheckedUsed →
      devAfter.completedSinceCheck > 0 →
      devAfter.usedCursor = devAfter.lastCheckedUsed.advance devAfter.cfg.size devAfter.completedSinceCheck →
      (stepPackedDevice pol ram finalRing devAfter .checkUsedNotify).2.2 = .notified true) := by
  have hfuel1 : w0.completedSlots - w0.consumedSlots ≤ w0.drv.cfg.size := by
    rw [hinv0.cfg_eq]
    have := hinv0.u_le_a; have := hinv0.a_le_p; have := hinv0.p_le_cap; omega
  have hdrain1 := packedCoupled_drainAllUsed_drains_to_empty hinv0 hfuel1
  cases hd1 : packedDrvDrainAllUsed w0.drv.cfg.size w0.ring w0.drv with
  | mk drv1 batch1 =>
    rw [hd1] at hdrain1
    dsimp only at hdrain1 ⊢
    rcases hdrain1 with ⟨hdrv1_cfg, _, _, hinv1⟩
    let w1 : PackedCoupledWorld := { w0 with drv := drv1, consumedSlots := w0.completedSlots }
    obtain ⟨hinvR, hdrvR, hconsR, _⟩ :=
      runPackedCoupledTrace_dev_preserves_drv pol ram w1 raceActs hrace_dev hinv1
    let wRace := (runPackedCoupledTrace pol ram w1 raceActs).1
    change PackedCoupledInv pol ram wRace at hinvR
    change wRace.drv = drv1 at hdrvR
    change wRace.consumedSlots = w0.completedSlots at hconsR
    have ⟨hszR, _⟩ := packedWF_size_bounds hinvR.wf
    unfold packedDrvDrainUsedWithRecheck
    rw [hd1]
    dsimp only
    let rearmMode : RingEventMode := if w0.drv.cfg.features.eventIdx then .Desc else .Enable
    have hrearm_param : ∀ (k : Nat),
        packedDevCheckEventParamsOk wRace.dev.cfg.features wRace.dev.cfg.size
          rearmMode (packedPos wRace.dev.cfg.size k) = true := by
      intro k
      have hfeat_eq : w0.drv.cfg.features = wRace.dev.cfg.features := by
        rw [← hdrv1_cfg, ← hdrvR, hinvR.cfg_eq]
      unfold packedDevCheckEventParamsOk packedEventModeCheck
      dsimp only [rearmMode]
      rw [hfeat_eq]
      cases wRace.dev.cfg.features.eventIdx
      · simp
      · simp [packedPos_index hszR, Nat.mod_lt _ hszR]
    let reenabledRing : PackedSharedRing := {
      wRace.ring with
      driverEventMode := rearmMode
      driverEventOff  := drv1.usedCursor
    }
    have hdrv1_cur : drv1.usedCursor = packedPos wRace.dev.cfg.size wRace.consumedSlots := by
      rw [← hdrvR]; exact hinvR.drv_used_eq
    have hinv_reen : PackedCoupledInv pol ram { wRace with ring := reenabledRing } := by
      rcases hinvR.witness with ⟨witR⟩
      exact { hinvR with
        drv_event_ok := by
          dsimp only [reenabledRing]; rw [hdrv1_cur]; exact hrearm_param _
        witness := ⟨{ witR with
          completed_ok := witR.completed_ok
          unpopped_ok := by
            apply PackedUnpoppedListOk_ring_congr hszR witR.unpopped_ok
            · intro p hp; exact hp
            · intro _ _ _; rfl
            · intro _ _ _; rfl }⟩
      }
    by_cases hrechk : (packedDrvConsumeUsed reenabledRing drv1).isNone = true
    · rw [ite_eq_left hrechk]
      have hnone_reen : packedDrvConsumeUsed reenabledRing drv1 = none :=
        Option.isNone_iff_eq_none.mp hrechk
      have hno_race_comp : wRace.completedSlots = wRace.consumedSlots := by
        by_cases hlt : wRace.consumedSlots < wRace.completedSlots
        · have hs := (packedCoupled_consumeUsed_isSome_iff hinv_reen).mpr hlt
          dsimp only at hs
          rw [hdrvR, hnone_reen] at hs; simp at hs
        · have := hinvR.c_le_u; omega
      have hcur_eq : drv1.usedCursor = wRace.dev.usedCursor := by
        rw [hdrv1_cur, ← hno_race_comp, ← hinvR.dev_used_eq]
      have hinv_post : PackedCoupledInv pol ram
          { wRace with ring := reenabledRing, drv := drv1, consumedSlots := wRace.completedSlots } := by
        have hsame : ({ wRace with ring := reenabledRing, drv := drv1, consumedSlots := wRace.completedSlots } : PackedCoupledWorld) =
            { wRace with ring := reenabledRing } := by
          rw [← hdrvR, hno_race_comp]
        rw [hsame]; exact hinv_reen
      refine ⟨hcur_eq, hnone_reen, rfl, hcur_eq, hinv_post, ?_⟩
      intro devAfter hnr hcfg_a hsig_a hpos_a hnext_a
      let devSync := (stepPackedDevice pol ram reenabledRing wRace.dev .checkUsedNotify).2.1
      have hsync_cfg : devSync.cfg = wRace.dev.cfg :=
        stepPackedDevice_cfg pol ram reenabledRing wRace.dev .checkUsedNotify
      have hsync_sig : devSync.lastCheckedUsed = wRace.dev.usedCursor := by
        dsimp only [devSync, stepPackedDevice]
        unfold stepPackedQueue
        have hnotReset : (PackedQueueAction.checkUsedNotify reenabledRing.driverEventMode reenabledRing.driverEventOff != .resetQueue) = true := rfl
        simp [hnotReset, hinvR.no_fault.1, hinv_reen.drv_event_ok]
      have hcfg_aR : devAfter.cfg = wRace.dev.cfg := hcfg_a.trans hsync_cfg
      exact packedDevCheckUsedNotify_armed_fires pol ram reenabledRing devAfter hnr
        (by rw [hcfg_aR]; exact hinv_reen.drv_event_ok)
        (by rw [hsig_a, hsync_sig, hinvR.dev_used_eq, hcfg_aR]; exact packedPos_wf hszR _)
        hpos_a hnext_a
        (by
          dsimp only [reenabledRing, rearmMode]
          cases w0.drv.cfg.features.eventIdx
          · exact Or.inl rfl
          · exact Or.inr ⟨rfl, by rw [hcur_eq, ← hsync_sig, ← hsig_a]⟩)
    · rw [ite_eq_right hrechk]
      have hfuel2 : ({ wRace with ring := reenabledRing }).completedSlots -
          ({ wRace with ring := reenabledRing }).consumedSlots ≤
          ({ wRace with ring := reenabledRing }).drv.cfg.size := by
        dsimp only
        rw [hinvR.cfg_eq]
        have := hinvR.u_le_a; have := hinvR.a_le_p; have := hinvR.p_le_cap; omega
      have hdrain2 := packedCoupled_drainAllUsed_drains_to_empty hinv_reen hfuel2
      dsimp only at hdrain2
      rw [hdrvR] at hdrain2
      cases hd2 : packedDrvDrainAllUsed drv1.cfg.size reenabledRing drv1 with
      | mk drv2 batch2 =>
        rw [hd2] at hdrain2
        dsimp only at hdrain2 ⊢
        rcases hdrain2 with ⟨_, hdrv2_cur, hnone2, hinv2⟩
        let finalRing : PackedSharedRing := {
          reenabledRing with
          driverEventMode := rearmMode
          driverEventOff  := drv2.usedCursor
        }
        have hnone_f : packedDrvConsumeUsed finalRing drv2 = none := by
          unfold packedDrvConsumeUsed at hnone2 ⊢
          exact hnone2
        have hparam_f : packedDevCheckEventParamsOk wRace.dev.cfg.features wRace.dev.cfg.size
            finalRing.driverEventMode finalRing.driverEventOff = true := by
          dsimp only [finalRing]
          rw [hdrv2_cur, hinvR.dev_used_eq]
          exact hrearm_param _
        have hinv_final : PackedCoupledInv pol ram
            { wRace with ring := finalRing, drv := drv2, consumedSlots := wRace.completedSlots } := by
          rcases hinv2.witness with ⟨wit2⟩
          exact { hinv2 with
            drv_event_ok := hparam_f
            witness := ⟨{ wit2 with
              completed_ok := wit2.completed_ok
              unpopped_ok := by
                apply PackedUnpoppedListOk_ring_congr hszR wit2.unpopped_ok
                · intro p hp; exact hp
                · intro _ _ _; rfl
                · intro _ _ _; rfl }⟩
          }
        refine ⟨hdrv2_cur, hnone_f, rfl, hdrv2_cur, hinv_final, ?_⟩
        intro devAfter hnr hcfg_a hsig_a hpos_a hnext_a
        let devSync := (stepPackedDevice pol ram finalRing wRace.dev .checkUsedNotify).2.1
        have hsync_cfg : devSync.cfg = wRace.dev.cfg :=
          stepPackedDevice_cfg pol ram finalRing wRace.dev .checkUsedNotify
        have hsync_sig : devSync.lastCheckedUsed = wRace.dev.usedCursor := by
          dsimp only [devSync, stepPackedDevice]
          unfold stepPackedQueue
          have hnotReset : (PackedQueueAction.checkUsedNotify finalRing.driverEventMode finalRing.driverEventOff != .resetQueue) = true := rfl
          simp [hnotReset, hinvR.no_fault.1, hparam_f]
        have hcfg_aR : devAfter.cfg = wRace.dev.cfg := hcfg_a.trans hsync_cfg
        exact packedDevCheckUsedNotify_armed_fires pol ram finalRing devAfter hnr
          (by rw [hcfg_aR]; exact hparam_f)
          (by rw [hsig_a, hsync_sig, hinvR.dev_used_eq, hcfg_aR]; exact packedPos_wf hszR _)
          hpos_a hnext_a
          (by
            dsimp only [finalRing, rearmMode]
            cases w0.drv.cfg.features.eventIdx
            · exact Or.inl rfl
            · exact Or.inr ⟨rfl, by rw [hdrv2_cur, ← hsync_sig, ← hsig_a]⟩)

/-! ## 7. Constructive Non-Power-of-Two Multi-Lap Closed-Loop Packed Witness -/

/-- **Constructive Packed Closed-Loop Witness (`size = 3`, `> 2 * size` Multi-Lap + Wrap Chain +
    Indirect + Out-of-Order Completion under `QueuePolicy.oasisStrict`)**:
    Executes a closed-loop trace over a **non-power-of-two** Packed Virtqueue (`size = 3`) spanning
    `7 > 2 * 3` descriptor slots (crossing **both** `wrapCounter = true → false` and `false → true`!):
    1. Publishes a 2-slot direct scatter-gather chain (`bufferId = 10`, slots `0, 1`) and a 1-slot
       `VIRTIO_F_INDIRECT_DESC` request (`bufferId = 20`, slot `2`, wrapping `availCursor` to `⟨0, false⟩`),
    2. Checks & sends Driver kick `(notifOff = 0, notifWrap = false)` (`checkPackedNotifyPayload = true`),
    3. Device pops both requests and completes `bufferId = 20` **FIRST** (out of order at `⟨0, true⟩`),
       then completes `bufferId = 10` (`slotCount = 2`, skipping slot `2` and wrapping `usedCursor` to `⟨0, false⟩`),
    4. Driver consumes both completions (advancing `drv.usedCursor` to `⟨0, false⟩`),
    5. Publishes a 2-slot chain (`bufferId = 30`, slots `0, 1` under `wrapCounter = false`) followed by a
       **wrap-boundary** 2-slot chain (`bufferId = 40`, slots `2` under `false` and `0` under `true`!)
       after reclaiming `bufferId = 30`, advancing all 4 cursors to `packedPos 3 7 = ⟨1, true⟩` (`7` slots
       processed, full reclamation, `needsReset = false`)! -/
@[oasis_helper] theorem witness_packed_coupled_non_pow2_multilap_ooo :
    let cfg : VqConfig := {
      size := 3
      features := { ringPacked := true, eventIdx := true, indirectDesc := true }
      descAddr := 0x1000
      driverAreaAddr := 0x2000
      deviceAreaAddr := 0x3000
    }
    let ram : RamLayout := { ranges := [⟨0, 0x100000⟩] }
    let trace : List PackedCoupledAction := [
      -- Lap 1 (`wrapCounter = true`, slots 0..2 -> wraps to `(0, false)`):
      .drvPublishDirect 10 [⟨0x10000, 32⟩] [⟨0x20000, 128⟩],          -- 2 slots (0, 1)
      .drvPublishIndirect 20 0x40000 [⟨0x50000, 64⟩] [⟨0x60000, 96⟩], -- 1 slot  (2) -> availCursor = (0, false)
      .drvCheckAndKick false,
      .devPopAvail,
      .devPopAvail,
      -- Out-of-order completion: complete 1-slot `id = 20` first, then 2-slot `id = 10`!
      .devCompleteById 20 40,
      .devCompleteById 10 80,
      .drvConsumeUsed,
      .drvConsumeUsed,
      -- Lap 2 (`wrapCounter = false`, slots 3..4):
      .drvPublishDirect 30 [⟨0x70000, 16⟩] [⟨0x80000, 64⟩],           -- 2 slots (0, 1 under false) -> pos 5 = (2, false)
      .devPopAvail,
      .devCompleteHead 24,
      .drvConsumeUsed,
      -- Wrap-spanning 2-slot chain across slot 2 (`false`) -> slot 0 (`true` = Lap 3!):
      .drvPublishDirect 40 [⟨0x90000, 32⟩] [⟨0xA0000, 64⟩],           -- 2 slots (2@false, 0@true) -> pos 7 = (1, true)
      .drvCheckAndKick false,
      .devPopAvail,
      .devCompleteHead 52,
      .drvConsumeUsed
    ]
    let (wFinal, _) := runPackedCoupledTrace QueuePolicy.oasisStrict ram (initPackedCoupledWorld cfg) trace
    cfg.packedWF ram = true ∧
    wFinal.dev.needsReset = false ∧
    wFinal.publishedSlots = 7 ∧
    wFinal.poppedSlots = 7 ∧
    wFinal.completedSlots = 7 ∧
    wFinal.consumedSlots = 7 ∧
    wFinal.drv.availCursor = { index := 1, wrapCounter := true } ∧
    wFinal.dev.usedCursor  = { index := 1, wrapCounter := true } ∧
    wFinal.drv.usedCursor  = { index := 1, wrapCounter := true } ∧
    wFinal.drv.activeReqs = [] ∧
    wFinal.dev.deviceOwnedSlots = [] ∧
    stepPackedCoupled QueuePolicy.oasisStrict ram wFinal .resetAll =
      (initPackedCoupledWorld cfg, .resetDone) := by
  decide

/-- §2.8.17 (`packed.sg.ring_space_before_publish`): Whenever `packedDrvPublishDirect` succeeds,
    its upfront space check enforces `req.slotCount > 0`,
    `drv.usedSlotsInRing + req.slotCount ≤ drv.cfg.size`, and
    `packedDrvSpaceBeforePublishOk drv.cfg.size drv.usedSlotsInRing req.slotCount = true`. -/
@[model_check "packed.sg.ring_space_before_publish", oasis_helper]
theorem packedDrvPublishDirect_space_before_publish
    {pol : QueuePolicy} {ram : RamLayout}
    {ring ring' : PackedSharedRing} {drv drv' : PackedDriverState}
    {bufferId : Nat} {readable writable : List GuestRange} {req : PackedDrvActiveReq}
    (hpub : packedDrvPublishDirect pol ram ring drv bufferId readable writable =
      some (ring', drv', req)) :
    req.slotCount > 0 ∧
    drv.usedSlotsInRing + req.slotCount ≤ drv.cfg.size ∧
    packedDrvSpaceBeforePublishOk drv.cfg.size drv.usedSlotsInRing req.slotCount = true := by
  unfold packedDrvPublishDirect at hpub
  let segs := readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))
  let slotCount := segs.length
  dsimp only at hpub
  by_cases hg1 : (drv.cfg.size == 0 || decide (drv.cfg.size > MAX_QUEUE_SIZE) ||
      decide (drv.availCursor.index ≥ drv.cfg.size) || decide (bufferId ≥ U16_MOD)) = true
  · rw [ite_eq_left hg1] at hpub; cases hpub
  · rw [ite_eq_right hg1] at hpub
    by_cases hg2 : (!packedDrvSpaceBeforePublishOk drv.cfg.size drv.usedSlotsInRing slotCount) = true
    · rw [ite_eq_left hg2] at hpub; cases hpub
    · rw [ite_eq_right hg2] at hpub
      by_cases hg3 : (drv.activeReqs.length ≥ drv.cfg.size ||
          drv.activeReqs.any (fun r => r.bufferId == bufferId)) = true
      · rw [ite_eq_left hg3] at hpub; cases hpub
      · rw [ite_eq_right hg3] at hpub
        by_cases hg4 : (!packedDrvBufferPolicyOk pol ram drv.cfg drv.activeReqs slotCount
            readable writable none) = true
        · rw [ite_eq_left hg4] at hpub; cases hpub
        · rw [ite_eq_right hg4] at hpub
          injection hpub with hp1
          injection hp1 with _ hp2
          injection hp2 with _ hreq
          have hsp : packedDrvSpaceBeforePublishOk drv.cfg.size drv.usedSlotsInRing req.slotCount = true := by
            rw [← hreq]
            revert hg2
            cases packedDrvSpaceBeforePublishOk drv.cfg.size drv.usedSlotsInRing slotCount <;> simp
          have hbounds := hsp
          unfold packedDrvSpaceBeforePublishOk at hbounds
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbounds
          exact ⟨hbounds.2, hbounds.1, hsp⟩

/-- §2.8.17 (`packed.sg.ring_space_before_publish`): Whenever `packedDrvPublishDirect` publishes
    a descriptor list, the ring has enough free space for the entire list before making the first
    descriptor available. -/
@[oasis "packed.sg.ring_space_before_publish" obligation]
theorem packedDrvPublishDirect_has_ring_space
    {pol : QueuePolicy} {ram : RamLayout}
    {ring ring' : PackedSharedRing} {drv drv' : PackedDriverState}
    {bufferId : Nat} {readable writable : List GuestRange} {req : PackedDrvActiveReq}
    (hpub : packedDrvPublishDirect pol ram ring drv bufferId readable writable =
      some (ring', drv', req)) :
    drv.usedSlotsInRing + req.slotCount ≤ drv.cfg.size :=
  (packedDrvPublishDirect_space_before_publish hpub).2.1

/-- §2.8.17 (`packed.sg.ring_space_before_publish`): Given sufficient upfront ring space and
    valid driver-local inputs, `packedDrvPublishDirect` publishes the entire descriptor list in
    one driver step without depending on the device to use more descriptors. -/
@[oasis "packed.sg.ring_space_before_publish" obligation]
theorem packedDrvPublishDirect_completes_without_device
    (pol : QueuePolicy) (ram : RamLayout) (ring : PackedSharedRing) (drv : PackedDriverState)
    (bufferId : Nat) (readable writable : List GuestRange)
    (hsz_pos : 0 < drv.cfg.size)
    (hsz_le : drv.cfg.size ≤ MAX_QUEUE_SIZE)
    (hcur : drv.availCursor.index < drv.cfg.size)
    (hact_lt : drv.activeReqs.length < drv.cfg.size)
    (hbid_u16 : bufferId < U16_MOD)
    (hbid_fresh : bufferId ∉ drv.activeReqs.map (fun r => r.bufferId))
    (hne : 0 < readable.length + writable.length)
    (hspace : drv.usedSlotsInRing + (readable.length + writable.length) ≤ drv.cfg.size)
    (hbuf : packedDrvBufferPolicyOk pol ram drv.cfg drv.activeReqs
              (readable.length + writable.length) readable writable none = true) :
    ∃ ring' drv' req,
      packedDrvPublishDirect pol ram ring drv bufferId readable writable =
        some (ring', drv', req) := by
  unfold packedDrvPublishDirect
  have hlen_segs : (readable.map (fun r => (r, false)) ++ writable.map (fun w => (w, true))).length =
      readable.length + writable.length := by simp
  have hg1 : (drv.cfg.size == 0 || decide (drv.cfg.size > MAX_QUEUE_SIZE) ||
      decide (drv.availCursor.index ≥ drv.cfg.size) || decide (bufferId ≥ U16_MOD)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]
    exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  have hg2 : (!packedDrvSpaceBeforePublishOk drv.cfg.size drv.usedSlotsInRing
      (readable.length + writable.length)) = false := by
    simp [packedDrvSpaceBeforePublishOk, hspace, hne]
  have hg3 : (decide (drv.activeReqs.length ≥ drv.cfg.size) ||
      drv.activeReqs.any (fun r => r.bufferId == bufferId)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, List.any_eq_false]
    refine ⟨by omega, ?_⟩
    intro r hr heq
    have heq' : r.bufferId = bufferId := beq_iff_eq.mp heq
    exact hbid_fresh (heq' ▸ List.mem_map_of_mem hr)
  have hg4 : (!packedDrvBufferPolicyOk pol ram drv.cfg drv.activeReqs
      (readable.length + writable.length) readable writable none) = false := by
    simp [hbuf]
  simp only [hlen_segs, hg1, hg2, hg3, hg4, Bool.false_eq_true, ↓reduceIte]
  exact ⟨_, _, _, rfl⟩

/-- §2.8.12 (`packed.ring.processing_and_completion_order`): Whenever `stepPackedDevice` pops
    the next available chain under `PackedCoupledInv` (`.popAvail` returning `.popped ireq`),
    it consumes `ireq.slotCount > 0` slots starting at `w.dev.availCursor`, advances
    `dev'.availCursor` by `ireq.slotCount`, and appends `ireq` to `w.dev.inFlight`. -/
@[oasis_helper] theorem stepPackedDevice_popAvail_preserves_order
    {pol : QueuePolicy} {ram : RamLayout} {w : PackedCoupledWorld}
    {ring' : PackedSharedRing} {dev' : PackedDevState} {ireq : PackedInFlightReq}
    (hinv : PackedCoupledInv pol ram w)
    (hpop : stepPackedDevice pol ram w.ring w.dev .popAvail = (ring', dev', .popped ireq)) :
    ireq.slotCount > 0 ∧
    dev'.availCursor = w.dev.availCursor.advance w.dev.cfg.size ireq.slotCount ∧
    dev'.inFlight = w.dev.inFlight ++ [ireq] := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hinf_eq : dev'.inFlight = w.dev.inFlight ++ [ireq] := by
    have hpop' := hpop
    unfold stepPackedDevice at hpop'
    dsimp only at hpop'
    unfold stepPackedQueue at hpop'
    have hnr : (PackedQueueAction.popAvail (indexedDescs w.ring.descRing)
        (lookupIndTable w.ring.indTables w.dev.availCursor.index) != .resetQueue &&
        w.dev.needsReset) = false := by simp [hinv.no_fault.1]
    rw [ite_eq_right (by simp [hnr])] at hpop'
    dsimp only at hpop'
    cases hspec : packedChainSpecWithIndirect pol.chainPolicy w.dev.cfg ram
        (oracleOfPackedList (indexedDescs w.ring.descRing))
        (oracleOfPackedList (lookupIndTable w.ring.indTables w.dev.availCursor.index))
        w.dev.availCursor with
    | error _ => rw [hspec] at hpop'; cases hpop'
    | ok opt =>
      cases opt with
      | none => rw [hspec] at hpop'; cases hpop'
      | some vc =>
        rw [hspec] at hpop'
        dsimp only at hpop'
        split at hpop' <;> try cases hpop'
        split at hpop' <;> try cases hpop'
        split at hpop' <;> try cases hpop'
        split at hpop'
        · cases hpop'
        · split at hpop' <;> try cases hpop'
          split at hpop' <;> try cases hpop'
          rfl
  have hinF : ireq ∈ dev'.inFlight := by
    rw [hinf_eq]
    exact List.mem_append_right _ List.mem_cons_self
  have hstep1 := packedPopAvail_preserves_inv hinv
  dsimp only [stepPackedCoupled] at hstep1
  rw [hpop] at hstep1
  dsimp only at hstep1
  have hinv1 := hstep1.1
  rcases hinv1.witness with ⟨wit1⟩
  have hmem1 : ireq ∈ wit1.inFlightPairs.map Prod.snd := by
    have hinf := wit1.inflight_eq
    dsimp only at hinf
    rw [← hinf]
    exact hinF
  rcases List.mem_map.mp hmem1 with ⟨pair, hp_mem, rfl⟩
  have hpos : pair.2.slotCount > 0 := by
    have hmatch := wit1.inflight_match pair hp_mem
    have hp1_act : pair.1 ∈ w.drv.activeReqs := (wit1.active_mem pair.1).mpr
      (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨pair, hp_mem, rfl⟩)))
    have hv := (wit1.reqs_valid pair.1 hp1_act).1
    omega
  have hcur : dev'.availCursor = w.dev.availCursor.advance w.dev.cfg.size pair.2.slotCount := by
    have hcfg : dev'.cfg = w.dev.cfg := hinv1.cfg_eq.symm.trans hinv.cfg_eq
    have hda := hinv1.dev_avail_eq
    dsimp only at hda
    rw [hda, hcfg, hinv.dev_avail_eq, ← packedPos_advance]
  exact ⟨hpos, hcur, hinf_eq⟩

/-- §2.8.12 (`packed.ring.processing_and_completion_order`): Whenever `stepPackedDevice` pops
    an available chain, the popped request's head descriptor starts at `dev.availCursor.index`. -/
@[oasis "packed.ring.processing_and_completion_order" obligation]
theorem stepPackedDevice_popAvail_starts_in_ring_order
    {pol : QueuePolicy} {ram : RamLayout}
    {ring ring' : PackedSharedRing} {dev dev' : PackedDevState} {ireq : PackedInFlightReq}
    (hpop : stepPackedDevice pol ram ring dev .popAvail = (ring', dev', .popped ireq)) :
    ireq.headSlot = dev.availCursor.index := by
  unfold stepPackedDevice at hpop
  dsimp only at hpop
  unfold stepPackedQueue at hpop
  cases hnr : dev.needsReset
  · simp only [hnr, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hpop
    cases hspec : packedChainSpecWithIndirect pol.chainPolicy dev.cfg ram
        (oracleOfPackedList (indexedDescs ring.descRing))
        (oracleOfPackedList (lookupIndTable ring.indTables dev.availCursor.index))
        dev.availCursor with
    | error _ => rw [hspec] at hpop; cases hpop
    | ok opt =>
      cases opt with
      | none => rw [hspec] at hpop; cases hpop
      | some vc =>
        rw [hspec] at hpop
        dsimp only at hpop
        split at hpop <;> try cases hpop
        split at hpop <;> try cases hpop
        split at hpop <;> try cases hpop
        split at hpop
        · cases hpop
        · split at hpop <;> try cases hpop
          split at hpop <;> try cases hpop
          rfl
  · simp [hnr] at hpop

/-- §2.8.15, §2.8.16 (`packed.desc.ownership_transitions`): Across a coupled Packed Driver
    publish → Device pop → Device completion sequence (`stepPackedCoupled`), publishing a
    non-empty chain (`sc > 0`) transitions `w.drv.availCursor` from unavailable
    (`isAvailable = false`) to available (`isAvailable = true`), and completing the head in-flight
    request marks `usedAt` used (`packedDescIsUsed = true`). `w.drv.availCursor` and `usedAt` need
    not be the same slot. -/
@[model_check "packed.desc.ownership_transitions", oasis_helper]
theorem stepPackedCoupled_slot_ownership_cycle
    {pol : QueuePolicy} {ram : RamLayout} {w w1 w2 w3 : PackedCoupledWorld}
    {bufferId bytesWritten bid sc bid' written : Nat}
    {readable writable : List GuestRange}
    {ireq : PackedInFlightReq} {usedAt : PackedIndex}
    (hinv : PackedCoupledInv pol ram w)
    (hpub : stepPackedCoupled pol ram w (.drvPublishDirect bufferId readable writable) =
      (w1, .drvPublished bid sc))
    (hpop : stepPackedCoupled pol ram w1 .devPopAvail = (w2, .devStep (.popped ireq)))
    (hcomp : stepPackedCoupled pol ram w2 (.devCompleteHead bytesWritten) =
      (w3, .devStep (.completed bid' written usedAt))) :
    sc > 0 ∧
    (w.ring.descRing[w.drv.availCursor.index]?).map (·.isAvailable w.drv.availCursor.wrapCounter) = some false ∧
    (w1.ring.descRing[w.drv.availCursor.index]?).map (·.isAvailable w.drv.availCursor.wrapCounter) = some true ∧
    (w3.ring.descRing[usedAt.index]?).map (packedDescIsUsed · usedAt.wrapCounter) = some true := by
  have ⟨hsz, _⟩ := packedWF_size_bounds hinv.wf
  have hpub_extract : ∃ ring1 drv1 req,
      packedDrvPublishDirect pol ram w.ring w.drv bufferId readable writable = some (ring1, drv1, req) ∧
      w1 = { w with ring := ring1, drv := drv1, publishedSlots := w.publishedSlots + req.slotCount } ∧
      sc = req.slotCount := by
    unfold stepPackedCoupled at hpub
    dsimp only at hpub
    cases h : packedDrvPublishDirect pol ram w.ring w.drv bufferId readable writable with
    | none => rw [h] at hpub; cases hpub
    | some triple =>
      rcases triple with ⟨ring1, drv1, req⟩
      rw [h] at hpub
      dsimp only at hpub
      injection hpub with hw1 hout1
      injection hout1 with _ hsc
      exact ⟨ring1, drv1, req, rfl, hw1.symm, hsc.symm⟩
  rcases hpub_extract with ⟨ring1, drv1, req, hpub0, hw1_eq, hsc_eq⟩
  have ⟨hpos_sc, _, _⟩ := packedDrvPublishDirect_space_before_publish hpub0
  have hsc_pos : sc > 0 := hsc_eq ▸ hpos_sc
  have hstep1 := stepPackedCoupled_preserves_inv_and_never_faults pol ram w
    (.drvPublishDirect bufferId readable writable) hinv
  rw [hpub] at hstep1
  have hinv1 := hstep1.1
  have hstep2 := stepPackedCoupled_preserves_inv_and_never_faults pol ram w1 .devPopAvail hinv1
  rw [hpop] at hstep2
  have hinv2 := hstep2.1
  have hpre_unav : (w.ring.descRing[w.drv.availCursor.index]?).map
      (·.isAvailable w.drv.availCursor.wrapCounter) = some false := by
    obtain ⟨d, hd, hab⟩ := hinv.availBit_at_published
    rw [hinv.drv_avail_eq, packedPos_index hsz, hd]
    dsimp only [Option.map]
    congr 1
    unfold PackedDesc.isAvailable
    rw [hab]
    cases (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter <;> simp
  have hpost_av : (w1.ring.descRing[w.drv.availCursor.index]?).map
      (·.isAvailable w.drv.availCursor.wrapCounter) = some true := by
    have hcfg1 : w1.dev.cfg = w.dev.cfg := by rw [hw1_eq]
    have hpub1 : w1.publishedSlots = w.publishedSlots + sc := by rw [hw1_eq, hsc_eq]
    have hcons1 : w1.consumedSlots = w.consumedSlots := by rw [hw1_eq]
    have hcomp1 : w1.completedSlots = w.completedSlots := by rw [hw1_eq]
    have hwin := hinv1.window_avail w.publishedSlots
      (by
        have hpc1 := hinv1.p_le_cap
        have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p
        rw [hcfg1, hcons1] at hpc1
        rw [hcfg1]
        omega)
      (by rw [hcfg1, hpub1]; omega)
      (by rw [hpub1]; omega)
    have hunc := hinv1.uncompleted_used w.publishedSlots
      (by rw [hcomp1]; have := hinv.c_le_u; have := hinv.u_le_a; have := hinv.a_le_p; omega)
      (by rw [hpub1]; omega)
    rw [hcfg1] at hwin hunc
    rw [hinv.drv_avail_eq, packedPos_index hsz]
    cases hget : w1.ring.descRing[w.publishedSlots % w.dev.cfg.size]? with
    | none => rw [hget] at hwin; simp at hwin
    | some d1 =>
      rw [hget] at hwin hunc
      dsimp only [Option.map] at hwin hunc ⊢
      injection hwin with hab
      injection hunc with hub
      congr 1
      unfold PackedDesc.isAvailable
      rw [hab, hub]
      cases (packedPos w.dev.cfg.size w.publishedSlots).wrapCounter <;> simp
  have hcomp_used : (w3.ring.descRing[usedAt.index]?).map
      (packedDescIsUsed · usedAt.wrapCounter) = some true := by
    unfold stepPackedCoupled at hcomp
    cases hinF : w2.dev.inFlight with
    | nil => rw [hinF] at hcomp; cases hcomp
    | cons req0 rest =>
      rw [hinF] at hcomp
      dsimp only at hcomp
      unfold stepPackedDevice at hcomp
      dsimp only at hcomp
      have hcomp_q : ∃ dev', stepPackedQueue pol ram w2.dev
          (.completeUsed req0.bufferId (min bytesWritten req0.writableCap)) =
          (dev', .completed bid' written usedAt) := by
        cases hq : stepPackedQueue pol ram w2.dev
            (.completeUsed req0.bufferId (min bytesWritten req0.writableCap)) with
        | mk dev' out =>
          rw [hq] at hcomp
          cases out with
          | completed bid0 wr0 u0 =>
            injection hcomp with _ hout
            dsimp only at hout
            injection hout with hout'
            injection hout' with h1 h2 h3
            subst h1; subst h2; subst h3
            exact ⟨dev', rfl⟩
          | haltedNeedsReset => cases hcomp
          | spuriousKick => cases hcomp
          | noAvail => cases hcomp
          | popped _ => cases hcomp
          | notified _ => cases hcomp
          | resetDone => cases hcomp
          | faultTriggered _ => cases hcomp
      rcases hcomp_q with ⟨dev', hq_eq⟩
      rw [hq_eq] at hcomp
      dsimp only at hcomp
      injection hcomp with hw3 _
      have hu_eq : usedAt = w2.dev.usedCursor := by
        unfold stepPackedQueue at hq_eq
        have hnr2 : (PackedQueueAction.completeUsed req0.bufferId (min bytesWritten req0.writableCap) !=
            .resetQueue && w2.dev.needsReset) = false := by simp [hinv2.no_fault.1]
        rw [ite_eq_right (by simp [hnr2])] at hq_eq
        dsimp only at hq_eq
        cases hf : w2.dev.inFlight.find? (fun r => r.bufferId == req0.bufferId) with
        | none => rw [hf] at hq_eq; cases hq_eq
        | some r =>
          rw [hf] at hq_eq
          dsimp only at hq_eq
          split at hq_eq <;> try cases hq_eq
          split at hq_eq <;> try cases hq_eq
          split at hq_eq <;> try cases hq_eq
          rfl
      have hsz2 := (packedWF_size_bounds hinv2.wf).1
      have hu_bnd : usedAt.index < w2.ring.descRing.length := by
        rw [hinv2.ring_len, hu_eq, hinv2.dev_used_eq, packedPos_index hsz2]
        exact Nat.mod_lt _ hsz2
      rw [← hw3]
      dsimp only
      rw [List.getElem?_set_self hu_bnd]
      dsimp only [Option.map]
      congr 1
      by_cases hw : written > 0 <;> cases usedAt.wrapCounter <;>
        simp [packedDescIsUsed, packedEncodeUsedFlags, packedClearAvailUsedFlags,
          PackedDesc.availBit, PackedDesc.usedBit, hw] <;> decide
  exact ⟨hsc_pos, hpre_unav, hpost_av, hcomp_used⟩

/-- Negative witness (`packed.flow.lifecycle`, §2.8): `stepPackedCoupled` with
    `PackedCoupledAction.devCompleteById` rejects completing an unknown/not-yet-popped buffer ID
    and rejects out-of-order completion when `VIRTIO_F_IN_ORDER` is negotiated. -/
@[oasis_helper] theorem neg_packed_coupled_out_of_order_and_unknown_id :
    let cfgInOrd : VqConfig := {
      size := 4, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000,
      features := { ringPacked := true, inOrder := true }
    }
    let ram : RamLayout := { ranges := [⟨0x1000, 0x100000⟩] }
    let w0 := initPackedCoupledWorld cfgInOrd
    let (w1, _) := stepPackedCoupled {} ram w0 (.drvPublishDirect 1 [⟨0x10000, 8⟩] [])
    let (w2, _) := stepPackedCoupled {} ram w1 (.drvPublishDirect 2 [⟨0x11000, 8⟩] [])
    let (w3, _) := stepPackedCoupled {} ram w2 .devPopAvail
    let (w4, _) := stepPackedCoupled {} ram w3 .devPopAvail
    (stepPackedCoupled {} ram w0 (.devCompleteById 99 0)).2 = .devIdle ∧
    (stepPackedCoupled {} ram w4 (.devCompleteById 2 0)).2 = .devIdle := by
  decide

end LeanVirtio.Strong
