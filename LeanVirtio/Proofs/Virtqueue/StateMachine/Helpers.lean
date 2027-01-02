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
Lightweight Shared Helpers for Virtqueue State-Machine & Consumer Proofs:
Small reusable lemmas shared across `StateMachine.{Queue,DriverDevice,Split,Packed,Completeness}`
and `Consumer.{Contracts,ContractsAdequacy}`, extracted here to avoid serializing
consumer and device proofs behind the Virtqueue state-machine proof tower.
-/

module

public import LeanVirtio.Spec.Virtqueue.StateMachine.Queue
public import LeanVirtio.Spec.Virtqueue.StateMachine.Driver
public import LeanVirtio.Spec.Virtqueue.StateMachine.Device
public import LeanVirtio.Spec.Virtqueue.Consumer.ByteStream
import LeanVirtio.Proofs.Basic
public import LeanVirtio.Proofs.Virtqueue.Packed.Index
meta import LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio.Strong

open LeanVirtio

@[simp, oasis_helper]
theorem applySplitFault_cfg (st : SplitDevState) (reason : QueueFaultReason) :
    (applySplitFault st reason).cfg = st.cfg := rfl

@[simp, oasis_helper]
theorem applyPackedFault_cfg (st : PackedDevState) (reason : QueueFaultReason) :
    (applyPackedFault st reason).cfg = st.cfg := rfl

/-- Executing the canonical 3-store sequence `emitSplitUsedCommit slot elem newIdx` via
    `applySplitUsedCommit` yields the exact post-commit ring
    `{ ring with usedRing := ring.usedRing.set slot elem, usedIdx := newIdx }`. -/
@[simp, oasis_helper] theorem applySplitUsedCommit_emitSplitUsedCommit_eq
    (ring : SplitSharedRing) (slot : Nat) (elem : UsedElem) (newIdx : BitVec 16) :
    applySplitUsedCommit ring (emitSplitUsedCommit slot elem newIdx) =
      { ring with usedRing := ring.usedRing.set slot elem, usedIdx := newIdx } := by
  unfold applySplitUsedCommit emitSplitUsedCommit
  simp only [List.foldl_cons, List.foldl_nil, applySplitUsedCommitEvent]
  cases hGet : ring.usedRing[slot]? with
  | none =>
    have hGe : ring.usedRing.length ≤ slot := List.getElem?_eq_none_iff.mp hGet
    simp [hGet, List.set_eq_of_length_le hGe]
  | some e =>
    have hLt : slot < ring.usedRing.length := by
      by_cases h : slot < ring.usedRing.length
      · exact h
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at hGet; cases hGet
    have hGet2 : (ring.usedRing.set slot { e with id := elem.id })[slot]? =
        some { e with id := elem.id } := by
      simp [List.getElem?_set_self hLt]
    simp only [hGet2]
    have hSet2 : (ring.usedRing.set slot { e with id := elem.id }).set slot
        { id := elem.id, len := elem.len } = ring.usedRing.set slot elem := by
      cases elem with
      | mk eid elen =>
        simp [List.set_set]
    simp [hSet2]

@[oasis_helper] theorem packedDrvIgnoreUsedNextFlag_preserves_status (d : PackedDesc) (usedWrap : Bool) :
    let sanitized : PackedDesc := { d with flags := packedDrvIgnoreUsedNextFlag d }
    sanitized.isWrite = d.isWrite ∧
    sanitized.availBit = d.availBit ∧
    sanitized.usedBit = d.usedBit ∧
    packedDescIsUsed sanitized usedWrap = packedDescIsUsed d usedWrap := by
  intro sanitized
  have hw : sanitized.isWrite = d.isWrite := by
    dsimp only [PackedDesc.isWrite, sanitized, packedDrvIgnoreUsedNextFlag,
      VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_WRITE]
    rw [BitVec.and_assoc]; congr 2
  have ha : sanitized.availBit = d.availBit := by
    dsimp only [PackedDesc.availBit, sanitized, packedDrvIgnoreUsedNextFlag,
      VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_AVAIL]
    rw [BitVec.and_assoc]; congr 2
  have hu : sanitized.usedBit = d.usedBit := by
    dsimp only [PackedDesc.usedBit, sanitized, packedDrvIgnoreUsedNextFlag,
      VIRTQ_DESC_F_NEXT, VIRTQ_DESC_F_USED]
    rw [BitVec.and_assoc]; congr 2
  refine ⟨hw, ha, hu, ?_⟩
  unfold packedDescIsUsed
  rw [ha, hu]

/-- `packedEncodeAvailFlags` and `packedEncodeUsedFlags` coincide with `Strong.markAvailFlags`
    and `Strong.markUsedFlags`. -/
@[oasis_helper] theorem packedEncodeAvailFlags_eq_markAvailFlags (f : BitVec 16) (w : Bool) :
    packedEncodeAvailFlags f w = markAvailFlags f w := rfl

@[oasis_helper] theorem packedEncodeUsedFlags_eq_markUsedFlags (f : BitVec 16) (w : Bool) :
    packedEncodeUsedFlags f w = markUsedFlags f w := rfl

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


/-- Exact index & prefix extraction via `List.findIdx?` over unique-keyed FIFO lists:
    when `key` is `Nodup` across `(init ++ [last]) ++ rest`, `findIdx? (fun r => key r == key last)`
    returns `some init.length`, `take (init.length + 1) = init ++ [last]`, and
    `drop (init.length + 1) = rest`. -/
@[oasis_helper] theorem findIdx?_key_eq
    {α : Type} (key : α → Nat) (init : List α) (last : α) (rest : List α)
    (hnd : (((init ++ [last]) ++ rest).map key).Nodup) :
    ((init ++ [last]) ++ rest).findIdx? (fun r => key r == key last) = some init.length ∧
    ((init ++ [last]) ++ rest).take (init.length + 1) = init ++ [last] ∧
    ((init ++ [last]) ++ rest).drop (init.length + 1) = rest := by
  induction init with
  | nil =>
    simp [List.findIdx?_cons]
  | cons x tl ih =>
    have hnd' := hnd
    simp only [List.cons_append, List.map_cons, List.nodup_cons, List.mem_map] at hnd'
    have hne : (key x == key last) = false := by
      apply beq_false_of_ne
      intro heq
      exact hnd'.1 ⟨last, by simp, heq.symm⟩
    have hih : (((tl ++ [last]) ++ rest).map key).Nodup := by
      simpa [List.cons_append] using hnd'.2
    obtain ⟨hf, ht, hd⟩ := ih hih
    have hcons : ((x :: tl ++ [last]) ++ rest) = x :: ((tl ++ [last]) ++ rest) := by
      simp [List.cons_append]
    rw [hcons]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.findIdx?_cons, hne, hf]
      simp
    · rw [List.length_cons, List.take_succ_cons, ht]
      rfl
    · rw [List.length_cons, List.drop_succ_cons, hd]

/-- Helper decomposing any non-empty `xs.take n` (`1 ≤ n ≤ xs.length`) into `init ++ [xs[n - 1]]`. -/
@[oasis_helper] theorem take_eq_init_append_getElem {α : Type} (xs : List α) (n : Nat)
    (hpos : 1 ≤ n) (hle : n ≤ xs.length) :
    ∃ init,
      xs.take n = init ++ [xs[n - 1]'(by omega)] ∧
      xs = (init ++ [xs[n - 1]'(by omega)]) ++ xs.drop n ∧
      (init ++ [xs[n - 1]'(by omega)]).length = n := by
  induction n generalizing xs with
  | zero => omega
  | succ n' ih =>
    cases xs with
    | nil => simp at hle
    | cons x tl =>
      cases n' with
      | zero =>
        exact ⟨[], rfl, rfl, rfl⟩
      | succ m =>
        obtain ⟨i', ht', hs', hlen'⟩ := ih tl (by omega) (by simp at hle; omega)
        simp only [Nat.add_sub_cancel] at ht' hs' hlen' ⊢
        refine ⟨x :: i', ?_, ?_, ?_⟩
        · simp [List.take_succ_cons, ht']
        · simp only [List.cons_append, List.drop_succ_cons, List.getElem_cons_succ]
          exact congrArg (x :: ·) hs'
        · simp only [List.cons_append, List.length_cons]
          exact congrArg Nat.succ hlen'


/-- Contiguous span writes (`writeSpan mem base vals`) leave `readByteStream mem rs` completely
    unchanged whenever `⟨base, vals.length⟩` is disjoint from every segment in `rs`. -/
@[oasis_helper] theorem writeSpan_preserves_readByteStream_disjoint
    (mem : GuestByteMem) (base : Nat) (vals : List UInt8) (rs : List GuestRange)
    (hdisj : ∀ r ∈ rs, GuestRange.disjoint ⟨base, vals.length⟩ r) :
    readByteStream (writeSpan mem base vals) rs = readByteStream mem rs := by
  unfold readByteStream
  apply List.map_congr_left
  intro a ha
  rw [mem_flatRanges_iff] at ha
  rcases ha with ⟨r, hr, ha_r⟩
  rw [GuestRange.mem_flat_iff] at ha_r
  have hd := hdisj r hr
  unfold writeSpan
  have hout : ¬ (base ≤ a ∧ a < base + vals.length) := by
    intro hin
    exact GuestRange.disjoint_not_both_contain hd hin ha_r
  simp [hout]


end LeanVirtio.Strong

namespace LeanVirtio

@[oasis_helper] theorem readBytesAt_writeSpan_eq (mem : GuestByteMem) (base : Nat)
    (vals : List UInt8) :
    readBytesAt (writeSpan mem base vals) base vals.length = vals := by
  apply List.ext_getElem
  · simp [readBytesAt]
  · intro i hi1 hi2
    simp only [readBytesAt, List.length_map, List.length_range] at hi1
    simp only [readBytesAt, List.getElem_map, List.getElem_range, writeSpan]
    have hIn : base ≤ base + i ∧ base + i < base + vals.length := by omega
    simp [hIn]

@[oasis_helper] theorem readBytesAt_writeSpan_disjoint (mem : GuestByteMem)
    (base addr len : Nat) (vals : List UInt8)
    (hDisj : GuestRange.disjoint ⟨base, vals.length⟩ ⟨addr, len⟩) :
    readBytesAt (writeSpan mem base vals) addr len =
      readBytesAt mem addr len := by
  apply List.ext_getElem
  · simp [readBytesAt]
  · intro i hi1 hi2
    simp only [readBytesAt, List.length_map, List.length_range] at hi1
    simp only [readBytesAt, List.getElem_map, List.getElem_range, writeSpan]
    have hOut : ¬ (base ≤ addr + i ∧ addr + i < base + vals.length) := by
      rcases hDisj with h0 | h0 | hL | hR <;> dsimp only at * <;> omega
    simp [hOut]

@[oasis_helper] theorem disjoint_of_containsRange {super1 super2 sub1 sub2 : GuestRange}
    (hDisj : super1.disjoint super2)
    (h1 : super1.containsRange sub1)
    (h2 : super2.containsRange sub2) :
    sub1.disjoint sub2 := by
  rcases h1 with h1z | ⟨h1l, h1r⟩
  · exact Or.inl h1z
  · rcases h2 with h2z | ⟨h2l, h2r⟩
    · exact Or.inr (Or.inl h2z)
    · rcases hDisj with hs1z | hs2z | hs12 | hs21
      · left; omega
      · right; left; omega
      · right; right; left; omega
      · right; right; right; omega

end LeanVirtio
