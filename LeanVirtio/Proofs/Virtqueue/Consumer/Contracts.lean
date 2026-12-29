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
# Phase 1b: Device-Queue Consumer Contract Proofs & Witnesses (§2.7.4, §2.7.5, §2.7.6, §2.7.8, §2.8)

Proves bidirectional `iff` equivalences between all executable consumer checkers and their
declarative specifications, establishes the four Phase 1b target theorems (plus Packed counterparts):
1. `T_consumer_write_and_bounds_enforced` (§2.7.5.1, §2.8.15)
2. `T_consumer_used_len_sound` & `T_packed_consumer_used_len_sound` (§2.7.8.2, §2.7.8.3, §2.8.3, §2.8.4)
3. `T_consumer_device_framing_independent` (§2.7.4.1)
4. `T_consumer_adversarial_bounded_and_live` & `T_packed_consumer_adversarial_bounded_and_live` (§2.7.5, §2.7.6.1, §2.8.12)
and provides constructive positive and single-violation negative witnesses.
-/

module

public import LeanVirtio.Spec.Virtqueue.Consumer.Contracts
meta import LeanVirtio.Spec.Virtqueue.Consumer.Contracts
import all LeanVirtio.Spec.Virtqueue.Consumer.Contracts
public import LeanVirtio.Proofs.Virtqueue.Consumer
import all LeanVirtio.Proofs.Virtqueue.Consumer
public import LeanVirtio.Proofs.Virtqueue.StateMachine.Completeness
import all LeanVirtio.Proofs.Virtqueue.StateMachine.Completeness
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
import all LeanVirtio.Spec.Virtqueue.Consumer.WorkerTrace
import all LeanVirtio.Spec.Virtqueue.Ordering.Contract
import all LeanVirtio.Spec.Virtqueue.Ordering.Split
import all LeanVirtio.Spec.Virtqueue.Ordering.Packed
import all LeanVirtio.Proofs.Virtqueue.StateMachine.DriverDevice

@[expose] public section

namespace LeanVirtio

/-! ## 1. Helper Lemmas for `writeConsumerBytes` Framing -/

@[oasis_helper] theorem writeConsumerBytes_eq_writeBytes (m : ByteMem) (addrs : List Nat) (vals : List UInt8) :
    writeConsumerBytes m addrs vals = Strong.writeBytes m addrs vals := by
  induction addrs generalizing m vals with
  | nil => simp [writeConsumerBytes, Strong.writeBytes]
  | cons a as ih =>
    cases vals with
    | nil => simp [writeConsumerBytes, Strong.writeBytes]
    | cons v vs =>
      simp only [writeConsumerBytes, Strong.writeBytes]
      exact ih (writeByte m a v) vs

@[oasis_helper] theorem writeConsumerBytes_frame (m : ByteMem) (addrs : List Nat) (vals : List UInt8) (a : Nat)
    (h : a ∉ addrs) : writeConsumerBytes m addrs vals a = m a := by
  rw [writeConsumerBytes_eq_writeBytes]
  exact Strong.writeBytes_frame m addrs vals a h

@[oasis_helper] theorem writeConsumerBytes_prefix_frame (m : ByteMem) (addrs : List Nat) (vals : List UInt8) (a : Nat)
    (h : a ∉ addrs.take vals.length) : writeConsumerBytes m addrs vals a = m a := by
  induction addrs generalizing m vals with
  | nil => simp [writeConsumerBytes]
  | cons b bs ih =>
    cases vals with
    | nil => simp [writeConsumerBytes]
    | cons v vs =>
      simp only [List.length_cons, List.take_succ_cons, List.mem_cons, not_or] at h
      simp only [writeConsumerBytes]
      rw [ih (writeByte m b v) vs h.2]
      simp [writeByte, h.1]

@[oasis_helper] theorem writeConsumerBytes_nodup_drop_frame
    (m : ByteMem) (addrs : List Nat) (payload : List UInt8)
    (h_nodup : addrs.Nodup) {a : Nat} (ha : a ∈ addrs.drop payload.length) :
    writeConsumerBytes m addrs payload a = m a := by
  apply writeConsumerBytes_prefix_frame
  intro h_in_take
  have h_split : addrs.take payload.length ++ addrs.drop payload.length = addrs :=
    List.take_append_drop payload.length addrs
  rw [← h_split, List.nodup_append] at h_nodup
  exact h_nodup.2.2 a h_in_take a ha rfl

/-! ## 2. Target Theorem 1: Write/Discard Permission & `[addr, addr + len)` Bounds (§2.7.5.1, §2.8.15) -/

/-- Bidirectional equivalence between `consumerMemOpCheck` and `ConsumerMemOpValid` (§2.7.5.1, §2.8.15). -/
@[oasis_helper] theorem consumerMemOpCheck_iff (readable writable : List GuestRange) (op : ConsumerMemOp) :
    consumerMemOpCheck readable writable op = true ↔ ConsumerMemOpValid readable writable op := by
  cases op with
  | readRange r =>
    simp [consumerMemOpCheck, ConsumerMemOpValid]
  | writeRange r payload =>
    simp [consumerMemOpCheck, ConsumerMemOpValid]
  | discardRange r =>
    simp [consumerMemOpCheck, ConsumerMemOpValid]

/-- Bidirectional equivalence between `consumerAccessTraceCheck` and `ConsumerAccessTraceValid` (§2.7.5.1, §2.8.15). -/
@[oasis_helper] theorem consumerAccessTraceCheck_iff (readable writable : List GuestRange) (ops : List ConsumerMemOp) :
    consumerAccessTraceCheck readable writable ops = true ↔ ConsumerAccessTraceValid readable writable ops := by
  unfold consumerAccessTraceCheck ConsumerAccessTraceValid
  rw [List.all_eq_true]
  constructor
  · intro h op hop
    exact (consumerMemOpCheck_iff readable writable op).mp (h op hop)
  · intro h op hop
    exact (consumerMemOpCheck_iff readable writable op).mpr (h op hop)

@[oasis_helper] theorem applyConsumerMemOp_frame
    {readable writable : List GuestRange} {op : ConsumerMemOp}
    (h_op : ConsumerMemOpValid readable writable op)
    (m : ByteMem) {a : Nat} (ha : a ∉ flatRanges writable) :
    applyConsumerMemOp m op a = m a := by
  cases op with
  | readRange r =>
    rfl
  | writeRange r payload =>
    simp only [ConsumerMemOpValid] at h_op
    unfold applyConsumerMemOp
    apply writeConsumerBytes_frame
    intro h_in_r
    exact ha (h_op.2 a h_in_r)
  | discardRange r =>
    simp only [ConsumerMemOpValid] at h_op
    unfold applyConsumerMemOp discardConsumerRange
    apply writeConsumerBytes_frame
    intro h_in_r
    exact ha (h_op a h_in_r)

@[oasis_helper] theorem applyConsumerMemTrace_frame
    {readable writable : List GuestRange} {ops : List ConsumerMemOp}
    (h_valid : ConsumerAccessTraceValid readable writable ops)
    (m : ByteMem) {a : Nat} (ha : a ∉ flatRanges writable) :
    applyConsumerMemTrace m ops a = m a := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    have h_head : ConsumerMemOpValid readable writable op := h_valid op List.mem_cons_self
    have h_tail : ConsumerAccessTraceValid readable writable rest :=
      fun x hx => h_valid x (List.mem_cons_of_mem _ hx)
    change applyConsumerMemTrace (applyConsumerMemOp m op) rest a = m a
    rw [ih h_tail (applyConsumerMemOp m op), applyConsumerMemOp_frame h_head m ha]

/-- **Phase 1b Target Theorem 1 (Write-Permission & Declared `[addr, addr + len)` Bounds Enforcement)**:
    Any compliant consumer memory trace (`ConsumerAccessTraceValid readable writable ops`, decided
    by `consumerAccessTraceCheck`):
    1. Keeps every read strictly inside `flatRanges readable` and every write or page-discard
       strictly inside `flatRanges writable` (`[addr, addr + len)` bounds enforcement).
    2. Leaves every byte outside `flatRanges writable` completely unchanged (`applyConsumerMemTrace m ops a = m a`).
    3. Preserves the entire device-readable byte stream `readByteStream _ readable` intact whenever
       `readable` and `writable` are pairwise `GuestRange.disjoint` (§2.7.5.1, §2.8.15). -/
@[oasis_helper] theorem T_consumer_write_and_bounds_enforced
    (readable writable : List GuestRange)
    (ops : List ConsumerMemOp)
    (m : ByteMem)
    (h_valid : ConsumerAccessTraceValid readable writable ops) :
    consumerAccessTraceCheck readable writable ops = true ∧
    (∀ a, a ∉ flatRanges writable → applyConsumerMemTrace m ops a = m a) ∧
    ((∀ r ∈ readable, ∀ w ∈ writable, GuestRange.disjoint r w) →
      readByteStream (applyConsumerMemTrace m ops) readable = readByteStream m readable) ∧
    (∀ r, ConsumerMemOp.readRange r ∈ ops → ∀ a ∈ r.flat, a ∈ flatRanges readable) ∧
    (∀ r bs, ConsumerMemOp.writeRange r bs ∈ ops → ∀ a ∈ r.flat, a ∈ flatRanges writable) ∧
    (∀ r, ConsumerMemOp.discardRange r ∈ ops → ∀ a ∈ r.flat, a ∈ flatRanges writable) := by
  refine ⟨(consumerAccessTraceCheck_iff readable writable ops).mpr h_valid,
          fun a ha => applyConsumerMemTrace_frame h_valid m ha,
          ?_, ?_, ?_, ?_⟩
  · intro h_disj
    unfold readByteStream
    apply List.map_congr_left
    intro a ha_read
    apply applyConsumerMemTrace_frame h_valid m
    intro ha_write
    exact (Strong.T2_pairwise_disjoint_iff_flatRanges_disjoint readable writable).mp
      h_disj a ha_read ha_write
  · intro r hr a ha
    exact h_valid (.readRange r) hr a ha
  · intro r bs hw a ha
    exact (h_valid (.writeRange r bs) hw).2 a ha
  · intro r hd a ha
    exact h_valid (.discardRange r) hd a ha

/-! ## 3. Target Theorem 2: Exact `used.len` Soundness (§2.7.8.2, §2.7.8.3, §2.8.3, §2.8.4) -/

@[model_check "split.used.payload_written_prior_to_idx"]
private theorem splitPayloadWrittenPriorToIdxCheck_iff (writable : List GuestRange)
    (elem : UsedElem) (stores : List SplitConsumerStore) :
    splitPayloadWrittenPriorToIdxCheck writable elem stores = true ↔
      SplitPayloadWrittenPriorToIdx writable elem stores := by
  cases h : splitWritesBeforeIdx stores <;>
    simp [splitPayloadWrittenPriorToIdxCheck, SplitPayloadWrittenPriorToIdx, h]

private theorem writes_before_commit (addrs : List Nat) (bytes : List UInt8)
    (slot : Nat) (elem : UsedElem) (idx : BitVec 16) :
    splitWritesBeforeIdx (List.zipWith SplitConsumerStore.payload addrs bytes ++
      (emitSplitUsedCommit slot elem idx).map SplitConsumerStore.used) =
        some (addrs.take bytes.length) := by
  induction addrs generalizing bytes with
  | nil => cases bytes <;> rfl
  | cons a rest ih =>
    cases bytes with
    | nil => rfl
    | cons b bs => simp [List.zipWith, splitWritesBeforeIdx, ih]

private theorem completion_length {pol : QueuePolicy} {ram : RamLayout}
    {dev dev' : SplitDevState} {headIdx : BitVec 16} {n : Nat} {elem : UsedElem} {flag : Bool}
    (h : stepSplitQueue pol ram dev (.completeUsed headIdx n) = (dev', .completed elem flag)) :
    elem.len.toNat = n := by
  cases (Strong.stepSplitQueue_iff_rel pol ram dev (.completeUsed headIdx n) dev' (.completed elem flag)).mp h with
  | completeUsed_ok _ _ _ _ hlt => exact Nat.mod_eq_of_lt hlt

private theorem run_stores_eq (state : ByteMem × SplitSharedRing) (stores log : List SplitConsumerStore) :
    runSplitConsumerStores state stores log =
      (stores.foldl SplitConsumerStore.apply state, log.reverse ++ stores) := by
  induction stores generalizing state log with
  | nil => simp [runSplitConsumerStores]
  | cons store rest ih => simp [runSplitConsumerStores, ih]

private theorem response_bounds {σ : Type} (c : DeviceConsumer σ) (st : σ) (mem : ByteMem)
    (readable writable : List GuestRange) :
    let response := prepareConsumerResponse c st mem readable writable
    response.payload.length ≤ totalRangeBytes writable ∧
      (response.rejected = true → response.payload = []) := by
  unfold prepareConsumerResponse
  dsimp only
  split
  · exact ⟨Nat.zero_le _, fun _ => rfl⟩
  split
  · exact ⟨Nat.zero_le _, fun _ => rfl⟩
  rename_i ok
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at ok
  exact ⟨Nat.le_of_not_gt ok.1.2, by simp⟩

/-- §2.7.8.2: a Split worker completion writes the entire reported prefix before `used.idx`. -/
@[oasis "split.used.payload_written_prior_to_idx" obligation]
theorem splitConsumer_writes_payload_prior_to_idx {σ : Type} (pol : QueuePolicy) (ram : RamLayout)
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem) (ring : SplitSharedRing)
    (dev : SplitDevState) (req : SplitInFlightReq) {elem : UsedElem} {flag : Bool}
    (h : (completeSplitConsumerWithStores pol ram c st mem ring dev req).outcome = .completed elem flag) :
    SplitPayloadWrittenPriorToIdx req.writable elem
      (completeSplitConsumerWithStores pol ram c st mem ring dev req).stores := by
  simp only [completeSplitConsumerWithStores, run_stores_eq, List.reverse_nil, List.nil_append] at h ⊢
  generalize hr : prepareConsumerResponse c st mem req.readable req.writable = response at h ⊢
  have bounds := response_bounds c st mem req.readable req.writable
  rw [hr] at bounds
  have writes : (if response.rejected then [] else
      List.zipWith SplitConsumerStore.payload (flatRanges req.writable) response.payload) =
      List.zipWith SplitConsumerStore.payload (flatRanges req.writable) response.payload := by
    split
    · rename_i rejected
      simp [bounds.2 rejected]
    · rfl
  rcases hq : stepSplitQueue pol ram dev (.completeUsed req.headIdx response.payload.length) with ⟨dev', out⟩
  rw [hq] at h
  dsimp only at h
  subst out
  simp only [writes, SplitPayloadWrittenPriorToIdx, writes_before_commit, completion_length hq]
  exact ⟨bounds.1, fun _ ha => ha⟩

private theorem fold_payload (mem : ByteMem) (ring : SplitSharedRing) (addrs : List Nat)
    (bytes : List UInt8) :
    (List.zipWith SplitConsumerStore.payload addrs bytes).foldl SplitConsumerStore.apply (mem, ring) =
      (writeConsumerBytes mem addrs bytes, ring) := by
  induction addrs generalizing mem bytes with
  | nil => cases bytes <;> rfl
  | cons a rest ih =>
    cases bytes with
    | nil => rfl
    | cons b bs => exact ih (writeByte mem a b) bs

/-- Forgetting the store order recovers the consumer and device transitions. -/
@[oasis_helper] theorem completeSplitConsumer_eq {σ : Type} (pol : QueuePolicy) (ram : RamLayout)
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem) (ring : SplitSharedRing)
    (dev : SplitDevState) (req : SplitInFlightReq) :
    completeSplitConsumer pol ram c st mem ring dev req =
      let result := execDeviceConsumer c st mem req.readable req.writable
      let (_, _, n, _) := result.tuple
      (result, stepSplitDevice pol ram ring dev (.completeUsed req.headIdx n)) := by
  simp only [completeSplitConsumer, completeSplitConsumerWithStores, run_stores_eq, execDeviceConsumer]
  generalize hr : prepareConsumerResponse c st mem req.readable req.writable = response
  have empty := (response_bounds c st mem req.readable req.writable).2
  rw [hr] at empty
  cases reject : response.rejected
  · simp only [reject, Bool.false_eq_true, ↓reduceIte, List.foldl_append, fold_payload,
      ConsumerResponse.finish, ConsumerExecOutcome.tuple, stepSplitDevice, stepSplitDeviceWithCommitEvents]
    rcases stepSplitQueue pol ram dev (.completeUsed req.headIdx response.payload.length) with ⟨d, out⟩
    cases out <;> rfl
  · simp only [reject, empty reject, ↓reduceIte, List.length_nil, ConsumerResponse.finish,
      ConsumerExecOutcome.tuple, stepSplitDevice, stepSplitDeviceWithCommitEvents]
    rcases stepSplitQueue pol ram dev (.completeUsed req.headIdx 0) with ⟨d, out⟩
    cases out <;> rfl

/-- Bidirectional equivalence between `consumerUsedLenCheck` and `ConsumerUsedLenSound` (§2.7.8.2, §2.8.4). -/
@[oasis_helper] theorem consumerUsedLenCheck_iff (writable : List GuestRange) (payload : List UInt8) (reportedUsedLen : Nat) :
    consumerUsedLenCheck writable payload.length reportedUsedLen = true ↔
      ConsumerUsedLenSound writable payload reportedUsedLen := by
  unfold consumerUsedLenCheck
  constructor
  · intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  · rintro ⟨h1, h2, h3⟩
    simp [h1, h2, h3]

/-- **Phase 1b Target Theorem 2 (Split Used-Length Soundness, §2.7.8.2 & §2.7.8.3)**:
    When a compliant device consumer completes an active Split request `req` after writing
    `payload` via `writeConsumerStream m req.writable payload` with `ConsumerUsedLenSound`:
    1. `stepSplitDevice` publishes `UsedElem` with `elem.len.toNat = payload.length`, satisfying
       `ValidUsedElem` (`elem.len ≤ payload.length ≤ req.writableCap`) and clearing `dev'.inFlight = []`.
    2. Under non-aliasing writable ranges (`(flatRanges req.writable).Nodup`, implied by
       `req.writable.Pairwise GuestRange.disjoint`), the driver's §2.7.8.3 consumption slice
       `splitDrvConsumeUsedBytes elem (readByteStream m' req.writable)` recovers `payload`
       byte-for-byte.
    3. Every byte in `req.writable` beyond `elem.len.toNat` AND every byte in guest RAM outside
       `(flatRanges req.writable).take elem.len.toNat` remains completely unmodified. -/
@[model_check "split.used.len_and_write_bounds", oasis_helper]
theorem T_consumer_used_len_sound
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : SplitSharedRing) (dev : SplitDevState)
    (req : SplitInFlightReq) (m : ByteMem)
    (payload : List UInt8) (reportedUsedLen : Nat)
    (h_active : dev.needsReset = false)
    (h_head_bound : req.headIdx.toNat < dev.cfg.size)
    (h_head : dev.inFlight = [req])
    (h_cap : req.writableCap = totalRangeBytes req.writable)
    (h_nodup : (flatRanges req.writable).Nodup)
    (h_sound : ConsumerUsedLenSound req.writable payload reportedUsedLen) :
    let m' := writeConsumerStream m req.writable payload
    let stepRes := stepSplitDevice pol ram ring dev (.completeUsed req.headIdx reportedUsedLen)
    consumerUsedLenCheck req.writable payload.length reportedUsedLen = true ∧
    (∃ elem : UsedElem,
      stepRes.2.2 = .completed elem true ∧
      elem.id.toNat = req.headIdx.toNat ∧
      elem.len.toNat = payload.length ∧
      ValidUsedElem dev.cfg req.headIdx.toNat payload.length req.writableCap elem ∧
      stepRes.2.1.inFlight = [] ∧
      splitDrvConsumeUsedBytes elem (readByteStream m' req.writable) = payload ∧
      (∀ a ∈ (flatRanges req.writable).drop elem.len.toNat, m' a = m a) ∧
      (∀ a, a ∉ (flatRanges req.writable).take elem.len.toNat → m' a = m a)) := by
  have ⟨h_eq, h_le_cap, h_lt_u32⟩ := h_sound
  subst h_eq
  dsimp only []
  refine ⟨(consumerUsedLenCheck_iff req.writable payload payload.length).mpr h_sound, ?_⟩
  let elem : UsedElem := { id := req.headIdx.zeroExtend 32, len := BitVec.ofNat 32 payload.length }
  have h_len_lt : payload.length < 4294967296 := by
    unfold U32_MOD at h_lt_u32
    exact h_lt_u32
  have h_elem_id : elem.id.toNat = req.headIdx.toNat := by
    simp [elem]
    omega
  have h_elem_len : elem.len.toNat = payload.length := by
    simp only [elem, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt h_len_lt
  have h_not_gt : ¬ (payload.length > req.writableCap) := by omega
  have h_not_ge : ¬ (payload.length ≥ U32_MOD) := by omega
  let usedSlot := if dev.cfg.size == 0 then 0 else dev.nextUsed.toNat % dev.cfg.size
  let dev_expected : SplitDevState := {
    dev with
    nextUsed            := dev.nextUsed + 1
    completedSinceCheck := dev.completedSinceCheck + 1
    inFlight            := []
    usedRing            := (dev.nextUsed.toNat % dev.cfg.size, elem) ::
                             dev.usedRing.filter (fun p => p.1 != dev.nextUsed.toNat % dev.cfg.size)
  }
  let ring_expected : SplitSharedRing := {
    ring with
    usedRing := ring.usedRing.set usedSlot elem
    usedIdx  := dev_expected.nextUsed
  }
  have h_step : stepSplitDevice pol ram ring dev (.completeUsed req.headIdx payload.length) =
      (ring_expected, dev_expected, .completed elem true) := by
    unfold stepSplitDevice stepSplitDeviceWithCommitEvents stepSplitQueue
    simp [h_active, h_head, h_not_gt, h_not_ge, elem, usedSlot, dev_expected, ring_expected,
      Strong.applySplitUsedCommit_emitSplitUsedCommit_eq]
  refine ⟨elem, ?_⟩
  rw [h_step]
  have h_flat_len : payload.length ≤ (flatRanges req.writable).length := by
    rw [flatRanges_length]
    exact h_le_cap
  refine ⟨rfl, h_elem_id, h_elem_len, ?_, rfl, ?_, ?_, ?_⟩
  · exact ⟨h_head_bound, h_elem_id, by omega, by omega⟩
  · unfold splitDrvConsumeUsedBytes readByteStream writeConsumerStream
    rw [h_elem_len, writeConsumerBytes_eq_writeBytes]
    exact Strong.writeBytes_read_prefix_of_nodup m (flatRanges req.writable) payload h_nodup h_flat_len
  · intro a ha
    unfold writeConsumerStream
    rw [h_elem_len] at ha
    exact writeConsumerBytes_nodup_drop_frame m (flatRanges req.writable) payload h_nodup ha
  · intro a ha
    unfold writeConsumerStream
    rw [h_elem_len] at ha
    exact writeConsumerBytes_prefix_frame m (flatRanges req.writable) payload a ha

/-- **Packed Counterpart to Target Theorem 2 (Packed Used-Descriptor `WRITE` Flag & Length Soundness, §2.8.3 & §2.8.4)**:
    When a compliant device consumer completes an active Packed request `req` after writing `payload`
    via `writeConsumerStream m req.writable payload` with `ConsumerUsedLenSound`:
    1. `stepPackedDevice` commits a single used descriptor `usedDesc` at `dev.usedCursor.index` with
       `usedDesc.isWrite = decide (payload.length > 0)` (§2.8.3), `usedDesc.len = payload.length` (§2.8.4),
       and `dev'.inFlight = []`.
    2. Across both `payload = []` (`VIRTQ_DESC_F_WRITE` clear, `len` ignored by drivers per §2.8.4)
       and `payload ≠ []` (`VIRTQ_DESC_F_WRITE` set), `packedDrvConsumeUsedDesc dev.usedCursor.wrapCounter usedDesc`
       recovers `some (req.bufferId, payload.length)`.
    3. Under `(flatRanges req.writable).Nodup`, `(readByteStream m' req.writable).take payload.length = payload`,
       and all unwritten writable tail bytes and outside RAM bytes remain unmodified. -/
@[oasis_helper] theorem T_packed_consumer_used_len_sound
    (pol : QueuePolicy) (ram : RamLayout)
    (ring : PackedSharedRing) (dev : PackedDevState)
    (req : PackedInFlightReq) (m : ByteMem)
    (payload : List UInt8) (reportedUsedLen : Nat)
    (h_active : dev.needsReset = false)
    (h_head : dev.inFlight = [req])
    (h_slot : dev.usedCursor.index < ring.descRing.length)
    (h_cap : req.writableCap = totalRangeBytes req.writable)
    (h_nodup : (flatRanges req.writable).Nodup)
    (h_sound : ConsumerUsedLenSound req.writable payload reportedUsedLen) :
    let m' := writeConsumerStream m req.writable payload
    let stepRes := stepPackedDevice pol ram ring dev (.completeUsed req.bufferId reportedUsedLen)
    consumerUsedLenCheck req.writable payload.length reportedUsedLen = true ∧
    (∃ usedDesc : PackedDesc,
      stepRes.2.2 = .completed req.bufferId payload.length dev.usedCursor ∧
      stepRes.2.1.inFlight = [] ∧
      stepRes.1.descRing[dev.usedCursor.index]? = some usedDesc ∧
      usedDesc.id.toNat = req.bufferId ∧
      usedDesc.len.toNat = payload.length ∧
      usedDesc.isWrite = decide (payload.length > 0) ∧
      packedDrvConsumeUsedDesc dev.usedCursor.wrapCounter usedDesc =
        some (req.bufferId, payload.length) ∧
      (readByteStream m' req.writable).take payload.length = payload ∧
      (∀ a ∈ (flatRanges req.writable).drop payload.length, m' a = m a) ∧
      (∀ a, a ∉ (flatRanges req.writable).take payload.length → m' a = m a)) := by
  have ⟨h_eq, h_le_cap, h_lt_u32⟩ := h_sound
  subst h_eq
  dsimp only []
  refine ⟨(consumerUsedLenCheck_iff req.writable payload payload.length).mpr h_sound, ?_⟩
  have h_not_gt : ¬ (payload.length > req.writableCap) := by omega
  have h_not_ge : ¬ (payload.length ≥ U32_MOD) := by omega
  let usedAt := dev.usedCursor
  let nextUsed := dev.usedCursor.advance dev.cfg.size req.slotCount
  let releasedSlots := packedChainSlots dev.cfg.size dev.usedCursor.index req.slotCount
  let dev_expected : PackedDevState := {
    dev with
    usedCursor          := nextUsed
    completedSinceCheck := dev.completedSinceCheck + req.slotCount
    inFlight            := []
    deviceOwnedSlots    := dev.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
  }
  let writeFlag := if payload.length > 0 then VIRTQ_DESC_F_WRITE else 0#16
  let usedDesc : PackedDesc := {
    addr  := 0#64
    len   := BitVec.ofNat 32 payload.length
    id    := BitVec.ofNat 16 req.bufferId
    flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
  }
  let ring_expected : PackedSharedRing := {
    ring with
    descRing := ring.descRing.set usedAt.index usedDesc
  }
  have h_step : stepPackedDevice pol ram ring dev (.completeUsed req.bufferId payload.length) =
      (ring_expected, dev_expected, .completed req.bufferId payload.length usedAt) := by
    unfold stepPackedDevice stepPackedQueue
    simp [h_active, h_head, h_not_gt, h_not_ge, usedAt, nextUsed, releasedSlots, dev_expected,
          writeFlag, usedDesc, ring_expected]
  refine ⟨usedDesc, ?_⟩
  rw [h_step]
  have h_get : (ring.descRing.set usedAt.index usedDesc)[dev.usedCursor.index]? = some usedDesc :=
    List.getElem?_set_self h_slot
  have h_bid : req.bufferId < U16_MOD := req.wireId.isLt
  have h_bits := Strong.packedEncodeUsedFlags_bits_and_write req.bufferId payload.length usedAt.wrapCounter h_bid h_lt_u32
  have h_id_eq : usedDesc.id.toNat = req.bufferId := by
    dsimp only [usedDesc]; simp [BitVec.toNat_ofNat]; unfold U16_MOD at h_bid; omega
  have h_len_eq : usedDesc.len.toNat = payload.length := by
    dsimp only [usedDesc]; simp [BitVec.toNat_ofNat]; unfold U32_MOD at h_lt_u32; omega
  have h_isWrite : usedDesc.isWrite = decide (payload.length > 0) := by
    dsimp only [usedDesc, writeFlag, usedAt, PackedDesc.isWrite]
    by_cases hpos : payload.length > 0 <;>
      cases dev.usedCursor.wrapCounter <;>
      simp only [hpos, ↓reduceIte, decide_true, decide_false] <;>
      decide
  have h_flat_len : payload.length ≤ (flatRanges req.writable).length := by
    rw [flatRanges_length]
    exact h_le_cap
  refine ⟨rfl, rfl, h_get, h_id_eq, h_len_eq, h_isWrite, h_bits.2.2.2, ?_, ?_, ?_⟩
  · unfold readByteStream writeConsumerStream
    rw [writeConsumerBytes_eq_writeBytes]
    exact Strong.writeBytes_read_prefix_of_nodup m (flatRanges req.writable) payload h_nodup h_flat_len
  · intro a ha
    unfold writeConsumerStream
    exact writeConsumerBytes_nodup_drop_frame m (flatRanges req.writable) payload h_nodup ha
  · intro a ha
    unfold writeConsumerStream
    exact writeConsumerBytes_prefix_frame m (flatRanges req.writable) payload a ha

/-! ## 4. Target Theorem 3: Device-Level Framing Independence (§2.7.4.1) -/

@[oasis_helper] theorem FramingEquiv.totalRangeBytes_eq {rs1 rs2 : List GuestRange}
    (h : FramingEquiv rs1 rs2) : totalRangeBytes rs1 = totalRangeBytes rs2 := by
  unfold FramingEquiv at h
  rw [← flatRanges_length, ← flatRanges_length, h]

/-- **Phase 1b Target Theorem 3 (Device-Level Framing Independence)**:
    For every `DeviceConsumer σ`, chain-level execution `execDeviceConsumer c` satisfies
    `DeviceFramingIndependent`: any two accepted descriptor chains `(r1, w1)` and `(r2, w2)`
    encoding equivalent readable and writable byte address streams (`FramingEquiv r1 r2` and
    `FramingEquiv w1 w2`, decided by `framingEquiv`) induce identical post-step device states,
    pointwise-identical guest memory updates, identical `readByteStream` outputs, identical
    `used.len`, and identical host allocation byte counts (§2.7.4.1). -/
@[model_check "split.framing.representation_independence", oasis_helper]
theorem T_consumer_device_framing_independent {σ : Type} (c : DeviceConsumer σ) :
    DeviceFramingIndependent (fun st mem r w => execDeviceConsumer c st mem r w) ∧
    DeviceFramingIndependent (fun st mem r w => (execDeviceConsumer c st mem r w).tuple) ∧
    (∀ (st : σ) (mem : ByteMem) (r1 r2 w1 w2 : List GuestRange),
      framingEquiv r1 r2 = true →
      framingEquiv w1 w2 = true →
      let res1 := (execDeviceConsumer c st mem r1 w1).tuple
      let res2 := (execDeviceConsumer c st mem r2 w2).tuple
      res1 = res2 ∧
      readByteStream res1.2.1 w1 = readByteStream res2.2.1 w2) := by
  have h_core : ∀ (st : σ) (mem : ByteMem) (r1 r2 w1 w2 : List GuestRange),
      FramingEquiv r1 r2 → FramingEquiv w1 w2 →
      execDeviceConsumer c st mem r1 w1 = execDeviceConsumer c st mem r2 w2 := by
    intro st mem r1 r2 w1 w2 hr hw
    have hr_len : totalRangeBytes r1 = totalRangeBytes r2 := hr.totalRangeBytes_eq
    have hw_len : totalRangeBytes w1 = totalRangeBytes w2 := hw.totalRangeBytes_eq
    unfold FramingEquiv at hr hw
    have hr_stream : readByteStream mem r1 = readByteStream mem r2 := by
      unfold readByteStream
      rw [hr]
    unfold execDeviceConsumer prepareConsumerResponse writeConsumerStream
    simp only [hr_len, hw_len, hr_stream, hw]
  refine ⟨h_core, ?_, ?_⟩
  · intro st mem r1 r2 w1 w2 hr hw
    dsimp only []
    rw [h_core st mem r1 r2 w1 w2 hr hw]
  · intro st mem r1 r2 w1 w2 hr_b hw_b
    have hr := (framingEquiv_iff r1 r2).mp hr_b
    have hw := (framingEquiv_iff w1 w2).mp hw_b
    have heq := h_core st mem r1 r2 w1 w2 hr hw
    dsimp only []
    rw [heq]
    refine ⟨rfl, ?_⟩
    unfold FramingEquiv at hw
    unfold readByteStream
    rw [hw]

/-- OASIS §2.7.4.1 (`MUST NOT`): device execution over an accepted descriptor chain depends only
    on the flattened readable and writable byte address sequences, not on descriptor segmentation. -/
@[oasis "split.framing.representation_independence" obligation]
theorem split_device_framing_independent {σ : Type} (c : DeviceConsumer σ) :
    DeviceFramingIndependent (fun st mem r w => execDeviceConsumer c st mem r w) :=
  (T_consumer_device_framing_independent c).1

/-! ## 5. Target Theorem 4: Adversarial Resilience, Bounded Resources, & Liveness (§2.7.5, §2.7.6.1, §2.8.12) -/

/-- Bidirectional equivalence between `splitHasPendingAvail` and `SplitHasPendingAvailSpec` (§2.7.6.1). -/
@[model_check "split.avail.monotonic_idx", oasis_helper]
theorem splitHasPendingAvail_iff (availIdx nextAvail : BitVec 16) :
    splitHasPendingAvail availIdx nextAvail = true ↔ SplitHasPendingAvailSpec availIdx nextAvail := by
  rw [splitHasPendingAvail, bne_iff_ne, ne_eq, ← BitVec.toNat_inj]
  simp [SplitHasPendingAvailSpec]
  omega

/-- Across any 16-bit wraparound boundary (`nextAvail` arbitrary in `0 .. 65535`), adding
    `1 ≤ k ≤ MAX_QUEUE_SIZE` (`32768`) pending descriptors makes `splitHasPendingAvail` evaluate
    to `true` (never stalling on `65535 → 0` wrap). -/
@[oasis_helper] theorem splitHasPendingAvail_wrap_complete (nextAvail : BitVec 16) (k : Nat)
    (hk_lo : 1 ≤ k) (hk_hi : k ≤ MAX_QUEUE_SIZE) :
    splitHasPendingAvail (nextAvail + BitVec.ofNat 16 k) nextAvail = true := by
  rw [splitHasPendingAvail_iff]
  rw [SplitHasPendingAvailSpec, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  unfold MAX_QUEUE_SIZE at hk_hi
  omega

/-- `execDeviceConsumer` always bounds `allocBytes ≤ c.maxAllocBudget`, `usedLen ≤ totalRangeBytes writable`,
    and `usedLen < U32_MOD`, and confines memory writes to `flatRanges writable`. -/
@[oasis_helper] theorem execDeviceConsumer_bounds_and_frame {σ : Type}
    (c : DeviceConsumer σ) (st : σ) (mem : ByteMem)
    (readable writable : List GuestRange) :
    let res := (execDeviceConsumer c st mem readable writable).tuple
    res.2.2.2 ≤ c.maxAllocBudget ∧
    res.2.2.1 ≤ totalRangeBytes writable ∧
    res.2.2.1 < U32_MOD ∧
    (∀ a, a ∉ flatRanges writable → res.2.1 a = mem a) := by
  unfold execDeviceConsumer prepareConsumerResponse
  dsimp only []
  split
  · dsimp only [ConsumerExecOutcome.tuple]
    have h0 : 0 < U32_MOD := by decide
    exact ⟨Nat.zero_le _, Nat.zero_le _, h0, fun _ _ => rfl⟩
  · split
    · dsimp only [ConsumerExecOutcome.tuple]
      have h0 : 0 < U32_MOD := by decide
      exact ⟨Nat.min_le_right _ _, Nat.zero_le _, h0, fun _ _ => rfl⟩
    · rename_i h_not_bad
      simp only [ConsumerResponse.finish, Bool.false_eq_true, ↓reduceIte, ConsumerExecOutcome.tuple]
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h_not_bad
      refine ⟨by omega, by omega, by omega, ?_⟩
      intro a ha
      exact writeConsumerBytes_frame mem (flatRanges writable) _ a ha

@[oasis_helper] theorem stepSplitQueue_popAvail_from_empty
    (pol : QueuePolicy) (ram : RamLayout) (dev : SplitDevState)
    (availIdx availHead : BitVec 16)
    (directDescs indDescs : List (Nat × SplitDesc))
    (h_empty : dev.inFlight = []) :
    let res := stepSplitQueue pol ram dev (.popAvail availIdx availHead directDescs indDescs)
    res.1.cfg = dev.cfg ∧
    ((∃ req, res.2 = .popped req ∧ res.1.needsReset = false ∧ res.1.inFlight = [req] ∧
        req.writableCap = totalRangeBytes req.writable) ∨
     ((∀ req, res.2 ≠ .popped req) ∧ res.1.inFlight = [])) := by
  dsimp only []
  rcases h_res : stepSplitQueue pol ram dev (.popAvail availIdx availHead directDescs indDescs) with
    ⟨dev1, out⟩
  dsimp only []
  unfold stepSplitQueue at h_res
  have h_ne : (SplitQueueAction.popAvail availIdx availHead directDescs indDescs != .resetQueue) = true := rfl
  rw [h_ne, Bool.true_and] at h_res
  cases hnr : dev.needsReset
  · rw [hnr, ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)] at h_res
    dsimp only [] at h_res
    split at h_res
    · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
    · split at h_res
      · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
      · split at h_res
        · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
        · split at h_res
          · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
          · split at h_res
            · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
            · split at h_res
              · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
              · split at h_res
                · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
                · split at h_res
                  · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
                  · split at h_res
                    · cases h_res; exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
                    · cases h_res
                      refine ⟨rfl, Or.inl ⟨_, rfl, rfl, ?_, ?_⟩⟩
                      · dsimp only []; rw [h_empty]; rfl
                      · exact (Strong.totalRangeBytes_eq_sum_len _).symm
  · rw [hnr, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at h_res
    cases h_res
    exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩

@[oasis_helper] theorem stepSplitDevice_popAvail_from_empty
    (pol : QueuePolicy) (ram : RamLayout) (ring : SplitSharedRing) (dev : SplitDevState)
    (h_empty : dev.inFlight = []) :
    let res := stepSplitDevice pol ram ring dev .popAvail
    res.2.1.cfg = dev.cfg ∧
    ((∃ req, res.2.2 = .popped req ∧ res.2.1.needsReset = false ∧ res.2.1.inFlight = [req] ∧
        req.writableCap = totalRangeBytes req.writable) ∨
     ((∀ req, res.2.2 ≠ .popped req) ∧ res.2.1.inFlight = [])) := by
  dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
  split
  · exact stepSplitQueue_popAvail_from_empty pol ram dev ring.availIdx 0 [] [] h_empty
  · exact stepSplitQueue_popAvail_from_empty pol ram dev ring.availIdx _ _ _ h_empty

@[oasis_helper] theorem stepSplitDevice_popAvail_needsReset_absorbing
    (pol : QueuePolicy) (ram : RamLayout) (ring : SplitSharedRing) (dev : SplitDevState)
    (h_nr : dev.needsReset = true) :
    stepSplitDevice pol ram ring dev .popAvail = (ring, dev, .haltedNeedsReset) := by
  simp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
  split <;> {
    unfold stepSplitQueue
    simp [h_nr]
  }

@[oasis_helper] theorem stepSplitDevice_checkUsedNotify_inFlight
    (pol : QueuePolicy) (ram : RamLayout) (ring : SplitSharedRing) (dev : SplitDevState) :
    (stepSplitDevice pol ram ring dev .checkUsedNotify).2.1.inFlight = dev.inFlight ∧
    (stepSplitDevice pol ram ring dev .checkUsedNotify).2.1.cfg = dev.cfg := by
  dsimp only [stepSplitDevice, stepSplitDeviceWithCommitEvents]
  unfold stepSplitQueue
  have h_ne : (SplitQueueAction.checkUsedNotify ring.availFlags ring.usedEvent != .resetQueue) = true := rfl
  rw [h_ne, Bool.true_and]
  cases hnr : dev.needsReset
  · rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    dsimp only []
    split <;> exact ⟨rfl, rfl⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨rfl, rfl⟩

/-- Single-step preservation of `SplitConsumerWorkerSafe` under any shared-ring contents. -/
@[oasis_helper] theorem stepSplitConsumerWorker_preserves_safe {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : SplitConsumerWorkerState σ)
    (h_empty : w.dev.inFlight = []) :
    let (w', _) := stepSplitConsumerWorker pol ram c w
    SplitConsumerWorkerSafe c.maxAllocBudget w' ∧
    w'.dev.cfg = w.dev.cfg ∧
    (w.dev.needsReset = true →
      w'.mem = w.mem ∧ w'.dev.needsReset = true ∧ w'.dev.inFlight = []) := by
  unfold stepSplitConsumerWorker
  simp only [completeSplitConsumer_eq]
  split
  · rename_i h_w_nr
    exact ⟨⟨Nat.zero_le _, h_empty⟩, rfl, fun _ => ⟨rfl, h_w_nr, h_empty⟩⟩
  · rename_i h_w_nr
    split
    · exact ⟨⟨Nat.zero_le _, h_empty⟩, rfl, fun h => False.elim (h_w_nr h)⟩
    · have h_pop_spec := stepSplitDevice_popAvail_from_empty pol ram w.ring w.dev h_empty
      rcases h_pop_eq : stepSplitDevice pol ram w.ring w.dev .popAvail with ⟨ring1, dev1, popOut⟩
      rw [h_pop_eq] at h_pop_spec
      dsimp only [] at h_pop_spec ⊢
      rcases h_pop_spec with ⟨h_cfg1, ⟨req, rfl, h_nr1, h_inf1, h_cap1⟩ | ⟨h_not_pop, h_inf1⟩⟩
      · dsimp only []
        have h_exec := execDeviceConsumer_bounds_and_frame c w.devModelState w.mem req.readable req.writable
        rcases h_tup : (execDeviceConsumer c w.devModelState w.mem req.readable req.writable).tuple with
          ⟨st', mem', usedLen, allocBytes⟩
        rw [h_tup] at h_exec
        dsimp only [] at h_exec
        have ⟨h_alloc, h_ulen_cap, h_ulen_u32, _⟩ := h_exec
        have h_not_gt : ¬ (usedLen > req.writableCap) := by omega
        have h_not_ge : ¬ (usedLen ≥ U32_MOD) := by omega
        let elem : UsedElem := { id := req.headIdx.zeroExtend 32, len := BitVec.ofNat 32 usedLen }
        let usedSlot := if dev1.cfg.size == 0 then 0 else dev1.nextUsed.toNat % dev1.cfg.size
        let dev2_expected : SplitDevState := {
          dev1 with
          nextUsed            := dev1.nextUsed + 1
          completedSinceCheck := dev1.completedSinceCheck + 1
          inFlight            := []
          usedRing            := (dev1.nextUsed.toNat % dev1.cfg.size, elem) ::
                                   dev1.usedRing.filter (fun p => p.1 != dev1.nextUsed.toNat % dev1.cfg.size)
        }
        let ring2_expected : SplitSharedRing := {
          ring1 with
          usedRing := ring1.usedRing.set usedSlot elem
          usedIdx  := dev2_expected.nextUsed
        }
        have h_comp : stepSplitDevice pol ram ring1 dev1 (.completeUsed req.headIdx usedLen) =
            (ring2_expected, dev2_expected, .completed elem true) := by
          unfold stepSplitDevice stepSplitDeviceWithCommitEvents stepSplitQueue
          simp [h_nr1, h_inf1, h_not_gt, h_not_ge, elem, usedSlot, dev2_expected, ring2_expected,
            Strong.applySplitUsedCommit_emitSplitUsedCommit_eq]
        rw [h_comp]
        dsimp only []
        have h_chk := stepSplitDevice_checkUsedNotify_inFlight pol ram ring2_expected dev2_expected
        rcases h_notif : stepSplitDevice pol ram ring2_expected dev2_expected .checkUsedNotify with
          ⟨ring3, dev3, notifOut⟩
        rw [h_notif] at h_chk
        dsimp only [] at h_chk
        have h_inf3 : dev3.inFlight = [] := by
          rw [h_chk.1]
        have h_cfg3 : dev3.cfg = w.dev.cfg := by
          rw [h_chk.2]
          exact h_cfg1
        cases notifOut <;>
          exact ⟨⟨h_alloc, h_inf3⟩, h_cfg3, fun h => False.elim (h_w_nr h)⟩
      · cases popOut with
        | popped r => exact False.elim (h_not_pop r rfl)
        | _ => exact ⟨⟨Nat.zero_le _, h_inf1⟩, h_cfg1, fun h => False.elim (h_w_nr h)⟩

/-- **Phase 1b Target Theorem 4 (Bounded Resources & Liveness Under Adversarial Input — Split)**:
    Across any multi-step schedule `advSchedule` where an adversarial guest arbitrarily mutates
    `SplitSharedRing` before every worker turn:
    1. Worker execution is total and preserves `SplitConsumerWorkerSafe`:
       - `lastAlloc ≤ c.maxAllocBudget` (per-request host allocation bounded by fixed constant),
       - `dev.inFlight = []` (zero descriptor leaks across both valid and consumer-rejected requests).
    2. Wrapping `splitHasPendingAvail` (`availIdx != nextAvail`) agrees with `SplitHasPendingAvailSpec`
       and never stalls across 16-bit `65535 → 0` wraparounds for `1 ≤ k ≤ MAX_QUEUE_SIZE`.
    3. Once a malformed chain latches `needsReset = true`, all subsequent turns preserve guest `mem`
       and keep `needsReset = true` with `inFlight = []`. -/
@[model_check "split.used.len_and_write_bounds", oasis_helper]
theorem T_consumer_adversarial_bounded_and_live {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w0 : SplitConsumerWorkerState σ)
    (h_init_safe : SplitConsumerWorkerSafe c.maxAllocBudget w0)
    (advSchedule : List (SplitSharedRing → SplitSharedRing)) :
    let (wFinal, _) := runSplitConsumerAdversarialSchedule pol ram c w0 advSchedule
    SplitConsumerWorkerSafe c.maxAllocBudget wFinal ∧
    (∀ (availIdx nextAvail : BitVec 16),
      splitHasPendingAvail availIdx nextAvail = true ↔ SplitHasPendingAvailSpec availIdx nextAvail) ∧
    (∀ (nextAvail : BitVec 16) (k : Nat),
      1 ≤ k → k ≤ MAX_QUEUE_SIZE →
      splitHasPendingAvail (nextAvail + BitVec.ofNat 16 k) nextAvail = true) ∧
    (w0.dev.needsReset = true →
      wFinal.mem = w0.mem ∧ wFinal.dev.needsReset = true ∧ wFinal.dev.inFlight = []) := by
  have h_sched : ∀ (w : SplitConsumerWorkerState σ),
      SplitConsumerWorkerSafe c.maxAllocBudget w →
      let res := runSplitConsumerAdversarialSchedule pol ram c w advSchedule
      SplitConsumerWorkerSafe c.maxAllocBudget res.1 ∧
      (w.dev.needsReset = true →
        res.1.mem = w.mem ∧ res.1.dev.needsReset = true ∧ res.1.dev.inFlight = []) := by
    induction advSchedule with
    | nil =>
      intro w hw
      exact ⟨hw, fun hnr => ⟨rfl, hnr, hw.no_inflight_leaks⟩⟩
    | cons adv rest ih =>
      intro w hw
      dsimp only [runSplitConsumerAdversarialSchedule]
      have h_step := stepSplitConsumerWorker_preserves_safe pol ram c
        { w with ring := adv w.ring } hw.no_inflight_leaks
      rcases h_s : stepSplitConsumerWorker pol ram c { w with ring := adv w.ring } with ⟨w1, out1⟩
      rw [h_s] at h_step
      dsimp only [] at h_step ⊢
      have ⟨h_safe1, _, h_nr1⟩ := h_step
      have h_tail := ih w1 h_safe1
      dsimp only [] at h_tail
      refine ⟨h_tail.1, ?_⟩
      intro h_w_nr
      have ⟨h_m1, h_n1, _⟩ := h_nr1 h_w_nr
      have ⟨h_mF, h_nF, h_iF⟩ := h_tail.2 h_n1
      exact ⟨h_mF.trans h_m1, h_nF, h_iF⟩
  have ⟨h_final_safe, h_final_nr⟩ := h_sched w0 h_init_safe
  exact ⟨h_final_safe, splitHasPendingAvail_iff, splitHasPendingAvail_wrap_complete, h_final_nr⟩

@[oasis_helper] theorem stepPackedDevice_popAvail_from_empty
    (pol : QueuePolicy) (ram : RamLayout) (ring : PackedSharedRing) (dev : PackedDevState)
    (h_empty : dev.inFlight = []) :
    let res := stepPackedDevice pol ram ring dev .popAvail
    res.2.1.cfg = dev.cfg ∧
    ((∃ req, res.2.2 = .popped req ∧ res.2.1.needsReset = false ∧ res.2.1.inFlight = [req] ∧
        req.writableCap = totalRangeBytes req.writable) ∨
     ((∀ req, res.2.2 ≠ .popped req) ∧ res.2.1.inFlight = [])) := by
  dsimp only [stepPackedDevice]
  unfold stepPackedQueue
  have h_ne : (PackedQueueAction.popAvail (indexedDescs ring.descRing)
      (lookupIndTable ring.indTables dev.availCursor.index) != .resetQueue) = true := rfl
  rw [h_ne, Bool.true_and]
  cases hnr : dev.needsReset
  · rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    dsimp only []
    split
    · exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
    · exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
    · split
      · exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
      · split
        · exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
        · split
          · exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
          · split
            · exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
            · split
              · exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
              · split
                · exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩
                · refine ⟨rfl, Or.inl ⟨_, rfl, rfl, ?_, ?_⟩⟩
                  · dsimp only []; rw [h_empty]; rfl
                  · exact (Strong.totalRangeBytes_eq_sum_len _).symm
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨rfl, Or.inr ⟨(fun _ h => by cases h), h_empty⟩⟩

@[oasis_helper] theorem stepPackedDevice_popAvail_needsReset_absorbing
    (pol : QueuePolicy) (ram : RamLayout) (ring : PackedSharedRing) (dev : PackedDevState)
    (h_nr : dev.needsReset = true) :
    stepPackedDevice pol ram ring dev .popAvail = (ring, dev, .haltedNeedsReset) := by
  unfold stepPackedDevice stepPackedQueue
  simp [h_nr]

@[oasis_helper] theorem stepPackedDevice_checkUsedNotify_inFlight
    (pol : QueuePolicy) (ram : RamLayout) (ring : PackedSharedRing) (dev : PackedDevState) :
    (stepPackedDevice pol ram ring dev .checkUsedNotify).2.1.inFlight = dev.inFlight ∧
    (stepPackedDevice pol ram ring dev .checkUsedNotify).2.1.cfg = dev.cfg := by
  dsimp only [stepPackedDevice]
  unfold stepPackedQueue
  have h_ne : (PackedQueueAction.checkUsedNotify ring.driverEventMode ring.driverEventOff != .resetQueue) = true := rfl
  rw [h_ne, Bool.true_and]
  cases hnr : dev.needsReset
  · rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    dsimp only []
    split <;> exact ⟨rfl, rfl⟩
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact ⟨rfl, rfl⟩

@[oasis_helper] theorem stepPackedConsumerWorker_preserves_safe {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w : PackedConsumerWorkerState σ)
    (h_empty : w.dev.inFlight = []) :
    let (w', _) := stepPackedConsumerWorker pol ram c w
    PackedConsumerWorkerSafe c.maxAllocBudget w' ∧
    w'.dev.cfg = w.dev.cfg ∧
    (w.dev.needsReset = true →
      w'.mem = w.mem ∧ w'.dev.needsReset = true ∧ w'.dev.inFlight = []) := by
  by_cases h_w_nr : w.dev.needsReset = true
  · have h_abs := stepPackedDevice_popAvail_needsReset_absorbing pol ram w.ring w.dev h_w_nr
    unfold stepPackedConsumerWorker
    rw [h_abs]
    exact ⟨⟨Nat.zero_le _, h_empty⟩, rfl, fun _ => ⟨rfl, h_w_nr, h_empty⟩⟩
  · have h_pop_spec := stepPackedDevice_popAvail_from_empty pol ram w.ring w.dev h_empty
    unfold stepPackedConsumerWorker
    rcases h_pop_eq : stepPackedDevice pol ram w.ring w.dev .popAvail with ⟨ring1, dev1, popOut⟩
    rw [h_pop_eq] at h_pop_spec
    dsimp only [] at h_pop_spec ⊢
    rcases h_pop_spec with ⟨h_cfg1, ⟨req, rfl, h_nr1, h_inf1, h_cap1⟩ | ⟨h_not_pop, h_inf1⟩⟩
    · dsimp only []
      have h_exec := execDeviceConsumer_bounds_and_frame c w.devModelState w.mem req.readable req.writable
      rcases h_tup : (execDeviceConsumer c w.devModelState w.mem req.readable req.writable).tuple with
        ⟨st', mem', usedLen, allocBytes⟩
      rw [h_tup] at h_exec
      dsimp only [] at h_exec
      have ⟨h_alloc, h_ulen_cap, h_ulen_u32, _⟩ := h_exec
      have h_not_gt : ¬ (usedLen > req.writableCap) := by omega
      have h_not_ge : ¬ (usedLen ≥ U32_MOD) := by omega
      let usedAt := dev1.usedCursor
      let nextUsed := dev1.usedCursor.advance dev1.cfg.size req.slotCount
      let releasedSlots := packedChainSlots dev1.cfg.size dev1.usedCursor.index req.slotCount
      let dev2_expected : PackedDevState := {
        dev1 with
        usedCursor          := nextUsed
        completedSinceCheck := dev1.completedSinceCheck + req.slotCount
        inFlight            := []
        deviceOwnedSlots    := dev1.deviceOwnedSlots.filter (fun s => !releasedSlots.contains s)
      }
      let writeFlag := if usedLen > 0 then VIRTQ_DESC_F_WRITE else 0#16
      let usedDesc : PackedDesc := {
        addr  := 0#64
        len   := BitVec.ofNat 32 usedLen
        id    := BitVec.ofNat 16 req.bufferId
        flags := packedEncodeUsedFlags writeFlag usedAt.wrapCounter
      }
      let ring2_expected : PackedSharedRing := {
        ring1 with
        descRing := ring1.descRing.set usedAt.index usedDesc
      }
      have h_comp : stepPackedDevice pol ram ring1 dev1 (.completeUsed req.bufferId usedLen) =
          (ring2_expected, dev2_expected, .completed req.bufferId usedLen usedAt) := by
        unfold stepPackedDevice stepPackedQueue
        simp [h_nr1, h_inf1, h_not_gt, h_not_ge, usedAt, nextUsed, releasedSlots, dev2_expected,
              writeFlag, usedDesc, ring2_expected]
      rw [h_comp]
      dsimp only []
      have h_chk := stepPackedDevice_checkUsedNotify_inFlight pol ram ring2_expected dev2_expected
      rcases h_notif : stepPackedDevice pol ram ring2_expected dev2_expected .checkUsedNotify with
        ⟨ring3, dev3, notifOut⟩
      rw [h_notif] at h_chk
      dsimp only [] at h_chk
      have h_inf3 : dev3.inFlight = [] := by
        rw [h_chk.1]
      have h_cfg3 : dev3.cfg = w.dev.cfg := by
        rw [h_chk.2]
        exact h_cfg1
      cases notifOut <;>
        exact ⟨⟨h_alloc, h_inf3⟩, h_cfg3, fun h => False.elim (h_w_nr h)⟩
    · cases popOut with
      | popped r => exact False.elim (h_not_pop r rfl)
      | _ => exact ⟨⟨Nat.zero_le _, h_inf1⟩, h_cfg1, fun h => False.elim (h_w_nr h)⟩

/-- **Packed Counterpart to Target Theorem 4 (§2.8.12, §2.8.15)**:
    Across any adversarial Packed ring mutation schedule, `runPackedConsumerAdversarialSchedule`
    is total, bounds per-request host allocation by `c.maxAllocBudget`, leaks zero in-flight
    descriptors (`dev.inFlight = []`), and preserves guest `mem` and `needsReset = true` once halted. -/
@[model_check "packed.ring.processing_and_completion_order", oasis_helper]
theorem T_packed_consumer_adversarial_bounded_and_live {σ : Type}
    (pol : QueuePolicy) (ram : RamLayout) (c : DeviceConsumer σ)
    (w0 : PackedConsumerWorkerState σ)
    (h_init_safe : PackedConsumerWorkerSafe c.maxAllocBudget w0)
    (advSchedule : List (PackedSharedRing → PackedSharedRing)) :
    let (wFinal, _) := runPackedConsumerAdversarialSchedule pol ram c w0 advSchedule
    PackedConsumerWorkerSafe c.maxAllocBudget wFinal ∧
    (w0.dev.needsReset = true →
      wFinal.mem = w0.mem ∧ wFinal.dev.needsReset = true ∧ wFinal.dev.inFlight = []) := by
  induction advSchedule generalizing w0 with
  | nil =>
    exact ⟨h_init_safe, fun hnr => ⟨rfl, hnr, h_init_safe.no_inflight_leaks⟩⟩
  | cons adv rest ih =>
    dsimp only [runPackedConsumerAdversarialSchedule]
    have h_step := stepPackedConsumerWorker_preserves_safe pol ram c
      { w0 with ring := adv w0.ring } h_init_safe.no_inflight_leaks
    rcases h_s : stepPackedConsumerWorker pol ram c { w0 with ring := adv w0.ring } with ⟨w1, _⟩
    rw [h_s] at h_step
    dsimp only [] at h_step ⊢
    have ⟨h_safe1, _, h_nr1⟩ := h_step
    have h_tail := ih w1 h_safe1
    dsimp only [] at h_tail
    refine ⟨h_tail.1, ?_⟩
    intro h_w_nr
    have ⟨h_m1, h_n1, _⟩ := h_nr1 h_w_nr
    have ⟨h_mF, h_nF, h_iF⟩ := h_tail.2 h_n1
    exact ⟨h_mF.trans h_m1, h_nF, h_iF⟩

/-! ## 6. Constructive Positive & Single-Violation Negative Witnesses -/

/-- Positive Witness (Item 1, §2.7.5.1 & §2.8.15):
    A consumer trace performing an in-bounds `readRange`, `writeRange`, and `discardRange` on
    disjoint readable (`[0x10000, 8)`) and writable (`[0x20000, 8)`) descriptors passes
    `consumerAccessTraceCheck = true` and leaves `readByteStream` on `readable` unchanged. -/
@[oasis "split.desc.no_write_readable" witness,
  oasis "packed.desc.no_write_readable" witness, oasis_helper]
theorem pos_consumer_write_and_discard_confined :
    let readable : List GuestRange := [⟨0x10000, 8⟩]
    let writable : List GuestRange := [⟨0x20000, 8⟩]
    let ops : List ConsumerMemOp := [
      .readRange ⟨0x10000, 4⟩,
      .writeRange ⟨0x20000, 4⟩ [0x11, 0x22, 0x33, 0x44],
      .discardRange ⟨0x20004, 4⟩
    ]
    let m0 : ByteMem := fun a => UInt8.ofNat (a % 251)
    let m1 := applyConsumerMemTrace m0 ops
    consumerAccessTraceCheck readable writable ops = true ∧
    readByteStream m1 readable = readByteStream m0 readable ∧
    readByteStream m1 writable = [0x11, 0x22, 0x33, 0x44, 0, 0, 0, 0] := by
  decide

/-- Negative Witness (Item 1a, §2.7.5.1 & §2.8.15):
    Page-discarding (`discardRange`) a read-only descriptor (`[0x10000, 8)`) is rejected by
    `consumerAccessTraceCheck = false`, and executing it unguarded zeroes out the readable buffer. -/
@[oasis "split.desc.no_write_readable" witness,
  oasis "packed.desc.no_write_readable" witness, oasis_helper]
theorem neg_consumer_discard_readonly_rejected :
    let readable : List GuestRange := [⟨0x10000, 8⟩]
    let writable : List GuestRange := [⟨0x20000, 8⟩]
    let badOps : List ConsumerMemOp := [.discardRange ⟨0x10000, 4⟩]
    let m0 : ByteMem := fun _ => 0xA5
    consumerAccessTraceCheck readable writable badOps = false ∧
    applyConsumerMemTrace m0 badOps 0x10000 = 0 := by
  decide

/-- Negative Witness (Item 1b, §2.7.5.1):
    Reading a 16-byte request header from an 8-byte readable descriptor (`[0x10000, 16)` vs
    declared `[0x10000, 8)`) reads past declared `[addr, addr + len)` bounds and is rejected by
    `consumerAccessTraceCheck = false`. -/
@[oasis "split.desc.no_write_readable" witness, oasis_helper]
theorem neg_consumer_read_past_declared_len_rejected :
    let readable : List GuestRange := [⟨0x10000, 8⟩]
    let writable : List GuestRange := [⟨0x20000, 8⟩]
    let oobReadOps : List ConsumerMemOp := [.readRange ⟨0x10000, 16⟩]
    consumerAccessTraceCheck readable writable oobReadOps = false := by
  decide

#guard splitPayloadWrittenPriorToIdxCheck [] ⟨0, 0⟩ [.used (.writeUsedIdx 0)]
#guard !splitPayloadWrittenPriorToIdxCheck [] ⟨0, 0⟩ []
#guard splitPayloadWrittenPriorToIdxCheck [⟨10, 1⟩, ⟨10, 1⟩] ⟨0, 2⟩
  [.payload 10 1, .used (.writeUsedIdx 1)]
#guard !splitPayloadWrittenPriorToIdxCheck [⟨10, 1⟩] ⟨0, 2⟩
  [.payload 10 1, .payload 10 2, .used (.writeUsedIdx 1)]

/-- A nonempty worker completion crosses a descriptor boundary and wraps the index. -/
@[oasis "split.used.payload_written_prior_to_idx" witness]
private theorem pos_split_payload_worker :
    let cfg : VqConfig := ⟨2, 0x1000, 0x2000, 0x3000, {}⟩
    let req : SplitInFlightReq := ⟨0, [], [⟨0x4000, 1⟩, ⟨0x5000, 2⟩], 3, 2⟩
    let dev := { initSplitDevState cfg with inFlight := [req], nextUsed := 65535 }
    let consumer : DeviceConsumer Unit := ⟨2, fun _ _ _ => ⟨(), [7, 8], 2⟩⟩
    let ring := { initSplitSharedRing cfg with usedIdx := 65535 }
    let turn := completeSplitConsumerWithStores QueuePolicy.oasisStrict ⟨[⟨0, 0x10000⟩]⟩
      consumer () (fun _ => 0) ring dev req
    turn.outcome = .completed ⟨0, 2⟩ true ∧
    turn.stores = [.payload 0x4000 7, .payload 0x5000 8, .used (.writeUsedId 1 0),
      .used (.writeUsedLen 1 2), .used (.writeUsedIdx 0)] ∧
    splitPayloadWrittenPriorToIdxCheck req.writable ⟨0, 2⟩ turn.stores = true := by decide

/-- A scatter-gather prefix with one extra byte, written out of address order. -/
@[oasis "split.used.payload_written_prior_to_idx" witness]
private theorem pos_split_payload_before_idx :
    splitPayloadWrittenPriorToIdxCheck [⟨10, 1⟩, ⟨20, 2⟩] ⟨0, 2⟩
      [.payload 20 1, .payload 10 2, .payload 21 3, .used (.writeUsedLen 0 2),
       .used (.writeUsedIdx 0)] = true := by decide

@[oasis "split.used.payload_written_prior_to_idx" witness]
private theorem neg_split_payload_late :
    splitPayloadWrittenPriorToIdxCheck [⟨10, 1⟩, ⟨20, 2⟩] ⟨0, 2⟩
      [.payload 10 2, .used (.writeUsedLen 0 2), .used (.writeUsedIdx 0), .payload 20 1] = false := by decide

@[oasis "split.used.payload_written_prior_to_idx" witness]
private theorem neg_split_payload_hole :
    splitPayloadWrittenPriorToIdxCheck [⟨10, 1⟩, ⟨20, 2⟩] ⟨0, 2⟩
      [.payload 10 2, .payload 21 3, .used (.writeUsedLen 0 2), .used (.writeUsedIdx 0)] = false := by decide

/-- Positive Witness (Item 2a, §2.7.8.2 & §2.7.8.3):
    Writing a 3-byte response `[0xDE, 0xAD, 0x01]` into an 8-byte writable descriptor and
    reporting exact `used.len = 3` passes `consumerUsedLenCheck = true`, recovers the exact
    3-byte payload via `splitDrvConsumeUsedBytes`, and preserves trailing writable canary bytes. -/
@[oasis "split.used.len_and_write_bounds" witness, oasis_helper]
theorem pos_consumer_exact_used_len_roundtrip :
    let writable : List GuestRange := [⟨0x20000, 8⟩]
    let payload : List UInt8 := [0xDE, 0xAD, 0x01]
    let m0 : ByteMem := fun _ => 0xA5
    let m1 := writeConsumerStream m0 writable payload
    let elem : UsedElem := { id := 0, len := 3 }
    consumerUsedLenCheck writable payload.length 3 = true ∧
    splitDrvConsumeUsedBytes elem (readByteStream m1 writable) = payload ∧
    (readByteStream m1 writable).drop 3 = [0xA5, 0xA5, 0xA5, 0xA5, 0xA5] := by
  decide

/-- Positive Witness (Item 2b, §2.8.3 & §2.8.4):
    Packed used-descriptor completion sets `VIRTQ_DESC_F_WRITE` iff `written > 0` and recovers
    exact `(bufferId, payload.length)` through `packedDrvConsumeUsedDesc` for both a 3-byte
    write (`(7, 3)`) and a 0-byte completion (`(7, 0)`). -/
@[oasis "packed.chaining.used_next_ignored" witness, oasis_helper]
theorem pos_packed_consumer_exact_used_len_roundtrip :
    let ud3 : PackedDesc := { addr := 0#64, len := 3#32, id := 7#16, flags := packedEncodeUsedFlags (VIRTQ_DESC_F_WRITE) true }
    let ud0 : PackedDesc := { addr := 0#64, len := 0#32, id := 7#16, flags := packedEncodeUsedFlags 0#16 true }
    ud3.isWrite = true ∧
    ud0.isWrite = false ∧
    packedDrvConsumeUsedDesc true ud3 = some (7, 3) ∧
    packedDrvConsumeUsedDesc true ud0 = some (7, 0) := by
  decide

/-- Negative Witness (Item 2, §2.7.8.2):
    Both silent under-reporting (`payloadLen = 1`, `reportedUsedLen = 0` after writing a 1-byte
    status) and over-reporting (`payloadLen = 1`, `reportedUsedLen = 8` equal to full buffer
    capacity) are rejected by `consumerUsedLenCheck = false`. -/
@[oasis "split.used.len_and_write_bounds" witness, oasis_helper]
theorem neg_consumer_used_len_under_and_over_report :
    let writable : List GuestRange := [⟨0x20000, 8⟩]
    consumerUsedLenCheck writable 1 0 = false ∧
    consumerUsedLenCheck writable 1 8 = false := by
  decide

/-- Positive Witness (Item 3, §2.7.4.1):
    Executing `mkCanonicalEchoConsumer 6 5 64` over a 1+1 descriptor chain vs. a fragmented
    3+2 descriptor chain (including a 0-length middle segment) produces identical `usedLen = 5`,
    identical `allocBytes = 6`, and identical response bytes in guest RAM. -/
@[oasis "split.framing.representation_independence" witness, oasis_helper]
theorem pos_consumer_device_framing_equiv_chains :
    let r1 : List GuestRange := [⟨0x10000, 6⟩]
    let r2 : List GuestRange := [⟨0x10000, 2⟩, ⟨0x90000, 0⟩, ⟨0x10002, 4⟩]
    let w1 : List GuestRange := [⟨0x20000, 8⟩]
    let w2 : List GuestRange := [⟨0x20000, 3⟩, ⟨0x20003, 5⟩]
    let m0 : ByteMem := fun a => UInt8.ofNat ((a * 7 + 3) % 256)
    let c := mkCanonicalEchoConsumer 6 5 64
    let res1 := (execDeviceConsumer c () m0 r1 w1).tuple
    let res2 := (execDeviceConsumer c () m0 r2 w2).tuple
    framingEquiv r1 r2 = true ∧
    framingEquiv w1 w2 = true ∧
    res1.2.2 = (5, 6) ∧
    res2.2.2 = (5, 6) ∧
    (readByteStream res1.2.1 w1).take 5 = canonicalConsumerTransform (readByteStream m0 r1) 5 ∧
    readByteStream res1.2.1 w1 = readByteStream res2.2.1 w2 := by
  decide

/-- Negative Witness (Item 3, §2.7.4.1):
    A boundary-sensitive handler that inspects only the first descriptor's length (`r.head?`)
    rather than reading the concatenated byte stream diverges (`false != true`) on two
    `FramingEquiv` chains `[⟨0x10000, 16⟩]` vs `[⟨0x10000, 8⟩, ⟨0x10008, 8⟩]`. -/
@[oasis "split.framing.representation_independence" witness, oasis_helper]
theorem neg_consumer_boundary_dependent_handler_diverges :
    let rSingle : List GuestRange := [⟨0x10000, 16⟩]
    let rSplit : List GuestRange := [⟨0x10000, 8⟩, ⟨0x10008, 8⟩]
    let buggyHeaderReady (rs : List GuestRange) : Bool :=
      match rs with
      | r :: _ => decide (r.len ≥ 16)
      | [] => false
    flatRanges rSingle = flatRanges rSplit ∧
    buggyHeaderReady rSplit = false ∧
    buggyHeaderReady rSingle ≠ buggyHeaderReady rSplit := by
  decide

/-- Positive Witness (Item 4, §2.7.6.1):
    `splitHasPendingAvail` detects 8 pending descriptors across the `65530 → 2` 16-bit wraparound,
    `execDeviceConsumer` rejects a `16 MiB` (`0x1000000`) readable chain prior to host buffer
    allocation (`allocBytes = 0`), and caps post-handle host allocation at `4096` when a handler
    requests `8192` bytes over an in-budget readable chain. -/
@[oasis "split.avail.monotonic_idx" witness, oasis_helper]
theorem pos_consumer_wraparound_pending_and_bounded_alloc :
    let nextAvail : BitVec 16 := 65530
    let availIdx : BitVec 16 := nextAvail + 8
    let cPre := mkCanonicalEchoConsumer 64 64 4096
    let outPre := (execDeviceConsumer cPre () (fun _ => 0) [⟨0x100000, 0x1000000⟩] [⟨0x200000, 64⟩]).tuple
    let cPost := mkCanonicalEchoConsumer 64 8192 4096
    let outPost := (execDeviceConsumer cPost () (fun _ => 0) [⟨0x100000, 64⟩] [⟨0x200000, 64⟩]).tuple
    availIdx = 2 ∧
    splitHasPendingAvail availIdx nextAvail = true ∧
    outPre.2.2 = (0, 0) ∧
    outPost.2.2 = (0, 4096) := by
  decide

/-- Negative Witness (Item 4, §2.7.6.1):
    A naive non-wrapping `nextAvail < availIdx` comparison evaluates to `false` across the 16-bit
    wraparound (`nextAvail = 65530`, `availIdx = 2`, 8 pending descriptors), causing post-restore
    queue stalls. -/
@[oasis "split.avail.monotonic_idx" witness, oasis_helper]
theorem neg_consumer_nonwrapping_avail_stalls_on_wrap :
    let nextAvail : BitVec 16 := 65530
    let availIdx : BitVec 16 := 2
    decide (nextAvail < availIdx) = false ∧
    decide (nextAvail < availIdx) ≠ splitHasPendingAvail availIdx nextAvail ∧
    (availIdx - nextAvail).toNat = 8 := by
  decide

end LeanVirtio
