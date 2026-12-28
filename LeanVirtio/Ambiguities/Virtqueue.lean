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
# Virtqueue Specification Ambiguities (`AMB-01`, `AMB-02`, `AMB-03`, `AMB-07`, `AMB-13`, `AMB-14`)

Formal divergence theorems and policy characterizations for OASIS VIRTIO 1.4
virtqueue specification ambiguities:
- `AMB-01` (§2.7.4.2, §2.7.5.1, §2.7.5.2): Zero-length read-only descriptors after writable descriptors
- `AMB-02` (§2.8, §2.8.10.1): Non-power-of-two Packed ring sizes vs. 16-bit index arithmetic
- `AMB-03` (§2.8.6, §2.8.17): Mid-chain unavailable descriptor handling in Packed scatter-gather lists
- `AMB-07` (§2.7.1, §2.7.5.1, §2.8.11, §2.8.15): Ring-part & buffer aliasing (witnesses in `Proofs/Virtqueue/` and `Proofs/Witnesses/`)
- `AMB-13` (§2.7.13, §2.8.21): Device-side memory barriers (formalized in `Spec/Virtqueue/Ordering/` and `Proofs/Virtqueue/Ordering/`)
- `AMB-14` (§2.7.8.3, §2.7.14): Missing read/acquire barrier in Split used-ring consumer pseudocode (formalized in `Proofs/Virtqueue/Ordering/Split.lean`)
-/

module

public import LeanVirtio.Spec.Virtqueue.Split
import all LeanVirtio.Spec.Virtqueue.Split
public import LeanVirtio.Spec.Virtqueue.Packed
import all LeanVirtio.Spec.Virtqueue.Packed
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features
import all LeanVirtio.Spec.Virtqueue.Common

@[expose] public section

namespace LeanVirtio.Ambiguities

/-! ## AMB-01: Zero-Length Read-Only Descriptors After Writable Descriptors (§2.7.4.2 / §2.7.5.1) -/

/-- AMB-01 Interpretation A (Permissive / Skip Zero-Length):
    Filters out `len = 0` descriptors before checking read/write order. -/
def permissiveChainCheck (seenWritable isWrite : Bool) (len : Nat) : Bool :=
  if len == 0 then true
  else if seenWritable && !isWrite then false
  else true

/-- AMB-01 Interpretation B (Strict Normative):
    Enforces read/write transition regardless of descriptor byte length. -/
def strictChainCheck (seenWritable isWrite : Bool) (_len : Nat) : Bool :=
  if seenWritable && !isWrite then false
  else true

/-- Theorem AMB-01: Under a chain with a zero-length read-only descriptor following
    a writable descriptor, Interpretation A accepts while Interpretation B rejects. -/
@[oasis "split.framing.writable_after_readable" ambiguity]
private theorem AMB_01_divergence :
    permissiveChainCheck true false 0 = true ∧
    strictChainCheck true false 0 = false :=
  ⟨rfl, rfl⟩

/-- The walker's read-after-write test under `ChainPolicy.oasis true` is `strictChainCheck`. -/
@[oasis "split.framing.writable_after_readable" ambiguity]
private theorem AMB_01_oasis_strict_is_strictChainCheck (seenWritable isWrite : Bool) (len : Nat) :
    (!(seenWritable && !isWrite &&
        ((ChainPolicy.oasis true).zeroLenReadAfterWriteIsViolation || decide (len > 0)))) =
      strictChainCheck seenWritable isWrite len := by
  cases seenWritable <;> cases isWrite <;> simp [ChainPolicy.oasis, strictChainCheck]

/-- The walker's read-after-write test under `ChainPolicy.oasis false` is `permissiveChainCheck`. -/
@[oasis "split.framing.writable_after_readable" ambiguity]
private theorem AMB_01_oasis_permissive_is_permissiveChainCheck (seenWritable isWrite : Bool) (len : Nat) :
    (!(seenWritable && !isWrite &&
        ((ChainPolicy.oasis false).zeroLenReadAfterWriteIsViolation || decide (len > 0)))) =
      permissiveChainCheck seenWritable isWrite len := by
  by_cases h : len = 0 <;> cases seenWritable <;> cases isWrite <;>
    simp [ChainPolicy.oasis, permissiveChainCheck, h] <;> omega

/-- Oracle placing a 0B writable descriptor at slot 0 followed by a 16B readable descriptor at slot 1. -/
def sampleZeroLenWriteThenReadOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x10000, len := 0,
                   flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT, next := 1 }
  | 1, 1 => some { addr := 0x20000, len := 16, flags := 0, next := 0 }
  | _, _ => none

/-- Theorem AMB-01 (Symmetric Zero-Length Writable Before Readable):
    A zero-length (`len = 0`) writable descriptor followed by a positive-length readable
    descriptor is rejected under `ChainPolicy.oasis true` (`WriteFollowedByRead 1`) and
    accepted under `ChainPolicy.oasis false` (`zeroLenReadAfterWriteIsViolation = false`). -/
@[oasis "split.framing.writable_after_readable" ambiguity]
private theorem AMB_01_zero_len_writable_before_readable_symmetry :
    chainSpec (.oasis true)
      { size := 4, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000, features := {} }
      { ranges := [⟨0, 0x100000⟩] } sampleZeroLenWriteThenReadOracle 0 =
        .error (.WriteFollowedByRead 1) ∧
    (chainSpec (.oasis false)
      { size := 4, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000, features := {} }
      { ranges := [⟨0, 0x100000⟩] } sampleZeroLenWriteThenReadOracle 0).isOk = true :=
  ⟨rfl, rfl⟩

/-! ## AMB-02: Non-Power-of-Two Packed Ring Sizes vs. 16-Bit Index Arithmetic (§2.8 / §2.8.10.1) -/

/-- Free-running 16-bit counter model: the slot is the counter (mod 2^16) reduced by ring size. -/
def freeRunningMod16 (startIdx count size : Nat) : Nat :=
  ((startIdx + count) % U16_MOD) % size

/-- Exact slot after `count` descriptors from `startIdx`. -/
def exactPackedSlot (startIdx count size : Nat) : Nat :=
  (startIdx + count) % size

/-- Theorem AMB-02: for a non-power-of-two packed ring size `3`, after `2^16` descriptors from
    slot 0 the free-running 16-bit counter wraps to slot 0, whereas the true slot is `1`. -/
@[oasis "split.layout.queue_size_power_of_two" ambiguity]
private theorem AMB_02_non_pow2_wrap_drift :
    freeRunningMod16 0 U16_MOD 3 ≠ exactPackedSlot 0 U16_MOD 3 := by
  decide

/-- Connection to `PackedIndex.advanceClosed`: our Packed cursor computes `exactPackedSlot`, avoiding
    the 16-bit wrap drift of `freeRunningMod16` on non-power-of-two rings. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" ambiguity]
private theorem AMB_02_advanceClosed_matches_exactPackedSlot
    (idx : PackedIndex) (size count : Nat) (hpos : size > 0) :
    (idx.advanceClosed size count).index = exactPackedSlot idx.index count size := by
  have hne : (size == 0) = false := by cases size <;> simp_all
  simp [PackedIndex.advanceClosed, exactPackedSlot, hne]

/-! ## AMB-03: Mid-Chain Unavailability Semantics in Packed Virtqueues (§2.8.6 / §2.8.17) -/

/-- Interpretation A (Quiet None): Treats any unavailable descriptor anywhere in the chain
    as an empty queue indication (`ok none`). -/
def quietUnavailableChain (_step : Nat) (avail : Bool) : Except ChainErr (Option Unit) :=
  if !avail then .ok none
  else .ok (some ())

/-- Interpretation B (Strict Error Framing): Treats mid-chain unavailable descriptors as fatal framing errors. -/
def strictUnavailableChain (step : Nat) (avail : Bool) : Except ChainErr (Option Unit) :=
  if !avail then
    if step == 0 then .ok none
    else .error (.MidChainUnavailable 0)
  else .ok (some ())

/-- Theorem AMB-03: At `step > 0`, encountering an unavailable descriptor causes Interpretation A
    to return `ok none` (masking the framing fault) while Interpretation B returns a protocol error. -/
@[oasis "packed.sg.mid_chain_unavailability" interpretation]
private theorem AMB_03_midchain_divergence :
    quietUnavailableChain 1 false = .ok none ∧
    strictUnavailableChain 1 false = .error (.MidChainUnavailable 0) :=
  ⟨rfl, rfl⟩

/-- Connection to `walkPackedChain`: our Packed chain walker implements `strictUnavailableChain`
    (`Interpretation B`), returning `.ok none` iff `step = 0` and `.error (.MidChainUnavailable _)`
    whenever `step > 0`. -/
@[oasis "packed.sg.mid_chain_unavailability" interpretation]
private theorem AMB_03_walkPackedChain_uses_strictUnavailableChain
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : PackedDescOracle)
    (fuel step : Nat) (cur : PackedIndex) (sw : Bool) (ra wa : List GuestRange) (tb : Nat)
    (d : PackedDesc)
    (hidx : cur.index < cfg.size)
    (hrd : rd step cur.index = some d)
    (hunavail : d.isAvailable cur.wrapCounter = false) :
    (walkPackedChain pol cfg ram rd (fuel + 1) step cur sw ra wa tb).map (fun _ => (none : Option Unit)) =
      if step == 0 then strictUnavailableChain 0 false else .error (.MidChainUnavailable cur.index) := by
  have h1 : ¬ (cur.index ≥ cfg.size) := by omega
  unfold walkPackedChain strictUnavailableChain
  simp only [h1, ite_false, hrd, hunavail, Bool.not_false, ite_true]
  cases step == 0 <;> rfl

end LeanVirtio.Ambiguities
