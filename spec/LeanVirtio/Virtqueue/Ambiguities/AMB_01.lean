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
OASIS VIRTIO 1.4 Specification Ambiguity AMB-01:
§2.7.4.2 / §2.8.17 — Zero-Length Descriptors vs. Read/Write Ordering Discipline.

Prose Analysis:
OASIS mandates that device-writable descriptors must follow device-readable descriptors
in a descriptor chain. However, the prose does not explicitly specify whether a zero-length
(`len = 0`) read-only descriptor placed after a writable descriptor constitutes a protocol
violation or an ignorable no-op.
-/

module

public import LeanVirtio.Virtqueue.Split.Spec
import all LeanVirtio.Virtqueue.Split.Spec
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
import all LeanVirtio.Core.Basic
import all LeanVirtio.Core.Features
import all LeanVirtio.Virtqueue.Common

@[expose] public section

namespace LeanVirtio.Ambiguities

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
theorem AMB_01_divergence :
    permissiveChainCheck true false 0 = true ∧
    strictChainCheck true false 0 = false :=
  ⟨rfl, rfl⟩

/-- The walker's read-after-write test under `ChainPolicy.oasis true` is `strictChainCheck`. -/
@[oasis "split.framing.writable_after_readable" ambiguity]
theorem AMB_01_oasis_strict_is_strictChainCheck (seenWritable isWrite : Bool) (len : Nat) :
    (!(seenWritable && !isWrite &&
        ((ChainPolicy.oasis true).zeroLenReadAfterWriteIsViolation || decide (len > 0)))) =
      strictChainCheck seenWritable isWrite len := by
  cases seenWritable <;> cases isWrite <;> simp [ChainPolicy.oasis, strictChainCheck]

/-- The walker's read-after-write test under `ChainPolicy.oasis false` is `permissiveChainCheck`. -/
@[oasis "split.framing.writable_after_readable" ambiguity]
theorem AMB_01_oasis_permissive_is_permissiveChainCheck (seenWritable isWrite : Bool) (len : Nat) :
    (!(seenWritable && !isWrite &&
        ((ChainPolicy.oasis false).zeroLenReadAfterWriteIsViolation || decide (len > 0)))) =
      permissiveChainCheck seenWritable isWrite len := by
  by_cases h : len = 0 <;> cases seenWritable <;> cases isWrite <;>
    simp [ChainPolicy.oasis, permissiveChainCheck, h] <;> omega

/-- Oracle placing a 0B writable descriptor at slot 0 followed by a 16B readable descriptor at slot 1. -/
def sampleZeroLenWriteThenReadOracle : SplitDescOracle
  | 0, 0 => some { addr := 0x10000, len := 0,  flags := VIRTQ_DESC_F_WRITE ||| VIRTQ_DESC_F_NEXT, next := 1 }
  | 1, 1 => some { addr := 0x20000, len := 16, flags := 0, next := 0 }
  | _, _ => none

/-- Theorem AMB-01 (Symmetric Zero-Length Writable Before Readable):
    A zero-length (`len = 0`) writable descriptor followed by a positive-length readable
    descriptor is rejected under `ChainPolicy.oasis true` (`WriteFollowedByRead 1`) and
    accepted under `ChainPolicy.oasis false` (`zeroLenReadAfterWriteIsViolation = false`). -/
@[oasis "split.framing.writable_after_readable" ambiguity]
theorem AMB_01_zero_len_writable_before_readable_symmetry :
    chainSpec (.oasis true)
      { size := 4, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000, features := {} }
      { ranges := [⟨0, 0x100000⟩] } sampleZeroLenWriteThenReadOracle 0 =
        .error (.WriteFollowedByRead 1) ∧
    (chainSpec (.oasis false)
      { size := 4, descAddr := 0x1000, driverAreaAddr := 0x2000, deviceAreaAddr := 0x3000, features := {} }
      { ranges := [⟨0, 0x100000⟩] } sampleZeroLenWriteThenReadOracle 0).isOk = true :=
  ⟨rfl, rfl⟩

end LeanVirtio.Ambiguities
