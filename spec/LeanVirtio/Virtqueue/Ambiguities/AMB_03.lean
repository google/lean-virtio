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
OASIS VIRTIO 1.4 Specification Ambiguity AMB-03:
§2.8.6 / §2.8.17 — Mid-Chain Unavailability Semantics in Packed Virtqueues.

Prose Analysis:
In Packed Virtqueues, when the head descriptor is not available, the queue is simply empty (`ok none`).
However, when a predecessor descriptor has `VIRTQ_DESC_F_NEXT` asserted and the subsequent descriptor
is not available, treating this condition as an empty queue rather than an error leaves the descriptor
chain partially processed without an associated buffer identifier.
-/

module

public import LeanVirtio.Virtqueue.Packed.Spec
import all LeanVirtio.Virtqueue.Packed.Spec
public meta import LeanVirtio.Core.Attr
import all LeanVirtio.Core.Attr
import all LeanVirtio.Core.Basic
import all LeanVirtio.Core.Features
import all LeanVirtio.Virtqueue.Common

@[expose] public section

namespace LeanVirtio.Ambiguities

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
theorem AMB_03_midchain_divergence :
    quietUnavailableChain 1 false = .ok none ∧
    strictUnavailableChain 1 false = .error (.MidChainUnavailable 0) :=
  ⟨rfl, rfl⟩

/-- Connection to `walkPackedChain`: our Packed chain walker implements `strictUnavailableChain`
    (`Interpretation B`), returning `.ok none` iff `step = 0` and `.error (.MidChainUnavailable _)`
    whenever `step > 0`. -/
@[oasis "packed.sg.mid_chain_unavailability" interpretation]
theorem AMB_03_walkPackedChain_uses_strictUnavailableChain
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
