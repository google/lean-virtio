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
# Split Virtqueue Specification (§2.7)

Descriptor table, layout well-formedness, direct and 1-level indirect descriptor
chain walkers, declarative acceptance relations, used-ring element recording, and
notification suppression for OASIS VIRTIO 1.4 Split Virtqueues (§2.7).
-/
module

public import LeanVirtio.Spec.Virtqueue.Common
import all LeanVirtio.Spec.Virtqueue.Common
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
import all LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Features

@[expose] public section

namespace LeanVirtio

/-- Split Virtqueue descriptor representation (§2.7.5). -/
@[oasis "split.desc.no_write_readable" definition]
structure SplitDesc where
  addr  : BitVec 64
  len   : BitVec 32
  flags : BitVec 16
  next  : BitVec 16
  deriving DecidableEq, Repr, Inhabited

namespace SplitDesc

def hasNext (d : SplitDesc) : Bool := (d.flags &&& VIRTQ_DESC_F_NEXT) != 0
/-- True iff `VIRTQ_DESC_F_WRITE` (`2`) is set, marking a device-writable buffer (§2.7.5). -/
@[oasis "split.desc.no_write_readable" decision]
def isWrite (d : SplitDesc) : Bool := (d.flags &&& VIRTQ_DESC_F_WRITE) != 0
def isIndirect (d : SplitDesc) : Bool := (d.flags &&& VIRTQ_DESC_F_INDIRECT) != 0

def toRange (d : SplitDesc) : GuestRange :=
  ⟨d.addr.toNat, d.len.toNat⟩

end SplitDesc

/-- Fields of `struct virtq_desc` (§2.7.5). -/
inductive SplitDescField where
  | addr
  | len
  | flags
  | next
  deriving DecidableEq

def splitDescLayout : WireLayout SplitDescField :=
  [.field .addr .le64, .field .len .le32, .field .flags .le16, .field .next .le16]

abbrev splitDescStride : Nat := splitDescLayout.size

/-- The fixed prefix of both `virtq_avail` and `virtq_used` (§2.7.6, §2.7.8). -/
inductive SplitRingHeaderField where
  | flags
  | idx
  deriving DecidableEq

def splitRingHeaderLayout : WireLayout SplitRingHeaderField :=
  [.field .flags .le16, .field .idx .le16]

/-- Each element of `virtq_avail.ring` is a descriptor index (§2.7.6). -/
abbrev splitAvailEntryStride : Nat := WireWidth.le16.bytes

/-- Fields of `struct virtq_used_elem` (§2.7.8). -/
inductive SplitUsedElemField where
  | id
  | len
  deriving DecidableEq

def splitUsedElemLayout : WireLayout SplitUsedElemField :=
  [.field .id .le32, .field .len .le32]

abbrev splitUsedElemStride : Nat := splitUsedElemLayout.size

/-- Width of either trailing event field, `used_event` or `avail_event` (§2.7.6, §2.7.8). -/
abbrev splitEventBytes : Nat := WireWidth.le16.bytes

namespace VqConfig

/-- Address of the Split Descriptor Table (occupies the Descriptor Area, §2.7, §2.7.5). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
abbrev descTableAddr (cfg : VqConfig) : Nat := cfg.descAddr

/-- Address of the Split Available Ring (occupies the Driver Area, §2.7, §2.7.6). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
abbrev availRingAddr (cfg : VqConfig) : Nat := cfg.driverAreaAddr

/-- Address of the Split Used Ring (occupies the Device Area, §2.7, §2.7.8). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
abbrev usedRingAddr (cfg : VqConfig) : Nat := cfg.deviceAreaAddr

/-- Byte size of Split descriptor table: `16 * size` (§2.7, §2.7.5). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
def splitDescTableBytes (cfg : VqConfig) : Nat := splitDescStride * cfg.size

/-- Byte size of Split available ring including `used_event`: `6 + 2 * size` (§2.7, §2.7.6). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
def splitAvailRingBytes (cfg : VqConfig) : Nat :=
  splitRingHeaderLayout.size + splitEventBytes + splitAvailEntryStride * cfg.size

/-- Byte size of Split used ring including `avail_event`: `6 + 8 * size` (§2.7, §2.7.8). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
def splitUsedRingBytes (cfg : VqConfig) : Nat :=
  splitRingHeaderLayout.size + splitEventBytes + splitUsedElemStride * cfg.size

/-- Guest physical range occupied by the Split Descriptor Table (`16 * size` bytes, §2.7, §2.7.5). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
def splitDescArea (cfg : VqConfig) : GuestRange :=
  ⟨cfg.descAddr, cfg.splitDescTableBytes⟩

/-- Guest physical range occupied by the Split Available Ring (`6 + 2 * size` bytes, §2.7, §2.7.6). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
def splitAvailArea (cfg : VqConfig) : GuestRange :=
  ⟨cfg.driverAreaAddr, cfg.splitAvailRingBytes⟩

/-- Guest physical range occupied by the Split Used Ring (`6 + 8 * size` bytes, §2.7, §2.7.8). -/
@[oasis "split.layout.alignment_and_contiguity" definition]
def splitUsedArea (cfg : VqConfig) : GuestRange :=
  ⟨cfg.deviceAreaAddr, cfg.splitUsedRingBytes⟩

/-- Pairwise disjointness of the three Split Virtqueue structures (Descriptor Table,
    Available Ring, Used Ring) in guest physical memory (§2.7, §2.7.1; `AMB-07`,
    `docs/oasis-issues/11`). -/
@[oasis "split.layout.alignment_and_contiguity" decision]
def splitAreasDisjoint (cfg : VqConfig) : Bool :=
  GuestRange.disjointBool cfg.splitDescArea cfg.splitAvailArea &&
  GuestRange.disjointBool cfg.splitDescArea cfg.splitUsedArea &&
  GuestRange.disjointBool cfg.splitAvailArea cfg.splitUsedArea

/-- Full well-formedness of a Split Virtqueue configuration:
    1. `size ≤ 32768` and `isPowerOfTwo size` (which implies `0 < size`, §2.7)
    2. 16B alignment for descriptor table, 2B for avail ring, 4B for used ring (§2.7.1)
    3. All three ring structures lie inside valid guest RAM ranges without 64-bit wrap
    4. Descriptor Table, Available Ring, and Used Ring are pairwise disjoint (`AMB-07`) -/
@[oasis "split.layout.queue_size_power_of_two" decision,
  oasis "split.layout.max_queue_size" decision,
  oasis "split.layout.alignment_and_contiguity" decision]
def splitWF (cfg : VqConfig) (ram : RamLayout) : Bool :=
  (cfg.size ≤ MAX_QUEUE_SIZE) &&
  isPowerOfTwo cfg.size &&
  (cfg.descAddr % 16 == 0) &&
  (cfg.driverAreaAddr % 2 == 0) &&
  (cfg.deviceAreaAddr % 4 == 0) &&
  ram.validRange cfg.splitDescArea &&
  ram.validRange cfg.splitAvailArea &&
  ram.validRange cfg.splitUsedArea &&
  cfg.splitAreasDisjoint

end VqConfig

/-! ## Notification Suppression: virtq_need_event (§2.7.7 / §2.7.10) -/

/-- Direct formalization of OASIS VIRTIO 1.4 `virtq_need_event`:
    `((uint16_t)(new_idx - event_idx - 1) < (uint16_t)(new_idx - old_idx))`. -/
@[oasis "split.notify.drv_used_flags_event_idx" decision,
  oasis "split.notify.dev_used_event_idx" decision,
  oasis "split.notify.drv_avail_event_idx" decision,
  oasis "split.notify.dev_avail_flags_event_idx" decision]
def virtqNeedEvent (eventIdx newIdx oldIdx : BitVec 16) : Bool :=
  (newIdx - eventIdx - 1) < (newIdx - oldIdx)

/-- Semantic cyclic half-open interval predicate:
    `eventIdx ∈ [oldIdx, newIdx) (mod 2^16)` in forward cyclic order. -/
@[oasis "split.notify.drv_used_flags_event_idx" definition,
  oasis "split.notify.dev_used_event_idx" definition,
  oasis "split.notify.dev_avail_flags_event_idx" definition]
def inCyclicHalfOpen16 (eventIdx newIdx oldIdx : BitVec 16) : Bool :=
  let distTotal := mod16Sub newIdx.toNat oldIdx.toNat
  let distToEvent := mod16Sub eventIdx.toNat oldIdx.toNat
  distToEvent < distTotal

/-- Read oracle interface for Split descriptor table entries. -/
abbrev SplitDescOracle := StepIdx → Nat → Option SplitDesc

/-- Validated descriptor chain representation separating readable and writable ranges,
    plus the 1-level indirect descriptor table range (when `VIRTQ_DESC_F_INDIRECT` was followed)
    captured from the single indirect-pointer read. -/
structure ValidatedChain where
  readable : List GuestRange
  writable : List GuestRange
  totalBytes : Nat
  stepsVisited : Nat
  indirectTableRange : Option GuestRange := none
  deriving DecidableEq, Repr, Inhabited

/-- Fuel-bounded Split descriptor chain traversal (§2.7.5) under policy `pol`.
    - Checks index bounds against queue size (§2.7.5) and bounds chain length by Queue Size (§2.7.5.3.1)
    - Rejects `VIRTQ_DESC_F_INDIRECT` unless negotiated (§2.7.5.3.1)
    - Enforces that readable descriptors precede writable descriptors (§2.7.4.2)
    - Enforces the `2^32` total chain length bound (§2.7.5.2)
    - Requires every non-empty buffer to be guest RAM (`RamLayout.Covers`). OASIS states no
      such driver requirement explicitly; a buffer is memory the driver offers to the device.
    - Guarantees termination bounded by fuel (queue size) -/
@[oasis "split.framing.writable_after_readable" decision,
  oasis "split.desc.total_len_and_no_loops" decision,
  oasis "split.desc.max_chain_len_queue_size" decision,
  oasis "split.desc.index_bounds_and_ram" decision]
def walkSplitChain
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : SplitDescOracle)
    (fuel : Nat)
    (step : StepIdx)
    (idx : Nat)
    (seenWritable : Bool)
    (readAcc : List GuestRange)
    (writeAcc : List GuestRange)
    (totalBytes : Nat) : Except ChainErr ValidatedChain :=
  match fuel with
  | 0 => .error (.LoopOrTooLong cfg.size)
  | fuel' + 1 =>
    if idx ≥ cfg.size then
      .error (.IndexOutOfBounds idx)
    else
      match rd step idx with
      | none => .error (.ReadFault step idx)
      | some d =>
        if d.isIndirect && !cfg.features.indirectDesc then
          .error (.UnnegotiatedFlag d.flags)
        else if d.isIndirect then
          .error (.IndirectNotModelled idx)
        else
          let isW := d.isWrite
          if seenWritable && !isW && (pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0) then
            .error (.WriteFollowedByRead idx)
          else
            let nextSeenWritable := seenWritable || (isW && (pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0))
            if totalBytes + d.len.toNat > U32_MOD then
              .error (.TotalLenOverflow totalBytes d.len.toNat)
            else
              let seg := d.toRange
              if d.len.toNat > 0 && !ram.validRange seg then
                .error (.RangeInvalid d.addr.toNat d.len.toNat)
              else
                let nextRead := if !isW && d.len.toNat > 0 then readAcc ++ [seg] else readAcc
                let nextWrite := if isW && d.len.toNat > 0 then writeAcc ++ [seg] else writeAcc
                let nextTotal := totalBytes + d.len.toNat
                if d.hasNext then
                  walkSplitChain pol cfg ram rd fuel' (step + 1) d.next.toNat nextSeenWritable nextRead nextWrite nextTotal
                else
                  .ok {
                    readable := nextRead
                    writable := nextWrite
                    totalBytes := nextTotal
                    stepsVisited := step + 1
                  }

/-- Top-level executable Split chain specification starting from `head` index (§2.7.5). -/
@[oasis "split.framing.writable_after_readable" decision,
  oasis "split.desc.total_len_and_no_loops" decision,
  oasis "split.desc.max_chain_len_queue_size" decision,
  oasis "split.desc.index_bounds_and_ram" decision]
def chainSpec
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : SplitDescOracle)
    (head : Nat) : Except ChainErr ValidatedChain :=
  walkSplitChain pol cfg ram rd cfg.size 0 head false [] [] 0

/-- Used ring entry recorded when a descriptor chain is completed (§2.7.8). -/
@[oasis "split.used.len_and_write_bounds" definition]
structure UsedElem where
  id : BitVec 32
  len : BitVec 32
  deriving DecidableEq, Repr

/-- Exact used-buffer constructor (§2.7.8, §2.7.8.2): sets `len = bytesWritten` when
    `bytesWritten ≤ writableCap` (§2.7.5.1) and `bytesWritten < 2^32` (width of `le32 len`).
    For the full OASIS relational specification allowing `len ≤ bytesWritten`, see `ValidUsedElem`.
    A chain may carry `2^32` writable bytes (§2.7.5.2), which `le32 len` cannot report if all are written. -/
@[oasis "split.used.len_and_write_bounds" decision]
def mkUsedElem (headIdx : Nat) (bytesWritten : Nat) (writableCap : Nat) : Option UsedElem :=
  if headIdx < MAX_QUEUE_SIZE && bytesWritten ≤ writableCap && bytesWritten < U32_MOD then
    some { id := BitVec.ofNat 32 headIdx, len := BitVec.ofNat 32 bytesWritten }
  else
    none

/-- Split descriptor `VIRTQ_DESC_F_INDIRECT` requires `VIRTIO_F_INDIRECT_DESC` (§2.7.5.3.1). -/
@[oasis "split.desc.indirect_negotiated" definition]
def SplitIndirectFlagValid (cfg : VqConfig) (d : SplitDesc) : Prop :=
  d.isIndirect = true → cfg.features.indirectDesc = true

/-- Boolean decision enforcing `VIRTIO_F_INDIRECT_DESC` before using `VIRTQ_DESC_F_INDIRECT` in Split queues (§2.7.5.3.1). -/
@[oasis "split.desc.indirect_negotiated" decision]
def splitIndirectFlagCheck (cfg : VqConfig) (d : SplitDesc) : Bool :=
  !(d.isIndirect && !cfg.features.indirectDesc)

/-- Exact equivalence between `splitIndirectFlagCheck` and `SplitIndirectFlagValid` (§2.7.5.3.1). -/
@[model_check "split.desc.indirect_negotiated", oasis_helper]
theorem splitIndirectFlagCheck_iff (cfg : VqConfig) (d : SplitDesc) :
    splitIndirectFlagCheck cfg d = true ↔ SplitIndirectFlagValid cfg d := by
  unfold splitIndirectFlagCheck SplitIndirectFlagValid
  cases d.isIndirect <;> cases cfg.features.indirectDesc <;> simp

/-- §2.7.5.3.1: without `VIRTIO_F_INDIRECT_DESC`, `splitIndirectFlagCheck` rejects
    `VIRTQ_DESC_F_INDIRECT`. -/
@[oasis "split.desc.indirect_negotiated" obligation]
theorem splitIndirectFlagCheck_rejects_unnegotiated
    (cfg : VqConfig) (d : SplitDesc)
    (hno : cfg.features.indirectDesc = false) (hind : d.isIndirect = true) :
    splitIndirectFlagCheck cfg d = false := by
  cases hck : splitIndirectFlagCheck cfg d with
  | false => rfl
  | true =>
    have hv := (splitIndirectFlagCheck_iff cfg d).mp hck hind
    rw [hno] at hv
    cases hv

/-! ## Declarative Virtqueue Layout Predicates (§2.7, §2.7.1, §2.8.10.1, §2.8.11) -/

private theorem two_pow_and_pred_zero (k : Nat) : 2 ^ k &&& (2 ^ k - 1) = 0 := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_self]

private theorem eq_two_pow_log2_of_and_pred_zero {n : Nat} (hn : 0 < n) (h : n &&& (n - 1) = 0) :
    n = 2 ^ n.log2 := by
  have hle : 2 ^ n.log2 ≤ n := Nat.log2_self_le (Nat.ne_of_gt hn)
  have hlt : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  refine Nat.le_antisymm (Nat.le_of_not_lt fun hgt => ?_) hle
  have h₁ : n.testBit n.log2 = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hle hlt
  have h₂ : (n - 1).testBit n.log2 = true :=
    Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (by omega) (by omega)
  have h₃ := Nat.testBit_and n (n - 1) n.log2
  rw [h, Nat.zero_testBit, h₁, h₂] at h₃
  exact Bool.false_ne_true h₃

/-- Declarative well-formedness of a Split Virtqueue layout (§2.7, §2.7.1):
    power-of-two Queue Size at most `32768` (implying `0 < cfg.size`), specified byte alignments
    (`16`, `2`, `4`), guest-RAM contiguity of Descriptor Table, Available Ring, and Used Ring, and
    pairwise disjointness of all three ring parts (`AMB-07`, `docs/oasis-issues/11`). -/
@[oasis "split.layout.queue_size_power_of_two" definition,
  oasis "split.layout.max_queue_size" definition,
  oasis "split.layout.alignment_and_contiguity" definition]
structure SplitQueueLayoutOk (cfg : VqConfig) (ram : RamLayout) : Prop where
  size_le_max : cfg.size ≤ MAX_QUEUE_SIZE
  size_pow2 : ∃ k, cfg.size = 2 ^ k
  desc_aligned : cfg.descAddr % 16 = 0
  avail_aligned : cfg.driverAreaAddr % 2 = 0
  used_aligned : cfg.deviceAreaAddr % 4 = 0
  desc_covered : ram.Covers ⟨cfg.descAddr, cfg.splitDescTableBytes⟩
  avail_covered : ram.Covers ⟨cfg.driverAreaAddr, cfg.splitAvailRingBytes⟩
  used_covered : ram.Covers ⟨cfg.deviceAreaAddr, cfg.splitUsedRingBytes⟩
  desc_avail_disjoint : GuestRange.disjoint cfg.splitDescArea cfg.splitAvailArea
  desc_used_disjoint : GuestRange.disjoint cfg.splitDescArea cfg.splitUsedArea
  avail_used_disjoint : GuestRange.disjoint cfg.splitAvailArea cfg.splitUsedArea

/-- Power-of-two Queue Size implies `0 < cfg.size`. -/
@[oasis_helper] theorem SplitQueueLayoutOk.size_pos {cfg : VqConfig} {ram : RamLayout}
    (h : SplitQueueLayoutOk cfg ram) : 0 < cfg.size := by
  obtain ⟨k, hk⟩ := h.size_pow2
  rw [hk]
  exact Nat.two_pow_pos k

/-- Exact equivalence between executable `cfg.splitWF ram = true` and `SplitQueueLayoutOk cfg ram` (§2.7, §2.7.1). -/
@[model_check "split.layout.alignment_and_contiguity",
  model_check "split.layout.max_queue_size",
  model_check "split.layout.queue_size_power_of_two", oasis_helper]
theorem splitWF_iff_layoutOk (cfg : VqConfig) (ram : RamLayout) :
    cfg.splitWF ram = true ↔ SplitQueueLayoutOk cfg ram := by
  have hpow : isPowerOfTwo cfg.size = true ↔ ∃ k, cfg.size = 2 ^ k := by
    rw [isPowerOfTwo_eq_true_iff]
    exact ⟨fun ⟨hn, h⟩ => ⟨cfg.size.log2, eq_two_pow_log2_of_and_pred_zero hn h⟩,
      fun ⟨k, hk⟩ => hk ▸ ⟨Nat.two_pow_pos k, two_pow_and_pred_zero k⟩⟩
  simp only [VqConfig.splitWF, VqConfig.splitAreasDisjoint, VqConfig.splitDescArea,
    VqConfig.splitAvailArea, VqConfig.splitUsedArea, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, RamLayout.validRange_iff, GuestRange.disjointBool_iff, hpow]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨h9, h10⟩, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨h9, h10⟩, h11⟩

/-! ## Declarative Split Descriptor Chain Predicates (§2.7.4.2, §2.7.5, §2.7.5.2, §2.7.5.3.1) -/

/-- Local acceptability of a single Split descriptor: no `INDIRECT` descriptor
    (unnegotiated: §2.7.5.3.1; negotiated: outside direct-table model), and any non-empty
    buffer lies in guest RAM. -/
@[oasis "split.desc.index_bounds_and_ram" definition]
def SplitDescLocalOk (ram : RamLayout) (d : SplitDesc) : Prop :=
  d.isIndirect = false ∧
  (d.len.toNat > 0 → ram.Covers d.toRange)

/-- §2.7.4.2 under policy `pol`: placing `later` after a device-writable `earlier` violates
    "The driver MUST place any device-writable descriptor elements after any device-readable
    descriptor elements" (parameterized by `AMB-01` for `earlier.len = 0` or `later.len = 0`). -/
@[oasis "split.framing.writable_after_readable" definition]
def ReadAfterWrite (pol : ChainPolicy) (earlier later : SplitDesc) : Prop :=
  earlier.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ earlier.len.toNat > 0) ∧
    later.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ later.len.toNat > 0)

/-- Declarative trace of a Split descriptor chain starting at `head` (§2.7.5, §2.7.5.3.1). -/
@[oasis "split.desc.total_len_and_no_loops" definition,
  oasis "split.desc.max_chain_len_queue_size" definition,
  oasis "split.desc.index_bounds_and_ram" definition]
structure SplitChainTrace (cfg : VqConfig) (rd : SplitDescOracle) (head : Nat)
    (tr : List (Nat × SplitDesc)) : Prop where
  head_eq : tr.head?.map Prod.fst = some head
  inBounds : ∀ p ∈ tr, p.1 < cfg.size
  fetched : ∀ (k : Nat) (h : k < tr.length), rd k tr[k].1 = some tr[k].2
  linked : ∀ (k : Nat) (h : k + 1 < tr.length), tr[k].2.hasNext = true ∧ tr[k].2.next.toNat = tr[k+1].1
  last : tr.getLast?.map (fun p => p.2.hasNext) = some false
  length_le : tr.length ≤ cfg.size

/-- Declarative acceptance of a Split descriptor sequence under policy `pol` (§2.7.4.2, §2.7.5.2). -/
@[oasis "split.framing.writable_after_readable" definition,
  oasis "split.desc.total_len_and_no_loops" definition]
structure SplitChainAccepted (pol : ChainPolicy) (ram : RamLayout) (ds : List SplitDesc) : Prop where
  local_ok : ∀ d ∈ ds, SplitDescLocalOk ram d
  order : ds.Pairwise (fun a b => ¬ ReadAfterWrite pol a b)
  total : (ds.map (fun d => d.len.toNat)).sum ≤ U32_MOD

/-- Device view of an accepted Split descriptor chain (§2.7.5, §2.7.5.1). -/
@[oasis "split.desc.no_write_readable" definition]
def splitChainView (ds : List SplitDesc) : ValidatedChain where
  readable := (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange
  writable := (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange
  totalBytes := (ds.map (fun d => d.len.toNat)).sum
  stepsVisited := ds.length

/-- `walkSplitChain` returns `.error (.UnnegotiatedFlag fl)` only when `VIRTQ_DESC_F_INDIRECT` is
    set in `fl` and `VIRTIO_F_INDIRECT_DESC` was not negotiated (§2.7.5.3.1). -/
@[oasis_helper] theorem walkSplitChain_unnegotiatedFlag_iff
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout) (rd : SplitDescOracle)
    (fuel : Nat) (step : StepIdx) (idx : Nat) (seenWritable : Bool)
    (readAcc writeAcc : List GuestRange) (totalBytes : Nat) (fl : BitVec 16)
    (h : walkSplitChain pol cfg ram rd fuel step idx seenWritable readAcc writeAcc totalBytes =
      .error (.UnnegotiatedFlag fl)) :
    (fl &&& VIRTQ_DESC_F_INDIRECT) != 0 ∧ cfg.features.indirectDesc = false := by
  induction fuel generalizing step idx seenWritable readAcc writeAcc totalBytes with
  | zero => simp [walkSplitChain] at h
  | succ fuel' ih =>
    unfold walkSplitChain at h
    dsimp only [] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i d _
        split at h
        · rename_i hflag
          injection h with h
          injection h with hfl_eq
          subst hfl_eq
          simpa only [SplitDesc.isIndirect, Bool.and_eq_true, Bool.not_eq_true'] using hflag
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · split at h
                · cases h
                · split at h
                  · exact ih _ _ _ _ _ _ h
                  · cases h

/-! ## Relational Used Ring Element Specification (§2.7.8.2) -/

/-- Relational specification of a valid Split used-ring element (§2.7.8, §2.7.8.2):
    - `headIdx < cfg.size`: `id` names a valid descriptor table index of queue `cfg` (§2.7.5, §2.7.8),
    - `e.id.toNat = headIdx`: `id` records the head of the completed descriptor chain,
    - "The device MUST write at least `len` bytes to descriptor, beginning at the first
      device-writable buffer, prior to updating the used `idx`." (`e.len.toNat ≤ bytesWritten`)
    - "The device MAY write more than `len` bytes to descriptor." (strict inequality permitted)
    - `bytesWritten ≤ writableCap` (§2.7.5.1 confinement to writable buffers). -/
@[oasis "split.used.len_and_write_bounds" definition]
def ValidUsedElem (cfg : VqConfig) (headIdx bytesWritten writableCap : Nat) (e : UsedElem) : Prop :=
  headIdx < cfg.size ∧
  e.id.toNat = headIdx ∧
  e.len.toNat ≤ bytesWritten ∧
  bytesWritten ≤ writableCap

/-- `mkUsedElem` is a sound refinement of `ValidUsedElem` selecting `e.len = bytesWritten`
    for any valid queue descriptor index `headIdx < cfg.size`. -/
@[oasis_helper] theorem mkUsedElem_sound_ValidUsedElem
    (cfg : VqConfig) {headIdx bytesWritten writableCap : Nat} {e : UsedElem}
    (h_head : headIdx < cfg.size)
    (h : mkUsedElem headIdx bytesWritten writableCap = some e) :
    ValidUsedElem cfg headIdx bytesWritten writableCap e := by
  unfold mkUsedElem at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨⟨h_max, h_le⟩, h_lt⟩
    cases h
    have h_id_lt : headIdx < 4294967296 := by unfold MAX_QUEUE_SIZE at h_max; omega
    have h_bw_lt : bytesWritten < 4294967296 := by unfold U32_MOD at h_lt; omega
    refine ⟨h_head, ?_, ?_, h_le⟩
    · simp [Nat.mod_eq_of_lt h_id_lt]
    · simp [Nat.mod_eq_of_lt h_bw_lt]
  · simp at h

/-- §2.7.8: `mkUsedElem` records the completed descriptor chain's head index in `id`. -/
@[oasis "split.used.len_and_write_bounds" obligation]
theorem mkUsedElem_id_eq_head
    {headIdx bytesWritten writableCap : Nat} {e : UsedElem}
    (h : mkUsedElem headIdx bytesWritten writableCap = some e) :
    e.id.toNat = headIdx :=
  (mkUsedElem_sound_ValidUsedElem
    { size := headIdx + 1, descAddr := 0, driverAreaAddr := 0, deviceAreaAddr := 0 }
    (Nat.lt_succ_self _) h).2.1

/-- §2.7.8.2: `mkUsedElem` never reports `len` greater than the bytes written (`bytesWritten`). -/
@[oasis "split.used.len_and_write_bounds" obligation]
theorem mkUsedElem_len_le_bytesWritten
    {headIdx bytesWritten writableCap : Nat} {e : UsedElem}
    (h : mkUsedElem headIdx bytesWritten writableCap = some e) :
    e.len.toNat ≤ bytesWritten :=
  (mkUsedElem_sound_ValidUsedElem
    { size := headIdx + 1, descAddr := 0, driverAreaAddr := 0, deviceAreaAddr := 0 }
    (Nat.lt_succ_self _) h).2.2.1

/-- §2.7.5.1 / §2.7.8.2: `mkUsedElem` succeeds only when `bytesWritten ≤ writableCap`. -/
@[oasis "split.used.len_and_write_bounds" obligation]
theorem mkUsedElem_bytesWritten_le_writableCap
    {headIdx bytesWritten writableCap : Nat} {e : UsedElem}
    (h : mkUsedElem headIdx bytesWritten writableCap = some e) :
    bytesWritten ≤ writableCap :=
  (mkUsedElem_sound_ValidUsedElem
    { size := headIdx + 1, descAddr := 0, driverAreaAddr := 0, deviceAreaAddr := 0 }
    (Nat.lt_succ_self _) h).2.2.2

/-- §2.7.8.2: `ValidUsedElem` preserves the `MAY` clause allowing the device to write strictly
    more bytes than reported in `len`. -/
@[oasis "split.used.len_and_write_bounds" obligation]
theorem validUsedElem_may_write_more_than_len
    (cfg : VqConfig) {headIdx bytesWritten writableCap : Nat} {e : UsedElem}
    (h_head : headIdx < cfg.size)
    (h_id : e.id.toNat = headIdx)
    (h_more : e.len.toNat < bytesWritten)
    (h_cap : bytesWritten ≤ writableCap) :
    ValidUsedElem cfg headIdx bytesWritten writableCap e :=
  ⟨h_head, h_id, Nat.le_of_lt h_more, h_cap⟩

/-- Decode a 16-byte little-endian slice into a Split Virtqueue descriptor (`struct virtq_desc`, §2.7.5):
    `le64 addr; le32 len; le16 flags; le16 next;`. -/
def decodeSplitDescLE : List UInt8 → Option SplitDesc
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
    some {
      addr  := decodeLE64 b0 b1 b2 b3 b4 b5 b6 b7
      len   := decodeLE32 b8 b9 b10 b11
      flags := decodeLE16 b12 b13
      next  := decodeLE16 b14 b15
    }
  | _ => none

/-- Encode a Split Virtqueue descriptor into 16 little-endian bytes (§2.7.5). -/
def encodeSplitDescLE (d : SplitDesc) : List UInt8 :=
  encodeLE64 d.addr ++ encodeLE32 d.len ++ encodeLE16 d.flags ++ encodeLE16 d.next

/-- Decode the `idx`-th 16-byte Split descriptor from a table at `tableAddr` in `mem`. -/
def readSplitDescAt (mem : GuestByteMem) (tableAddr : Addr) (idx : Nat) : Option SplitDesc :=
  decodeSplitDescLE (readBytesAt mem (tableAddr + splitDescStride * idx) splitDescStride)

/-- Under `VIRTIO_F_IN_ORDER` (§2.7.5.2 `split.desc.in_order_next_offsets`), a Split ring descriptor at
    slot `idx` that chains to another descriptor must set `next = 0` when `idx = size - 1` and
    `next = idx + 1` otherwise. -/
def splitRingInOrderNextOk (size : Nat) (idx : Nat) (d : SplitDesc) : Bool :=
  !d.hasNext || decide (d.next.toNat == (if idx + 1 == size then 0 else idx + 1))

/-- Under `VIRTIO_F_IN_ORDER` (§2.7.5.3.1 `split.indirect.driver_table_rules`), an indirect table
    descriptor at entry `idx` must place descriptors sequentially (`next = idx + 1` whenever `hasNext`). -/
def splitIndirectInOrderNextOk (idx : Nat) (d : SplitDesc) : Bool :=
  !d.hasNext || decide (d.next.toNat == idx + 1)

/-! ## 1-Level `VIRTIO_F_INDIRECT_DESC` Split Chain Specification (§2.7.5.3.1, §2.7.5.3.2) -/

/-- Explicit error taxonomy for Split Virtqueue chains with 1-level `VIRTIO_F_INDIRECT_DESC` support. -/
inductive SplitIndirectError where
  | indexOutOfBounds (idx : Nat) (size : Nat)
  | oracleFault (step : Nat) (idx : Nat)
  | unnegotiatedIndirect (step : Nat) (idx : Nat)
  | indirectWithNext (step : Nat) (idx : Nat)
  | invalidIndirectTableLen (step : Nat) (idx : Nat) (len : Nat)
  | invalidIndirectTableRange (step : Nat) (idx : Nat) (reg : GuestRange)
  | nestedIndirectForbidden (step : Nat) (indIdx : Nat)
  | indirectIndexOutOfBounds (step : Nat) (indIdx : Nat) (tableEntries : Nat)
  | directInOrderViolation (step : Nat) (idx : Nat) (nextIdx : Nat)
  | indirectInOrderViolation (step : Nat) (indIdx : Nat) (nextIdx : Nat)
  | invalidBufferRange (step : Nat) (idx : Nat) (reg : GuestRange)
  | writeOrderViolation (step : Nat) (idx : Nat)
  | totalLengthOverflow (step : Nat) (newTotal : Nat)
  | loopOrLimitExceeded (stepsVisited : Nat)
  deriving DecidableEq, Repr

/-- Step-indexed oracle for an indirect Split descriptor table `(step, indirectEntryIdx) → Option SplitDesc`. -/
abbrev SplitIndirectOracle := StepIdx → Nat → Option SplitDesc

/-- Validate a single indirect table descriptor `d` (excluding link structure):
    1. Must NOT set `VIRTQ_DESC_F_INDIRECT` (§2.7.5.3.1: only one indirect table level allowed).
    2. Under `inOrder = true`, `next` must equal `idx + 1` whenever `hasNext` is set.
    3. Any non-empty buffer range must lie in guest RAM. -/
def SplitIndirectEntryLocalOk (ram : RamLayout) (inOrder : Bool)
    (idx : Nat) (d : SplitDesc) : Prop :=
  d.isIndirect = false ∧
  (inOrder = true → d.hasNext = true → d.next.toNat = idx + 1) ∧
  (d.len.toNat > 0 → ram.Covers d.toRange)

/-- Executable walker for a 1-level Split indirect descriptor table of `tableEntries = tableBytes / 16`
    entries (§2.7.5.3.1, §2.7.5.3.2). -/
def walkSplitIndirectTable
    (pol : ChainPolicy)
    (ram : RamLayout)
    (inOrder : Bool)
    (tableEntries : Nat)
    (indRd : SplitIndirectOracle)
    (fuel : Nat)
    (step : StepIdx)
    (indIdx : Nat)
    (seenWrite : Bool)
    (readAcc : List GuestRange)
    (writeAcc : List GuestRange)
    (totalBytes : Nat) : Except SplitIndirectError ValidatedChain :=
  match fuel with
  | 0 => .error (.loopOrLimitExceeded step)
  | fuel' + 1 =>
    if indIdx >= tableEntries then
      .error (.indirectIndexOutOfBounds step indIdx tableEntries)
    else
      match indRd step indIdx with
      | none => .error (.oracleFault step indIdx)
      | some d =>
        if d.isIndirect then
          .error (.nestedIndirectForbidden step indIdx)
        else if inOrder && d.hasNext && decide (d.next.toNat != indIdx + 1) then
          .error (.indirectInOrderViolation step indIdx d.next.toNat)
        else
          let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true
          if !segOk then
            .error (.invalidBufferRange step indIdx d.toRange)
          else
            let isReadAfterWrite :=
              seenWrite && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))
            if isReadAfterWrite then
              .error (.writeOrderViolation step indIdx)
            else
              let newTotal := totalBytes + d.len.toNat
              if newTotal > U32_MOD then
                .error (.totalLengthOverflow step newTotal)
              else
                let seenWrite' := seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0)))
                let readAcc'   := if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc
                let writeAcc'  := if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc
                if d.hasNext then
                  walkSplitIndirectTable pol ram inOrder tableEntries indRd
                    fuel' (step + 1) d.next.toNat seenWrite' readAcc' writeAcc' newTotal
                else
                  .ok {
                    readable     := readAcc'
                    writable     := writeAcc'
                    totalBytes   := newTotal
                    stepsVisited := step + 1
                  }

/-- Executable Split chain walker supporting zero or more direct descriptors followed by an optional
    terminal `VIRTQ_DESC_F_INDIRECT` table descriptor (§2.7.5.3.1, §2.7.5.3.2):
    - Enforces `cfg.features.indirectDesc` when `d.isIndirect` is set.
    - Rejects `d.isIndirect && d.hasNext` (§2.7.5.3.1: driver MUST NOT set both `F_INDIRECT` and `F_NEXT`).
    - Ignores `VIRTQ_DESC_F_WRITE` on the indirect pointer descriptor (§2.7.5.3.2: device MUST ignore
      `F_WRITE` on the descriptor referencing the indirect table).
    - Validates `d.len.toNat > 0 ∧ d.len.toNat % 16 == 0` and `ram.validRange d.toRange` for the indirect table. -/
@[oasis "split.indirect.device_table_handling" decision,
  oasis "split.desc.indirect_negotiated" decision]
def walkSplitChainWithIndirect
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (directRd : SplitDescOracle)
    (indRd : SplitIndirectOracle)
    (fuel : Nat)
    (step : StepIdx)
    (currIdx : Nat)
    (seenWrite : Bool)
    (readAcc : List GuestRange)
    (writeAcc : List GuestRange)
    (totalBytes : Nat) : Except SplitIndirectError ValidatedChain :=
  match fuel with
  | 0 => .error (.loopOrLimitExceeded step)
  | fuel' + 1 =>
    if currIdx >= cfg.size then
      .error (.indexOutOfBounds currIdx cfg.size)
    else
      match directRd step currIdx with
      | none => .error (.oracleFault step currIdx)
      | some d =>
        if d.isIndirect then
          if !cfg.features.indirectDesc then
            .error (.unnegotiatedIndirect step currIdx)
          else if d.hasNext then
            .error (.indirectWithNext step currIdx)
          else if d.len.toNat == 0 || d.len.toNat % splitDescStride != 0 then
            .error (.invalidIndirectTableLen step currIdx d.len.toNat)
          else if !ram.validRange d.toRange then
            .error (.invalidIndirectTableRange step currIdx d.toRange)
          else
            let tableEntries := d.len.toNat / splitDescStride
            let indFuel := min (fuel' + 1) tableEntries
            -- Note (§2.7.5.3.2): `d.isWrite` on the indirect pointer descriptor is ignored,
            -- the indirect pointer descriptor itself does not consume buffer-descriptor budget
            -- `fuel' + 1` (so `stepsVisited` counts only buffer descriptors), while the
            -- indirect oracle access counter starts strictly after the pointer read (`step + 1`).
            match walkSplitIndirectTable pol ram cfg.features.inOrder tableEntries indRd
                    indFuel (step + 1) 0 seenWrite readAcc writeAcc totalBytes with
            | .ok indVc =>
              .ok { indVc with
                    stepsVisited       := indVc.stepsVisited - 1
                    indirectTableRange := some d.toRange }
            | .error e => .error e
        else if cfg.features.inOrder && !splitRingInOrderNextOk cfg.size currIdx d then
          .error (.directInOrderViolation step currIdx d.next.toNat)
        else
          let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true
          if !segOk then
            .error (.invalidBufferRange step currIdx d.toRange)
          else
            let isReadAfterWrite :=
              seenWrite && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))
            if isReadAfterWrite then
              .error (.writeOrderViolation step currIdx)
            else
              let newTotal := totalBytes + d.len.toNat
              if newTotal > U32_MOD then
                .error (.totalLengthOverflow step newTotal)
              else
                let seenWrite' := seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0)))
                let readAcc'   := if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc
                let writeAcc'  := if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc
                if d.hasNext then
                  walkSplitChainWithIndirect pol cfg ram directRd indRd
                    fuel' (step + 1) d.next.toNat seenWrite' readAcc' writeAcc' newTotal
                else
                  .ok {
                    readable     := readAcc'
                    writable     := writeAcc'
                    totalBytes   := newTotal
                    stepsVisited := step + 1
                  }

/-- Top-level Split descriptor chain specification with 1-level `VIRTIO_F_INDIRECT_DESC` support (§2.7.5.3.2). -/
@[oasis "split.indirect.device_table_handling" decision,
  oasis "split.desc.indirect_negotiated" decision]
def chainSpecWithIndirect
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (directRd : SplitDescOracle)
    (indRd : SplitIndirectOracle)
    (headIdx : Nat) : Except SplitIndirectError ValidatedChain :=
  walkSplitChainWithIndirect pol cfg ram directRd indRd cfg.size 0 headIdx false [] [] 0

/-- Declarative acceptance predicate for a sequence of indirect Split descriptors `tr`
    starting after `seenWrite` and `initBytes` from any preceding direct descriptors (§2.7.5.3.1, §2.7.5.3.2). -/
def SplitIndirectTableAccepted (pol : ChainPolicy) (ram : RamLayout) (inOrder : Bool)
    (seenWrite : Bool) (initBytes : Nat) (tr : List (Nat × SplitDesc)) : Prop :=
  let ds := tr.map Prod.snd
  (∀ p ∈ tr, SplitIndirectEntryLocalOk ram inOrder p.1 p.2) ∧
  (seenWrite = true → ∀ d ∈ ds, ¬ (d.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0))) ∧
  ds.Pairwise (fun a b => ¬ ReadAfterWrite pol a b) ∧
  initBytes + (ds.map (fun d => d.len.toNat)).sum ≤ U32_MOD

/-- Structural link relation for a 1-level Split indirect descriptor table of `tableEntries` slots (§2.7.5.3.2). -/
def SplitIndirectChainLinks (tableEntries : Nat) (indRd : SplitIndirectOracle) :
    Nat → Nat → List (Nat × SplitDesc) → Prop
  | _, _, [] => False
  | step, idx, p :: rest =>
    p.1 = idx ∧ idx < tableEntries ∧ indRd step idx = some p.2 ∧
      ((rest = [] ∧ p.2.hasNext = false) ∨
        (p.2.hasNext = true ∧ SplitIndirectChainLinks tableEntries indRd (step + 1) p.2.next.toNat rest))

/-- Canonical `ValidatedChain` accumulator output after appending indirect/direct descriptors `ds`
    starting from `(step, readAcc, writeAcc, initBytes)` (§2.7.5.3.2). -/
def splitChainAccumView (step : Nat) (readAcc writeAcc : List GuestRange)
    (initBytes : Nat) (ds : List SplitDesc) : ValidatedChain where
  readable     := readAcc ++ (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange
  writable     := writeAcc ++ (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map SplitDesc.toRange
  totalBytes   := initBytes + (ds.map (fun d => d.len.toNat)).sum
  stepsVisited := step + ds.length

/-- §2.7.5.3.2 (`split.indirect.device_table_handling`): Declarative validity of a Split direct
    descriptor `ptr` referencing an indirect descriptor table. Notably, `ptr.isWrite`
    (`flags & VIRTQ_DESC_F_WRITE`) is absent and ignored by the device. -/
@[oasis "split.indirect.device_table_handling" definition]
structure SplitIndirectPtrValid (cfg : VqConfig) (ram : RamLayout) (ptr : SplitDesc) : Prop where
  is_indirect : ptr.isIndirect = true
  feature_negotiated : cfg.features.indirectDesc = true
  no_next : ptr.hasNext = false
  table_len_aligned : ptr.len.toNat > 0 ∧ ptr.len.toNat % 16 = 0
  table_in_ram : ram.Covers ptr.toRange

/-- §2.7.5.3.2 (`split.indirect.device_table_handling`): Declarative step-indexed relation modeling
    device handling of zero or more normal chained Split descriptors (`direct_cons` / `direct_last`)
    optionally followed by a single terminal `VIRTQ_DESC_F_INDIRECT` descriptor (`terminal_indirect`)
    whose `VIRTQ_DESC_F_WRITE` flag is ignored when transitioning into the indirect table. -/
@[oasis "split.indirect.device_table_handling" definition]
inductive SplitChainWithIndirectRel
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle) :
    Nat → StepIdx → Nat → Bool → List GuestRange → List GuestRange → Nat → ValidatedChain → Prop where
  | direct_last {fuel' step currIdx : Nat} {seenWrite : Bool}
      {readAcc writeAcc : List GuestRange} {totalBytes : Nat} {d : SplitDesc}
      (hbnd : currIdx < cfg.size)
      (hrd : directRd step currIdx = some d)
      (hnotInd : d.isIndirect = false)
      (hseg : d.len.toNat > 0 → ram.Covers d.toRange)
      (hnraw : ¬ (seenWrite = true ∧ d.isWrite = false ∧
        (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)))
      (htot : totalBytes + d.len.toNat ≤ U32_MOD)
      (hnoNext : d.hasNext = false) :
      SplitChainWithIndirectRel pol cfg ram directRd indRd
        (fuel' + 1) step currIdx seenWrite readAcc writeAcc totalBytes
        { readable     := if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc
          writable     := if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc
          totalBytes   := totalBytes + d.len.toNat
          stepsVisited := step + 1 }
  | direct_cons {fuel' step currIdx : Nat} {seenWrite : Bool}
      {readAcc writeAcc : List GuestRange} {totalBytes : Nat} {d : SplitDesc} {vc : ValidatedChain}
      (hbnd : currIdx < cfg.size)
      (hrd : directRd step currIdx = some d)
      (hnotInd : d.isIndirect = false)
      (hinOrd : cfg.features.inOrder = true → d.next.toNat = (if currIdx + 1 = cfg.size then 0 else currIdx + 1))
      (hseg : d.len.toNat > 0 → ram.Covers d.toRange)
      (hnraw : ¬ (seenWrite = true ∧ d.isWrite = false ∧
        (pol.zeroLenReadAfterWriteIsViolation = true ∨ d.len.toNat > 0)))
      (htot : totalBytes + d.len.toNat ≤ U32_MOD)
      (hhasNext : d.hasNext = true)
      (htail : SplitChainWithIndirectRel pol cfg ram directRd indRd
        fuel' (step + 1) d.next.toNat
        (seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))))
        (if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc)
        (if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc)
        (totalBytes + d.len.toNat) vc) :
      SplitChainWithIndirectRel pol cfg ram directRd indRd
        (fuel' + 1) step currIdx seenWrite readAcc writeAcc totalBytes vc
  | terminal_indirect {fuel' step currIdx : Nat} {seenWrite : Bool}
      {readAcc writeAcc : List GuestRange} {totalBytes : Nat} {ptr : SplitDesc}
      {indTr : List (Nat × SplitDesc)}
      (hbnd : currIdx < cfg.size)
      (hrd : directRd step currIdx = some ptr)
      (hptr : SplitIndirectPtrValid cfg ram ptr)
      (hlen : indTr.length ≤ min (fuel' + 1) (ptr.len.toNat / 16))
      (hlinks : SplitIndirectChainLinks (ptr.len.toNat / 16) indRd (step + 1) 0 indTr)
      (hacc : SplitIndirectTableAccepted pol ram cfg.features.inOrder seenWrite totalBytes indTr) :
      SplitChainWithIndirectRel pol cfg ram directRd indRd
        (fuel' + 1) step currIdx seenWrite readAcc writeAcc totalBytes
        { splitChainAccumView step readAcc writeAcc totalBytes (indTr.map Prod.snd) with
          indirectTableRange := some ptr.toRange }

/-- §2.7.5.3.2 (`split.indirect.device_table_handling`): Top-level declarative acceptance predicate
    for a Split Virtqueue chain of zero or more normal chained direct descriptors optionally followed
    by a single terminal `VIRTQ_DESC_F_INDIRECT` table descriptor (ignoring `VIRTQ_DESC_F_WRITE` on
    the indirect pointer descriptor). -/
@[oasis "split.indirect.device_table_handling" definition]
def SplitDeviceIndirectChainAccepted
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : SplitDescOracle) (indRd : SplitIndirectOracle)
    (headIdx : Nat) (vc : ValidatedChain) : Prop :=
  SplitChainWithIndirectRel pol cfg ram directRd indRd cfg.size 0 headIdx false [] [] 0 vc

/-! ## Split Ring Notification Suppression Flags (§2.7.6, §2.7.8) -/

/-- Available-ring flag bit advising the device that used-buffer notifications are not needed
    when `VIRTIO_F_EVENT_IDX` is not negotiated (§2.7.6, §2.7.7.1). -/
@[oasis "split.notify.drv_used_flags_no_event_idx" definition]
def VIRTQ_AVAIL_F_NO_INTERRUPT : BitVec 16 := 1

/-- Used-ring flag bit advising the driver that available-buffer notifications are not needed
    when `VIRTIO_F_EVENT_IDX` is not negotiated (§2.7.8, §2.7.10.2). -/
@[oasis "split.notify.dev_avail_flags_no_event_idx" definition]
def VIRTQ_USED_F_NO_NOTIFY : BitVec 16 := 1

/-! ## §2.7.7.1 Driver Requirements: Used Buffer Notification Suppression -/

/-- Driver invariant on `avail.flags` (§2.7.7.1):
    - If `VIRTIO_F_EVENT_IDX` is not negotiated, `flags` MUST be `0` or `1`.
    - If `VIRTIO_F_EVENT_IDX` is negotiated, `flags` MUST be `0`. -/
@[oasis "split.notify.drv_used_flags_no_event_idx" definition,
  oasis "split.notify.drv_used_flags_event_idx" definition]
def SplitDriverAvailFlagsOk (features : VqFeatures) (availFlags : BitVec 16) : Prop :=
  if features.eventIdx then
    availFlags = 0
  else
    availFlags = 0 ∨ availFlags = VIRTQ_AVAIL_F_NO_INTERRUPT

/-- Boolean decision validating driver `avail.flags` against `VIRTIO_F_EVENT_IDX` (§2.7.7.1). -/
@[oasis "split.notify.drv_used_flags_no_event_idx" decision,
  oasis "split.notify.drv_used_flags_event_idx" decision]
def splitDriverAvailFlagsCheck (features : VqFeatures) (availFlags : BitVec 16) : Bool :=
  if features.eventIdx then
    availFlags == 0
  else
    availFlags == 0 || availFlags == VIRTQ_AVAIL_F_NO_INTERRUPT

/-- Exact equivalence between `splitDriverAvailFlagsCheck` and `SplitDriverAvailFlagsOk` (§2.7.7.1). -/
@[model_check "split.notify.drv_used_flags_event_idx",
  model_check "split.notify.drv_used_flags_no_event_idx", oasis_helper]
theorem splitDriverAvailFlagsCheck_iff (features : VqFeatures) (availFlags : BitVec 16) :
    splitDriverAvailFlagsCheck features availFlags = true ↔
      SplitDriverAvailFlagsOk features availFlags := by
  unfold splitDriverAvailFlagsCheck SplitDriverAvailFlagsOk
  cases features.eventIdx <;> simp

/-- §2.7.7.1: without `VIRTIO_F_EVENT_IDX`, `splitDriverAvailFlagsCheck` accepts only `0` or `1`. -/
@[oasis "split.notify.drv_used_flags_no_event_idx" obligation]
theorem splitDriverAvailFlagsCheck_no_eventIdx_sound
    (features : VqFeatures) (hno : features.eventIdx = false) (availFlags : BitVec 16)
    (hok : splitDriverAvailFlagsCheck features availFlags = true) :
    availFlags = 0 ∨ availFlags = VIRTQ_AVAIL_F_NO_INTERRUPT := by
  have h := (splitDriverAvailFlagsCheck_iff features availFlags).mp hok
  simpa [SplitDriverAvailFlagsOk, hno] using h

/-- §2.7.7.1: without `VIRTIO_F_EVENT_IDX`, the driver `MAY` set `avail.flags` to `1`. -/
@[oasis "split.notify.drv_used_flags_no_event_idx" obligation]
theorem splitDriverAvailFlagsCheck_no_eventIdx_may_one
    (features : VqFeatures) (hno : features.eventIdx = false) :
    splitDriverAvailFlagsCheck features VIRTQ_AVAIL_F_NO_INTERRUPT = true :=
  (splitDriverAvailFlagsCheck_iff features VIRTQ_AVAIL_F_NO_INTERRUPT).mpr
    (by simp [SplitDriverAvailFlagsOk, hno])

/-- §2.7.7.1: with `VIRTIO_F_EVENT_IDX`, `splitDriverAvailFlagsCheck` accepts only `flags = 0`. -/
@[oasis "split.notify.drv_used_flags_event_idx" obligation]
theorem splitDriverAvailFlagsCheck_eventIdx_sound
    (features : VqFeatures) (hei : features.eventIdx = true) (availFlags : BitVec 16)
    (hok : splitDriverAvailFlagsCheck features availFlags = true) :
    availFlags = 0 := by
  have h := (splitDriverAvailFlagsCheck_iff features availFlags).mp hok
  simpa [SplitDriverAvailFlagsOk, hei] using h

/-- Device-side check on `avail.flags` during used-buffer notification checks (§2.7.7.2):
    when `VIRTIO_F_EVENT_IDX` is negotiated, the device MUST ignore bit 0 (`VIRTQ_AVAIL_F_NO_INTERRUPT`),
    rejecting only unknown/reserved flag bits (`availFlags > 1`). -/
@[oasis "split.notify.dev_used_no_event_idx" decision,
  oasis "split.notify.dev_used_event_idx" decision]
def splitDevCheckAvailFlagsOk (availFlags : BitVec 16) : Bool :=
  availFlags == 0 || availFlags == VIRTQ_AVAIL_F_NO_INTERRUPT

/-! ## §2.7.7.2 Device Requirements: Used Buffer Notification Suppression -/

/-- Normative device obligation for sending a used-buffer notification (§2.7.7.2):
    - When `VIRTIO_F_EVENT_IDX` is not negotiated: ignores `used_event`; if lower bit of `flags`
      is `0`, `MUST` notify; if `1`, `SHOULD NOT` notify.
    - When `VIRTIO_F_EVENT_IDX` is negotiated: ignores lower bit of `flags`; if `virtqNeedEvent`
      fires, `MUST` notify; otherwise `SHOULD NOT` notify. -/
@[oasis "split.notify.dev_used_no_event_idx" definition,
  oasis "split.notify.dev_used_event_idx" definition]
def splitUsedNotifyObligation
    (features : VqFeatures) (availFlags usedEvent newIdx oldIdx : BitVec 16) : NotifyObligation :=
  if features.eventIdx then
    if virtqNeedEvent usedEvent newIdx oldIdx then .mustNotify else .shouldNotNotify
  else
    if (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0 then .mustNotify else .shouldNotNotify

/-- Conforming boolean decision for sending a Split used-buffer notification (§2.7.7.2). -/
@[oasis "split.notify.dev_used_no_event_idx" decision,
  oasis "split.notify.dev_used_event_idx" decision]
def splitShouldSendUsedNotify
    (features : VqFeatures) (availFlags usedEvent newIdx oldIdx : BitVec 16) : Bool :=
  (splitUsedNotifyObligation features availFlags usedEvent newIdx oldIdx).shouldSend

/-- §2.7.7.2: when `VIRTIO_F_EVENT_IDX` is not negotiated, the device ignores `used_event`. -/
@[oasis "split.notify.dev_used_no_event_idx" obligation]
theorem splitUsedNotify_ignores_usedEvent_when_no_eventIdx
    (features : VqFeatures) (hno : features.eventIdx = false)
    (availFlags e1 e2 newIdx oldIdx : BitVec 16) :
    splitUsedNotifyObligation features availFlags e1 newIdx oldIdx =
      splitUsedNotifyObligation features availFlags e2 newIdx oldIdx := by
  simp [splitUsedNotifyObligation, hno]

/-- §2.7.7.2: when `VIRTIO_F_EVENT_IDX` is not negotiated, `flags = 0` yields `mustNotify` and
    `flags = 1` yields `shouldNotNotify`. -/
@[oasis_helper] theorem splitUsedNotify_no_eventIdx_iff
    (features : VqFeatures) (hno : features.eventIdx = false)
    (usedEvent newIdx oldIdx : BitVec 16) :
    splitUsedNotifyObligation features 0 usedEvent newIdx oldIdx = .mustNotify ∧
    splitUsedNotifyObligation features VIRTQ_AVAIL_F_NO_INTERRUPT usedEvent newIdx oldIdx =
      .shouldNotNotify := by
  simp [splitUsedNotifyObligation, hno, VIRTQ_AVAIL_F_NO_INTERRUPT]

/-- §2.7.7.2: `splitDevCheckAvailFlagsOk` accepts exactly `0` and `VIRTQ_AVAIL_F_NO_INTERRUPT`. -/
@[oasis_helper] theorem splitDevCheckAvailFlagsOk_iff (availFlags : BitVec 16) :
    splitDevCheckAvailFlagsOk availFlags = true ↔
      availFlags = 0 ∨ availFlags = VIRTQ_AVAIL_F_NO_INTERRUPT := by
  simp [splitDevCheckAvailFlagsOk]

/-- §2.7.7.2: when `VIRTIO_F_EVENT_IDX` is not negotiated, `splitShouldSendUsedNotify` sends
    iff `availFlags` bit 0 (`VIRTQ_AVAIL_F_NO_INTERRUPT`) is 0. -/
@[oasis_helper] theorem splitShouldSendUsedNotify_no_eventIdx_iff
    (features : VqFeatures) (hno : features.eventIdx = false)
    (availFlags usedEvent newIdx oldIdx : BitVec 16) :
    splitShouldSendUsedNotify features availFlags usedEvent newIdx oldIdx =
      ((availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0) := by
  unfold splitShouldSendUsedNotify splitUsedNotifyObligation
  simp only [hno, Bool.false_eq_true, ↓reduceIte]
  cases (availFlags &&& VIRTQ_AVAIL_F_NO_INTERRUPT) == 0 <;> rfl

/-- §2.7.7.2: when `VIRTIO_F_EVENT_IDX` is negotiated, `splitUsedNotifyObligation` ignores all
    bits of `avail.flags` (stronger helper supporting `splitUsedNotify_ignores_flag_bit0_when_eventIdx`). -/
private theorem splitUsedNotify_ignores_flags_when_eventIdx
    (features : VqFeatures) (hei : features.eventIdx = true)
    (f1 f2 usedEvent newIdx oldIdx : BitVec 16) :
    splitUsedNotifyObligation features f1 usedEvent newIdx oldIdx =
      splitUsedNotifyObligation features f2 usedEvent newIdx oldIdx := by
  simp [splitUsedNotifyObligation, hei]

/-- §2.7.7.2: when `VIRTIO_F_EVENT_IDX` is negotiated, the device ignores the lower bit of
    `avail.flags`. -/
@[oasis "split.notify.dev_used_event_idx" obligation]
theorem splitUsedNotify_ignores_flag_bit0_when_eventIdx
    (features : VqFeatures) (hei : features.eventIdx = true)
    (availFlags usedEvent newIdx oldIdx : BitVec 16) :
    splitUsedNotifyObligation features availFlags usedEvent newIdx oldIdx =
      splitUsedNotifyObligation features (availFlags ^^^ VIRTQ_AVAIL_F_NO_INTERRUPT)
        usedEvent newIdx oldIdx :=
  splitUsedNotify_ignores_flags_when_eventIdx features hei availFlags
    (availFlags ^^^ VIRTQ_AVAIL_F_NO_INTERRUPT) usedEvent newIdx oldIdx

/-- §2.7.7.2: when `VIRTIO_F_EVENT_IDX` is negotiated, `splitShouldSendUsedNotify` coincides
    with `virtqNeedEvent`. -/
@[oasis_helper] theorem splitShouldSendUsedNotify_eventIdx_eq_virtqNeedEvent
    (features : VqFeatures) (hei : features.eventIdx = true)
    (availFlags usedEvent newIdx oldIdx : BitVec 16) :
    splitShouldSendUsedNotify features availFlags usedEvent newIdx oldIdx =
      virtqNeedEvent usedEvent newIdx oldIdx := by
  unfold splitShouldSendUsedNotify splitUsedNotifyObligation
  simp only [hei, ite_true]
  cases virtqNeedEvent usedEvent newIdx oldIdx <;> rfl

/-! ## §2.7.10.1 & §2.7.10.2 Available Buffer Notification Suppression -/

/-- Device invariant on `used.flags` (§2.7.10.2):
    - If `VIRTIO_F_EVENT_IDX` is not negotiated, `flags` MUST be `0` or `1`.
    - If `VIRTIO_F_EVENT_IDX` is negotiated, `flags` MUST be `0`. -/
@[oasis "split.notify.dev_avail_flags_no_event_idx" definition,
  oasis "split.notify.dev_avail_flags_event_idx" definition]
def SplitDeviceUsedFlagsOk (features : VqFeatures) (usedFlags : BitVec 16) : Prop :=
  if features.eventIdx then
    usedFlags = 0
  else
    usedFlags = 0 ∨ usedFlags = VIRTQ_USED_F_NO_NOTIFY

/-- Boolean decision validating device `used.flags` against `VIRTIO_F_EVENT_IDX` (§2.7.10.2). -/
@[oasis "split.notify.dev_avail_flags_no_event_idx" decision,
  oasis "split.notify.dev_avail_flags_event_idx" decision]
def splitDeviceUsedFlagsCheck (features : VqFeatures) (usedFlags : BitVec 16) : Bool :=
  if features.eventIdx then
    usedFlags == 0
  else
    usedFlags == 0 || usedFlags == VIRTQ_USED_F_NO_NOTIFY

/-- Exact equivalence between `splitDeviceUsedFlagsCheck` and `SplitDeviceUsedFlagsOk` (§2.7.10.2). -/
@[model_check "split.notify.dev_avail_flags_event_idx",
  model_check "split.notify.dev_avail_flags_no_event_idx", oasis_helper]
theorem splitDeviceUsedFlagsCheck_iff (features : VqFeatures) (usedFlags : BitVec 16) :
    splitDeviceUsedFlagsCheck features usedFlags = true ↔
      SplitDeviceUsedFlagsOk features usedFlags := by
  unfold splitDeviceUsedFlagsCheck SplitDeviceUsedFlagsOk
  cases features.eventIdx <;> simp

/-- §2.7.10.2: without `VIRTIO_F_EVENT_IDX`, `splitDeviceUsedFlagsCheck` accepts only `0` or `1`. -/
@[oasis "split.notify.dev_avail_flags_no_event_idx" obligation]
theorem splitDeviceUsedFlagsCheck_no_eventIdx_sound
    (features : VqFeatures) (hno : features.eventIdx = false) (usedFlags : BitVec 16)
    (hok : splitDeviceUsedFlagsCheck features usedFlags = true) :
    usedFlags = 0 ∨ usedFlags = VIRTQ_USED_F_NO_NOTIFY := by
  have h := (splitDeviceUsedFlagsCheck_iff features usedFlags).mp hok
  simpa [SplitDeviceUsedFlagsOk, hno] using h

/-- §2.7.10.2: without `VIRTIO_F_EVENT_IDX`, the device `MAY` set `used.flags` to `1`. -/
@[oasis "split.notify.dev_avail_flags_no_event_idx" obligation]
theorem splitDeviceUsedFlagsCheck_no_eventIdx_may_one
    (features : VqFeatures) (hno : features.eventIdx = false) :
    splitDeviceUsedFlagsCheck features VIRTQ_USED_F_NO_NOTIFY = true :=
  (splitDeviceUsedFlagsCheck_iff features VIRTQ_USED_F_NO_NOTIFY).mpr
    (by simp [SplitDeviceUsedFlagsOk, hno])

/-- §2.7.10.2: with `VIRTIO_F_EVENT_IDX`, `splitDeviceUsedFlagsCheck` accepts only `flags = 0`. -/
@[oasis "split.notify.dev_avail_flags_event_idx" obligation]
theorem splitDeviceUsedFlagsCheck_eventIdx_sound
    (features : VqFeatures) (hei : features.eventIdx = true) (usedFlags : BitVec 16)
    (hok : splitDeviceUsedFlagsCheck features usedFlags = true) :
    usedFlags = 0 := by
  have h := (splitDeviceUsedFlagsCheck_iff features usedFlags).mp hok
  simpa [SplitDeviceUsedFlagsOk, hei] using h

/-- Normative driver obligation for sending an available-buffer notification (§2.7.10.1). -/
@[oasis "split.notify.drv_avail_no_event_idx" definition,
  oasis "split.notify.drv_avail_event_idx" definition]
def splitAvailNotifyObligation
    (features : VqFeatures) (usedFlags availEvent newIdx oldIdx : BitVec 16) : NotifyObligation :=
  if features.eventIdx then
    if virtqNeedEvent availEvent newIdx oldIdx then .mustNotify else .shouldNotNotify
  else
    if (usedFlags &&& VIRTQ_USED_F_NO_NOTIFY) == 0 then .mustNotify else .shouldNotNotify

/-- Conforming boolean decision for sending a Split available-buffer notification (§2.7.10.1). -/
@[oasis "split.notify.drv_avail_no_event_idx" decision,
  oasis "split.notify.drv_avail_event_idx" decision]
def splitShouldSendAvailNotify
    (features : VqFeatures) (usedFlags availEvent newIdx oldIdx : BitVec 16) : Bool :=
  (splitAvailNotifyObligation features usedFlags availEvent newIdx oldIdx).shouldSend

/-- §2.7.10.1: when `VIRTIO_F_EVENT_IDX` is not negotiated, the driver ignores `avail_event`. -/
@[oasis "split.notify.drv_avail_no_event_idx" obligation]
theorem splitAvailNotify_ignores_availEvent_when_no_eventIdx
    (features : VqFeatures) (hno : features.eventIdx = false)
    (usedFlags e1 e2 newIdx oldIdx : BitVec 16) :
    splitAvailNotifyObligation features usedFlags e1 newIdx oldIdx =
      splitAvailNotifyObligation features usedFlags e2 newIdx oldIdx := by
  simp [splitAvailNotifyObligation, hno]

/-- §2.7.10.1: when `VIRTIO_F_EVENT_IDX` is not negotiated, `flags = 0` yields `mustNotify` and
    `flags = 1` yields `shouldNotNotify`. -/
@[oasis_helper] theorem splitAvailNotify_no_eventIdx_iff
    (features : VqFeatures) (hno : features.eventIdx = false)
    (availEvent newIdx oldIdx : BitVec 16) :
    splitAvailNotifyObligation features 0 availEvent newIdx oldIdx = .mustNotify ∧
    splitAvailNotifyObligation features VIRTQ_USED_F_NO_NOTIFY availEvent newIdx oldIdx =
      .shouldNotNotify := by
  simp [splitAvailNotifyObligation, hno, VIRTQ_USED_F_NO_NOTIFY]

/-- §2.7.10.1: when `VIRTIO_F_EVENT_IDX` is not negotiated, `splitShouldSendAvailNotify` sends
    iff `usedFlags` bit 0 (`VIRTQ_USED_F_NO_NOTIFY`) is 0. -/
@[oasis_helper] theorem splitShouldSendAvailNotify_no_eventIdx_iff
    (features : VqFeatures) (hno : features.eventIdx = false)
    (usedFlags availEvent newIdx oldIdx : BitVec 16) :
    splitShouldSendAvailNotify features usedFlags availEvent newIdx oldIdx =
      ((usedFlags &&& VIRTQ_USED_F_NO_NOTIFY) == 0) := by
  unfold splitShouldSendAvailNotify splitAvailNotifyObligation
  simp only [hno, Bool.false_eq_true, ↓reduceIte]
  cases (usedFlags &&& VIRTQ_USED_F_NO_NOTIFY) == 0 <;> rfl

/-- §2.7.10.1: when `VIRTIO_F_EVENT_IDX` is negotiated, `splitAvailNotifyObligation` ignores all
    bits of `used.flags` (stronger helper supporting `splitAvailNotify_ignores_flag_bit0_when_eventIdx`). -/
private theorem splitAvailNotify_ignores_flags_when_eventIdx
    (features : VqFeatures) (hei : features.eventIdx = true)
    (f1 f2 availEvent newIdx oldIdx : BitVec 16) :
    splitAvailNotifyObligation features f1 availEvent newIdx oldIdx =
      splitAvailNotifyObligation features f2 availEvent newIdx oldIdx := by
  simp [splitAvailNotifyObligation, hei]

/-- §2.7.10.1: when `VIRTIO_F_EVENT_IDX` is negotiated, the driver ignores the lower bit of
    `used.flags`. -/
@[oasis "split.notify.drv_avail_event_idx" obligation]
theorem splitAvailNotify_ignores_flag_bit0_when_eventIdx
    (features : VqFeatures) (hei : features.eventIdx = true)
    (usedFlags availEvent newIdx oldIdx : BitVec 16) :
    splitAvailNotifyObligation features usedFlags availEvent newIdx oldIdx =
      splitAvailNotifyObligation features (usedFlags ^^^ VIRTQ_USED_F_NO_NOTIFY)
        availEvent newIdx oldIdx :=
  splitAvailNotify_ignores_flags_when_eventIdx features hei usedFlags
    (usedFlags ^^^ VIRTQ_USED_F_NO_NOTIFY) availEvent newIdx oldIdx

/-- §2.7.10.1: when `VIRTIO_F_EVENT_IDX` is negotiated, `splitShouldSendAvailNotify` coincides
    with `virtqNeedEvent`. -/
@[model_check "split.notify.drv_avail_event_idx", oasis_helper]
theorem splitShouldSendAvailNotify_eventIdx_eq_virtqNeedEvent
    (features : VqFeatures) (hei : features.eventIdx = true)
    (usedFlags availEvent newIdx oldIdx : BitVec 16) :
    splitShouldSendAvailNotify features usedFlags availEvent newIdx oldIdx =
      virtqNeedEvent availEvent newIdx oldIdx := by
  unfold splitShouldSendAvailNotify splitAvailNotifyObligation
  simp only [hei, ite_true]
  cases virtqNeedEvent availEvent newIdx oldIdx <;> rfl

end LeanVirtio
