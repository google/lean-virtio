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
# Packed Virtqueue Specification (§2.8)

Descriptor ring, wrap counters, layout well-formedness, direct and 1-level indirect
descriptor chain walkers, declarative acceptance relations, and event suppression
for OASIS VIRTIO 1.4 Packed Virtqueues (§2.8).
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

/-- Packed Virtqueue buffer availability flag: bit 7 (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" definition]
def VIRTQ_DESC_F_AVAIL : BitVec 16 := 1#16 <<< 7   -- 128

/-- Packed Virtqueue buffer used flag: bit 15 (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" definition]
def VIRTQ_DESC_F_USED  : BitVec 16 := 1#16 <<< 15  -- 32768

/-- Event suppression flags in Packed Virtqueues (§2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" definition]
inductive RingEventMode where
  | Enable   -- 0: Ring events enabled
  | Disable  -- 1: Ring events disabled
  | Desc     -- 2: Specific descriptor notification
  | Reserved -- 3: Reserved
  deriving DecidableEq, Repr, Inhabited

/-- Packed descriptor layout (§2.8.13). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" definition,
  oasis "packed.desc.no_write_readable" definition]
structure PackedDesc where
  addr  : BitVec 64
  len   : BitVec 32
  id    : BitVec 16
  flags : BitVec 16
  deriving DecidableEq, Repr, Inhabited

/-- Fields of `struct pvirtq_desc` (§2.8.13). -/
inductive PackedDescField where
  | addr
  | len
  | id
  | flags
  deriving DecidableEq

def packedDescLayout : WireLayout PackedDescField :=
  [.field .addr .le64, .field .len .le32, .field .id .le16, .field .flags .le16]

abbrev packedDescStride : Nat := packedDescLayout.size

/-- Words of `struct pvirtq_event_suppress` (§2.8.14). -/
inductive PackedEventField where
  | desc
  | flags
  deriving DecidableEq

def packedEventLayout : WireLayout PackedEventField :=
  [.field .desc .le16, .field .flags .le16]

abbrev packedEventBytes : Nat := packedEventLayout.size

namespace PackedDesc

def hasNext (d : PackedDesc) : Bool := (d.flags &&& VIRTQ_DESC_F_NEXT) != 0#16
/-- True iff `VIRTQ_DESC_F_WRITE` (`2`) is set, marking a device-writable buffer (§2.8.15). -/
@[oasis "packed.desc.no_write_readable" decision]
def isWrite (d : PackedDesc) : Bool := (d.flags &&& VIRTQ_DESC_F_WRITE) != 0#16
def isIndirect (d : PackedDesc) : Bool := (d.flags &&& VIRTQ_DESC_F_INDIRECT) != 0#16

def availBit (d : PackedDesc) : Bool := (d.flags &&& VIRTQ_DESC_F_AVAIL) != 0#16
def usedBit (d : PackedDesc) : Bool := (d.flags &&& VIRTQ_DESC_F_USED) != 0#16

/-- Invariant §2.8.1: A descriptor is available if and only if its AVAIL flag matches
    the driver's current wrap counter and its USED flag differs. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" decision,
  oasis "packed.desc.use_only_available" decision]
def isAvailable (d : PackedDesc) (wrapCounter : Bool) : Bool :=
  d.availBit == wrapCounter && d.usedBit != wrapCounter

def toRange (d : PackedDesc) : GuestRange :=
  ⟨d.addr.toNat, d.len.toNat⟩

end PackedDesc

/-- Logical state of a Packed Virtqueue cursor (§2.8.1). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" definition]
structure PackedIndex where
  index : Nat
  wrapCounter : Bool
  deriving DecidableEq, Repr, Inhabited

namespace PackedIndex

/-- Well-formedness invariant: index must be strictly less than ring size. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" definition]
def WF (idx : PackedIndex) (size : Nat) : Prop :=
  idx.index < size ∧ size > 0

/-- Single-step progression advancing index and toggling wrap counter at ring boundary. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" decision]
def stepOne (idx : PackedIndex) (size : Nat) : PackedIndex :=
  if size == 0 then idx
  else if idx.index + 1 ≥ size then
    ⟨0, !idx.wrapCounter⟩
  else
    ⟨idx.index + 1, idx.wrapCounter⟩

/-- Multi-step progression advancing cursor by `n` slots. -/
@[oasis "packed.wrap.counter_and_avail_used_bits" decision]
def advance (idx : PackedIndex) (size : Nat) : Nat → PackedIndex
  | 0 => idx
  | n + 1 => stepOne (advance idx size n) size

/-- Closed-form `O(1)` progression advancing cursor by `n` slots without recursion stack growth.
    Proven equal to `advance` for well-formed cursors (`advanceClosed_eq_advance`). -/
@[oasis "packed.wrap.counter_and_avail_used_bits" decision]
def advanceClosed (idx : PackedIndex) (size n : Nat) : PackedIndex :=
  if size == 0 then idx
  else
    let total := idx.index + n
    ⟨total % size, if (total / size) % 2 == 1 then !idx.wrapCounter else idx.wrapCounter⟩

/-- Single-step Packed cursor advance preserves `PackedIndex.WF size` (§2.8.1). -/
@[oasis_helper] theorem stepOne_wf {idx : PackedIndex} {size : Nat} (h : idx.WF size) :
    (stepOne idx size).WF size := by
  unfold stepOne WF at *
  rcases h with ⟨hidx, hpos⟩
  have hne : (size == 0) = false := by
    cases size <;> simp_all
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> simp_all

/-- Multi-step Packed cursor advance preserves `PackedIndex.WF size` for any `n` (§2.8.1). -/
@[oasis_helper] theorem advance_wf {idx : PackedIndex} {size : Nat} (h : idx.WF size) (n : Nat) :
    (advance idx size n).WF size := by
  induction n with
  | zero => exact h
  | succ n ih =>
    exact stepOne_wf ih

end PackedIndex

namespace VqConfig

/-- Address of the Packed Driver Event Suppression structure (occupies the Driver Area, §2.8, §2.8.10.1). -/
@[oasis "packed.layout.alignment_and_size" definition]
abbrev driverEventAddr (cfg : VqConfig) : Nat := cfg.driverAreaAddr

/-- Address of the Packed Device Event Suppression structure (occupies the Device Area, §2.8, §2.8.10.1). -/
@[oasis "packed.layout.alignment_and_size" definition]
abbrev deviceEventAddr (cfg : VqConfig) : Nat := cfg.deviceAreaAddr

/-- Guest physical range occupied by the Packed Descriptor Ring (`16 * size` bytes, §2.8, §2.8.13). -/
@[oasis "packed.layout.alignment_and_size" definition]
def packedDescArea (cfg : VqConfig) : GuestRange :=
  ⟨cfg.descAddr, packedDescStride * cfg.size⟩

/-- Guest physical range occupied by the Packed Driver Event Suppression structure (`4` bytes, §2.8.10.1). -/
@[oasis "packed.layout.alignment_and_size" definition]
def packedDriverArea (cfg : VqConfig) : GuestRange :=
  ⟨cfg.driverAreaAddr, packedEventBytes⟩

/-- Guest physical range occupied by the Packed Device Event Suppression structure (`4` bytes, §2.8.10.1). -/
@[oasis "packed.layout.alignment_and_size" definition]
def packedDeviceArea (cfg : VqConfig) : GuestRange :=
  ⟨cfg.deviceAreaAddr, packedEventBytes⟩

/-- Pairwise disjointness of the Packed Descriptor Ring, Driver Event Suppression structure,
    and Device Event Suppression structure in guest physical memory (§2.8, §2.8.10.1, §2.8.11;
    `AMB-07`, `docs/oasis-issues/11`). -/
@[oasis "packed.layout.alignment_and_size" decision]
def packedAreasDisjoint (cfg : VqConfig) : Bool :=
  GuestRange.disjointBool cfg.packedDescArea cfg.packedDriverArea &&
  GuestRange.disjointBool cfg.packedDescArea cfg.packedDeviceArea &&
  GuestRange.disjointBool cfg.packedDriverArea cfg.packedDeviceArea

/-- Full well-formedness of a Packed Virtqueue configuration (§2.8, §2.8.10.1, §2.8.11):
    1. `0 < size ≤ MAX_QUEUE_SIZE`
    2. 16B alignment for descriptor ring, 4B alignment for event suppression structures
    3. Structures mapped inside valid guest RAM
    4. Descriptor Ring, Driver Area, and Device Area are pairwise disjoint (`AMB-07`) -/
@[oasis "packed.layout.alignment_and_size" decision]
def packedWF (cfg : VqConfig) (ram : RamLayout) : Bool :=
  (cfg.size > 0) &&
  (cfg.size ≤ MAX_QUEUE_SIZE) &&
  (cfg.descAddr % 16 == 0) &&
  (cfg.driverAreaAddr % 4 == 0) &&
  (cfg.deviceAreaAddr % 4 == 0) &&
  ram.validRange cfg.packedDescArea &&
  ram.validRange cfg.packedDriverArea &&
  ram.validRange cfg.packedDeviceArea &&
  cfg.packedAreasDisjoint

end VqConfig

/-- Encode `RingEventMode` as its 2-bit integer value (`0..3`) for wire encoding and fault reporting (§2.8.10.1, §2.8.14). -/
def ringEventModeCode : RingEventMode → BitVec 2
  | .Enable   => 0#2
  | .Disable  => 1#2
  | .Desc     => 2#2
  | .Reserved => 3#2

/-- Canonical all-zero Packed descriptor (`addr = 0`, `len = 0`, `id = 0`, `flags = 0`, §2.8.1, §2.8.13). -/
def zeroPackedDesc : PackedDesc :=
  { addr := 0#64, len := 0#32, id := 0#16, flags := 0#16 }

/-- Read oracle interface for Packed descriptor ring entries. -/
abbrev PackedDescOracle := StepIdx → Nat → Option PackedDesc

/-- Validated Packed descriptor chain carrying the terminal buffer identifier, buffer-descriptor
    count (`stepsVisited`), and optional 1-level indirect descriptor table range (§2.8.6, §2.8.19). -/
@[oasis "packed.chaining.flags_and_buffer_id" definition]
structure ValidatedPackedChain where
  wireId : BitVec 16
  readable : List GuestRange
  writable : List GuestRange
  totalBytes : Nat
  nextAvail : PackedIndex
  stepsVisited : Nat := 0
  indirectTableRange : Option GuestRange := none
  deriving DecidableEq, Repr, Inhabited

/-- Numeric view of the terminal Packed buffer identifier (§2.8.6). -/
@[inline] def ValidatedPackedChain.bufferId (vc : ValidatedPackedChain) : Nat :=
  vc.wireId.toNat

/-- Fuel-bounded Packed descriptor chain traversal (§2.8.6, §2.8.17) under policy `pol`. -/
@[oasis "packed.chaining.flags_and_buffer_id" decision,
  oasis "packed.desc.use_only_available" decision,
  oasis "packed.sg.max_list_len_queue_size" decision,
  oasis "packed.sg.writable_after_readable" decision,
  oasis "packed.sg.use_in_chained_order" decision]
def walkPackedChain
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : PackedDescOracle)
    (fuel : Nat)
    (step : StepIdx)
    (cur : PackedIndex)
    (seenWritable : Bool)
    (readAcc : List GuestRange)
    (writeAcc : List GuestRange)
    (totalBytes : Nat) : Except ChainErr (Option ValidatedPackedChain) :=
  match fuel with
  | 0 => .error (.LoopOrTooLong cfg.size)
  | fuel' + 1 =>
    if cur.index ≥ cfg.size then
      .error (.IndexOutOfBounds cur.index)
    else
      match rd step cur.index with
      | none => .error (.ReadFault step cur.index)
      | some d =>
        if !d.isAvailable cur.wrapCounter then
          if step == 0 then
            .ok none
          else
            .error (.MidChainUnavailable cur.index)
        else if d.isIndirect && !cfg.features.indirectDesc then
          .error (.UnnegotiatedFlag d.flags)
        else if d.isIndirect then
          .error (.IndirectNotModelled cur.index)
        else
          let isW := d.isWrite
          if seenWritable && !isW && (pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0) then
            .error (.WriteFollowedByRead cur.index)
          else
            let nextSeenWritable := seenWritable || (isW && (pol.zeroLenReadAfterWriteIsViolation || d.len.toNat > 0))
            let seg := d.toRange
            if d.len.toNat > 0 && !ram.validRange seg then
              .error (.RangeInvalid d.addr.toNat d.len.toNat)
            else
              let nextRead := if !isW && d.len.toNat > 0 then readAcc ++ [seg] else readAcc
              let nextWrite := if isW && d.len.toNat > 0 then writeAcc ++ [seg] else writeAcc
              let nextTotal := totalBytes + d.len.toNat
              let nextIdx := cur.stepOne cfg.size
              if d.hasNext then
                walkPackedChain pol cfg ram rd fuel' (step + 1) nextIdx nextSeenWritable nextRead nextWrite nextTotal
              else
                .ok (some {
                  wireId := d.id
                  readable := nextRead
                  writable := nextWrite
                  totalBytes := nextTotal
                  nextAvail := nextIdx
                  stepsVisited := step + 1
                })

/-- Top-level executable Packed chain specification starting at `availCursor` (§2.8.6). -/
@[oasis "packed.chaining.flags_and_buffer_id" decision,
  oasis "packed.desc.no_write_readable" decision,
  oasis "packed.desc.use_only_available" decision,
  oasis "packed.sg.max_list_len_queue_size" decision,
  oasis "packed.sg.writable_after_readable" decision,
  oasis "packed.sg.use_in_chained_order" decision]
def packedChainSpec
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : PackedDescOracle)
    (availCursor : PackedIndex) : Except ChainErr (Option ValidatedPackedChain) :=
  walkPackedChain pol cfg ram rd cfg.size 0 availCursor false [] [] 0

/-! ## Feature Negotiation Predicates (§2.7.5.3.1, §2.8, §2.8.19) -/

/-- Packed virtqueue format requires `VIRTIO_F_RING_PACKED` negotiation (§2.8). -/
@[oasis "packed.feature.ring_packed" definition]
def PackedRingFeatureNegotiated (cfg : VqConfig) : Prop :=
  cfg.features.ringPacked = true

/-- Boolean decision checking whether `VIRTIO_F_RING_PACKED` was negotiated (§2.8). -/
@[oasis "packed.feature.ring_packed" decision]
def packedRingFeatureCheck (cfg : VqConfig) : Bool :=
  cfg.features.ringPacked

@[model_check "packed.feature.ring_packed", oasis_helper]
theorem packedRingFeatureCheck_iff (cfg : VqConfig) :
    packedRingFeatureCheck cfg = true ↔ PackedRingFeatureNegotiated cfg :=
  Iff.rfl

/-- Packed descriptor `VIRTQ_DESC_F_INDIRECT` requires `VIRTIO_F_INDIRECT_DESC` (§2.8.19). -/
@[oasis "packed.indirect.negotiated" definition]
def PackedIndirectFlagValid (cfg : VqConfig) (d : PackedDesc) : Prop :=
  d.isIndirect = true → cfg.features.indirectDesc = true

/-- Boolean decision enforcing `VIRTIO_F_INDIRECT_DESC` before using `VIRTQ_DESC_F_INDIRECT` in Packed queues (§2.8.19). -/
@[oasis "packed.indirect.negotiated" decision]
def packedIndirectFlagCheck (cfg : VqConfig) (d : PackedDesc) : Bool :=
  !(d.isIndirect && !cfg.features.indirectDesc)

/-- Exact equivalence between `packedIndirectFlagCheck` and `PackedIndirectFlagValid` (§2.8.19). -/
@[model_check "packed.indirect.negotiated", oasis_helper]
theorem packedIndirectFlagCheck_iff (cfg : VqConfig) (d : PackedDesc) :
    packedIndirectFlagCheck cfg d = true ↔ PackedIndirectFlagValid cfg d := by
  unfold packedIndirectFlagCheck PackedIndirectFlagValid
  cases d.isIndirect <;> cases cfg.features.indirectDesc <;> simp

/-- Declarative well-formedness of a Packed Virtqueue layout (§2.8, §2.8.10.1, §2.8.11):
    positive Queue Size at most `2^15` (not required to be a power of two), 16B alignment of the
    Descriptor Ring, 4B alignment of Driver and Device Event Suppression structures, guest-RAM
    contiguity of all three parts, and pairwise disjointness (`AMB-07`, `docs/oasis-issues/11`). -/
@[oasis "packed.layout.alignment_and_size" definition]
structure PackedQueueLayoutOk (cfg : VqConfig) (ram : RamLayout) : Prop where
  size_pos : 0 < cfg.size
  size_le_max : cfg.size ≤ MAX_QUEUE_SIZE
  desc_aligned : cfg.descAddr % 16 = 0
  driver_event_aligned : cfg.driverEventAddr % 4 = 0
  device_event_aligned : cfg.deviceEventAddr % 4 = 0
  desc_covered : ram.Covers ⟨cfg.descAddr, 16 * cfg.size⟩
  driver_event_covered : ram.Covers ⟨cfg.driverEventAddr, 4⟩
  device_event_covered : ram.Covers ⟨cfg.deviceEventAddr, 4⟩
  desc_driver_event_disjoint : GuestRange.disjoint cfg.packedDescArea cfg.packedDriverArea
  desc_device_event_disjoint : GuestRange.disjoint cfg.packedDescArea cfg.packedDeviceArea
  driver_device_event_disjoint : GuestRange.disjoint cfg.packedDriverArea cfg.packedDeviceArea

/-- Exact equivalence between executable `cfg.packedWF ram = true` and `PackedQueueLayoutOk cfg ram` (§2.8, §2.8.10.1, §2.8.11). -/
@[model_check "packed.layout.alignment_and_size", oasis_helper]
theorem packedWF_iff_layoutOk (cfg : VqConfig) (ram : RamLayout) :
    cfg.packedWF ram = true ↔ PackedQueueLayoutOk cfg ram := by
  simp only [VqConfig.packedWF, VqConfig.packedAreasDisjoint, VqConfig.packedDescArea,
    VqConfig.packedDriverArea, VqConfig.packedDeviceArea,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, gt_iff_lt,
    RamLayout.validRange_iff, GuestRange.disjointBool_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨h9, h10⟩, h11⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, ⟨h9, h10⟩, h11⟩

/-! ## Declarative Packed Descriptor Chain Predicates (§2.8.1, §2.8.6, §2.8.17, §2.8.18) -/

/-- Declarative trace of a Packed descriptor list starting at `cur` (§2.8.1, §2.8.6, §2.8.17, §2.8.18). -/
@[oasis "packed.chaining.flags_and_buffer_id" definition,
  oasis "packed.desc.use_only_available" definition,
  oasis "packed.sg.max_list_len_queue_size" definition,
  oasis "packed.sg.use_in_chained_order" definition]
structure PackedChainTrace (cfg : VqConfig) (rd : PackedDescOracle) (cur : PackedIndex)
    (ds : List PackedDesc) : Prop where
  cur_lt : cur.index < cfg.size
  fetched : ∀ (k : Nat) (h : k < ds.length), rd k (cur.advance cfg.size k).index = some ds[k]
  available : ∀ (k : Nat) (h : k < ds.length),
    ds[k].isAvailable (cur.advance cfg.size k).wrapCounter = true
  linked : ∀ (k : Nat) (h : k + 1 < ds.length), ds[k].hasNext = true
  last : ds.getLast?.map PackedDesc.hasNext = some false
  length_le : ds.length ≤ cfg.size

/-- Local acceptability of a single direct Packed descriptor: no `INDIRECT` descriptor
    (unnegotiated: §2.8.19; negotiated: outside direct-ring model), and any non-empty buffer
    lies in guest RAM. -/
@[oasis "packed.chaining.flags_and_buffer_id" definition]
def PackedDescLocalOk (ram : RamLayout) (d : PackedDesc) : Prop :=
  d.isIndirect = false ∧
  (d.len.toNat > 0 → ram.Covers d.toRange)

/-- §2.8.17 under policy `pol`: `later` placed after a device-writable `earlier`. -/
@[oasis "packed.sg.writable_after_readable" definition]
def PackedReadAfterWrite (pol : ChainPolicy) (earlier later : PackedDesc) : Prop :=
  earlier.isWrite = true ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ earlier.len.toNat > 0) ∧
    later.isWrite = false ∧ (pol.zeroLenReadAfterWriteIsViolation = true ∨ later.len.toNat > 0)

/-- Declarative acceptance of a Packed descriptor list under policy `pol` (§2.8.17). -/
@[oasis "packed.sg.writable_after_readable" definition]
structure PackedChainAccepted (pol : ChainPolicy) (ram : RamLayout) (ds : List PackedDesc) : Prop where
  local_ok : ∀ d ∈ ds, PackedDescLocalOk ram d
  order : ds.Pairwise (fun a b => ¬ PackedReadAfterWrite pol a b)

/-- Device view of an accepted Packed descriptor list (§2.8.6, §2.8.15, §2.8.18). -/
@[oasis "packed.chaining.flags_and_buffer_id" definition,
  oasis "packed.desc.no_write_readable" definition,
  oasis "packed.sg.use_in_chained_order" definition]
def packedChainView (cfg : VqConfig) (cur : PackedIndex) (bufferId : BitVec 16) (ds : List PackedDesc) :
    ValidatedPackedChain where
  wireId := bufferId
  readable := (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange
  writable := (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange
  totalBytes := (ds.map (fun d => d.len.toNat)).sum
  nextAvail := cur.advance cfg.size ds.length
  stepsVisited := ds.length

/-- Decode a 16-byte little-endian slice into a Packed Virtqueue descriptor (`struct pvirtq_desc`, §2.8.13):
    `le64 addr; le32 len; le16 id; le16 flags;`. -/
def decodePackedDescLE : List UInt8 → Option PackedDesc
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =>
    some {
      addr  := decodeLE64 b0 b1 b2 b3 b4 b5 b6 b7
      len   := decodeLE32 b8 b9 b10 b11
      id    := decodeLE16 b12 b13
      flags := decodeLE16 b14 b15
    }
  | _ => none

/-- Encode a Packed Virtqueue descriptor into 16 little-endian bytes (§2.8.13). -/
def encodePackedDescLE (d : PackedDesc) : List UInt8 :=
  encodeLE64 d.addr ++ encodeLE32 d.len ++ encodeLE16 d.id ++ encodeLE16 d.flags

/-- Decode the `idx`-th 16-byte Packed descriptor from a table at `tableAddr` in `mem`. -/
def readPackedDescAt (mem : GuestByteMem) (tableAddr : Addr) (idx : Nat) : Option PackedDesc :=
  decodePackedDescLE (readBytesAt mem (tableAddr + packedDescStride * idx) packedDescStride)

/-! ## 1-Level `VIRTIO_F_INDIRECT_DESC` Packed Chain Specification (§2.8.7, §2.8.19) -/

/-- Explicit error taxonomy for Packed Virtqueue chains with 1-level `VIRTIO_F_INDIRECT_DESC` support. -/
inductive PackedIndirectError where
  | indexOutOfBounds (idx : Nat) (size : Nat)
  | oracleFault (step : Nat) (idx : Nat)
  | midChainNotAvailable (step : Nat) (idx : Nat)
  | unnegotiatedIndirect (step : Nat) (idx : Nat)
  | indirectInChainedList (step : Nat) (idx : Nat)
  | invalidIndirectTableLen (step : Nat) (idx : Nat) (len : Nat)
  | invalidIndirectTableRange (step : Nat) (idx : Nat) (reg : GuestRange)
  | indirectIndexOutOfBounds (step : Nat) (indIdx : Nat) (tableEntries : Nat)
  | invalidIndirectEntryFlags (step : Nat) (indIdx : Nat) (flags : BitVec 16)
  | invalidBufferRange (step : Nat) (idx : Nat) (reg : GuestRange)
  | writeOrderViolation (step : Nat) (idx : Nat)
  | loopOrLimitExceeded (stepsVisited : Nat)
  deriving DecidableEq, Repr

/-- Step-indexed oracle for a Packed indirect descriptor table `(step, indirectEntryIdx) → Option PackedDesc`. -/
abbrev PackedIndirectOracle := StepIdx → Nat → Option PackedDesc

/-- Driver-side flag validity for a Packed indirect descriptor entry (§2.8.7, §2.8.19;
    `packed.indirect.table_and_chaining_rules`):
    the driver MUST only set `VIRTQ_DESC_F_WRITE` (`flags & ~VIRTQ_DESC_F_WRITE == 0`), leaving
    `F_NEXT`, `F_INDIRECT`, `F_AVAIL`, `F_USED`, and all reserved bits clear. Contrast with the
    weaker device-side acceptance predicate `packedIndirectEntryDeviceFlagsOk` below. -/
@[oasis "packed.indirect.table_and_chaining_rules" decision]
def packedIndirectEntryFlagsOk (d : PackedDesc) : Bool :=
  d.flags == 0#16 || d.flags == VIRTQ_DESC_F_WRITE

/-- Device-side flag acceptance for a Packed indirect descriptor entry (§2.8.7, §2.8.19;
    `packed.indirect.table_and_chaining_rules`):
    the device rejects `F_NEXT` and `F_INDIRECT` (which would violate indirect table linearity or
    nested indirection), while ignoring other reserved flag bits (`F_AVAIL`, `F_USED`, etc.)
    per §2.8.7 ("The `VIRTQ_DESC_F_WRITE` flags bit is the only valid flag for descriptors in the
    indirect table. Others are reserved and are ignored by the device"). -/
def packedIndirectEntryDeviceFlagsOk (d : PackedDesc) : Bool :=
  !d.hasNext && !d.isIndirect

/-- Declarative local validity of a single Packed indirect descriptor entry (§2.8.7, §2.8.19). -/
def PackedIndirectEntryLocalOk (ram : RamLayout) (d : PackedDesc) : Prop :=
  packedIndirectEntryDeviceFlagsOk d = true ∧
  (d.len.toNat > 0 → ram.Covers d.toRange)

/-- Executable sequential walker for a Packed indirect descriptor table of `tableEntries = d.len / 16`
    entries (§2.8.7, §2.8.19). Unlike Split indirect tables, Packed indirect entries are read
    sequentially `0, 1, ..., tableEntries - 1` without `F_NEXT` chaining, and the request's
    `bufferId` comes from the direct indirect-pointer descriptor `headBufferId`.
    Oracle accesses advance monotonically along `step : StepIdx` (called with `step = 1` after the
    direct indirect-pointer read at `step = 0`), and `ptrReg` records the indirect table range. -/
def walkPackedIndirectTable
    (pol : ChainPolicy)
    (ram : RamLayout)
    (tableEntries : Nat)
    (indRd : PackedIndirectOracle)
    (headBufferId : BitVec 16)
    (nextAvail : PackedIndex)
    (ptrReg : GuestRange)
    (step : StepIdx)
    (indIdx : Nat)
    (remaining : Nat)
    (seenWrite : Bool)
    (readAcc : List GuestRange)
    (writeAcc : List GuestRange)
    (totalBytes : Nat) : Except PackedIndirectError ValidatedPackedChain :=
  match remaining with
  | 0 =>
    .ok {
      wireId             := headBufferId
      readable           := readAcc
      writable           := writeAcc
      totalBytes         := totalBytes
      nextAvail          := nextAvail
      stepsVisited       := tableEntries
      indirectTableRange := some ptrReg
    }
  | rem' + 1 =>
    if indIdx >= tableEntries then
      .error (.indirectIndexOutOfBounds step indIdx tableEntries)
    else
      match indRd step indIdx with
      | none => .error (.oracleFault step indIdx)
      | some d =>
        if !packedIndirectEntryDeviceFlagsOk d then
          .error (.invalidIndirectEntryFlags step indIdx d.flags)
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
              let seenWrite' := seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0)))
              let readAcc'   := if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc
              let writeAcc'  := if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc
              walkPackedIndirectTable pol ram tableEntries indRd headBufferId nextAvail ptrReg
                (step + 1) (indIdx + 1) rem' seenWrite' readAcc' writeAcc' newTotal

/-- Direct Packed descriptor chain walker that rejects any mid-chain `VIRTQ_DESC_F_INDIRECT`
    with `.indirectInChainedList` (§2.8.19). -/
@[oasis "packed.indirect.negotiated" decision]
def walkPackedDirectChainNoIndirect
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (rd : PackedDescOracle)
    (fuel : Nat)
    (step : StepIdx)
    (curr : PackedIndex)
    (seenWrite : Bool)
    (readAcc : List GuestRange)
    (writeAcc : List GuestRange)
    (totalBytes : Nat) : Except PackedIndirectError (Option ValidatedPackedChain) :=
  match fuel with
  | 0 => .error (.loopOrLimitExceeded step)
  | fuel' + 1 =>
    if curr.index >= cfg.size then
      .error (.indexOutOfBounds curr.index cfg.size)
    else
      match rd step curr.index with
      | none => .error (.oracleFault step curr.index)
      | some d =>
        if !d.isAvailable curr.wrapCounter then
          if step == 0 then
            .ok none
          else
            .error (.midChainNotAvailable step curr.index)
        else if d.isIndirect then
          if !cfg.features.indirectDesc then
            .error (.unnegotiatedIndirect step curr.index)
          else
            .error (.indirectInChainedList step curr.index)
        else
          let segOk := if d.len.toNat > 0 then ram.validRange d.toRange else true
          if !segOk then
            .error (.invalidBufferRange step curr.index d.toRange)
          else
            let isReadAfterWrite :=
              seenWrite && !d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0))
            if isReadAfterWrite then
              .error (.writeOrderViolation step curr.index)
            else
              let newTotal := totalBytes + d.len.toNat
              let seenWrite' := seenWrite || (d.isWrite && (pol.zeroLenReadAfterWriteIsViolation || decide (d.len.toNat > 0)))
              let readAcc'   := if !d.isWrite && d.len.toNat > 0 then readAcc ++ [d.toRange] else readAcc
              let writeAcc'  := if d.isWrite && d.len.toNat > 0 then writeAcc ++ [d.toRange] else writeAcc
              let nextIdx    := curr.stepOne cfg.size
              if d.hasNext then
                walkPackedDirectChainNoIndirect pol cfg ram rd
                  fuel' (step + 1) nextIdx seenWrite' readAcc' writeAcc' newTotal
              else
                .ok (some {
                  wireId       := d.id
                  readable     := readAcc'
                  writable     := writeAcc'
                  totalBytes   := newTotal
                  nextAvail    := nextIdx
                  stepsVisited := step + 1
                })

/-- Top-level Packed descriptor chain walker with 1-level `VIRTIO_F_INDIRECT_DESC` support (§2.8.7, §2.8.19). -/
@[oasis "packed.indirect.table_and_chaining_rules" decision,
  oasis "packed.indirect.negotiated" decision,
  oasis "packed.sg.max_list_len_queue_size" decision]
def packedChainSpecWithIndirect
    (pol : ChainPolicy)
    (cfg : VqConfig)
    (ram : RamLayout)
    (directRd : PackedDescOracle)
    (indRd : PackedIndirectOracle)
    (avail : PackedIndex) : Except PackedIndirectError (Option ValidatedPackedChain) :=
  if cfg.size == 0 then
    .error (.loopOrLimitExceeded 0)
  else if avail.index >= cfg.size then
    .error (.indexOutOfBounds avail.index cfg.size)
  else
    match directRd 0 avail.index with
    | none => .error (.oracleFault 0 avail.index)
    | some d =>
      if !d.isAvailable avail.wrapCounter then
        .ok none
      else if d.isIndirect then
        if !cfg.features.indirectDesc then
          .error (.unnegotiatedIndirect 0 avail.index)
        else if d.hasNext then
          .error (.indirectInChainedList 0 avail.index)
        else if d.len.toNat == 0 || d.len.toNat % packedDescStride != 0 then
          .error (.invalidIndirectTableLen 0 avail.index d.len.toNat)
        else
          let tableEntries := d.len.toNat / packedDescStride
          if tableEntries > cfg.size then
            .error (.loopOrLimitExceeded tableEntries)
          else if !ram.validRange d.toRange then
            .error (.invalidIndirectTableRange 0 avail.index d.toRange)
          else
            match walkPackedIndirectTable pol ram tableEntries indRd d.id (avail.stepOne cfg.size)
                    d.toRange 1 0 tableEntries false [] [] 0 with
            | .ok vc => .ok (some vc)
            | .error e => .error e
      else
        walkPackedDirectChainNoIndirect pol cfg ram directRd cfg.size 0 avail false [] [] 0

/-- Declarative acceptance predicate for a sequential Packed indirect descriptor table `ds : List PackedDesc` (§2.8.19). -/
def PackedIndirectTableAccepted (pol : ChainPolicy) (ram : RamLayout) (ds : List PackedDesc) : Prop :=
  (∀ d ∈ ds, PackedIndirectEntryLocalOk ram d) ∧
  ds.Pairwise (fun a b => ¬ PackedReadAfterWrite pol a b)

/-- Sequential table fetch of `remaining` entries starting at `(step, indIdx)` within `tableEntries` (§2.8.19). -/
def PackedIndirectTableEntriesAt (tableEntries : Nat) (indRd : PackedIndirectOracle) :
    StepIdx → Nat → Nat → List PackedDesc → Prop
  | _, _, 0, ds => ds = []
  | step, idx, rem' + 1, ds =>
    idx < tableEntries ∧ ∃ d rest, ds = d :: rest ∧ indRd step idx = some d ∧
      PackedIndirectTableEntriesAt tableEntries indRd (step + 1) (idx + 1) rem' rest

/-- Declarative validity of a Packed direct descriptor `ptr` referencing a 1-level indirect
    descriptor table (§2.8.7, §2.8.19). -/
structure PackedIndirectPtrValid (cfg : VqConfig) (ram : RamLayout) (availWrap : Bool) (ptr : PackedDesc) : Prop where
  is_available : ptr.isAvailable availWrap = true
  is_indirect : ptr.isIndirect = true
  feature_negotiated : cfg.features.indirectDesc = true
  no_next : ptr.hasNext = false
  table_len_aligned : ptr.len.toNat > 0 ∧ ptr.len.toNat % 16 = 0
  entries_within_size : ptr.len.toNat / 16 ≤ cfg.size
  table_in_ram : ram.Covers ptr.toRange

/-- Canonical `ValidatedPackedChain` view produced by a Packed indirect descriptor table `ds` (§2.8.19). -/
def packedIndirectChainView (headBufferId : BitVec 16) (nextAvail : PackedIndex) (ptrReg : GuestRange)
    (ds : List PackedDesc) : ValidatedPackedChain where
  wireId             := headBufferId
  readable           := (ds.filter (fun d => !d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange
  writable           := (ds.filter (fun d => d.isWrite && d.len.toNat > 0)).map PackedDesc.toRange
  totalBytes         := (ds.map (fun d => d.len.toNat)).sum
  nextAvail          := nextAvail
  stepsVisited       := ds.length
  indirectTableRange := some ptrReg

/-- §2.8.7, §2.8.19 (`packed.indirect.table_and_chaining_rules`): Top-level declarative acceptance
    predicate for a Packed Virtqueue descriptor list supporting either a 1-level
    `VIRTIO_F_INDIRECT_DESC` table (`ptr.isIndirect = true`) or a direct `VIRTQ_DESC_F_NEXT`
    scatter-gather list free of `VIRTQ_DESC_F_INDIRECT`. -/
@[oasis "packed.indirect.table_and_chaining_rules" definition]
def PackedDeviceIndirectChainAccepted
    (pol : ChainPolicy) (cfg : VqConfig) (ram : RamLayout)
    (directRd : PackedDescOracle) (indRd : PackedIndirectOracle)
    (avail : PackedIndex) (vc : ValidatedPackedChain) : Prop :=
  cfg.size > 0 ∧ avail.index < cfg.size ∧
  ((∃ ptr ds,
      directRd 0 avail.index = some ptr ∧
      PackedIndirectPtrValid cfg ram avail.wrapCounter ptr ∧
      PackedIndirectTableEntriesAt (ptr.len.toNat / 16) indRd 1 0 (ptr.len.toNat / 16) ds ∧
      PackedIndirectTableAccepted pol ram ds ∧
      vc = packedIndirectChainView ptr.id (avail.stepOne cfg.size) ptr.toRange ds) ∨
    (∃ ds last,
      PackedChainTrace cfg directRd avail ds ∧
      PackedChainAccepted pol ram ds ∧
      ds.getLast? = some last ∧
      vc = packedChainView cfg avail last.id ds))

/-- §2.8.19 (`packed.indirect.table_and_chaining_rules`): Declarative driver rules for Packed
    indirect descriptor tables and `VIRTQ_DESC_F_NEXT` scatter-gather lists:
    1. `indirect_negotiated`: `VIRTQ_DESC_F_INDIRECT` on any direct descriptor requires
       `VIRTIO_F_INDIRECT_DESC`.
    2. `no_indirect_in_chained_list`: a scatter-gather list linked by `VIRTQ_DESC_F_NEXT`
       (`(∃ d ∈ directList, d.hasNext = true) ∨ directList.length > 1`) MUST NOT contain any direct
       descriptor with `VIRTQ_DESC_F_INDIRECT` set.
    3. `indirect_entries_write_only_flag`: within an indirect descriptor table `indTable`, the driver
       MUST NOT set any flags except `VIRTQ_DESC_F_WRITE` (`flags = 0 ∨ flags = VIRTQ_DESC_F_WRITE`).
    4. `indirect_table_within_ring`: the indirect descriptor table length MUST NOT exceed the ring size
       `cfg.size` (§2.8.7, §2.8.17). -/
@[oasis "packed.indirect.table_and_chaining_rules" definition]
structure PackedIndirectAndChainingRulesOk (cfg : VqConfig)
    (directList : List PackedDesc) (indTable : List PackedDesc) : Prop where
  indirect_negotiated :
    (∃ d ∈ directList, d.isIndirect = true) → cfg.features.indirectDesc = true
  no_indirect_in_chained_list :
    ((∃ d ∈ directList, d.hasNext = true) ∨ directList.length > 1) →
      ∀ d ∈ directList, d.isIndirect = false
  indirect_entries_write_only_flag :
    ∀ d ∈ indTable, d.flags = 0#16 ∨ d.flags = VIRTQ_DESC_F_WRITE
  indirect_table_within_ring :
    indTable.length ≤ cfg.size

/-- §2.8.19 (`packed.indirect.table_and_chaining_rules`): Executable checker for Packed indirect
    table entry flags, ring-size bound, and exclusion of `VIRTQ_DESC_F_INDIRECT` from
    `VIRTQ_DESC_F_NEXT`-linked lists. -/
@[oasis "packed.indirect.table_and_chaining_rules" decision,
  oasis "packed.indirect.negotiated" decision,
  oasis "packed.sg.max_list_len_queue_size" decision]
def packedIndirectAndChainingRulesCheck (cfg : VqConfig)
    (directList : List PackedDesc) (indTable : List PackedDesc) : Bool :=
  let indUsed := directList.any PackedDesc.isIndirect
  let isChained := directList.any PackedDesc.hasNext || decide (directList.length > 1)
  (!indUsed || cfg.features.indirectDesc) &&
  (!isChained || directList.all (fun d => !d.isIndirect)) &&
  indTable.all packedIndirectEntryFlagsOk &&
  decide (indTable.length ≤ cfg.size)

/-! ## §2.8.10 Packed Event Suppression Mode Validity & Full-Cycle Ring Distance -/

/-- §2.8.10: `RING_EVENT_FLAGS_DESC` (`0x2`) is valid only if `VIRTIO_F_EVENT_IDX` was negotiated,
    and `0x3` (`Reserved`) is reserved. -/
@[oasis "packed.notify.event_suppression_protocol" definition]
def PackedEventModeValid (features : VqFeatures) (mode : RingEventMode) : Prop :=
  match mode with
  | .Enable => True
  | .Disable => True
  | .Desc => features.eventIdx = true
  | .Reserved => False

/-- Boolean decision checking whether `mode` is permitted under `features.eventIdx` (§2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" decision]
def packedEventModeCheck (features : VqFeatures) (mode : RingEventMode) : Bool :=
  match mode with
  | .Enable => true
  | .Disable => true
  | .Desc => features.eventIdx
  | .Reserved => false

/-- Exact equivalence between `packedEventModeCheck` and `PackedEventModeValid` (§2.8.10). -/
@[model_check "packed.notify.event_suppression_protocol", oasis_helper]
theorem packedEventModeCheck_iff (features : VqFeatures) (mode : RingEventMode) :
    packedEventModeCheck features mode = true ↔ PackedEventModeValid features mode := by
  cases mode <;> simp [packedEventModeCheck, PackedEventModeValid]

/-- `RING_EVENT_FLAGS_DESC` (`0x2`) is valid only if `VIRTIO_F_EVENT_IDX` was negotiated (§2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" obligation]
theorem packedEventModeCheck_desc_requires_eventIdx
    {features : VqFeatures} (h : packedEventModeCheck features .Desc = true) :
    features.eventIdx = true :=
  (packedEventModeCheck_iff features .Desc).mp h

/-- Forward distance from `fromIdx` to `toIdx` on the `2 * ringSize` wrap-extended Packed ring
    (§2.8.1, §2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" definition]
def packedRingDistance (ringSize : Nat) (fromIdx toIdx : PackedIndex) : Nat :=
  if fromIdx.wrapCounter == toIdx.wrapCounter then
    if toIdx.index ≥ fromIdx.index then
      toIdx.index - fromIdx.index
    else
      2 * ringSize + toIdx.index - fromIdx.index
  else
    ringSize + toIdx.index - fromIdx.index

/-- Full `2 * ringSize`-cycle Packed interrupt decision (§2.8.10). -/
@[oasis "packed.notify.event_suppression_protocol" decision]
def packedShouldSendNotify
    (mode : RingEventMode)
    (ringSize : Nat)
    (eventOff oldUsed newUsed : PackedIndex) : Bool :=
  match mode with
  | .Disable => false
  | .Enable => true
  | .Reserved => false
  | .Desc =>
    if eventOff.index ≥ ringSize then
      false
    else
      let totalAdvance := packedRingDistance ringSize oldUsed newUsed
      let fromStartToEvent := packedRingDistance ringSize oldUsed eventOff
      totalAdvance > 0 && fromStartToEvent < totalAdvance

/-- Normative Packed event-suppression obligation (§2.8.10), explicitly treating `.Reserved` and
    unnegotiated `.Desc` as `.mayNotify` rather than hardcoding silent suppression as an OASIS mandate. -/
@[oasis "packed.notify.event_suppression_protocol" definition]
def packedNotifyObligation
    (features : VqFeatures)
    (mode : RingEventMode)
    (ringSize : Nat)
    (eventOff oldUsed newUsed : PackedIndex) : NotifyObligation :=
  match mode with
  | .Enable => .mustNotify
  | .Disable => .shouldNotNotify
  | .Desc =>
    if features.eventIdx then
      if packedShouldSendNotify .Desc ringSize eventOff oldUsed newUsed then .mustNotify
      else .shouldNotNotify
    else
      .mayNotify
  | .Reserved => .mayNotify

/-- Under `PackedEventModeValid`, `(packedNotifyObligation ...).shouldSend` agrees identically
    with `packedShouldSendNotify`. -/
@[model_check "packed.notify.event_suppression_protocol", oasis_helper]
theorem packedNotifyObligation_shouldSend_eq
    {features : VqFeatures} {mode : RingEventMode}
    (hvalid : PackedEventModeValid features mode)
    (ringSize : Nat) (eventOff oldUsed newUsed : PackedIndex) :
    (packedNotifyObligation features mode ringSize eventOff oldUsed newUsed).shouldSend =
      packedShouldSendNotify mode ringSize eventOff oldUsed newUsed := by
  cases mode with
  | Enable => rfl
  | Disable => rfl
  | Reserved => cases hvalid
  | Desc =>
    simp only [PackedEventModeValid] at hvalid
    simp only [packedNotifyObligation, hvalid, ite_true]
    cases packedShouldSendNotify .Desc ringSize eventOff oldUsed newUsed <;> simp [NotifyObligation.shouldSend]

end LeanVirtio
