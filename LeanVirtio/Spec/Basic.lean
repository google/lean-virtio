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
Architectural Fundamentals & Guest Physical Memory Model:
Formalizes architectural constants, fixed-width arithmetic domains, guest physical address
(GPA) ranges, and abstract multi-region memory layouts for the OASIS VIRTIO 1.4 specification.
-/

module

public import LeanVirtio.Trace.Attr
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio

/-- Exact 16-bit architectural modulus (`2^16`). -/
def U16_MOD : Nat := 65536
/-- Exact 32-bit architectural modulus (`2^32`, maximum split descriptor chain length per §2.7.5.2). -/
@[oasis "split.desc.total_len_and_no_loops" definition]
def U32_MOD : Nat := 4294967296
/-- Exact 64-bit architectural modulus (`2^64`). -/
def U64_MOD : Nat := 18446744073709551616
/-- Maximum Virtqueue Queue Size (`2^15 = 32768`) permitted by §2.7 and §2.8. -/
@[oasis "split.layout.max_queue_size" definition]
def MAX_QUEUE_SIZE : Nat := 32768

/-- Standard power-of-two predicate for Split Virtqueue size constraints (§2.7). -/
@[oasis "split.layout.queue_size_power_of_two" decision]
def isPowerOfTwo (n : Nat) : Bool :=
  decide (n > 0 ∧ (n &&& (n - 1) = 0))

/-- Equivalence between `isPowerOfTwo n = true` and the bitmask characterization `n > 0 ∧ (n &&& (n - 1)) = 0`. -/
@[oasis_helper] theorem isPowerOfTwo_eq_true_iff (n : Nat) :
    isPowerOfTwo n = true ↔ (n > 0 ∧ (n &&& (n - 1) = 0)) := by
  simp [isPowerOfTwo]

/-- Contiguous byte range in guest physical address space. -/
structure GuestRange where
  addr : Nat
  len : Nat
  deriving DecidableEq, Repr, Inhabited

namespace GuestRange

/-- Well-formedness: range must not wrap around the 64-bit address space. -/
def WF (r : GuestRange) : Prop :=
  r.addr + r.len ≤ U64_MOD

def wfCheck (r : GuestRange) : Bool :=
  decide (r.addr + r.len ≤ U64_MOD)

@[oasis_helper] theorem wfCheck_eq_true_iff (r : GuestRange) : r.wfCheck = true ↔ r.WF := by
  simp [wfCheck, WF]

/-- Address membership in a range: `r.addr ≤ a < r.addr + r.len`. -/
def containsAddr (r : GuestRange) (a : Nat) : Prop :=
  r.addr ≤ a ∧ a < r.addr + r.len

/-- Sub-range inclusion: `sub` lies completely within `super`. -/
def containsRange (super sub : GuestRange) : Prop :=
  sub.len = 0 ∨ (super.addr ≤ sub.addr ∧ sub.addr + sub.len ≤ super.addr + super.len)

def containsRangeBool (super sub : GuestRange) : Bool :=
  (sub.len == 0) || (decide (super.addr ≤ sub.addr) && decide (sub.addr + sub.len ≤ super.addr + super.len))

@[oasis_helper] theorem containsRangeBool_iff (super sub : GuestRange) :
    containsRangeBool super sub = true ↔ containsRange super sub := by
  simp [containsRangeBool, containsRange]

/-- Disjointness of two memory ranges. -/
@[oasis "split.desc.no_write_readable" definition,
  oasis "split.desc.no_write_desc_table" definition,
  oasis "packed.desc.no_write_readable" definition]
def disjoint (r1 r2 : GuestRange) : Prop :=
  r1.len = 0 ∨ r2.len = 0 ∨ r1.addr + r1.len ≤ r2.addr ∨ r2.addr + r2.len ≤ r1.addr

/-- Decidable check for `GuestRange.disjoint`. -/
def disjointBool (r1 r2 : GuestRange) : Bool :=
  (r1.len == 0) || (r2.len == 0) ||
  decide (r1.addr + r1.len ≤ r2.addr) ||
  decide (r2.addr + r2.len ≤ r1.addr)

@[oasis_helper] theorem disjointBool_iff (r1 r2 : GuestRange) :
    disjointBool r1 r2 = true ↔ disjoint r1 r2 := by
  unfold disjointBool disjoint
  simp [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

@[oasis_helper] theorem disjoint_symm {r1 r2 : GuestRange} (h : disjoint r1 r2) : disjoint r2 r1 := by
  rcases h with h1 | h2 | h3 | h4
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr (Or.inr h3))
  · exact Or.inr (Or.inr (Or.inl h4))

@[oasis_helper] theorem disjoint_not_both_contain {r1 r2 : GuestRange} {a : Nat}
    (hd : disjoint r1 r2) (h1 : containsAddr r1 a) (h2 : containsAddr r2 a) : False := by
  have ⟨h1l, h1r⟩ := h1
  have ⟨h2l, h2r⟩ := h2
  rcases hd with e1 | e2 | d12 | d21 <;> omega

/-- Canonical flat list of byte addresses spanned by `r`. -/
def flat (r : GuestRange) : List Nat :=
  (List.range r.len).map (fun i => r.addr + i)

@[simp, oasis_helper]
theorem flat_length (r : GuestRange) : r.flat.length = r.len := by
  simp [flat]

@[oasis_helper] theorem mem_flat_iff (r : GuestRange) (a : Nat) :
    a ∈ r.flat ↔ containsAddr r a := by
  simp only [flat, List.mem_map, List.mem_range, containsAddr]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro ⟨hl, hr⟩
    refine ⟨a - r.addr, ?_, ?_⟩ <;> omega

@[oasis_helper] theorem containsRange_subset_flat {super sub : GuestRange}
    (h : containsRange super sub) {a : Nat} (ha : a ∈ sub.flat) :
    a ∈ super.flat := by
  rw [mem_flat_iff] at ha ⊢
  unfold containsAddr at ha ⊢
  have ⟨hl, hr⟩ := ha
  rcases h with hzero | ⟨hsl, hsr⟩
  · omega
  · omega

end GuestRange

/-- Abstract physical memory map: the guest RAM is the union of these ranges. -/
structure RamLayout where
  ranges : List GuestRange
  deriving DecidableEq, Repr, Inhabited

namespace RamLayout

/-- Address `a` is guest RAM: some well-formed range contains it. -/
def ContainsAddr (ram : RamLayout) (a : Nat) : Prop :=
  ∃ r ∈ ram.ranges, r.WF ∧ r.containsAddr a

/-- OASIS (§2.7, §2.8.10.1) requires each virtqueue part to be "physically-contiguous in guest
    memory". A range is therefore valid iff every byte of it is guest RAM; it may span several
    back-to-back RAM ranges. -/
@[oasis "split.layout.alignment_and_contiguity" definition]
def Covers (ram : RamLayout) (seg : GuestRange) : Prop :=
  ∀ a, seg.containsAddr a → ram.ContainsAddr a

/-- First well-formed range containing address `a`. -/
def rangeAt? (ram : RamLayout) (a : Nat) : Option GuestRange :=
  ram.ranges.find? (fun r => r.wfCheck && decide (r.addr ≤ a) && decide (a < r.addr + r.len))

/-- Executable coverage walk over `[cur, stop)`: jump to the end of the range containing `cur`
    until `stop` is reached. Each jump advances by at least one byte, so `stop - cur` fuel suffices. -/
def coversFrom (ram : RamLayout) : Nat → Nat → Nat → Bool
  | 0, cur, stop => decide (stop ≤ cur)
  | fuel + 1, cur, stop =>
    if stop ≤ cur then true
    else
      match ram.rangeAt? cur with
      | none => false
      | some r => ram.coversFrom fuel (r.addr + r.len) stop

/-- Executable check for `Covers` (see `validRange_iff`). -/
@[oasis "split.layout.alignment_and_contiguity" decision]
def validRange (ram : RamLayout) (seg : GuestRange) : Bool :=
  ram.coversFrom seg.len seg.addr (seg.addr + seg.len)

@[oasis_helper] theorem rangeAt?_spec {ram : RamLayout} {a : Nat} {r : GuestRange} (h : ram.rangeAt? a = some r) :
    r ∈ ram.ranges ∧ r.WF ∧ r.addr ≤ a ∧ a < r.addr + r.len := by
  unfold rangeAt? at h
  have hp := List.find?_some h
  simp only [Bool.and_eq_true, decide_eq_true_eq, GuestRange.wfCheck] at hp
  exact ⟨List.mem_of_find?_eq_some h, hp.1.1, hp.1.2, hp.2⟩

@[oasis_helper] theorem coversFrom_sound (ram : RamLayout) :
    ∀ fuel cur stop, ram.coversFrom fuel cur stop = true →
      ∀ a, cur ≤ a → a < stop → ram.ContainsAddr a := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur stop h a h1 h2
    simp [coversFrom] at h
    omega
  | succ fuel ih =>
    intro cur stop h a h1 h2
    unfold coversFrom at h
    split at h
    · omega
    · split at h
      · simp at h
      · rename_i r hr
        have ⟨hmem, hwf, hlo, _⟩ := rangeAt?_spec hr
        by_cases ha : a < r.addr + r.len
        · exact ⟨r, hmem, hwf, by unfold GuestRange.containsAddr; omega⟩
        · exact ih _ _ h a (by omega) h2

@[oasis_helper] theorem coversFrom_complete (ram : RamLayout) :
    ∀ fuel cur stop, stop - cur ≤ fuel →
      (∀ a, cur ≤ a → a < stop → ram.ContainsAddr a) → ram.coversFrom fuel cur stop = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur stop hf _
    simp [coversFrom]
    omega
  | succ fuel ih =>
    intro cur stop hf hcov
    unfold coversFrom
    split
    · rfl
    · rename_i hlt
      have ⟨r, hmem, hwf, hlo, hhi⟩ := hcov cur (Nat.le_refl _) (by omega)
      have hsome : (ram.rangeAt? cur).isSome := by
        unfold rangeAt?
        rw [List.find?_isSome]
        exact ⟨r, hmem, by simp [GuestRange.wfCheck, hlo, hhi]; exact hwf⟩
      cases hr : ram.rangeAt? cur with
      | none => simp [hr] at hsome
      | some r' =>
        have ⟨_, _, hlo', hhi'⟩ := rangeAt?_spec hr
        exact ih _ _ (by omega) (fun a h1 h2 => hcov a (by omega) h2)

/-- `validRange` decides `Covers` exactly. -/
@[oasis_helper] theorem validRange_iff (ram : RamLayout) (seg : GuestRange) :
    ram.validRange seg = true ↔ ram.Covers seg := by
  unfold validRange Covers GuestRange.containsAddr
  constructor
  · intro h a ⟨h1, h2⟩
    exact coversFrom_sound ram _ _ _ h a h1 h2
  · intro h
    exact coversFrom_complete ram _ _ _ (by omega) (fun a h1 h2 => h a ⟨h1, h2⟩)

@[oasis_helper] theorem validRange_sound {ram : RamLayout} {seg : GuestRange}
    (h : ram.validRange seg = true) : ram.Covers seg :=
  (validRange_iff ram seg).mp h

/-- Every guest RAM address fits in 64 bits. -/
@[oasis_helper] theorem ContainsAddr.lt_U64 {ram : RamLayout} {a : Nat} (h : ram.ContainsAddr a) : a < U64_MOD := by
  have ⟨r, _, hwf, hc⟩ := h
  unfold GuestRange.WF at hwf
  unfold GuestRange.containsAddr at hc
  omega

/-- Full structural well-formedness of guest RAM layout. -/
def WF (ram : RamLayout) : Prop :=
  ∀ r ∈ ram.ranges, r.WF

end RamLayout

/-- General address type aliases. -/
abbrev Addr := Nat
abbrev StepIdx := Nat


/-! ## Wrapping Modular Arithmetic -/

/-- Modular distance `(a - b) mod 65536` on natural numbers. -/
def mod16Sub (a b : Nat) : Nat :=
  (a + U16_MOD - (b % U16_MOD)) % U16_MOD

/-! ## Raw 16-Byte Little-Endian Descriptor Encoding & Decoding (§2.7.5, §2.8.15) -/

/-- Decode a 16-bit unsigned integer from two little-endian bytes. -/
def decodeLE16 (b0 b1 : UInt8) : BitVec 16 :=
  b1.toBitVec ++ b0.toBitVec

/-- Encode a 16-bit word as two little-endian bytes. -/
def encodeLE16 (v : BitVec 16) : List UInt8 :=
  [⟨v.extractLsb' 0 8⟩, ⟨v.extractLsb' 8 8⟩]

/-- Decode a 32-bit unsigned integer from four little-endian bytes. -/
def decodeLE32 (b0 b1 b2 b3 : UInt8) : BitVec 32 :=
  decodeLE16 b2 b3 ++ decodeLE16 b0 b1

/-- Encode a 32-bit word as four little-endian bytes. -/
def encodeLE32 (v : BitVec 32) : List UInt8 :=
  encodeLE16 (v.extractLsb' 0 16) ++ encodeLE16 (v.extractLsb' 16 16)

/-- Decode a 64-bit unsigned integer from eight little-endian bytes. -/
def decodeLE64 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : BitVec 64 :=
  decodeLE32 b4 b5 b6 b7 ++ decodeLE32 b0 b1 b2 b3

/-- Encode a 64-bit word as eight little-endian bytes. -/
def encodeLE64 (v : BitVec 64) : List UInt8 :=
  encodeLE32 (v.extractLsb' 0 32) ++ encodeLE32 (v.extractLsb' 32 32)

/-- Abstract guest byte memory map (`Addr → UInt8`). -/
abbrev GuestByteMem := Addr → UInt8

/-- Read `n` contiguous bytes from `mem` starting at physical address `base`. -/
def readBytesAt (mem : GuestByteMem) (base : Addr) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => mem (base + i))

/-! ## Wire layouts -/

universe u

/-- Fixed-width wire types. Multi-byte values are little-endian. -/
inductive WireWidth where
  | u8
  | le16
  | le32
  | le64

/-- Width in bytes, independent of the host ABI. -/
def WireWidth.bytes (width : WireWidth) : Nat :=
  match width with
  | .u8 => 1
  | .le16 => 2
  | .le32 => 4
  | .le64 => 8

/-- A named field or an explicit gap measured in 32-bit words. -/
inductive WireLayout.Entry (Key : Type u) where
  | field (key : Key) (width : WireWidth)
  | reservedWords (words : Nat)

/-- Entries in wire order, without implicit alignment or padding. -/
abbrev WireLayout (Key : Type u) := List (WireLayout.Entry Key)

namespace WireLayout

variable {Key : Type u}

/-- Bytes occupied by a field or a reserved span. -/
def Entry.bytes (entry : Entry Key) : Nat :=
  match entry with
  | .field _ width => width.bytes
  | .reservedWords words => words * WireWidth.le32.bytes

/-- Total bytes, including explicit gaps. -/
def size (layout : WireLayout Key) : Nat :=
  match layout with
  | [] => 0
  | entry :: rest => entry.bytes + size rest

/-- Wire position and type of a field. -/
structure FieldSpan where
  offset : Nat
  width : WireWidth

/-- A lookup is allowed only when the named field occurs exactly once. -/
def HasUniqueField [DecidableEq Key] (layout : WireLayout Key) (key : Key) : Prop :=
  (positions key layout 0).length = 1
where
  /-- Collect matches while carrying the byte size of the preceding entries. -/
  positions (key : Key) (layout : WireLayout Key) (start : Nat) : List FieldSpan :=
    match layout with
    | [] => []
    | entry :: rest =>
      let tail := positions key rest (start + entry.bytes)
      match entry with
      | .field actual width => if key = actual then ⟨start, width⟩ :: tail else tail
      | .reservedWords _ => tail

instance [DecidableEq Key] (layout : WireLayout Key) (key : Key) :
    Decidable (layout.HasUniqueField key) :=
  inferInstanceAs (Decidable ((HasUniqueField.positions key layout 0).length = 1))

/-- Span of the unique named field. -/
def fieldSpan [DecidableEq Key] (layout : WireLayout Key) (key : Key)
    (unique : layout.HasUniqueField key) : FieldSpan :=
  (HasUniqueField.positions key layout 0).head (List.ne_nil_of_length_eq_add_one unique)

/-- Byte offset of the unique named field. -/
def offsetOf [DecidableEq Key] (layout : WireLayout Key) (key : Key)
    (unique : layout.HasUniqueField key) : Nat :=
  (fieldSpan layout key unique).offset

/-- Byte width of the unique named field. -/
def widthOf [DecidableEq Key] (layout : WireLayout Key) (key : Key)
    (unique : layout.HasUniqueField key) : Nat :=
  (fieldSpan layout key unique).width.bytes

open HasUniqueField (positions)

private theorem positions_append [DecidableEq Key] (key : Key) (before after : WireLayout Key)
    (start : Nat) :
    positions key (before ++ after) start =
      positions key before start ++ positions key after (start + before.size) := by
  induction before generalizing start with
  | nil => simp [positions, size]
  | cons entry before ih =>
    have hstart : start + size (entry :: before) = start + entry.bytes + size before := by
      rw [size, Nat.add_assoc]
    cases entry with
    | field actual width =>
      simp only [List.cons_append, positions, hstart]
      split <;> simp [ih]
    | reservedWords words => simp [positions, ih, hstart]

private theorem fieldSpan_prefix [DecidableEq Key] (key : Key) (width : WireWidth)
    (before after : WireLayout Key)
    (unique : HasUniqueField (before ++ .field key width :: after) key) :
    fieldSpan (before ++ .field key width :: after) key unique = ⟨before.size, width⟩ := by
  have found : ⟨before.size, width⟩ ∈ positions key (before ++ .field key width :: after) 0 := by
    simp [positions_append, positions]
  have selected : fieldSpan (before ++ .field key width :: after) key unique ∈
      positions key (before ++ .field key width :: after) 0 :=
    List.head_mem (List.ne_nil_of_length_eq_add_one unique)
  obtain ⟨only, hOnly⟩ := List.length_eq_one_iff.mp unique
  rw [hOnly] at found selected
  exact (List.mem_singleton.mp selected).trans (List.mem_singleton.mp found).symm

end WireLayout

end LeanVirtio
