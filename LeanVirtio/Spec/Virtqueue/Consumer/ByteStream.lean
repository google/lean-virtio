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
OASIS VIRTIO 1.4 §2.7.4.1 Message Framing & Representation Independence:
Formalizes the mapping from scatter-gather guest physical address ranges to
continuous sequences of byte addresses (`flatRanges`), byte-stream reads
(`readByteStream`), framing equivalence (`FramingEquiv`, `framingEquiv`), and
framing representation independence (`FramingIndependent`).
-/

module

public import LeanVirtio.Spec.Basic
import all LeanVirtio.Spec.Basic
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr

@[expose] public section

namespace LeanVirtio

/-- Flatten a list of guest physical address ranges into a continuous sequence of byte addresses. -/
@[oasis "split.framing.representation_independence" definition]
def flatRanges (rs : List GuestRange) : List Nat :=
  rs.foldr (fun r acc => r.flat ++ acc) []

@[simp, oasis_helper]
theorem flatRanges_nil : flatRanges [] = [] := rfl

@[simp, oasis_helper]
theorem flatRanges_cons (r : GuestRange) (rs : List GuestRange) :
    flatRanges (r :: rs) = r.flat ++ flatRanges rs := rfl

@[oasis_helper] theorem flatRanges_append (rs1 rs2 : List GuestRange) :
    flatRanges (rs1 ++ rs2) = flatRanges rs1 ++ flatRanges rs2 := by
  induction rs1 with
  | nil => simp
  | cons r rs ih => simp [ih, List.append_assoc]

/-- Total byte length across a list of guest physical address ranges. -/
def totalRangeBytes (rs : List GuestRange) : Nat :=
  rs.foldr (fun r acc => r.len + acc) 0

@[simp, oasis_helper]
theorem flatRanges_length (rs : List GuestRange) :
    (flatRanges rs).length = totalRangeBytes rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [flatRanges_cons, totalRangeBytes, List.length_append, GuestRange.flat_length, ih]

/-- Logical byte stream obtained by reading `mem` along the flattened scatter-gather ranges `rs` (§2.7.4.1). -/
@[oasis "split.framing.representation_independence" definition]
def readByteStream (mem : Nat → UInt8) (rs : List GuestRange) : List UInt8 :=
  (flatRanges rs).map mem

/-- Two scatter-gather range lists frame the exact same sequence of guest physical byte addresses (§2.7.4.1). -/
@[oasis "split.framing.representation_independence" definition]
def FramingEquiv (rs1 rs2 : List GuestRange) : Prop :=
  flatRanges rs1 = flatRanges rs2

/-- Executable decision procedure for `FramingEquiv` (§2.7.4.1). -/
@[oasis "split.framing.representation_independence" decision]
def framingEquiv (rs1 rs2 : List GuestRange) : Bool :=
  decide (flatRanges rs1 = flatRanges rs2)

/-- Exact equivalence between `framingEquiv` and `FramingEquiv` (§2.7.4.1). -/
@[oasis_helper] theorem framingEquiv_iff (rs1 rs2 : List GuestRange) :
    framingEquiv rs1 rs2 = true ↔ FramingEquiv rs1 rs2 := by
  simp [framingEquiv, FramingEquiv]

/-- Representation independence (§2.7.4.1): `f` depends only on the framed byte stream
    (`flatRanges rs`) and never on descriptor boundary segmentation. -/
@[oasis "split.framing.representation_independence" definition]
def FramingIndependent {α : Type} (f : List GuestRange → (Nat → UInt8) → α) : Prop :=
  ∀ rs1 rs2 mem, FramingEquiv rs1 rs2 → f rs1 mem = f rs2 mem


/-! ## Part 2: Spatial Confinement Theorems (§2.7.1, §2.7.5.1, §2.8.15) -/

@[oasis_helper] theorem mem_flatRanges_iff (rs : List GuestRange) (a : Nat) :
    a ∈ flatRanges rs ↔ ∃ s ∈ rs, a ∈ s.flat := by
  induction rs with
  | nil => simp [flatRanges]
  | cons s rest ih =>
    simp only [flatRanges_cons, List.mem_append, ih, List.mem_cons]
    constructor
    · rintro (ha | ⟨s', hs', ha⟩)
      · exact ⟨s, Or.inl rfl, ha⟩
      · exact ⟨s', Or.inr hs', ha⟩
    · rintro ⟨s', rfl | hs', ha⟩
      · exact Or.inl ha
      · exact Or.inr ⟨s', hs', ha⟩

abbrev ByteMem := Nat → UInt8

/-- Single-byte memory update modeling a device byte store at physical address `a`. -/
@[oasis "split.desc.no_write_readable" decision,
  oasis "split.desc.no_write_desc_table" decision,
  oasis "packed.desc.no_write_readable" decision]
def writeByte (m : ByteMem) (a : Nat) (v : UInt8) : ByteMem :=
  fun x => if x == a then v else m x

end LeanVirtio
