module

public import LeanVirtio.Trace.Attr
public meta import LeanVirtio.Trace.Attr

@[expose] public section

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
# RC11 Execution Graphs: Modes, Labels, Events, and Relational Combinators

Core datatypes, access-mode predicates, and generic relational-algebra combinators
for the Repaired C/C++11 (RC11) memory model of Lahav et al.,
"Repairing Sequential Consistency in C/C++11" (PLDI 2017, Section 3).
-/

namespace LeanVirtio.Memory.RC11

/-- C11 memory-access and fence orderings (Lahav et al., PLDI 2017, Section 3). -/
inductive Mode where
  | na
  | rlx
  | acq
  | rel
  | acqRel
  | sc
  deriving DecidableEq, Repr, Inhabited

namespace Mode

/-- Mode strength partial order `a ⊑ b` (Lahav et al., PLDI 2017, Section 3):
    `na ⊑ rlx ⊑ {acq, rel} ⊑ acqRel ⊑ sc`. -/
def le : Mode → Mode → Bool
  | .na, _ => true
  | .rlx, .na => false
  | .rlx, _ => true
  | .acq, .acq | .acq, .acqRel | .acq, .sc => true
  | .acq, _ => false
  | .rel, .rel | .rel, .acqRel | .rel, .sc => true
  | .rel, _ => false
  | .acqRel, .acqRel | .acqRel, .sc => true
  | .acqRel, _ => false
  | .sc, .sc => true
  | .sc, _ => false

/-- True iff `m` is an atomic mode (`rlx ⊑ m`, i.e., `m ≠ na`). -/
def isAtomic (m : Mode) : Bool :=
  m != .na

/-- True iff `m` carries acquire semantics (`acq ⊑ m`: `acq`, `acqRel`, or `sc`). -/
def isAcq (m : Mode) : Bool :=
  le .acq m

/-- True iff `m` carries release semantics (`rel ⊑ m`: `rel`, `acqRel`, or `sc`). -/
def isRel (m : Mode) : Bool :=
  le .rel m

/-- True iff `m` is sequentially consistent (`sc`). -/
def isSc (m : Mode) : Bool :=
  m == .sc

end Mode

/-- Event labels for memory reads, writes, and fences (Lahav et al., PLDI 2017, Section 3). -/
inductive Label where
  | read  (loc val : Nat) (m : Mode)
  | write (loc val : Nat) (m : Mode)
  | fence (m : Mode)
  deriving DecidableEq, Repr, Inhabited

namespace Label

/-- True iff the label is a memory read (`R`). -/
def isRead : Label → Bool
  | .read _ _ _ => true
  | _ => false

/-- True iff the label is a memory write (`W`). -/
def isWrite : Label → Bool
  | .write _ _ _ => true
  | _ => false

/-- True iff the label is a memory fence (`F`). -/
def isFence : Label → Bool
  | .fence _ => true
  | _ => false

/-- Memory location accessed by a read or write, or `none` for fences. -/
def loc? : Label → Option Nat
  | .read loc _ _ => some loc
  | .write loc _ _ => some loc
  | .fence _ => none

/-- Value read or written by a memory access, or `none` for fences. -/
def val? : Label → Option Nat
  | .read _ val _ => some val
  | .write _ val _ => some val
  | .fence _ => none

/-- Access or fence ordering mode of a label. -/
def mode : Label → Mode
  | .read _ _ m => m
  | .write _ _ m => m
  | .fence m => m

/-- True iff the label has an atomic mode (`m ≠ na`). -/
def isAtomic (l : Label) : Bool :=
  l.mode.isAtomic

/-- True iff the label is an atomic read (`R_{⊒ rlx}`). -/
def isAtomicRead (l : Label) : Bool :=
  l.isRead && l.isAtomic

/-- True iff the label is an atomic write (`W_{⊒ rlx}`). -/
def isAtomicWrite (l : Label) : Bool :=
  l.isWrite && l.isAtomic

/-- True iff the label carries acquire semantics (`E_{⊒ acq}`). -/
def isAcq (l : Label) : Bool :=
  l.mode.isAcq

/-- True iff the label carries release semantics (`E_{⊒ rel}`). -/
def isRel (l : Label) : Bool :=
  l.mode.isRel

/-- True iff the label has sequentially consistent mode (`E_{sc}`). -/
def isSc (l : Label) : Bool :=
  l.mode.isSc

/-- True iff the label is a sequentially consistent fence (`F_{sc}`). -/
def isScFence (l : Label) : Bool :=
  l.isFence && l.isSc

/-- True iff `a` and `b` access the same memory location (always `false` for fences). -/
def sameLoc (a b : Label) : Bool :=
  match a.loc?, b.loc? with
  | some l1, some l2 => l1 == l2
  | _, _ => false

/-- True iff `l` is a read at location `loc` returning `val`. -/
def isReadOf (loc val : Nat) : Label → Bool
  | .read l v _ => l == loc && v == val
  | _ => false

/-- True iff `l` is a write at location `loc` storing `val`. -/
def isWriteOf (loc val : Nat) : Label → Bool
  | .write l v _ => l == loc && v == val
  | _ => false

/-- Mode validity per label kind (Lahav et al., PLDI 2017, Section 3):
    plain reads do not use `rel`, plain writes do not use `acq`, and fences are atomic
    (`acq`, `rel`, `acqRel`, or `sc`). (`acqRel` is permitted on split-RMW `read`/`write` pairs.) -/
def wfMode : Label → Bool
  | .read _ _ m => m != .rel
  | .write _ _ m => m != .acq
  | .fence m => m == .acq || m == .rel || m == .acqRel || m == .sc

end Label

/-- Distinguished thread ID `0` reserved for initialization writes (`I`, Lahav et al., PLDI 2017,
    Section 3). Execution threads use `tid ≥ 1`. -/
def initTid : Nat := 0

/-- The `idx`-th event of thread `tid`; program order is `idx` order within a thread
    (Lahav et al., PLDI 2017, Section 3). -/
structure Event where
  tid : Nat
  idx : Nat
  lab : Label
  deriving DecidableEq, Repr, Inhabited

namespace Event

/-- True iff two events access the same memory location. -/
def sameLoc (a b : Event) : Bool :=
  a.lab.sameLoc b.lab

/-- True iff `e` belongs to the initialization thread (`tid = initTid`). -/
def isInit (e : Event) : Bool :=
  e.tid == initTid

end Event

/-- Insert an event into a list ordered by ascending `idx`. -/
def insertEventByIdx (e : Event) : List Event → List Event
  | [] => [e]
  | x :: xs => if e.idx ≤ x.idx then e :: x :: xs else x :: insertEventByIdx e xs

/-- Sort a list of events by ascending `idx` (preserving relative order on ties). -/
def sortEventsByIdx : List Event → List Event
  | [] => []
  | e :: es => insertEventByIdx e (sortEventsByIdx es)

/-! ## Binary Relations and Bounded Graph Reachability -/

/-- Binary relation over type `α`. -/
abbrev Rel (α : Type) := α → α → Prop

namespace Rel

/-- Relational composition `(r₁ ⨾ r₂) a c ↔ ∃ b, r₁ a b ∧ r₂ b c`. -/
def seq {α : Type} (r₁ r₂ : Rel α) : Rel α :=
  fun a c => ∃ b, r₁ a b ∧ r₂ b c

/-- Relational union `(r₁ ∪ᵣ r₂) a b ↔ r₁ a b ∨ r₂ a b`. -/
def union {α : Type} (r₁ r₂ : Rel α) : Rel α :=
  fun a b => r₁ a b ∨ r₂ a b

/-- Reflexive closure `r^? a b ↔ a = b ∨ r a b`. -/
def reflClosure {α : Type} (r : Rel α) : Rel α :=
  fun a b => a = b ∨ r a b

/-- Inverse relation `r⁻¹ a b ↔ r b a`. -/
def inv {α : Type} (r : Rel α) : Rel α :=
  fun a b => r b a

/-- Irreflexivity predicate `∀ a, ¬ r a a`. -/
def Irreflexive {α : Type} (r : Rel α) : Prop :=
  ∀ a, ¬ r a a

/-- Acyclicity predicate `Irreflexive (Relation.TransGen r)`. -/
def Acyclic {α : Type} (r : Rel α) : Prop :=
  Irreflexive (Relation.TransGen r)

@[oasis_helper] theorem transGen_mono {α : Type} {r₁ r₂ : Rel α} (h : ∀ a b, r₁ a b → r₂ a b)
    {a b : α} (ht : Relation.TransGen r₁ a b) : Relation.TransGen r₂ a b := by
  induction ht with
  | single hab => exact .single (h _ _ hab)
  | tail _ hbc ih => exact .tail ih (h _ _ hbc)

@[oasis_helper] theorem transGen_trans {α : Type} {r : Rel α} {a b c : α}
    (hab : Relation.TransGen r a b) (hbc : Relation.TransGen r b c) :
    Relation.TransGen r a c := by
  induction hbc with
  | single h => exact .tail hab h
  | tail _ hcd ih => exact .tail ih hcd

@[oasis_helper] theorem transGen_idem {α : Type} {r : Rel α} {a b : α}
    (ht : Relation.TransGen (Relation.TransGen r) a b) : Relation.TransGen r a b := by
  induction ht with
  | single h => exact h
  | tail _ hbc ih => exact transGen_trans ih hbc

@[oasis_helper] theorem acyclic_mono {α : Type} {r₁ r₂ : Rel α} (h : ∀ a b, r₁ a b → r₂ a b)
    (ha : Acyclic r₂) : Acyclic r₁ :=
  fun a hcycle => ha a (transGen_mono h hcycle)

@[oasis_helper] theorem irrefl_of_acyclic {α : Type} {r : Rel α} (ha : Acyclic r) : Irreflexive r :=
  fun a haa => ha a (.single haa)

end Rel

scoped infixr:70 " ⨾ " => Rel.seq
scoped infixl:65 " ∪ᵣ " => Rel.union
scoped postfix:max "^?" => Rel.reflClosure

/-- Membership-backed relation over an explicit list of event pairs, equipped with `DecidableRel`. -/
def relOfPairs (edges : List (Event × Event)) : Rel Event :=
  fun a b => edges.contains (a, b) = true

instance (edges : List (Event × Event)) : DecidableRel (relOfPairs edges) :=
  fun a b => inferInstanceAs (Decidable (edges.contains (a, b) = true))

/-- A candidate execution graph `⟨E, rf, mo, rmw⟩` (Lahav et al., PLDI 2017, Section 3). -/
structure Graph where
  events : List Event
  rf  : Rel Event
  mo  : Rel Event
  rmw : Rel Event

namespace Graph

/-- Construct a `Graph` from explicit lists of events and `(rf, mo, rmw)` edge pairs. -/
@[reducible]
def ofLists (events : List Event)
    (rfEdges moEdges rmwEdges : List (Event × Event)) : Graph where
  events := events
  rf := relOfPairs rfEdges
  mo := relOfPairs moEdges
  rmw := relOfPairs rmwEdges

/-- All events of thread `tid` in `G`, ordered by ascending `idx`. -/
def threadEvents (G : Graph) (tid : Nat) : List Event :=
  sortEventsByIdx (G.events.filter fun e => e.tid == tid)

/-- Label trace of thread `tid` in program order. -/
def thread (G : Graph) (tid : Nat) : List Label :=
  (G.threadEvents tid).map Event.lab

end Graph

/-! ## Sound & Complete Finite Graph Reachability (`TransGen` Decision Procedure) -/

section Reachability

/-- `k`-fold function iteration helper. -/
def iterFn {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterFn f k (f x)

private theorem iterFn_succ_right {α : Type} (f : α → α) (k : Nat) (x : α) :
    iterFn f (k + 1) x = f (iterFn f k x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => exact ih (f x)

private theorem iterFn_add {α : Type} (f : α → α) (m n : Nat) (x : α) :
    iterFn f (m + n) x = iterFn f m (iterFn f n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    exact ih (f x)

private theorem iterFn_fix {α : Type} (f : α → α) {x : α} (hfix : f x = x) (k : Nat) :
    iterFn f k x = x := by
  induction k with
  | zero => rfl
  | succ k ih => simp [iterFn, hfix, ih]

/-- One closure step over `V`: retain `y ∈ V` already in `cur` or reachable in one `step`. -/
def closeStep (V : List Event) (step : Event → Event → Bool) (cur : List Event) : List Event :=
  V.filter fun y => cur.contains y || cur.any (fun x => step x y)

/-- Iterate `closeStep` up to `fuel` times, terminating early once the frontier stabilizes. -/
def reachFix (V : List Event) (step : Event → Event → Bool) : Nat → List Event → List Event
  | 0, cur => cur
  | fuel + 1, cur =>
    let next := closeStep V step cur
    if next == cur then cur else reachFix V step fuel next

/-- Executable transitive reachability: true iff `b ∈ V` is reachable from `a` in ≥ 1 `step`s. -/
def transReachBool (V : List Event) (step : Event → Event → Bool) (a b : Event) : Bool :=
  let init := V.filter fun y => step a y
  (reachFix V step V.length init).contains b

/-- Executable acyclicity check over finite vertex list `V`. -/
def acyclicBool (V : List Event) (step : Event → Event → Bool) : Bool :=
  V.all fun a => !(transReachBool V step a a)

private theorem mem_closeStep_iff {V : List Event} {step : Event → Event → Bool}
    {cur : List Event} {y : Event} :
    y ∈ closeStep V step cur ↔ y ∈ V ∧ (y ∈ cur ∨ ∃ x ∈ cur, step x y = true) := by
  simp only [closeStep, List.mem_filter, Bool.or_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, List.any_eq_true]

private theorem reachFix_eq_iterFn (V : List Event) (step : Event → Event → Bool)
    (fuel : Nat) (cur : List Event) :
    reachFix V step fuel cur = iterFn (closeStep V step) fuel cur := by
  induction fuel generalizing cur with
  | zero => rfl
  | succ fuel ih =>
    unfold reachFix
    dsimp only
    split
    · rename_i hbeq
      have heq : closeStep V step cur = cur := beq_iff_eq.mp hbeq
      exact (iterFn_fix (closeStep V step) heq (fuel + 1)).symm
    · exact ih (closeStep V step cur)

private theorem reachFix_sound {V : List Event} {R : Rel Event} {step : Event → Event → Bool}
    (hstep : ∀ x y, step x y = true → R x y)
    {a : Event} (fuel : Nat) {cur : List Event}
    (hcur : ∀ x ∈ cur, Relation.TransGen R a x)
    {b : Event} (hb : b ∈ reachFix V step fuel cur) :
    Relation.TransGen R a b := by
  induction fuel generalizing cur with
  | zero => exact hcur b hb
  | succ fuel ih =>
    unfold reachFix at hb
    dsimp only at hb
    split at hb
    · exact hcur b hb
    · refine ih (fun y hy => ?_) hb
      rw [mem_closeStep_iff] at hy
      rcases hy.2 with hy_cur | ⟨x, hx_cur, hxy⟩
      · exact hcur y hy_cur
      · exact .tail (hcur x hx_cur) (hstep x y hxy)

private theorem transReachBool_sound {V : List Event} {R : Rel Event} {step : Event → Event → Bool}
    (hstep : ∀ x y, step x y = true → R x y)
    {a b : Event} (h : transReachBool V step a b = true) :
    Relation.TransGen R a b := by
  unfold transReachBool at h
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  refine reachFix_sound hstep V.length (fun x hx => ?_) h
  rw [List.mem_filter] at hx
  exact .single (hstep a x hx.2)

private theorem mem_erase_of_ne {α : Type} [DecidableEq α] {x y : α} {xs : List α}
    (hx : x ∈ xs) (hne : x ≠ y) : x ∈ xs.erase y := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [List.erase_cons]
    by_cases hzy : z = y
    · subst hzy
      simp only [beq_self_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp hx with rfl | hxzs
      · exact absurd rfl hne
      · exact hxzs
    · have hbeq : (z == y) = false := beq_false_of_ne hzy
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      rcases List.mem_cons.mp hx with rfl | hxzs
      · exact Or.inl rfl
      · exact Or.inr (ih hxzs)

private theorem length_erase_lt_of_mem {α : Type} [DecidableEq α] {y : α} {xs : List α}
    (hy : y ∈ xs) : (xs.erase y).length < xs.length := by
  induction xs with
  | nil => cases hy
  | cons z zs ih =>
    simp only [List.erase_cons]
    by_cases hzy : z = y
    · subst hzy
      simp
    · have hbeq : (z == y) = false := beq_false_of_ne hzy
      rcases List.mem_cons.mp hy with rfl | hyzs
      · exact absurd rfl hzy
      · simp only [hbeq, Bool.false_eq_true, ↓reduceIte, List.length_cons]
        have := ih hyzs
        omega

private theorem nodup_length_le_of_subset {α : Type} [DecidableEq α]
    {p V : List α} (hnd : p.Nodup) (hsub : ∀ x ∈ p, x ∈ V) : p.length ≤ V.length := by
  induction p generalizing V with
  | nil => simp
  | cons x xs ih =>
    simp only [List.nodup_cons] at hnd
    have hxV : x ∈ V := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ V.erase x := fun y hy =>
      mem_erase_of_ne (hsub y (List.mem_cons_of_mem x hy)) (fun heq => hnd.1 (heq ▸ hy))
    have hle := ih hnd.2 hsub'
    have hlt := length_erase_lt_of_mem hxV
    simp only [List.length_cons]
    omega

/-- Non-empty `R`-path `a → p[0] → p[1] → ...`. -/
private def IsChain {α : Type} (R : Rel α) : α → List α → Prop
  | _, [] => False
  | a, [b] => R a b
  | a, x :: y :: rest => R a x ∧ IsChain R x (y :: rest)

private theorem isChain_snoc {α : Type} {R : Rel α} {a b c : α} {p : List α}
    (hp : IsChain R a p) (hlast : p.getLast? = some b) (hbc : R b c) :
    IsChain R a (p ++ [c]) := by
  induction p generalizing a with
  | nil => cases hp
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      exact ⟨hp, hbc⟩
    | cons y ys =>
      simp only [IsChain] at hp
      have hlast' : (y :: ys).getLast? = some b := by
        simpa [List.getLast?_cons] using hlast
      exact ⟨hp.1, ih hp.2 hlast'⟩

private theorem isChain_head {α : Type} {R : Rel α} {a x : α} {xs : List α}
    (hc : IsChain R a (x :: xs)) : R a x := by
  cases xs with
  | nil => exact hc
  | cons _ _ => exact hc.1

private theorem isChain_step {α : Type} {R : Rel α} {a : α} {p : List α}
    (hc : IsChain R a p) :
    ∀ i (hi : i + 1 < p.length), R (p[i]'(Nat.lt_of_succ_lt hi)) (p[i + 1]'hi) := by
  induction p generalizing a with
  | nil =>
    intro i hi
    simp at hi
  | cons x xs ih =>
    cases xs with
    | nil =>
      intro i hi
      simp at hi
    | cons y ys =>
      intro i hi
      cases i with
      | zero => exact isChain_head hc.2
      | succ i =>
        simp only [List.getElem_cons_succ]
        exact ih hc.2 i (by simpa using hi)

private theorem isChain_take_at {α : Type} {R : Rel α} {a c : α} {pref suf : List α}
    (hc : IsChain R a (pref ++ c :: suf)) : IsChain R a (pref ++ [c]) := by
  induction pref generalizing a with
  | nil =>
    simp only [List.nil_append] at hc ⊢
    exact isChain_head hc
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [List.cons_append, List.nil_append] at hc ⊢
      exact ⟨hc.1, isChain_head hc.2⟩
    | cons y ys =>
      simp only [List.cons_append] at hc ⊢
      exact ⟨hc.1, ih hc.2⟩

private theorem split_prefix_at {α : Type} [DecidableEq α] {c : α} {xs : List α}
    (hc : c ∈ xs) : ∃ pref suf, xs = pref ++ c :: suf ∧ c ∉ pref := by
  induction xs with
  | nil => cases hc
  | cons x rest ih =>
    by_cases hxc : x = c
    · subst hxc
      exact ⟨[], rest, rfl, by simp⟩
    · rcases List.mem_cons.mp hc with rfl | hrest
      · exact absurd rfl hxc
      · rcases ih hrest with ⟨pref, suf, h_eq, hnot⟩
        exact ⟨x :: pref, suf, by rw [h_eq]; rfl, by simp [Ne.symm hxc, hnot]⟩

private theorem transGen_exists_nodup_chain {α : Type} [DecidableEq α] {R : Rel α} {a b : α}
    (ht : Relation.TransGen R a b) :
    ∃ p : List α, p ≠ [] ∧ p.Nodup ∧ IsChain R a p ∧ p.getLast? = some b := by
  induction ht with
  | @single b0 hab =>
    exact ⟨[b0], by simp, by simp, hab, rfl⟩
  | @tail b' c _ hbc ih =>
    rcases ih with ⟨p, hne, hnd, hchain, hlast⟩
    by_cases hmem : c ∈ p
    · rcases split_prefix_at hmem with ⟨pref, suf, rfl, hnot⟩
      refine ⟨pref ++ [c], by simp, ?_, isChain_take_at hchain, by simp⟩
      have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd).1
      rw [List.nodup_append]
      exact ⟨hnd_pref, by simp, fun x hx y hy hxy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hnot (hxy ▸ hx)⟩
    · refine ⟨p ++ [c], by simp, ?_, isChain_snoc hchain hlast hbc, by simp⟩
      rw [List.nodup_append]
      exact ⟨hnd, by simp, fun x hx y hy hxy => by
        simp only [List.mem_singleton] at hy
        subst hy
        exact hmem (hxy ▸ hx)⟩

private theorem isChain_mem_supp {V : List Event} {R : Rel Event}
    (hsupp : ∀ x y, R x y → x ∈ V ∧ y ∈ V) {a : Event} {p : List Event}
    (hc : IsChain R a p) : ∀ x ∈ p, x ∈ V := by
  induction p generalizing a with
  | nil => cases hc
  | cons y ys ih =>
    cases ys with
    | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact (hsupp a x hc).2
    | cons z zs =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact (hsupp a x hc.1).2
      · exact ih hc.2 x hrest

private theorem iterFn_closeStep_monotone {V : List Event} {step : Event → Event → Bool}
    {cur : List Event} {x : Event} (hxV : x ∈ V) (hx : x ∈ cur) (k : Nat) :
    x ∈ iterFn (closeStep V step) k cur := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [iterFn_succ_right, mem_closeStep_iff]
    exact ⟨hxV, Or.inl ih⟩

private theorem transReachBool_complete {V : List Event} {R : Rel Event} {step : Event → Event → Bool}
    (hsupp : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hstep : ∀ x y, R x y → step x y = true)
    {a b : Event} (ht : Relation.TransGen R a b) :
    transReachBool V step a b = true := by
  rcases transGen_exists_nodup_chain ht with ⟨p, hne, hnd, hchain, hlast⟩
  have hpV : ∀ x ∈ p, x ∈ V := isChain_mem_supp hsupp hchain
  have hp_len : p.length ≤ V.length := nodup_length_le_of_subset hnd hpV
  have hstep_idx : ∀ i (hi : i < p.length),
      p[i]'hi ∈ iterFn (closeStep V step) i (V.filter fun y => step a y) := by
    intro i
    induction i with
    | zero =>
      intro hi
      cases p with
      | nil => cases hne rfl
      | cons b0 rest =>
        have hab0 : R a b0 := isChain_head hchain
        exact List.mem_filter.mpr ⟨(hsupp a b0 hab0).2, hstep a b0 hab0⟩
    | succ i ih =>
      intro hi
      have hprev := ih (Nat.lt_of_succ_lt hi)
      have hrel := isChain_step hchain i hi
      rw [iterFn_succ_right, mem_closeStep_iff]
      exact ⟨(hsupp _ _ hrel).2, Or.inr ⟨p[i]'(Nat.lt_of_succ_lt hi), hprev, hstep _ _ hrel⟩⟩
  have hlen_pos : 0 < p.length := List.length_pos_iff.mpr hne
  have hlast_idx : p[p.length - 1]'(by omega) = b := by
    have h_eq : p.getLast? = some (p[p.length - 1]'(by omega)) := by
      rw [List.getLast?_eq_getElem?]
      simp [Nat.sub_lt hlen_pos (by omega : 0 < 1)]
    rw [h_eq] at hlast
    injection hlast
  have hin_m : b ∈ iterFn (closeStep V step) (p.length - 1) (V.filter fun y => step a y) := by
    rw [← hlast_idx]
    exact hstep_idx (p.length - 1) (by omega)
  have hsplit : V.length = (V.length - (p.length - 1)) + (p.length - 1) := by omega
  unfold transReachBool
  rw [List.contains_eq_mem, decide_eq_true_eq, reachFix_eq_iterFn, hsplit, iterFn_add]
  exact iterFn_closeStep_monotone (hpV b (by rw [← hlast_idx]; exact List.getElem_mem _)) hin_m _

@[oasis_helper] theorem transReachBool_iff {V : List Event} {R : Rel Event} {step : Event → Event → Bool}
    (hsupp : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hiff : ∀ x y, step x y = true ↔ R x y)
    (a b : Event) :
    transReachBool V step a b = true ↔ Relation.TransGen R a b :=
  ⟨transReachBool_sound (fun x y h => (hiff x y).mp h),
   transReachBool_complete hsupp (fun x y h => (hiff x y).mpr h)⟩

private theorem transGen_mem_supp {V : List Event} {R : Rel Event}
    (hsupp : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    {a b : Event} (ht : Relation.TransGen R a b) : a ∈ V ∧ b ∈ V := by
  induction ht with
  | single h => exact hsupp _ _ h
  | tail _ hbc ih => exact ⟨ih.1, (hsupp _ _ hbc).2⟩

@[oasis_helper] theorem acyclicBool_iff {V : List Event} {R : Rel Event} {step : Event → Event → Bool}
    (hsupp : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hiff : ∀ x y, step x y = true ↔ R x y) :
    acyclicBool V step = true ↔ Rel.Acyclic R := by
  unfold acyclicBool Rel.Acyclic Rel.Irreflexive
  simp only [List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
  constructor
  · intro h a hcycle
    have haV : a ∈ V := (transGen_mem_supp hsupp hcycle).1
    exact (h a haV) ((transReachBool_iff hsupp hiff a a).mpr hcycle)
  · intro h a _ hreach
    exact h a ((transReachBool_iff hsupp hiff a a).mp hreach)

/-- Precomputed adjacency / reachability table mapping each `a ∈ V` to its reachable targets. -/
def reachTable (V : List Event) (step : Event → Event → Bool) : List (Event × List Event) :=
  V.map fun a => (a, reachFix V step V.length (V.filter fun y => step a y))

/-- Precomputed Boolean relation table over `V × V` for fast repeated lookup. -/
def relTable (V : List Event) (r : Event → Event → Bool) : List (Event × List Event) :=
  V.map fun a => (a, V.filter fun b => r a b)

/-- Lookup `(a, b)` inside a precomputed adjacency table. -/
def tableLookup (tbl : List (Event × List Event)) (a b : Event) : Bool :=
  match tbl.find? (fun p => p.1 == a) with
  | some (_, targets) => targets.contains b
  | none => false

@[oasis_helper] theorem tableLookup_reachTable_iff {V : List Event} {R : Rel Event} {step : Event → Event → Bool}
    (hsupp : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hiff : ∀ x y, step x y = true ↔ R x y)
    (a b : Event) :
    tableLookup (reachTable V step) a b = true ↔ Relation.TransGen R a b := by
  unfold tableLookup reachTable
  cases hfind : (V.map fun x => (x, reachFix V step V.length (V.filter fun y => step x y))).find?
      (fun p => p.1 == a) with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro ht
    have haV : a ∈ V := (transGen_mem_supp hsupp ht).1
    have hnone := List.find?_eq_none.mp hfind (a, reachFix V step V.length (V.filter fun y => step a y))
      (List.mem_map.mpr ⟨a, haV, rfl⟩)
    simp at hnone
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [beq_iff_eq] at hp
    rcases List.mem_map.mp hmem with ⟨x, _, hpx⟩
    subst hpx
    dsimp only at hp ⊢
    subst hp
    exact transReachBool_iff hsupp hiff x b

@[oasis_helper] theorem tableLookup_relTable_iff {V : List Event} {R : Rel Event} {r : Event → Event → Bool}
    (hsupp : ∀ x y, R x y → x ∈ V ∧ y ∈ V)
    (hiff : ∀ x y, r x y = true ↔ R x y)
    (a b : Event) :
    tableLookup (relTable V r) a b = true ↔ R a b := by
  unfold tableLookup relTable
  cases hfind : (V.map fun x => (x, V.filter fun y => r x y)).find? (fun p => p.1 == a) with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    intro hr
    have haV : a ∈ V := (hsupp a b hr).1
    have hnone := List.find?_eq_none.mp hfind (a, V.filter fun y => r a y)
      (List.mem_map.mpr ⟨a, haV, rfl⟩)
    simp at hnone
  | some p =>
    have hmem := List.mem_of_find?_eq_some hfind
    have hp := List.find?_some hfind
    simp only [beq_iff_eq] at hp
    rcases List.mem_map.mp hmem with ⟨x, _, hpx⟩
    subst hpx
    dsimp only at hp ⊢
    subst hp
    simp only [List.contains_eq_mem, decide_eq_true_eq, List.mem_filter]
    exact ⟨fun h => (hiff x b).mp h.2, fun h => ⟨(hsupp x b h).2, (hiff x b).mpr h⟩⟩

end Reachability

end LeanVirtio.Memory.RC11
