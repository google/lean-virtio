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
Viewer enrichment for `trace_export`:
Kernel/elaborator-derived presentation data for the Specification Audit Viewer
(short pretty-printing under the `LeanVirtio` namespace, binder telescopes, statement
shape (`Iff` vs. other), constant-tagged statement tokens, constructor literals of
sample constants, Boolean-parameter instances, leading `have` bindings and
equational conjuncts of counterexample theorems). Nothing here affects the
semantic lock (`typeHash` / `valueHash`); every field is purely additive.
-/

module

public import Lean

@[expose] public section

open Lean Meta

namespace TraceExport.Enrich

/-- Pretty-printer width used for all short statements. -/
def ppWidth : Nat := 100

structure ExactExpr where
  expr : Expr

instance : BEq ExactExpr where
  beq a b := Expr.equal a.expr b.expr

instance : Hashable ExactExpr where
  hash a := Expr.hash a.expr

/-! ### Kernel-Exact Structure-Update Delaborators (Presentation-Only) -/

section StructUpdateDelab

open PrettyPrinter.Delaborator SubExpr

/-- Prefix-free `SubExpr.Pos` coordinate for the `k`-th updated field under `pos.push 2`. -/
def pushStructUpdateFieldPos (p : SubExpr.Pos) (k : Nat) : SubExpr.Pos :=
  let rec go : Nat → SubExpr.Pos → SubExpr.Pos
    | 0, acc => acc.push 1
    | n + 1, acc => go n (acc.push 0)
  go k (p.push 2)

/-- Extract the projected target expression if `arg` is an exact kernel projection of field
    `fieldIdx` (`projFn`) of structure `structName`. -/
def structFieldProjTarget? (structName : Name) (fieldIdx : Nat) (projFn : Name)
    (numParams : Nat) (arg : Expr) : Option Expr :=
  let a := arg.consumeMData
  match a with
  | .proj sn idx s =>
    if sn == structName && idx == fieldIdx then some s.consumeMData else none
  | _ =>
    if a.getAppFn.isConstOf projFn && a.getAppNumArgs == numParams + 1 then
      some (a.getArg! numParams).consumeMData
    else
      none

/-- Kernel-exact check & delaboration of a structure constructor application `ctorApp` as
    `{ base with changedField := val, ... }`.
    - When `targetIsBVar = true`, `target` is `.bvar 0` (bound to `base` by `let`/`have __src`).
    - When `targetIsBVar = false`, `target` is `base` itself (atomic fvar/const) and a strict
      majority of fields (`numFields ≥ 3`, `unchanged ≥ 2`, `unchanged > changed`) must match. -/
def delabStructUpdateCore (base ctorApp : Expr) (targetIsBVar : Bool) : Delab := do
  guard <| ← getPPOption getPPStructureInstances
  guard <| !(← getPPOption getPPExplicit)
  let env ← getEnv
  let body := ctorApp.consumeMData
  let .const ctorName _ := body.getAppFn | failure
  let some (.ctorInfo cval) := env.find? ctorName | failure
  guard <| isStructure env cval.induct
  let args := body.getAppArgs
  guard <| args.size == cval.numParams + cval.numFields
  guard <| (appUnexpanderAttribute.getValues env ctorName).isEmpty
  guard <| !hasPPUsingAnonymousConstructorAttribute env cval.induct
  let fieldNames := getStructureFields env cval.induct
  guard <| fieldNames.size == cval.numFields
  guard <| !base.hasLooseBVars
  if cval.numParams > 0 then
    let baseTy ← whnf (← inferType base)
    guard <| baseTy.getAppFn.isConstOf cval.induct
    let baseParams := baseTy.getAppArgs
    guard <| baseParams.size == cval.numParams
    for pIdx in [0:cval.numParams] do
      guard <| baseParams[pIdx]! == args[pIdx]!
  let target := if targetIsBVar then Expr.bvar 0 else base.consumeMData
  let mut unchangedCount : Nat := 0
  let mut changed : Array (Name × Name × Expr) := #[]
  for i in [0:cval.numFields] do
    let fieldName := fieldNames[i]!
    let some finfo := Lean.getFieldInfo? env cval.induct fieldName | failure
    let arg := args[cval.numParams + i]!
    match structFieldProjTarget? cval.induct i finfo.projFn cval.numParams arg with
    | some s =>
      if s == target then
        unchangedCount := unchangedCount + 1
      else
        if targetIsBVar && arg.hasLooseBVar 0 then
          if base.isFVar || base.isConst then
            changed := changed.push (fieldName, finfo.projFn, arg.instantiate1 base)
          else
            failure
        else
          changed := changed.push (fieldName, finfo.projFn, arg)
    | none =>
      if targetIsBVar && arg.hasLooseBVar 0 then
        if base.isFVar || base.isConst then
          changed := changed.push (fieldName, finfo.projFn, arg.instantiate1 base)
        else
          failure
      else
        changed := changed.push (fieldName, finfo.projFn, arg)
  guard <| unchangedCount > 0 && !changed.isEmpty
  if !targetIsBVar then
    guard <| cval.numFields ≥ 3 && unchangedCount ≥ 2 && unchangedCount > changed.size
  let baseStx ← descend base 1 delab
  let curPos ← getPos
  let mut fieldsStx : Array (TSyntax ``Parser.Term.structInstField) := #[]
  for idx in [0:changed.size] do
    let (fieldName, projFn, argExpr) := changed[idx]!
    let valPos := pushStructUpdateFieldPos curPos idx
    let valStx ← withTheReader SubExpr (fun cfg => { cfg with expr := argExpr, pos := valPos }) delab
    let fieldPos ← nextExtraPos
    let fieldId : Ident := ⟨annotatePos fieldPos (mkIdent fieldName)⟩
    addFieldInfo fieldPos projFn fieldName fieldId argExpr
    let fieldStx ← `(Parser.Term.structInstField|$fieldId:ident := $valStx)
    fieldsStx := fieldsStx.push fieldStx
  let tyStx? : Option Term ← withType do
    if ← getPPOption getPPStructureInstanceType then delab else pure none
  let stx ← `({ $baseStx with $fieldsStx,* $[: $tyStx?]? })
  annotateCurPos stx

/-- Collapse elaborated `let`/`have __src := base; S.mk (__src.f1) ...` back to `{ base with ... }`. -/
def delabStructUpdateLetE : Delab := do
  let Expr.letE n _ v b _ ← getExpr | failure
  guard <| n.eraseMacroScopes == `__src
  delabStructUpdateCore v b (targetIsBVar := true)

/-- Collapse elaborated `letFun base (fun __src => S.mk (__src.f1) ...)` back to `{ base with ... }`. -/
def delabStructUpdateLetFun : Delab := do
  let e ← getExpr
  guard <| e.isAppOfArity ``letFun 4
  let v := e.getArg! 2
  let .lam n _ b _ := e.getArg! 3 | failure
  guard <| n.eraseMacroScopes == `__src
  delabStructUpdateCore v b (targetIsBVar := true)

/-- Collapse direct `S.mk (x.f1) (x.f2) ...` updates over an atomic `base` (fvar/const)
    when a strict majority of fields are exact kernel projections of `base`. -/
def delabStructUpdateCtor : Delab := do
  let e ← getExpr
  let .const ctorName _ := e.getAppFn | failure
  let env ← getEnv
  let some (.ctorInfo cval) := env.find? ctorName | failure
  guard <| isStructure env cval.induct
  guard <| cval.numFields ≥ 3
  let args := e.getAppArgs
  guard <| args.size == cval.numParams + cval.numFields
  let fieldNames := getStructureFields env cval.induct
  guard <| fieldNames.size == cval.numFields
  -- Find the atomic candidate `base` with the highest count of exact field projections.
  let mut counts : Array (Expr × Nat) := #[]
  for i in [0:cval.numFields] do
    let fieldName := fieldNames[i]!
    if let some finfo := Lean.getFieldInfo? env cval.induct fieldName then
      if let some tgt := structFieldProjTarget? cval.induct i finfo.projFn cval.numParams args[cval.numParams + i]! then
        if tgt.isFVar || tgt.isConst then
          match counts.findIdx? (fun p => p.1 == tgt) with
          | some j =>
            let (t, c) := counts[j]!
            counts := counts.set! j (t, c + 1)
          | none =>
            counts := counts.push (tgt, 1)
  let mut best : Option (Expr × Nat) := none
  for (t, c) in counts do
    match best with
    | none => best := some (t, c)
    | some (_, bc) => if c > bc then best := some (t, c)
  let some (base, bestCnt) := best | failure
  guard <| bestCnt ≥ 2 && bestCnt * 2 > cval.numFields
  delabStructUpdateCore base e (targetIsBVar := false)

/-- Install the presentation-only structure-update delaborators into a cloned `Environment`.
    Never applied to the base environment used for locked `ppType`. -/
def addStructUpdateDelabs (env : Environment) : Environment :=
  let ext := delabAttribute.ext
  let env := ext.addEntry env {
    key := `letE
    declName := ``delabStructUpdateLetE
    isBuiltin := false
    value := delabStructUpdateLetE
  }
  let env := ext.addEntry env {
    key := `app.letFun
    declName := ``delabStructUpdateLetFun
    isBuiltin := false
    value := delabStructUpdateLetFun
  }
  ext.addEntry env {
    key := `app
    declName := ``delabStructUpdateCtor
    isBuiltin := false
    value := delabStructUpdateCtor
  }

end StructUpdateDelab

def ppShort (e : Expr) : MetaM String := do
  let f ← ppExpr e
  return f.pretty ppWidth

def isIdentTokenChar (ch : Char) : Bool :=
  ch.isAlphanum || ch == '_' || ch == '\'' || ch == '′' || ch == '?' || ch == '!' || ch == '.'

def leanSyntaxKeywords : Array String := #[
  "match", "with", "if", "then", "else", "have", "let", "fun", "in", "do", "by",
  "where", "at", "for", "return", "show", "from", "set", "mut", "structure",
  "inductive", "def", "theorem", "forall", "exists"
]

def isTaggableIdent (s : String) : Bool :=
  !s.isEmpty
    && s.any (fun ch => ch.isAlpha || ch == '_')
    && !leanSyntaxKeywords.contains s

def isMatchAuxConstName (s : String) : Bool :=
  match s.splitOn "." |>.reverse with
  | last :: _ => last.startsWith "match_"
  | [] => false

/-- Split a leaf string into maximal runs of identifier/projection chars vs delimiter/whitespace chars. -/
def splitIdentRuns (s : String) : List (Bool × String) :=
  let rec go (cs : List Char) (curKind : Bool) (curRev : List Char) (accRev : List (Bool × String)) :
      List (Bool × String) :=
    match cs with
    | [] =>
      let accRev := if curRev.isEmpty then accRev else (curKind, String.ofList curRev.reverse) :: accRev
      accRev.reverse
    | ch :: rest =>
      let k := isIdentTokenChar ch
      if curRev.isEmpty then
        go rest k [ch] accRev
      else if k == curKind then
        go rest curKind (ch :: curRev) accRev
      else
        go rest k [ch] ((curKind, String.ofList curRev.reverse) :: accRev)
  go s.toList false [] []

/-- Split trailing `.` characters off an identifier run so dangling dots stay untagged. -/
def splitTrailingDots (s : String) : String × String :=
  let rev := s.toList.reverse
  let dots := rev.takeWhile (· == '.')
  if dots.isEmpty then (s, "")
  else
    let core := (rev.drop dots.length).reverse
    (String.ofList core, String.ofList dots)

/-- Short pretty-printed form and constant-tagged tokens of `e` in a single delaboration pass.
    Only identifier/projection tokens carry constant tags; punctuation, delimiters, whitespace,
    and Lean syntax keywords are always emitted untagged (`"c": null`). -/
def ppShortAndTokensOf (e : Expr) : MetaM (String × Array Json) := do
  let fi ← PrettyPrinter.ppExprWithInfos e
  let infoMap : Std.HashMap Nat Elab.Info :=
    fi.infos.toList.foldl (fun m (k, v) => m.insert k v) {}
  let ppStr := fi.fmt.pretty ppWidth
  let tt := Widget.TaggedText.prettyTagged fi.fmt (w := ppWidth)
  -- `some (some c)`: term/field headed by constant `c`; `some none`: term headed by a local/literal
  -- (clears any enclosing constant tag); `none`: no term info (inherit the enclosing tag).
  let constOf (n : Nat) : Option (Option String) :=
    match infoMap.get? n with
    | some (.ofFieldInfo fld) =>
      some (some fld.projName.toString)
    | some (.ofTermInfo ti) =>
      match ti.expr.getAppFn with
      | .const nm _ =>
        let s := nm.toString
        if isMatchAuxConstName s then some none else some (some s)
      | _ => some none
    | _ => none
  let flushPending (acc : Array Json) (pending : String) : Array Json :=
    if pending.isEmpty then acc
    else acc.push (Json.mkObj [("t", Json.str pending), ("c", Json.null)])
  let emitLeaf (cur : Option String) (s : String) (st : Array Json × String) : Array Json × String :=
    if s.isEmpty then st
    else
      match cur with
      | none => (st.1, st.2 ++ s)
      | some c =>
        (splitIdentRuns s).foldl (fun (acc, pend) (isId, seg) =>
          if !isId then
            (acc, pend ++ seg)
          else
            let (core, trailDots) := splitTrailingDots seg
            if isTaggableIdent core then
              let acc' := (flushPending acc pend).push (Json.mkObj [("t", Json.str core), ("c", Json.str c)])
              (acc', trailDots)
            else
              (acc, pend ++ seg)) st
  let rec go (cur : Option String) (t : Widget.TaggedText (Nat × Nat))
      (st : Array Json × String) : Array Json × String :=
    match t with
    | .text s => emitLeaf cur s st
    | .append xs => xs.foldl (fun a x => go cur x a) st
    | .tag (n, _) x => go (match constOf n with | some c => c | none => cur) x st
  let (acc, pend) := go none tt (#[], "")
  return (ppStr, flushPending acc pend)

/-- Strip leading `let`, `have` (`letFun`), and single-branch tuple-destructuring `match` bindings
    using `withLetDecl` / `lambdaBoundedTelescope` so downstream pretty-printing preserves concise
    local binder names instead of verbatim-inlining `have` bodies. Also tracks each bound fvar's
    defining expression (or match scrutinee) for counterexample `eq_rows` extraction. -/
partial def withStripHaves {α : Type} (e : Expr)
    (acc : Array Json := #[])
    (scrutMap : Std.HashMap FVarId Expr := {})
    (k : Array Json → Std.HashMap FVarId Expr → Expr → MetaM α) : MetaM α := do
  match e with
  | .letE n ty v b nonDep =>
    let cleanName := n.eraseMacroScopes
    if cleanName == `__src then
      k acc scrutMap e
    else
      let valStr ← ppShort v
      let acc' := acc.push (Json.mkObj [("name", Json.str cleanName.toString), ("value", Json.str valStr)])
      withLetDecl cleanName ty v (nondep := nonDep) fun fvar =>
        withStripHaves (b.instantiate1 fvar) acc' (scrutMap.insert fvar.fvarId! v) k
  | _ =>
    if e.isAppOfArity ``letFun 4 then
      let ty := e.getArg! 0
      let v := e.getArg! 2
      match e.getArg! 3 with
      | .lam n _ b _ =>
        let cleanName := n.eraseMacroScopes
        if cleanName == `__src then
          k acc scrutMap e
        else
          let valStr ← ppShort v
          let acc' := acc.push (Json.mkObj [("name", Json.str cleanName.toString), ("value", Json.str valStr)])
          withLetDecl cleanName ty v (nondep := true) fun fvar =>
            withStripHaves (b.instantiate1 fvar) acc' (scrutMap.insert fvar.fvarId! v) k
      | _ => k acc scrutMap e
    else
      match ← Meta.matchMatcherApp? e (alsoCasesOn := true) with
      | some mapp =>
        if mapp.discrs.size == 1 && mapp.alts.size == 1 && mapp.remaining.isEmpty then
          let numVars := mapp.altNumParams[0]!
          if numVars ≥ 1 then
            let discr := mapp.discrs[0]!
            let alt := mapp.alts[0]!
            let valStr ← ppShort discr
            lambdaBoundedTelescope alt numVars fun pvars altBody => do
              if pvars.size != numVars then
                k acc scrutMap e
              else
                let mut names : Array String := #[]
                let mut scrutMap' := scrutMap
                for v in pvars do
                  let un := (← v.fvarId!.getUserName).eraseMacroScopes
                  names := names.push (if un.hasMacroScopes then "_" else un.toString)
                  scrutMap' := scrutMap'.insert v.fvarId! discr
                let lhsName :=
                  if names.size == 1 then names[0]!
                  else "(" ++ String.intercalate ", " names.toList ++ ")"
                let acc' := acc.push (Json.mkObj [("name", Json.str lhsName), ("value", Json.str valStr)])
                withStripHaves altBody acc' scrutMap' k
          else
            k acc scrutMap e
        else
          k acc scrutMap e
      | none =>
        k acc scrutMap e

partial def conjuncts (e : Expr) : List Expr :=
  if e.isAppOfArity ``And 2 then conjuncts (e.getArg! 0) ++ conjuncts (e.getArg! 1) else [e]

def headConst? (e : Expr) : Option String :=
  match e.getAppFn with
  | .const nm _ => some nm.toString
  | _ => none

def binderInfoStr : BinderInfo → String
  | .default => "explicit"
  | .implicit => "implicit"
  | .strictImplicit => "strict_implicit"
  | .instImplicit => "instance"

/-- Binder names of the type of constant `f` (first `n`), emitting `"_"` for hygienic binders. -/
def binderNames (f : Name) (n : Nat) : MetaM (Array String) := do
  let some ci := (← getEnv).find? f | return #[]
  forallTelescope ci.type fun xs _ => do
    let mut out := #[]
    for x in xs.toList.take n do
      let un ← x.fvarId!.getUserName
      out := out.push (if un.hasMacroScopes then "_" else un.toString)
    return out

structure StatementInfo where
  params : Array Json := #[]
  conclusion : String := ""
  conclusionTokens : Option (Array Json) := none
  shape : Option String := none
  shapeKind : Option String := none
  iffHeads : Json := Json.null
  haveBindings : Array Json := #[]
  eqRows : Array Json := #[]
  traceSteps : Array Json := #[]
  traceRuns : Array Json := #[]

partial def listElems? (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  if e.isAppOfArity ``List.nil 1 then some acc
  else if e.isAppOfArity ``List.cons 3 then
    listElems? (e.getArg! 2) (acc.push (e.getArg! 1))
  else none

/-- Unfold only the `List` spine via `whnf` up to `limit` elements (keeping elements unreduced). -/
partial def listElemsWhnf? (e : Expr) (limit : Nat := 64) (acc : Array Expr := #[]) :
    MetaM (Option (Array Expr)) := do
  if acc.size > limit then return none
  let v ← whnf e
  if v.isAppOfArity ``List.nil 1 then return some acc
  else if v.isAppOfArity ``List.cons 3 then
    listElemsWhnf? (v.getArg! 2) limit (acc.push (v.getArg! 1))
  else return none

inductive TraceRunner where
  | splitCoupled
  | packedCoupled
  | lifecycle
  | pci
  | mmio
  | pciBridged
  | mmioBridged
  | consolePci
  | consoleMmio
  | entropyPci
  | entropyMmio
  deriving BEq

def TraceRunner.matchExpr? (e : Expr) : Option TraceRunner :=
  if e.hasLooseBVars || e.hasFVar then none
  else
    let fn := e.getAppFn
    let n := e.getAppNumArgs
    if fn.isConstOf `LeanVirtio.runSplitCoupledTrace && n == 4 then some .splitCoupled
    else if fn.isConstOf `LeanVirtio.runPackedCoupledTrace && n == 4 then some .packedCoupled
    else if fn.isConstOf `LeanVirtio.Transport.runLifecycleTrace && n == 3 then some .lifecycle
    else if fn.isConstOf `LeanVirtio.Transport.runPciTrace && n == 3 then some .pci
    else if fn.isConstOf `LeanVirtio.Transport.runMmioTrace && n == 3 then some .mmio
    else if fn.isConstOf `LeanVirtio.Transport.runPciBridgedTrace && n == 4 then some .pciBridged
    else if fn.isConstOf `LeanVirtio.Transport.runMmioBridgedTrace && n == 4 then some .mmioBridged
    else if fn.isConstOf `LeanVirtio.Device.runConsolePciTrace && n == 5 then some .consolePci
    else if fn.isConstOf `LeanVirtio.Device.runConsoleMmioTrace && n == 5 then some .consoleMmio
    else if fn.isConstOf `LeanVirtio.Device.runEntropyPciTrace && n == 5 then some .entropyPci
    else if fn.isConstOf `LeanVirtio.Device.runEntropyMmioTrace && n == 5 then some .entropyMmio
    else none

def TraceRunner.actsArgIdx : TraceRunner → Nat
  | .consolePci | .consoleMmio | .entropyPci | .entropyMmio => 4
  | .splitCoupled | .packedCoupled | .pciBridged | .mmioBridged => 3
  | .lifecycle | .pci | .mmio => 2

def TraceRunner.isTransport : TraceRunner → Bool
  | .splitCoupled | .packedCoupled => false
  | .lifecycle | .pci | .mmio | .pciBridged | .mmioBridged | .consolePci | .consoleMmio | .entropyPci | .entropyMmio => true

def TraceRunner.constName : TraceRunner → String
  | .splitCoupled => "LeanVirtio.runSplitCoupledTrace"
  | .packedCoupled => "LeanVirtio.runPackedCoupledTrace"
  | .lifecycle => "LeanVirtio.Transport.runLifecycleTrace"
  | .pci => "LeanVirtio.Transport.runPciTrace"
  | .mmio => "LeanVirtio.Transport.runMmioTrace"
  | .pciBridged => "LeanVirtio.Transport.runPciBridgedTrace"
  | .mmioBridged => "LeanVirtio.Transport.runMmioBridgedTrace"
  | .consolePci => "LeanVirtio.Device.runConsolePciTrace"
  | .consoleMmio => "LeanVirtio.Device.runConsoleMmioTrace"
  | .entropyPci => "LeanVirtio.Device.runEntropyPciTrace"
  | .entropyMmio => "LeanVirtio.Device.runEntropyMmioTrace"

/-- Collect every distinct closed `run*Trace` invocation inside `e` in deterministic source order,
    memoizing visited DAG nodes (`ExactExpr`) to stay linear through chained `let` / `letFun`
    bindings while deduplicating repeated references to the same trace run. -/
partial def findAllTraceRuns (e : Expr) : Array (TraceRunner × Expr) :=
  let rec go (e : Expr) :
      StateM (Std.HashSet ExactExpr × Std.HashSet ExactExpr × Array (TraceRunner × Expr)) Unit := do
    let key : ExactExpr := ⟨e⟩
    let (vis, _, _) ← get
    if vis.contains key then
      return
    modify fun (v, f, out) => (v.insert key, f, out)
    match TraceRunner.matchExpr? e with
    | some r =>
      -- Recurse into arguments first so prerequisite inner trace runs appear before continuations.
      for arg in e.getAppArgs do
        go arg
      modify fun (v, f, out) =>
        if f.contains key then (v, f, out)
        else (v, f.insert key, out.push (r, e))
    | none =>
      match e with
      | .letE _ _ v b _ =>
        go v
        go (b.instantiate1 v)
      | _ =>
        if e.isAppOfArity ``letFun 4 then
          let v := e.getArg! 2
          go v
          match e.getArg! 3 with
          | .lam _ _ b _ => go (b.instantiate1 v)
          | other => go other
        else
          match e with
          | .app f a =>
            go f
            go a
          | .proj _ _ b => go b
          | .mdata _ b => go b
          | .lam _ _ b _ => go b
          | .forallE _ d b _ =>
            go d
            go b
          | _ => pure ()
  ((go e).run ({}, {}, #[])).2.2.2

partial def findTraceRun? (e : Expr) : Option (TraceRunner × Expr) :=
  (findAllTraceRuns e)[0]?

partial def findCoupledRun? (e : Expr) : Option Expr :=
  (findTraceRun? e).map Prod.snd

/-- Re-fold reduced `UInt*` and `BitVec` terms into readable numerals. -/
partial def reboxUIntLiterals (e : Expr) : MetaM Expr := do
  let fn := e.getAppFn
  let isUInt := (fn.isConstOf ``UInt8.ofBitVec || fn.isConstOf ``UInt16.ofBitVec ||
      fn.isConstOf ``UInt32.ofBitVec || fn.isConstOf ``UInt64.ofBitVec) && e.getAppNumArgs == 1
  let bv := if isUInt then e.getArg! 0 else e
  if bv.isAppOfArity ``BitVec.ofFin 2 then
    let fin := bv.getArg! 1
    if fin.isAppOfArity ``Fin.mk 3 then
      if let .lit (.natVal n) := fin.getArg! 1 then
        return ← Meta.mkNumeral (← Meta.inferType e) n
  match e with
  | .app f a => return mkApp (← reboxUIntLiterals f) (← reboxUIntLiterals a)
  | _ => return e

def withTransportOpen {α : Type} (k : MetaM α) : MetaM α :=
  withTheReader Core.Context
    (fun ctx => { ctx with
      openDecls := OpenDecl.simple `LeanVirtio.Transport [] :: ctx.openDecls
      maxRecDepth := max ctx.maxRecDepth 8192 })
    k

def projStructField? (st : Expr) (structName fieldName : Name) : MetaM (Option Expr) := do
  let env ← getEnv
  let fields := getStructureFields env structName
  match fields.findIdx? (· == fieldName) with
  | some idx => return some (mkProj structName idx st)
  | none => return none

def reduceNat? (e : Expr) : MetaM (Option Nat) := do
  let ty ← whnf (← Meta.inferType e)
  let e := if ty.isAppOfArity ``BitVec 1 then
    mkApp2 (mkConst ``BitVec.toNat) ty.appArg! e
  else e
  let v ← whnf e
  match v with
  | .lit (.natVal n) => return some n
  | _ =>
    let v' ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    match v' with
    | .lit (.natVal n) => return some n
    | _ => return none

def reduceBool? (e : Expr) : MetaM (Option Bool) := do
  let v ← whnf e
  if v.isConstOf ``Bool.true then return some true
  else if v.isConstOf ``Bool.false then return some false
  else return none

def reduceNatList? (e : Expr) (limit : Nat := 16) : MetaM (Option (Array Nat)) := do
  let some elems ← listElemsWhnf? e limit | return none
  let mut out : Array Nat := #[]
  for el in elems do
    let some n ← reduceNat? el | return none
    out := out.push n
  return some out

def formatHex (n : Nat) : String :=
  "0x" ++ String.ofList (Nat.toDigits 16 n)

def formatHexByte (n : Nat) : String :=
  let s := String.ofList (Nat.toDigits 16 n)
  if s.length == 1 then "0x0" ++ s else "0x" ++ s

/-- Format a VirtIO device status bitmask (`§2.1`) from a kernel-reduced `Nat` using the exact
    VirtIO status bit constants (`ACK=1`, `DRIVER=2`, `DRIVER_OK=4`, `FEATURES_OK=8`,
    `SUSPEND=16`, `NEEDS_RESET=64`, `FAILED=128`) in lifecycle order. -/
def formatStatusMask (n : Nat) : String := Id.run do
  if n == 0 then
    return "0x00 (RESET)"
  else
    let bits : List (Nat × String) := [
      (1, "ACK"),
      (2, "DRIVER"),
      (8, "FEATURES_OK"),
      (4, "DRIVER_OK"),
      (16, "SUSPEND"),
      (64, "NEEDS_RESET"),
      (128, "FAILED")
    ]
    let mut names : Array String := #[]
    let mut knownSum : Nat := 0
    for (mask, label) in bits do
      if (n &&& mask) != 0 then
        names := names.push label
        knownSum := knownSum + mask
    let rem := n - knownSum
    if rem != 0 then
      names := names.push s!"UNKNOWN:{formatHex rem}"
    return s!"{formatHexByte n} ({String.intercalate "|" names.toList})"

def formatNatList (ns : Array Nat) : String :=
  "[" ++ String.intercalate ", " (ns.toList.map toString) ++ "]"

def formatRecord (fields : Array String) : String :=
  if fields.isEmpty then "{}"
  else "{ " ++ String.intercalate ", " fields.toList ++ " }"

def formatRecordKV (fields : Array (String × String)) : String :=
  formatRecord (fields.map fun (k, v) => s!"{k} := {v}")

def stateFieldsToJson (fields : Array (String × String)) : Json :=
  Json.arr (fields.map fun (k, v) => Json.mkObj [("k", Json.str k), ("v", Json.str v)])

def summarizeQueueSlots (qsExpr : Expr) : MetaM (Array Nat × Array Nat) := do
  let some slots ← listElemsWhnf? qsExpr 32 | return (#[], #[])
  let mut enabled : Array Nat := #[]
  let mut resetting : Array Nat := #[]
  for i in [0:slots.size] do
    let q := slots[i]!
    if let some enE ← projStructField? q `LeanVirtio.Transport.QueueSlotConfig `enabled then
      if (← reduceBool? enE) == some true then
        enabled := enabled.push i
    if let some rstE ← projStructField? q `LeanVirtio.Transport.QueueSlotConfig `resetting then
      if (← reduceBool? rstE) == some true then
        resetting := resetting.push i
  return (enabled, resetting)

def summarizeActiveQueueIds (aqsExpr : Expr) : MetaM (Array Nat) := do
  let some pairs ← listElemsWhnf? aqsExpr 32 | return #[]
  let mut ids : Array Nat := #[]
  for p in pairs do
    if let some n ← reduceNat? (mkProj ``Prod 0 p) then
      ids := ids.push n
  return ids.qsort (· < ·)

def summarizeLifecycleStateFields (st : Expr) : MetaM (Array (String × String)) := do
  let mut fields : Array (String × String) := #[]
  if let some e ← projStructField? st `LeanVirtio.Transport.LifecycleState `status then
    if let some n ← reduceNat? e then
      fields := fields.push ("status", formatStatusMask n)
  if let some e ← projStructField? st `LeanVirtio.Transport.LifecycleState `driverFeatures then
    if let some n ← reduceNat? e then
      if n != 0 then
        fields := fields.push ("driverFeatures", formatHex n)
  if let some e ← projStructField? st `LeanVirtio.Transport.LifecycleState `featuresLocked then
    if (← reduceBool? e) == some true then
      fields := fields.push ("featuresLocked", "true")
  if let some e ← projStructField? st `LeanVirtio.Transport.LifecycleState `configChangePending then
    if (← reduceBool? e) == some true then
      fields := fields.push ("configChangePending", "true")
  return fields

def summarizeLifecycleState (st : Expr) : MetaM String := do
  return formatRecordKV (← summarizeLifecycleStateFields st)

def summarizePciStateFields (st : Expr) (extraFields : Array (String × String) := #[]) :
    MetaM (Array (String × String)) := do
  let mut fields : Array (String × String) := #[]
  if let some e ← projStructField? st `LeanVirtio.Transport.PciState `status then
    if let some n ← reduceNat? e then
      fields := fields.push ("status", formatStatusMask n)
  if let some e ← projStructField? st `LeanVirtio.Transport.PciState `featuresLocked then
    if (← reduceBool? e) == some true then
      fields := fields.push ("featuresLocked", "true")
  if let some e ← projStructField? st `LeanVirtio.Transport.PciState `activated then
    if (← reduceBool? e) == some true then
      fields := fields.push ("activated", "true")
  if let some e ← projStructField? st `LeanVirtio.Transport.PciState `driverFeatures then
    if let some n ← reduceNat? e then
      if n != 0 then
        fields := fields.push ("driverFeatures", formatHex n)
  if let some e ← projStructField? st `LeanVirtio.Transport.PciState `queueSelect then
    if let some n ← reduceNat? e then
      if n != 0 then
        fields := fields.push ("queueSelect", toString n)
  if let some e ← projStructField? st `LeanVirtio.Transport.PciState `configMsixVector then
    if let some n ← reduceNat? e then
      if n != 0xFFFF then
        fields := fields.push ("configMsixVector", toString n)
  if let some e ← projStructField? st `LeanVirtio.Transport.PciState `isrStatus then
    if let some n ← reduceNat? e then
      if n != 0 then
        fields := fields.push ("isrStatus", toString n)
  if let some e ← projStructField? st `LeanVirtio.Transport.PciState `msixDelivered then
    if let some ns ← reduceNatList? e then
      if !ns.isEmpty then
        fields := fields.push ("msixDelivered", formatNatList ns)
  if let some csE ← projStructField? st `LeanVirtio.Transport.PciState `configSpace then
    if let some gE ← projStructField? csE `LeanVirtio.Transport.ConfigSpaceState `configGeneration then
      if let some g ← reduceNat? gE then
        if g != 0 then
          fields := fields.push ("configGen", toString g)
  if let some qsE ← projStructField? st `LeanVirtio.Transport.PciState `queues then
    let (en, rst) ← summarizeQueueSlots qsE
    if !en.isEmpty then
      fields := fields.push ("enabledQueues", formatNatList en)
    if !rst.isEmpty then
      fields := fields.push ("resettingQueues", formatNatList rst)
  for ef in extraFields do
    fields := fields.push ef
  return fields

def summarizeMmioStateFields (st : Expr) (extraFields : Array (String × String) := #[]) :
    MetaM (Array (String × String)) := do
  let mut fields : Array (String × String) := #[]
  if let some e ← projStructField? st `LeanVirtio.Transport.MmioState `status then
    if let some n ← reduceNat? e then
      fields := fields.push ("status", formatStatusMask n)
  if let some e ← projStructField? st `LeanVirtio.Transport.MmioState `featuresLocked then
    if (← reduceBool? e) == some true then
      fields := fields.push ("featuresLocked", "true")
  if let some e ← projStructField? st `LeanVirtio.Transport.MmioState `activated then
    if (← reduceBool? e) == some true then
      fields := fields.push ("activated", "true")
  if let some e ← projStructField? st `LeanVirtio.Transport.MmioState `driverFeatures then
    if let some n ← reduceNat? e then
      if n != 0 then
        fields := fields.push ("driverFeatures", formatHex n)
  if let some e ← projStructField? st `LeanVirtio.Transport.MmioState `queueSelect then
    if let some n ← reduceNat? e then
      if n != 0 then
        fields := fields.push ("queueSelect", toString n)
  if let some e ← projStructField? st `LeanVirtio.Transport.MmioState `interruptStatus then
    if let some n ← reduceNat? e then
      if n != 0 then
        fields := fields.push ("interruptStatus", toString n)
  if let some e ← projStructField? st `LeanVirtio.Transport.MmioState `shmSel then
    if let some n ← reduceNat? e then
      if n != 0 then
        fields := fields.push ("shmSel", toString n)
  if let some csE ← projStructField? st `LeanVirtio.Transport.MmioState `configSpace then
    if let some gE ← projStructField? csE `LeanVirtio.Transport.ConfigSpaceState `configGeneration then
      if let some g ← reduceNat? gE then
        if g != 0 then
          fields := fields.push ("configGen", toString g)
  if let some qsE ← projStructField? st `LeanVirtio.Transport.MmioState `queues then
    let (en, rst) ← summarizeQueueSlots qsE
    if !en.isEmpty then
      fields := fields.push ("enabledQueues", formatNatList en)
    if !rst.isEmpty then
      fields := fields.push ("resettingQueues", formatNatList rst)
  for ef in extraFields do
    fields := fields.push ef
  return fields

def ppReduced (e : Expr) : MetaM String := do
  let r ← Meta.reduce e (explicitOnly := false) (skipTypes := true) (skipProofs := true)
  ppShort (← reboxUIntLiterals r)

/-- Format a Transport outcome as `(fullOutcomeStr, outcomeHead, stateFields)`.
    Whenever `stateFields` is non-empty, `fullOutcomeStr` is `s!"{outcomeHead} {formatRecordKV stateFields}"`. -/
def formatLifecycleOutcome (out : Expr) : MetaM (String × String × Array (String × String)) := do
  let v ← whnf out
  let fn := v.getAppFn
  let args := v.getAppArgs
  if fn.isConstOf `LeanVirtio.Transport.LifecycleOutcome.ok && args.size == 1 then
    let fs ← summarizeLifecycleStateFields args[0]!
    let head := "LifecycleOutcome.ok"
    return (s!"{head} {formatRecordKV fs}", head, fs)
  else if fn.isConstOf `LeanVirtio.Transport.LifecycleOutcome.featuresRejected && args.size == 1 then
    let fs ← summarizeLifecycleStateFields args[0]!
    let head := "LifecycleOutcome.featuresRejected"
    return (s!"{head} {formatRecordKV fs}", head, fs)
  else if fn.isConstOf `LeanVirtio.Transport.LifecycleOutcome.rejected && args.size == 2 then
    return (s!"LifecycleOutcome.rejected ({← ppReduced args[0]!})", "", #[])
  else
    return (← ppReduced v, "", #[])

def formatPciStepOutcome (out : Expr) (overrideSt? : Option Expr := none)
    (extraFields : Array (String × String) := #[]) :
    MetaM (String × String × Array (String × String)) := do
  let v ← whnf out
  let fn := v.getAppFn
  let args := v.getAppArgs
  if fn.isConstOf `LeanVirtio.Transport.PciStepOutcome.ok && args.size == 1 then
    let st := overrideSt?.getD args[0]!
    let fs ← summarizePciStateFields st extraFields
    let head := "PciStepOutcome.ok"
    return (s!"{head} {formatRecordKV fs}", head, fs)
  else if fn.isConstOf `LeanVirtio.Transport.PciStepOutcome.readOk && args.size == 2 then
    let valStr ← match ← reduceNat? args[0]! with | some n => pure (toString n) | none => ppReduced args[0]!
    let st := overrideSt?.getD args[1]!
    let fs ← summarizePciStateFields st extraFields
    let head := s!"PciStepOutcome.readOk {valStr}"
    return (s!"{head} {formatRecordKV fs}", head, fs)
  else if fn.isConstOf `LeanVirtio.Transport.PciStepOutcome.featuresRejected && args.size == 1 then
    let st := overrideSt?.getD args[0]!
    let fs ← summarizePciStateFields st extraFields
    let head := "PciStepOutcome.featuresRejected"
    return (s!"{head} {formatRecordKV fs}", head, fs)
  else if fn.isConstOf `LeanVirtio.Transport.PciStepOutcome.rejected && args.size == 2 then
    return (s!"PciStepOutcome.rejected ({← ppReduced args[0]!})", "", #[])
  else
    return (← ppReduced v, "", #[])

def formatMmioStepOutcome (out : Expr) (overrideSt? : Option Expr := none)
    (extraFields : Array (String × String) := #[]) :
    MetaM (String × String × Array (String × String)) := do
  let v ← whnf out
  let fn := v.getAppFn
  let args := v.getAppArgs
  if fn.isConstOf `LeanVirtio.Transport.MmioStepOutcome.ok && args.size == 1 then
    let st := overrideSt?.getD args[0]!
    let fs ← summarizeMmioStateFields st extraFields
    let head := "MmioStepOutcome.ok"
    return (s!"{head} {formatRecordKV fs}", head, fs)
  else if fn.isConstOf `LeanVirtio.Transport.MmioStepOutcome.readOk && args.size == 2 then
    let valStr ← match ← reduceNat? args[0]! with | some n => pure (toString n) | none => ppReduced args[0]!
    let st := overrideSt?.getD args[1]!
    let fs ← summarizeMmioStateFields st extraFields
    let head := s!"MmioStepOutcome.readOk {valStr}"
    return (s!"{head} {formatRecordKV fs}", head, fs)
  else if fn.isConstOf `LeanVirtio.Transport.MmioStepOutcome.featuresRejected && args.size == 1 then
    let st := overrideSt?.getD args[0]!
    let fs ← summarizeMmioStateFields st extraFields
    let head := "MmioStepOutcome.featuresRejected"
    return (s!"{head} {formatRecordKV fs}", head, fs)
  else if fn.isConstOf `LeanVirtio.Transport.MmioStepOutcome.rejected && args.size == 2 then
    return (s!"MmioStepOutcome.rejected ({← ppReduced args[0]!})", "", #[])
  else
    return (← ppReduced v, "", #[])

def extractKickField? (kickOpt : Expr) : MetaM (Option (String × String)) := do
  let v ← whnf kickOpt
  if v.isAppOfArity ``Option.some 2 then
    return some ("kick", ← ppReduced (v.getArg! 1))
  else
    return none

def formatPciBridgedOutcome (out : Expr) : MetaM (String × String × Array (String × String)) := do
  let v ← whnf out
  let fn := v.getAppFn
  let args := v.getAppArgs
  if fn.isConstOf `LeanVirtio.Transport.PciBridgedOutcome.transportStep && args.size == 3 then
    let bs := args[2]!
    let tSt? ← projStructField? bs `LeanVirtio.Transport.PciBridgedState `transport
    let mut extra : Array (String × String) := #[]
    if let some aqsE ← projStructField? bs `LeanVirtio.Transport.PciBridgedState `activeQueues then
      let ids ← summarizeActiveQueueIds aqsE
      if !ids.isEmpty then
        extra := extra.push ("activeQueues", formatNatList ids)
    if let some kickKV ← extractKickField? args[1]! then
      extra := extra.push kickKV
    formatPciStepOutcome args[0]! tSt? extra
  else if fn.isConstOf `LeanVirtio.Transport.PciBridgedOutcome.queueStep && args.size == 2 then
    let qStr ← ppReduced args[0]!
    let bs := args[1]!
    let mut irqFields : Array (String × String) := #[]
    if let some tSt ← projStructField? bs `LeanVirtio.Transport.PciBridgedState `transport then
      if let some e ← projStructField? tSt `LeanVirtio.Transport.PciState `status then
        if let some n ← reduceNat? e then
          if (n &&& 64) != 0 then irqFields := irqFields.push ("status", formatStatusMask n)
      if let some e ← projStructField? tSt `LeanVirtio.Transport.PciState `isrStatus then
        if let some n ← reduceNat? e then
          if n != 0 then irqFields := irqFields.push ("isrStatus", toString n)
      if let some e ← projStructField? tSt `LeanVirtio.Transport.PciState `msixDelivered then
        if let some ns ← reduceNatList? e then
          if !ns.isEmpty then irqFields := irqFields.push ("msixDelivered", formatNatList ns)
    if irqFields.isEmpty then
      return (qStr, "", #[])
    else
      return (s!"{qStr} {formatRecordKV irqFields}", qStr, irqFields)
  else
    return (← ppReduced v, "", #[])

def formatMmioBridgedOutcome (out : Expr) : MetaM (String × String × Array (String × String)) := do
  let v ← whnf out
  let fn := v.getAppFn
  let args := v.getAppArgs
  if fn.isConstOf `LeanVirtio.Transport.MmioBridgedOutcome.transportStep && args.size == 3 then
    let bs := args[2]!
    let tSt? ← projStructField? bs `LeanVirtio.Transport.MmioBridgedState `transport
    let mut extra : Array (String × String) := #[]
    if let some aqsE ← projStructField? bs `LeanVirtio.Transport.MmioBridgedState `activeQueues then
      let ids ← summarizeActiveQueueIds aqsE
      if !ids.isEmpty then
        extra := extra.push ("activeQueues", formatNatList ids)
    if let some kickKV ← extractKickField? args[1]! then
      extra := extra.push kickKV
    formatMmioStepOutcome args[0]! tSt? extra
  else if fn.isConstOf `LeanVirtio.Transport.MmioBridgedOutcome.queueStep && args.size == 2 then
    let qStr ← ppReduced args[0]!
    let bs := args[1]!
    let mut irqFields : Array (String × String) := #[]
    if let some tSt ← projStructField? bs `LeanVirtio.Transport.MmioBridgedState `transport then
      if let some e ← projStructField? tSt `LeanVirtio.Transport.MmioState `status then
        if let some n ← reduceNat? e then
          if (n &&& 64) != 0 then irqFields := irqFields.push ("status", formatStatusMask n)
      if let some e ← projStructField? tSt `LeanVirtio.Transport.MmioState `interruptStatus then
        if let some n ← reduceNat? e then
          if n != 0 then irqFields := irqFields.push ("interruptStatus", toString n)
    if irqFields.isEmpty then
      return (qStr, "", #[])
    else
      return (s!"{qStr} {formatRecordKV irqFields}", qStr, irqFields)
  else
    return (← ppReduced v, "", #[])

/-- Extract structured `(k, v)` fields directly from a kernel-reduced Virtqueue Coupled outcome
    constructor (e.g., `SplitCoupledOutcome.*` / `PackedCoupledOutcome.*`). -/
def extractCoupledOutcomeFields (out : Expr) : MetaM (String × Array (String × String)) := do
  let env ← getEnv
  let v := out.consumeMData
  let .const ctorName _ := v.getAppFn | return ("", #[])
  let some (.ctorInfo cval) := env.find? ctorName | return ("", #[])
  let args := v.getAppArgs
  if args.size != cval.numParams + cval.numFields || cval.numFields == 0 then
    return ("", #[])
  let fieldArgs := args.extract cval.numParams args.size
  -- Unwrap single-arg `devStep (innerCtor ...)` into inner constructor/struct fields when structured.
  if (ctorName == `LeanVirtio.SplitCoupledOutcome.devStep ||
      ctorName == `LeanVirtio.PackedCoupledOutcome.devStep) && fieldArgs.size == 1 then
    let inner := fieldArgs[0]!.consumeMData
    if let .const innerCtor _ := inner.getAppFn then
      if let some (.ctorInfo icval) := env.find? innerCtor then
        let iArgs := inner.getAppArgs
        if iArgs.size == icval.numParams + icval.numFields && icval.numFields > 0 then
          let iFieldArgs := iArgs.extract icval.numParams iArgs.size
          let outerShort := (ctorName.replacePrefix `LeanVirtio .anonymous).toString
          let innerShort := (innerCtor.replacePrefix `LeanVirtio .anonymous).toString
          -- If the single inner field is itself a structure constructor (e.g., `popped { bufferId := ... }`),
          -- emit its exact structure fields.
          if iFieldArgs.size == 1 then
            let sExpr := iFieldArgs[0]!.consumeMData
            if let .const sCtor _ := sExpr.getAppFn then
              if let some (.ctorInfo scval) := env.find? sCtor then
                if isStructure env scval.induct then
                  let sArgs := sExpr.getAppArgs
                  let fnames := getStructureFields env scval.induct
                  if sArgs.size == scval.numParams + scval.numFields && fnames.size == scval.numFields then
                    let mut fs : Array (String × String) := #[]
                    for i in [0:fnames.size] do
                      fs := fs.push (fnames[i]!.toString, ← ppShort sArgs[scval.numParams + i]!)
                    return (s!"{outerShort} ({innerShort})", fs)
          let pnames ← binderNames innerCtor (icval.numParams + icval.numFields)
          let mut fs : Array (String × String) := #[]
          for i in [0:iFieldArgs.size] do
            let pname := pnames.getD (icval.numParams + i) s!"arg{i}"
            let k := if pname == "_" then s!"arg{i}" else pname
            fs := fs.push (k, ← ppShort iFieldArgs[i]!)
          return (s!"{outerShort} ({innerShort})", fs)
  let pnames ← binderNames ctorName (cval.numParams + cval.numFields)
  let shortHead := (ctorName.replacePrefix `LeanVirtio .anonymous).toString
  let mut fs : Array (String × String) := #[]
  for i in [0:fieldArgs.size] do
    let pname := pnames.getD (cval.numParams + i) s!"arg{i}"
    let k := if pname == "_" then s!"arg{i}" else pname
    fs := fs.push (k, ← ppShort fieldArgs[i]!)
  return (shortHead, fs)

partial def classifyActionSide (runner : TraceRunner) (act : Expr) : String :=
  let act := act.consumeMData
  match act.getAppFn with
  | .const nm _ =>
    match nm with
    -- Split & Packed coupled virtqueue actions (preserved verbatim)
    | `LeanVirtio.SplitCoupledAction.drvPublishDirect
    | `LeanVirtio.SplitCoupledAction.drvPublishIndirect
    | `LeanVirtio.SplitCoupledAction.drvCheckAndKick
    | `LeanVirtio.SplitCoupledAction.drvConsumeUsed
    | `LeanVirtio.SplitCoupledAction.drvSetUsedNotifyHints
    | `LeanVirtio.PackedCoupledAction.drvPublishDirect
    | `LeanVirtio.PackedCoupledAction.drvPublishIndirect
    | `LeanVirtio.PackedCoupledAction.drvCheckAndKick
    | `LeanVirtio.PackedCoupledAction.drvConsumeUsed
    | `LeanVirtio.PackedCoupledAction.drvSetEventSuppression => "driver"
    | `LeanVirtio.SplitCoupledAction.devPopAvail
    | `LeanVirtio.SplitCoupledAction.devCompleteHead
    | `LeanVirtio.SplitCoupledAction.devCompleteById
    | `LeanVirtio.SplitCoupledAction.devCheckUsedNotify
    | `LeanVirtio.SplitCoupledAction.devUpdateAvailEvent
    | `LeanVirtio.PackedCoupledAction.devPopAvail
    | `LeanVirtio.PackedCoupledAction.devCompleteHead
    | `LeanVirtio.PackedCoupledAction.devCompleteById
    | `LeanVirtio.PackedCoupledAction.devCheckUsedNotify
    | `LeanVirtio.PackedCoupledAction.devUpdateDeviceEvent => "device"
    -- Transport Lifecycle actions
    | `LeanVirtio.Transport.LifecycleAction.writeDriverFeatureWord => "driver"
    | `LeanVirtio.Transport.LifecycleAction.writeStatus => "lifecycle"
    | `LeanVirtio.Transport.LifecycleAction.deviceSignalNeedsReset => "device"
    | `LeanVirtio.Transport.LifecycleAction.ackConfigChange => "config"
    -- Transport PCI actions
    | `LeanVirtio.Transport.PciAction.readCommon
    | `LeanVirtio.Transport.PciAction.writeCommon
    | `LeanVirtio.Transport.PciAction.readIsr
    | `LeanVirtio.Transport.PciAction.notifyQueue => "pci"
    | `LeanVirtio.Transport.PciAction.readDeviceConfig
    | `LeanVirtio.Transport.PciAction.writeDeviceConfig => "config"
    | `LeanVirtio.Transport.PciAction.deviceSignalUsed
    | `LeanVirtio.Transport.PciAction.deviceUpdateConfig
    | `LeanVirtio.Transport.PciAction.deviceSignalNeedsReset
    | `LeanVirtio.Transport.PciAction.completeQueueReset => "device"
    -- Transport MMIO actions
    | `LeanVirtio.Transport.MmioAction.readReg
    | `LeanVirtio.Transport.MmioAction.writeReg => "mmio"
    | `LeanVirtio.Transport.MmioAction.deviceSignalUsed
    | `LeanVirtio.Transport.MmioAction.deviceUpdateConfig
    | `LeanVirtio.Transport.MmioAction.deviceSignalNeedsReset
    | `LeanVirtio.Transport.MmioAction.completeQueueReset => "device"
    -- Bridged PCI & MMIO actions
    | `LeanVirtio.Transport.PciBridgedAction.transport =>
      if act.getAppNumArgs ≥ 1 then classifyActionSide .pci (act.getArg! 0) else "pci"
    | `LeanVirtio.Transport.MmioBridgedAction.transport =>
      if act.getAppNumArgs ≥ 1 then classifyActionSide .mmio (act.getArg! 0) else "mmio"
    | `LeanVirtio.Transport.PciBridgedAction.queueOp
    | `LeanVirtio.Transport.MmioBridgedAction.queueOp => "bridge"
    | `LeanVirtio.Device.PciDeviceAction.transport =>
      if act.getAppNumArgs ≥ 1 then classifyActionSide .pci (act.getArg! 0) else "pci"
    | `LeanVirtio.Device.MmioDeviceAction.transport =>
      if act.getAppNumArgs ≥ 1 then classifyActionSide .mmio (act.getArg! 0) else "mmio"
    | `LeanVirtio.Device.PciDeviceAction.queue
    | `LeanVirtio.Device.MmioDeviceAction.queue => "device"
    | _ =>
      match runner with
      | .splitCoupled | .packedCoupled => "coupled"
      | .lifecycle => "lifecycle"
      | .pci => "pci"
      | .mmio => "mmio"
      | .pciBridged | .mmioBridged => "bridge"
      | .consolePci | .consoleMmio | .entropyPci | .entropyMmio => "device"
  | _ =>
    match runner with
    | .splitCoupled | .packedCoupled => "coupled"
    | .lifecycle => "lifecycle"
    | .pci => "pci"
    | .mmio => "mmio"
    | .pciBridged | .mmioBridged => "bridge"
    | .consolePci | .consoleMmio | .entropyPci | .entropyMmio => "device"

/-- Build a step JSON object with uniform `state_fields` (and `outcome_head` when non-empty). -/
def mkTraceStepJson (stepIdx : Nat) (side actStr outStr outHead : String)
    (stateFields : Array (String × String)) : Json :=
  let base : List (String × Json) := [
    ("step", toJson stepIdx),
    ("side", Json.str side),
    ("action", Json.str actStr),
    ("outcome", Json.str outStr),
    ("state_fields", stateFieldsToJson stateFields)
  ]
  let fields :=
    if !outHead.isEmpty && !stateFields.isEmpty then
      base ++ [("outcome_head", Json.str outHead)]
    else
      base
  Json.mkObj fields

/-- Extract kernel-reduced `(step, side, action, outcome, state_fields)` rows for one closed
    Split/Packed coupled trace or Transport trace invocation (`P1 kernel-reduced`). -/
def extractTraceRunSteps (runner : TraceRunner) (scrut : Expr) : MetaM (Array Json) := do
  let actsArg := scrut.getArg! runner.actsArgIdx
  let acts? :=
    match listElems? actsArg with
    | some xs => pure (some xs)
    | none => listElemsWhnf? actsArg 64
  let some acts ← acts? | return #[]
  if acts.isEmpty || acts.size > 64 then return #[]
  if !runner.isTransport then
    let outsExpr ← try
      Meta.reduce (mkProj ``Prod 1 scrut) (explicitOnly := false) (skipTypes := true) (skipProofs := true)
    catch _ =>
      return #[]
    let some outs := listElems? outsExpr | return #[]
    if outs.size != acts.size then return #[]
    let mut rows : Array Json := #[]
    for i in [0:acts.size] do
      let act := acts[i]!
      let side := classifyActionSide runner act
      let out ← reboxUIntLiterals outs[i]!
      let outStr ← ppShort out
      let (outHead, sFields) ← extractCoupledOutcomeFields out
      rows := rows.push (mkTraceStepJson (i + 1) side (← ppShort act) outStr outHead sFields)
    return rows
  else
    withTransportOpen do
      let outs? ← try
        listElemsWhnf? (mkProj ``Prod 1 scrut) 64
      catch _ =>
        pure none
      let some outs := outs? | return #[]
      if outs.size != acts.size then return #[]
      let mut rows : Array Json := #[]
      for i in [0:acts.size] do
        let act := acts[i]!
        let side := classifyActionSide runner act
        let actStr ← ppShort act
        let (outStr, outHead, sFields) ← try
          match runner with
          | .lifecycle => formatLifecycleOutcome outs[i]!
          | .pci => formatPciStepOutcome outs[i]!
          | .mmio => formatMmioStepOutcome outs[i]!
          | .pciBridged => formatPciBridgedOutcome outs[i]!
          | .mmioBridged => formatMmioBridgedOutcome outs[i]!
          | .consolePci | .entropyPci =>
            let r ← Meta.whnf outs[i]!
            if r.getAppFn.isConstOf `LeanVirtio.Device.PciDeviceStepResult.transportStep && r.getAppNumArgs ≥ 1 then
              formatPciStepOutcome (r.getArg! 0)
            else
              pure (← ppReduced r, "", #[])
          | .consoleMmio | .entropyMmio =>
            let r ← Meta.whnf outs[i]!
            if r.getAppFn.isConstOf `LeanVirtio.Device.MmioDeviceStepResult.transportStep && r.getAppNumArgs ≥ 1 then
              formatMmioStepOutcome (r.getArg! 0)
            else
              pure (← ppReduced r, "", #[])
          | .splitCoupled | .packedCoupled => pure (← ppReduced outs[i]!, "", #[])
        catch _ =>
          return #[]
        rows := rows.push (mkTraceStepJson (i + 1) side actStr outStr outHead sFields)
      return rows

/-- Extract all kernel-reduced trace runs from `body`, returning `(firstRunSteps, traceRunsJson)`.
    `firstRunSteps` preserves schema-2 `traceSteps` compatibility while `traceRunsJson` exports
    every distinct closed `run*Trace` invocation (e.g., both PCI and MMIO runs). -/
def extractTraceRuns (e : Expr) : MetaM (Array Json × Array Json) := do
  let found := findAllTraceRuns e
  if found.isEmpty then return (#[], #[])
  let mut firstSteps : Array Json := #[]
  let mut runs : Array Json := #[]
  for (runner, scrut) in found do
    let steps ← extractTraceRunSteps runner scrut
    if !steps.isEmpty then
      if firstSteps.isEmpty then
        firstSteps := steps
      runs := runs.push (Json.mkObj [
        ("runner", Json.str runner.constName),
        ("steps", Json.arr steps)
      ])
  return (firstSteps, runs)

def extractTraceSteps (body : Expr) : MetaM (Array Json) := do
  return (← extractTraceRuns body).1

/-- Classify the exact outer kernel `Expr` head of a theorem conclusion (after stripping `forallE`
    binders and leading `have`/`let` bindings). -/
def classifyShapeKind (body : Expr) (hasPropHyp : Bool) : String :=
  if body.isAppOfArity ``Iff 2 then "iff"
  else if body.isAppOfArity ``Eq 3 || body.isAppOfArity ``HEq 4 then "equality"
  else if body.isAppOfArity ``Exists 2 then "existential"
  else if body.isAppOfArity ``Not 1 || body.isAppOfArity ``Ne 3 then "negation"
  else if body.isAppOfArity ``And 2 then "conjunction"
  else if body.isForall || hasPropHyp then "implication"
  else "atomic"

/-- Extract a `(op, lhs, rhs)` pair from an `Eq`, `Ne`, or `Not (Eq ...)` conjunct. -/
def matchEqOrNe? (c : Expr) : Option (String × Expr × Expr) :=
  if c.isAppOfArity ``Eq 3 then
    some ("=", c.getArg! 1, c.getArg! 2)
  else if c.isAppOfArity ``Ne 3 then
    some ("≠", c.getArg! 1, c.getArg! 2)
  else if c.isAppOfArity ``Not 1 then
    let inner := c.getArg! 0
    if inner.isAppOfArity ``Eq 3 then
      some ("≠", inner.getArg! 1, inner.getArg! 2)
    else
      none
  else
    none

/-- Resolve an equality/inequality LHS to `(projectConstName, args)` for counterexample `eqRows`,
    supporting direct `LeanVirtio.*` calls, `Expr.proj` field projections, and local `fvar`s bound
    by `have`/`let` or single-branch destructuring `match` scrutinees. -/
def resolveEqLhs? (lhs : Expr) (scrutMap : Std.HashMap FVarId Expr) : MetaM (Option (Name × Array Expr)) := do
  let lhs := lhs.consumeMData
  match lhs.getAppFn with
  | .const f _ =>
    if f.getRoot == `LeanVirtio then
      return some (f, lhs.getAppArgs)
    else
      return none
  | _ =>
    match lhs with
    | .proj structName idx s =>
      if structName.getRoot == `LeanVirtio then
        match getStructureInfo? (← getEnv) structName >>= (·.getProjFn? idx) with
        | some projFn => return some (projFn, #[s])
        | none => return none
      else
        return none
    | .fvar fid =>
      match scrutMap.get? fid with
      | some discr =>
        let discr := discr.consumeMData
        match discr.getAppFn with
        | .const f _ =>
          if f.getRoot == `LeanVirtio then
            return some (f, discr.getAppArgs)
          else
            return none
        | _ =>
          match discr with
          | .proj structName idx s =>
            if structName.getRoot == `LeanVirtio then
              match getStructureInfo? (← getEnv) structName >>= (·.getProjFn? idx) with
              | some projFn => return some (projFn, #[s])
              | none => return none
            else
              return none
          | _ => return none
      | none => return none
    | _ => return none

/-- Telescope / shape / counterexample rows of a declaration type. -/
def statementInfo (type : Expr) (isThm : Bool) : MetaM StatementInfo := do
  withStripHaves type #[] {} fun outerHb outerScrutMap body0 => do
    forallTelescope body0 fun xs rawBody => do
      let mut params : Array Json := #[]
      let mut hasPropHyp := false
      for x in xs do
        let decl ← x.fvarId!.getDecl
        let isProp ← try Meta.isProp decl.type catch _ => pure false
        if isProp then
          hasPropHyp := true
        let (tyStr, tyToks) ← ppShortAndTokensOf decl.type
        params := params.push (Json.mkObj [
          ("name", Json.str decl.userName.toString),
          ("type", Json.str tyStr),
          ("type_tokens", Json.arr tyToks),
          ("is_prop", Json.bool isProp),
          ("explicit", Json.bool decl.binderInfo.isExplicit),
          ("binder_info", Json.str (binderInfoStr decl.binderInfo))])
      let (conclusion, conclusionTokens) ←
        if !xs.isEmpty then
          let (s, toks) ← ppShortAndTokensOf rawBody
          pure (s, some toks)
        else
          pure (← ppShort rawBody, none)
      withStripHaves rawBody outerHb outerScrutMap fun hb scrutMap body => do
        let mut shape : Option String := none
        let mut shapeKind : Option String := none
        let mut iffHeads := Json.null
        let mut eqRows : Array Json := #[]
        if isThm then
          shapeKind := some (classifyShapeKind body hasPropHyp)
          if body.isAppOfArity ``Iff 2 then
            shape := some "iff"
            -- For `f … = true ↔ P …` report the decision head `f` rather than `Eq`.
            let sideHead (e : Expr) : Option String :=
              if e.isAppOfArity ``Eq 3 then headConst? (e.getArg! 1) else headConst? e
            let l := sideHead (body.getArg! 0)
            let r := sideHead (body.getArg! 1)
            iffHeads := Json.mkObj [
              ("lhs", match l with | some s => Json.str s | none => Json.null),
              ("rhs", match r with | some s => Json.str s | none => Json.null)]
          else
            shape := some "non_iff"
          for c in conjuncts body do
            if let some (op, lhs, rhs) := matchEqOrNe? c then
              if let some (f, args) ← resolveEqLhs? lhs scrutMap then
                let names ← binderNames f args.size
                let mut argStrs : Array Json := #[]
                for a in args do
                  argStrs := argStrs.push (Json.str (← ppShort a))
                eqRows := eqRows.push (Json.mkObj [
                  ("fn", Json.str f.toString),
                  ("fn_params", Json.arr (names.map Json.str)),
                  ("args", Json.arr argStrs),
                  ("op", Json.str op),
                  ("value", Json.str (← ppShort rhs))])
        -- Run trace extraction on the original closed `type` (zero `withLetDecl` fvars).
        let (traceSteps, traceRuns) ←
          if isThm && xs.isEmpty then extractTraceRuns type else pure (#[], #[])
        return {
          params, conclusion, conclusionTokens, shape, shapeKind, iffHeads,
          haveBindings := hb, eqRows, traceSteps, traceRuns
        }

/-- Format a closed `BitVec` expression as a decimal string if it reduces to a numeral. -/
def formatBitVecLiteral? (e : Expr) : MetaM (Option String) := do
  let ty ← try whnf (← Meta.inferType e) catch _ => return none
  if !ty.isAppOfArity ``BitVec 1 then return none
  let some n ← try reduceNat? e catch _ => pure none | return none
  return some (toString n)

/-- Literal (constructor application or literal) of a closed term, if it reduces to one. -/
def literalOf (e : Expr) : MetaM (Option (String × Json)) := do
  if let some s ← formatBitVecLiteral? e then
    return some (s, Json.null)
  let v ← try whnf e catch _ => pure e
  let env ← getEnv
  match v with
  | .lit _ => return some (← ppShort v, Json.null)
  | _ =>
    match v.getAppFn with
    | .const c _ =>
      match env.find? c with
      | some (.ctorInfo cval) =>
        -- Never expose internal `BitVec.ofFin` / `Fin.Internal.ofNat` structure details.
        if cval.induct == ``BitVec then return none
        let s ← ppShort (← reboxUIntLiterals v)
        if s.length > 4000 then return none
        let mut fields := Json.null
        if isStructure env cval.induct then
          let fnames := getStructureFields env cval.induct
          let args := v.getAppArgs.toList.drop cval.numParams
          let mut arr : Array Json := #[]
          for (fn, a) in fnames.toList.zip args do
            let valStr ← match (← formatBitVecLiteral? a) with
              | some nStr => pure nStr
              | none => ppShort (← reboxUIntLiterals a)
            arr := arr.push (Json.mkObj [("field", Json.str fn.toString), ("value", Json.str valStr)])
          fields := Json.arr arr
        return some (s, fields)
      | _ => return none
    | _ => return none

/-- Boolean instantiations of a definition whose explicit parameters are all `Bool` (≤ 2). -/
def boolInstances (nm : Name) (type : Expr) : MetaM (Option Json) := do
  forallTelescope type fun xs _ => do
    if xs.isEmpty || xs.size > 2 then return none
    for x in xs do
      let d ← x.fvarId!.getDecl
      if !d.binderInfo.isExplicit then return none
      if !(d.type.isConstOf ``Bool) then return none
    let combos : List (List Bool) :=
      if xs.size == 1 then [[true], [false]] else [[true, true], [true, false], [false, true], [false, false]]
    let mut out : Array Json := #[]
    for combo in combos do
      let args := combo.map fun b => if b then mkConst ``Bool.true else mkConst ``Bool.false
      let app := mkAppN (mkConst nm) args.toArray
      match ← literalOf app with
      | some (s, fields) =>
        out := out.push (Json.mkObj [
          ("args", Json.arr (combo.map fun b => Json.str (toString b)).toArray),
          ("literal", Json.str s),
          ("literal_fields", fields)])
      | none => pure ()
    return if out.isEmpty then none else some (Json.arr out)

/-- All enrichment fields for one declaration, as JSON key/value pairs. -/
def enrich (nm : Name) (cinfo : ConstantInfo) : MetaM (List (String × Json)) := do
  let (ppTypeShort, tokens) ← ppShortAndTokensOf cinfo.type
  let isThm := match cinfo with | .thmInfo _ => true | _ => false
  let si ← statementInfo cinfo.type isThm
  let mut literal := Json.null
  let mut literalFields := Json.null
  let mut instances := Json.null
  match cinfo with
  | .defnInfo val =>
    if !val.type.isForall then
      match ← literalOf (mkConst nm (val.levelParams.map Level.param)) with
      | some (s, f) => literal := Json.str s; literalFields := f
      | none => pure ()
    else
      match ← boolInstances nm val.type with
      | some j => instances := j
      | none => pure ()
  | _ => pure ()
  return [
    ("ppTypeShort", Json.str ppTypeShort),
    ("ppTypeTokens", Json.arr tokens),
    ("params", Json.arr si.params),
    ("conclusion", Json.str si.conclusion),
    ("conclusionTokens", match si.conclusionTokens with | some toks => Json.arr toks | none => Json.null),
    ("shape", match si.shape with | some s => Json.str s | none => Json.null),
    ("shapeKind", match si.shapeKind with | some s => Json.str s | none => Json.null),
    ("iffHeads", si.iffHeads),
    ("haveBindings", Json.arr si.haveBindings),
    ("eqRows", Json.arr si.eqRows),
    ("traceSteps", Json.arr si.traceSteps),
    ("traceRuns", Json.arr si.traceRuns),
    ("literal", literal),
    ("literalFields", literalFields),
    ("instances", instances)]

end TraceExport.Enrich
