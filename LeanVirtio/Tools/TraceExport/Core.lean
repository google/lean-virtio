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
Shared Kernel-Environment Reflection & Merkle-DAG Hashing Core (`LeanVirtio.Tools.TraceExport.Core`):
Provides pure FIPS 180-4 SHA-256, binder-alpha-invariant and metadata-stripped
Merkle-DAG `Expr` hashing, constant dependency extraction, and Lean 4.35 kernel
hygiene predicates (`native_decide`, `partial`, `unsafe`, `extern`, `implemented_by`).
-/

module

public import Lean

public section

open Lean

namespace TraceExportCore

/-! ### Pure FIPS 180-4 SHA-256 -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

@[inline] private def rotr32 (x n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

def sha256Bytes (msg : ByteArray) : ByteArray := Id.run do
  let bitLen : UInt64 := msg.size.toUInt64 * 8
  let totalLen := ((msg.size + 9 + 63) / 64) * 64
  let mut padded := ByteArray.emptyWithCapacity totalLen
  padded := padded ++ msg
  padded := padded.push 0x80
  while padded.size + 8 < totalLen do
    padded := padded.push 0x00
  padded := padded
    |>.push (bitLen >>> 56).toUInt8
    |>.push (bitLen >>> 48).toUInt8
    |>.push (bitLen >>> 40).toUInt8
    |>.push (bitLen >>> 32).toUInt8
    |>.push (bitLen >>> 24).toUInt8
    |>.push (bitLen >>> 16).toUInt8
    |>.push (bitLen >>> 8).toUInt8
    |>.push bitLen.toUInt8

  let mut h0 : UInt32 := 0x6a09e667
  let mut h1 : UInt32 := 0xbb67ae85
  let mut h2 : UInt32 := 0x3c6ef372
  let mut h3 : UInt32 := 0xa54ff53a
  let mut h4 : UInt32 := 0x510e527f
  let mut h5 : UInt32 := 0x9b05688c
  let mut h6 : UInt32 := 0x1f83d9ab
  let mut h7 : UInt32 := 0x5be0cd19

  let numBlocks := padded.size / 64
  for blk in [0:numBlocks] do
    let base := blk * 64
    let mut w : Array UInt32 := Array.mkEmpty 64
    for i in [0:16] do
      let j := base + i * 4
      let b0 := padded[j]!.toUInt32
      let b1 := padded[j + 1]!.toUInt32
      let b2 := padded[j + 2]!.toUInt32
      let b3 := padded[j + 3]!.toUInt32
      w := w.push ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
    for i in [16:64] do
      let w15 := w[i - 15]!
      let w2  := w[i - 2]!
      let s0 := rotr32 w15 7 ^^^ rotr32 w15 18 ^^^ (w15 >>> 3)
      let s1 := rotr32 w2 17 ^^^ rotr32 w2 19 ^^^ (w2 >>> 10)
      w := w.push (w[i - 16]! + s0 + w[i - 7]! + s1)

    let mut a := h0
    let mut b := h1
    let mut c := h2
    let mut d := h3
    let mut e := h4
    let mut f := h5
    let mut g := h6
    let mut h := h7

    for i in [0:64] do
      let bigS1 := rotr32 e 6 ^^^ rotr32 e 11 ^^^ rotr32 e 25
      let ch := (e &&& f) ^^^ ((~~~e) &&& g)
      let temp1 := h + bigS1 + ch + sha256K[i]! + w[i]!
      let bigS0 := rotr32 a 2 ^^^ rotr32 a 13 ^^^ rotr32 a 22
      let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
      let temp2 := bigS0 + maj
      h := g
      g := f
      f := e
      e := d + temp1
      d := c
      c := b
      b := a
      a := temp1 + temp2

    h0 := h0 + a
    h1 := h1 + b
    h2 := h2 + c
    h3 := h3 + d
    h4 := h4 + e
    h5 := h5 + f
    h6 := h6 + g
    h7 := h7 + h

  let mut out := ByteArray.emptyWithCapacity 32
  for word in #[h0, h1, h2, h3, h4, h5, h6, h7] do
    out := out.push ((word >>> 24).toUInt8)
    out := out.push ((word >>> 16).toUInt8)
    out := out.push ((word >>> 8).toUInt8)
    out := out.push word.toUInt8
  return out

private def hexDigit (n : UInt8) : Char :=
  if n < 10 then Char.ofNat ('0'.toNat + n.toNat)
  else Char.ofNat ('a'.toNat + (n.toNat - 10))

def bytesToHex (bs : ByteArray) : String := Id.run do
  let mut chars : Array Char := Array.mkEmpty (bs.size * 2)
  for i in [0:bs.size] do
    let b := bs[i]!
    chars := chars.push (hexDigit (b >>> 4))
    chars := chars.push (hexDigit (b &&& 0x0f))
  return String.ofList chars.toList

def sha256Hex (msg : ByteArray) : String :=
  bytesToHex (sha256Bytes msg)

def verifySha256SelfTest : IO Bool := do
  let abcDigest := sha256Hex "abc".toUTF8
  let emptyDigest := sha256Hex ByteArray.empty
  if abcDigest != "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad" ||
     emptyDigest != "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" then
    IO.eprintln s!"FATAL: SHA-256 self-check failed: abc={abcDigest}, empty={emptyDigest}"
    return false
  return true

/-! ### Canonical Merkle-DAG Hashing of Kernel `Expr` -/

structure ExactExpr where
  expr : Expr

instance : BEq ExactExpr where
  beq a b := Expr.equal a.expr b.expr

instance : Hashable ExactExpr where
  hash a := Expr.hash a.expr

def pushUInt64BE (buf : ByteArray) (v : UInt64) : ByteArray :=
  buf
    |>.push ((v >>> 56).toUInt8)
    |>.push ((v >>> 48).toUInt8)
    |>.push ((v >>> 40).toUInt8)
    |>.push ((v >>> 32).toUInt8)
    |>.push ((v >>> 24).toUInt8)
    |>.push ((v >>> 16).toUInt8)
    |>.push ((v >>> 8).toUInt8)
    |>.push v.toUInt8

def pushStr (buf : ByteArray) (s : String) : ByteArray :=
  let utf8 := s.toUTF8
  (pushUInt64BE buf utf8.size.toUInt64) ++ utf8

/-- Canonicalize a declaration name for module-move invariance: strip both
    `_private.<Module>.0.` prefixes and Lean 4 macro-hygiene scopes
    (`._@.<Module>.<hash>._hygCtx._hyg.<n>`). -/
def canonConstNameStr (nm : Name) : String :=
  ((Lean.privateToUserName? nm).getD nm).eraseMacroScopes.toString

private def listIdx? (xs : List Name) (target : Name) : Option Nat :=
  let rec go : List Name → Nat → Option Nat
    | [], _ => none
    | x :: rest, i => if x == target then some i else go rest (i + 1)
  go xs 0

private def canonLevel (uParams : List Name) (buf : ByteArray) : Level → ByteArray
  | .zero => buf.push 0x00
  | .succ l => canonLevel uParams (buf.push 0x01) l
  | .max l1 l2 => canonLevel uParams (canonLevel uParams (buf.push 0x02) l1) l2
  | .imax l1 l2 => canonLevel uParams (canonLevel uParams (buf.push 0x03) l1) l2
  | .param nm =>
    match listIdx? uParams nm with
    | some idx => pushUInt64BE (buf.push 0x04) idx.toUInt64
    | none => pushStr (buf.push 0x05) nm.toString
  | .mvar id => pushStr (buf.push 0x06) id.name.toString

private def binderInfoByte : BinderInfo → UInt8
  | .default => 0x00
  | .implicit => 0x01
  | .strictImplicit => 0x02
  | .instImplicit => 0x03

abbrev MonoExprMemo := Std.HashMap ExactExpr ByteArray

partial def merkleDigestExprMemo (uParams : List Name) (e : Expr) :
    StateM (MonoExprMemo × MonoExprMemo) ByteArray := do
  match e with
  | .mdata _ inner => merkleDigestExprMemo uParams inner
  | _ =>
    let isMono := !e.hasLevelParam
    let key : ExactExpr := ⟨e⟩
    let (monoM, polyM) ← get
    if let some d := (if isMono then monoM[key]? else polyM[key]?) then
      return d
    let digest ← match e with
      | .bvar idx =>
        pure <| sha256Bytes (pushStr (ByteArray.empty.push 0x01) (toString idx))
      | .fvar id =>
        pure <| sha256Bytes (pushStr (ByteArray.empty.push 0x02) id.name.toString)
      | .mvar id =>
        pure <| sha256Bytes (pushStr (ByteArray.empty.push 0x03) id.name.toString)
      | .sort u =>
        pure <| sha256Bytes (canonLevel uParams (ByteArray.empty.push 0x04) u)
      | .const declName us =>
        let mut buf := pushStr (ByteArray.empty.push 0x05) (canonConstNameStr declName)
        buf := pushUInt64BE buf us.length.toUInt64
        for u in us do
          buf := canonLevel uParams buf u
        pure <| sha256Bytes buf
      | .app fn arg =>
        let df ← merkleDigestExprMemo uParams fn
        let da ← merkleDigestExprMemo uParams arg
        pure <| sha256Bytes ((ByteArray.emptyWithCapacity 65 |>.push 0x06) ++ df ++ da)
      | .lam _ ty body bi =>
        let dt ← merkleDigestExprMemo uParams ty
        let db ← merkleDigestExprMemo uParams body
        pure <| sha256Bytes ((ByteArray.emptyWithCapacity 66 |>.push 0x07 |>.push (binderInfoByte bi)) ++ dt ++ db)
      | .forallE _ ty body bi =>
        let dt ← merkleDigestExprMemo uParams ty
        let db ← merkleDigestExprMemo uParams body
        pure <| sha256Bytes ((ByteArray.emptyWithCapacity 66 |>.push 0x08 |>.push (binderInfoByte bi)) ++ dt ++ db)
      | .letE _ ty val body nonDep =>
        let dt ← merkleDigestExprMemo uParams ty
        let dv ← merkleDigestExprMemo uParams val
        let db ← merkleDigestExprMemo uParams body
        let nd : UInt8 := if nonDep then 0x01 else 0x00
        pure <| sha256Bytes ((ByteArray.emptyWithCapacity 98 |>.push 0x09 |>.push nd) ++ dt ++ dv ++ db)
      | .lit (.natVal v) =>
        pure <| sha256Bytes (pushStr (ByteArray.empty.push 0x0a |>.push 0x01) (toString v))
      | .lit (.strVal s) =>
        pure <| sha256Bytes (pushStr (ByteArray.empty.push 0x0a |>.push 0x02) s)
      | .proj typeName idx struct =>
        let ds ← merkleDigestExprMemo uParams struct
        let buf := pushStr (ByteArray.empty.push 0x0b) (canonConstNameStr typeName)
        let buf := pushStr buf (toString idx)
        pure <| sha256Bytes (buf ++ ds)
      | .mdata _ inner => merkleDigestExprMemo uParams inner
    modify fun (mm, pm) =>
      if isMono then (mm.insert key digest, pm) else (mm, pm.insert key digest)
    return digest

def hashExprHexMemo (uParams : List Name) (e : Expr) (monoMemo : MonoExprMemo) : String × MonoExprMemo :=
  let (d, (monoMemo', _)) := (merkleDigestExprMemo uParams e).run (monoMemo, {})
  (bytesToHex d, monoMemo')

def hashExprHex (uParams : List Name) (e : Expr) : String :=
  (hashExprHexMemo uParams e {}).1

def inductValueHashHexMemo (env : Environment) (val : InductiveVal) (monoMemo : MonoExprMemo) :
    String × MonoExprMemo := Id.run do
  let mut memo := monoMemo
  let mut buf := pushStr (ByteArray.empty.push 0x20) (canonConstNameStr val.name)
  buf := pushUInt64BE buf val.numParams.toUInt64
  buf := pushUInt64BE buf val.numIndices.toUInt64
  buf := pushUInt64BE buf val.ctors.length.toUInt64
  for ctorName in val.ctors do
    buf := pushStr buf (canonConstNameStr ctorName)
    if let some ctorInfo := env.find? ctorName then
      let (ctorDigest, (nextMemo, _)) := (merkleDigestExprMemo ctorInfo.levelParams ctorInfo.type).run (memo, {})
      memo := nextMemo
      buf := buf ++ ctorDigest
  return (sha256Hex buf, memo)

def inductValueHashHex (env : Environment) (val : InductiveVal) : String :=
  (inductValueHashHexMemo env val {}).1

def constValueHashJsonMemo (env : Environment) (cinfo : ConstantInfo) (monoMemo : MonoExprMemo) :
    Json × MonoExprMemo :=
  match cinfo with
  | .defnInfo val =>
    let (h, m) := hashExprHexMemo val.levelParams val.value monoMemo
    (Json.str h, m)
  | .opaqueInfo val =>
    let (h, m) := hashExprHexMemo val.levelParams val.value monoMemo
    (Json.str h, m)
  | .inductInfo val =>
    let (h, m) := inductValueHashHexMemo env val monoMemo
    (Json.str h, m)
  | .ctorInfo val =>
    (Json.str (sha256Hex (pushStr ByteArray.empty s!"ctor:{canonConstNameStr val.induct}:{val.cidx}:{val.numParams}:{val.numFields}")), monoMemo)
  | _ => (Json.null, monoMemo)

def constValueHashJson (env : Environment) (cinfo : ConstantInfo) : Json :=
  (constValueHashJsonMemo env cinfo {}).1

/-! ### Expression Dependency Extraction -/

partial def collectExprDeps (env : Environment) (e : Expr) :
    StateM (Std.HashSet ExactExpr × NameHashSet) Unit := do
  let key : ExactExpr := ⟨e⟩
  let (vis, _) ← get
  if vis.contains key then
    return
  modify fun (v, d) => (v.insert key, d)
  match e with
  | .forallE _ d b _ =>
    collectExprDeps env d
    collectExprDeps env b
  | .lam _ d b _ =>
    collectExprDeps env d
    collectExprDeps env b
  | .mdata _ b =>
    collectExprDeps env b
  | .letE _ t v b _ =>
    collectExprDeps env t
    collectExprDeps env v
    collectExprDeps env b
  | .app f a =>
    collectExprDeps env f
    collectExprDeps env a
  | .proj typeName idx b =>
    modify fun (v, d) =>
      let d := d.insert typeName
      let d := match getStructureInfo? env typeName >>= (·.getProjFn? idx) with
        | some projFn => d.insert projFn
        | none => d
      (v, d)
    collectExprDeps env b
  | .const c _ =>
    modify fun (v, d) => (v, d.insert c)
  | _ => pure ()

def exprDepsSorted (env : Environment) (es : List Expr) (extra : List Name := []) : Array String := Id.run do
  let (_, (_, depSet)) := (es.forM (collectExprDeps env)).run ({}, {})
  let mut depSet := depSet
  for nm in extra do
    depSet := depSet.insert nm
  let arr := depSet.toArray.map Name.toString
  return arr.qsort (· < ·)

/-- Fast C++ kernel constant scan (`Expr.getUsedConstants`) avoiding pure-Lean subterm walks on
    large proof terms. -/
def exprUsedConstSet (es : List Expr) : NameHashSet := Id.run do
  let mut depSet : NameHashSet := {}
  for e in es do
    for c in e.getUsedConstants do
      depSet := depSet.insert c
  return depSet

/-! ### Declaration Classification & Kernel `native_decide` Detection -/

def constKind : ConstantInfo → String
  | .axiomInfo _  => "axiom"
  | .defnInfo _   => "defn"
  | .thmInfo _    => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _   => "quot"
  | .inductInfo _ => "induct"
  | .ctorInfo _   => "ctor"
  | .recInfo _    => "recursor"

def isInternalDecl (env : Environment) (nm : Name) : Bool :=
  nm.isInternalDetail
    || (Lean.privateToUserName? nm).isSome
    || Lean.isAuxRecursor env nm
    || Lean.isNoConfusion env nm

def autoGeneratedSuffixes : Array String := #[
  ".rec", ".recOn", ".casesOn", ".below", ".brecOn", ".ibelow", ".binductionOn",
  ".noConfusion", ".noConfusionType", ".inj", ".injEq", ".sizeOf_spec", ".eq_def",
  ".ofNat_ctorIdx", ".ctorIdx", ".toCtorIdx"
]

/-- Identify compiler-synthesized recursors and auxiliary lemmas that never appear in human-facing
    specification cards or viewer alignments. -/
def isAutoGeneratedDecl (cinfo : ConstantInfo) (nm : Name) : Bool :=
  match cinfo with
  | .recInfo _ => true
  | _ =>
    let s := nm.toString
    autoGeneratedSuffixes.any (fun suf => s.endsWith suf)

def findModuleOf? (env : Environment) (nm : Name) : Option Name := do
  let modIdx ← env.getModuleIdxFor? nm
  env.header.moduleNames[modIdx.toNat]?

def collectBatchAxioms (env : Environment) (names : Array Name) : IO (Std.HashMap Name (Array Name)) := do
  let coreCtx : Core.Context := { fileName := "<trace_export>", fileMap := default, maxRecDepth := 4096 }
  let coreState : Core.State := { env := env }
  let act : CoreM (Std.HashMap Name (Array Name)) := do
    let mut out : Std.HashMap Name (Array Name) := {}
    for nm in names do
      let axs ← Lean.collectAxioms nm
      out := out.insert nm axs
    return out
  let (res, _) ← act.toIO coreCtx coreState
  return res

/-- Detect kernel-level `native_decide` artifacts across Lean 4 versions:
    - Lean 4.35+: auxiliary `_native` axioms (`<decl>._native.native_decide.ax_*`) and `Lean.trustCompiler`
    - Legacy Lean 4: `Lean.ofReduceBool` / `Lean.ofReduceNat`. -/
def isNativeDecideConst (nm : Name) : Bool :=
  nm.components.contains `_native
    || nm == `Lean.trustCompiler
    || nm == `Lean.ofReduceBool
    || nm == `Lean.ofReduceNat

partial def hasTransitiveNativeDecide
    (shouldRecurseMod : Name → Bool)
    (env : Environment)
    (nm : Name) :
    StateM (Std.HashMap Name Bool) Bool := do
  if isNativeDecideConst nm then
    return true
  if let some res := (← get)[nm]? then
    return res
  modify fun m => m.insert nm false
  let some cinfo := env.find? nm | return false
  let mut exprs : List Expr := [cinfo.type]
  if let some v := cinfo.value? (allowOpaque := true) then
    exprs := v :: exprs
  let depSet := exprUsedConstSet exprs
  let mut found := false
  for dep in depSet.toArray do
    if isNativeDecideConst dep then
      found := true
      break
    let shouldWalk := match findModuleOf? env dep with
      | some depMod => shouldRecurseMod depMod
      | none => true
    if shouldWalk then
      if ← hasTransitiveNativeDecide shouldRecurseMod env dep then
        found := true
        break
  modify fun m => m.insert nm found
  return found

structure HygieneFlags where
  isUnsafe : Bool
  isPartial : Bool
  isExtern : Bool
  implementedBy : Option String

def declHygieneFlags (env : Environment) (nm : Name) (cinfo : ConstantInfo) : HygieneFlags :=
  let isCompilerUnsafeRec : Bool := match nm with
    | .str _ "_unsafe_rec" => true
    | _ => false
  let isExt := Lean.isExtern env nm
  let implBy? := (Lean.Compiler.getImplementedBy? env nm).map Name.toString
  let isUnsafe : Bool :=
    !isCompilerUnsafeRec && (match cinfo with
      | .defnInfo val => val.safety == .unsafe
      | .opaqueInfo val => val.isUnsafe
      | .inductInfo val => val.isUnsafe
      | .ctorInfo val => val.isUnsafe
      | .recInfo val => val.isUnsafe
      | .axiomInfo val => val.isUnsafe
      | _ => false)
  let isPartial : Bool :=
    !isCompilerUnsafeRec && (match cinfo with
      | .defnInfo val => val.safety == .partial
      | .opaqueInfo _ => implBy? == some (Name.str nm "_unsafe_rec").toString
      | _ => false)
  { isUnsafe, isPartial, isExtern := isExt, implementedBy := implBy? }

/-! ### Kernel-Exact Structure Field Semantic Liveness Reflection -/

private structure FieldWalkKey where
  inCtor : Option (Name × Nat)
  expr : ExactExpr
  deriving BEq, Hashable

private structure FieldUsageState where
  semantic : NameHashSet := {}
  selfUpdate : NameHashSet := {}
  copyThrough : NameHashSet := {}
  visited : Std.HashSet FieldWalkKey := {}

private def fieldProjName? (env : Environment) (s : Name) (idx : Nat) : Option Name :=
  (getStructureInfo? env s).bind (·.getProjFn? idx)

private def nonClassProjFn? (env : Environment) (c : Name) : Option (Name × Nat) :=
  match env.getProjectionFnInfo? c with
  | some info =>
    if info.fromClass then none
    else
      match env.find? info.ctorName with
      | some (.ctorInfo ci) => some (ci.induct, info.i)
      | _ => none
  | none => none

private def isDirectStructFieldProj (env : Environment) (targetStruct : Name) (targetIdx : Nat) (e : Expr) : Bool :=
  match e.consumeMData with
  | .proj s i _ => s == targetStruct && i == targetIdx
  | _ =>
    match e.getAppFn.consumeMData with
    | .const c _ =>
      match nonClassProjFn? env c with
      | some (s, i) => s == targetStruct && i == targetIdx
      | none => false
    | _ => false

private def hasSubstrLocal (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

private def isBranchingOrPredHead (c : Name) : Bool :=
  let cs := c.toString
  c == ``ite || c == ``dite || c == ``cond ||
  cs.endsWith ".casesOn" || cs.endsWith ".match_1" || cs.endsWith ".rec" ||
  hasSubstrLocal cs "BEq" || hasSubstrLocal cs "Decidable" ||
  hasSubstrLocal cs "contains" || hasSubstrLocal cs "any" ||
  hasSubstrLocal cs "all" || hasSubstrLocal cs "filter" ||
  hasSubstrLocal cs "find" || hasSubstrLocal cs "erase"

private def recordFieldUse (inCtorField : Option (Name × Nat)) (s : Name) (idx : Nat) (pfn : Name) :
    StateM FieldUsageState Unit :=
  modify fun u =>
    match inCtorField with
    | some (cs, ci) =>
      if cs == s && ci == idx then { u with selfUpdate := u.selfUpdate.insert pfn }
      else { u with semantic := u.semantic.insert pfn }
    | none => { u with semantic := u.semantic.insert pfn }

private partial def walkFieldUsage (env : Environment) (inCtorField : Option (Name × Nat)) (e : Expr) :
    StateM FieldUsageState Unit := do
  let st ← get
  let key : FieldWalkKey := { inCtor := inCtorField, expr := ⟨e⟩ }
  if st.visited.contains key then
    pure ()
  else
    set { st with visited := st.visited.insert key }
    match e with
    | .mdata _ inner => walkFieldUsage env inCtorField inner
    | .proj s idx b =>
      if let some pfn := fieldProjName? env s idx then
        recordFieldUse inCtorField s idx pfn
      walkFieldUsage env none b
    | .const c _ =>
      if let some (s, idx) := nonClassProjFn? env c then
        recordFieldUse inCtorField s idx c
    | .app .. =>
      let fn := e.getAppFn.consumeMData
      let args := e.getAppArgs
      let walkGeneric : StateM FieldUsageState Unit := do
        walkFieldUsage env none fn
        let propCtx :=
          match fn with
          | .const c _ => if isBranchingOrPredHead c then none else inCtorField
          | _ => none
        for arg in args do
          walkFieldUsage env propCtx arg
      match fn with
      | .const ctorName _ =>
        match env.find? ctorName with
        | some (.ctorInfo ci) =>
          if isStructure env ci.induct && !isClass env ci.induct then
            for k in [0:args.size] do
              let arg := args[k]!
              if k < ci.numParams then
                walkFieldUsage env none arg
              else
                let fIdx := k - ci.numParams
                if isDirectStructFieldProj env ci.induct fIdx arg then
                  if let some pfn := fieldProjName? env ci.induct fIdx then
                    modify fun u => { u with copyThrough := u.copyThrough.insert pfn }
                  match arg.consumeMData with
                  | .proj _ _ base => walkFieldUsage env none base
                  | _ =>
                    for a2 in arg.getAppArgs do
                      walkFieldUsage env none a2
                else
                  walkFieldUsage env (some (ci.induct, fIdx)) arg
          else
            walkGeneric
        | _ =>
          match nonClassProjFn? env ctorName with
          | some (s, idx) =>
            recordFieldUse inCtorField s idx ctorName
            for arg in args do
              walkFieldUsage env none arg
          | none =>
            if ctorName == ``ite || ctorName == ``dite then
              for k in [0:args.size] do
                if k >= 3 then walkFieldUsage env inCtorField args[k]!
                else walkFieldUsage env none args[k]!
            else if ctorName == ``cond then
              for k in [0:args.size] do
                if k >= 2 then walkFieldUsage env inCtorField args[k]!
                else walkFieldUsage env none args[k]!
            else
              walkGeneric
      | _ => walkGeneric
    | .lam _ t b _ =>
      walkFieldUsage env none t
      walkFieldUsage env inCtorField b
    | .forallE _ t b _ =>
      walkFieldUsage env none t
      walkFieldUsage env none b
    | .letE _ t v b _ =>
      walkFieldUsage env none t
      walkFieldUsage env none v
      walkFieldUsage env inCtorField b
    | _ => pure ()

private def isPropReturnType : Expr → Bool
  | .forallE _ _ b _ => isPropReturnType b
  | .sort u => u == Level.zero
  | _ => false

private def isSortReturnType : Expr → Bool
  | .forallE _ _ b _ => isSortReturnType b
  | .sort _ => true
  | _ => false

private def returnTypeHeadName : Expr → String
  | .forallE _ _ b _ => returnTypeHeadName b
  | e =>
    match e.getAppFn.consumeMData with
    | .const c _ => c.toString
    | _ => "<expr>"

private def isSpecLivenessModule (modStr : String) : Bool :=
  modStr.startsWith "LeanVirtio.Spec."

private def isProofLivenessModule (modStr : String) : Bool :=
  modStr.startsWith "LeanVirtio.Proofs." ||
  modStr.startsWith "LeanVirtio.Ambiguities."

private def isDerivedHelperName (nmStr : String) : Bool :=
  hasSubstrLocal nmStr "instDecidableEq" || hasSubstrLocal nmStr "instRepr" ||
  hasSubstrLocal nmStr "instBEq" || hasSubstrLocal nmStr "instInhabited" ||
  nmStr.endsWith ".rec" || nmStr.endsWith ".recOn" || nmStr.endsWith ".casesOn" ||
  nmStr.endsWith ".noConfusion" || nmStr.endsWith ".inj" || nmStr.endsWith ".injEq" ||
  nmStr.endsWith ".sizeOf_spec" || nmStr.endsWith ".eq_def"

/-- Compute kernel-exact semantic field-liveness records for every non-`Prop` structure declared
    in `LeanVirtio` specification modules, distinguishing genuine semantic reads (guards,
    branches, wire encodings, cross-field reads) from self-accumulation (`s.cnt + 1`) and
    struct-update copy-through (`{ s with ... }`). Purely declarative `Sort`-field contract
    bundles (where every field returns `Prop` or `Type u`, such as `DeviceContract`) are excluded. -/
def collectFieldLivenessJson (env : Environment) : Array Json := Id.run do
  let mut structs : Array (String × Name × Array (Name × Name)) := #[]
  let mut declarativeStructs : Std.HashSet String := {}
  for i in [0:env.header.moduleNames.size] do
    let modStr := env.header.moduleNames[i]!.toString
    if !isSpecLivenessModule modStr then continue
    let modData := env.header.moduleData[i]!
    for cinfo in modData.constants do
      match cinfo with
      | .inductInfo iv =>
        if isStructure env iv.name && !isClass env iv.name && !iv.isRec && !isPropReturnType iv.type then
          if let some sinfo := getStructureInfo? env iv.name then
            let mut fnames : Array (Name × Name) := #[]
            let mut hasRuntimeField := false
            for fidx in [0:sinfo.fieldNames.size] do
              if let some pfn := sinfo.getProjFn? fidx then
                fnames := fnames.push (sinfo.fieldNames[fidx]!, pfn)
                if let some pci := env.find? pfn then
                  if !isSortReturnType pci.type then
                    hasRuntimeField := true
            if hasRuntimeField then
              structs := structs.push (modStr, iv.name, fnames)
            else
              declarativeStructs := declarativeStructs.insert iv.name.toString
      | _ => pure ()

  let mut execU : FieldUsageState := {}
  let mut propU : FieldUsageState := {}
  let mut proofU : FieldUsageState := {}
  for i in [0:env.header.moduleNames.size] do
    let modStr := env.header.moduleNames[i]!.toString
    let isS := isSpecLivenessModule modStr
    let isP := isProofLivenessModule modStr
    if !isS && !isP then continue
    let modData := env.header.moduleData[i]!
    for cinfo in modData.constants do
      let nmStr := cinfo.name.toString
      if isDerivedHelperName nmStr then continue
      if (nonClassProjFn? env cinfo.name).isSome then continue
      if isP then
        let mut exprs : List Expr := [cinfo.type]
        match cinfo with
        | .thmInfo _ => pure ()
        | _ =>
          if let some v := cinfo.value? (allowOpaque := true) then
            exprs := v :: exprs
        let (_, u) := (exprs.forM (walkFieldUsage env none)).run proofU
        proofU := u
      else
        match cinfo with
        | .thmInfo _ =>
          let (_, u) := (walkFieldUsage env none cinfo.type).run proofU
          proofU := u
        | _ =>
          let mut exprs : List Expr := [cinfo.type]
          if let some v := cinfo.value? (allowOpaque := true) then
            exprs := v :: exprs
          if isPropReturnType cinfo.type || declarativeStructs.contains (returnTypeHeadName cinfo.type) then
            let (_, u) := (exprs.forM (walkFieldUsage env none)).run propU
            propU := u
          else
            let (_, u) := (exprs.forM (walkFieldUsage env none)).run execU
            execU := u

  let mut rows : Array (String × Json) := #[]
  for (modStr, sname, fnames) in structs do
    for (fname, pfn) in fnames do
      let fieldTypeStr :=
        match env.find? pfn with
        | some ci => returnTypeHeadName ci.type
        | none => "<unknown>"
      let isBool := fieldTypeStr == "Bool"
      let semE := execU.semantic.contains pfn
      let selfE := execU.selfUpdate.contains pfn
      let copyE := execU.copyThrough.contains pfn
      let semP := propU.semantic.contains pfn
      let proofUsed := proofU.semantic.contains pfn || proofU.selfUpdate.contains pfn
      let key := pfn.toString
      rows := rows.push (key, Json.mkObj [
        ("module", Json.str modStr),
        ("struct", Json.str sname.toString),
        ("field", Json.str fname.toString),
        ("proj", Json.str key),
        ("fieldType", Json.str fieldTypeStr),
        ("isBool", Json.bool isBool),
        ("execSemantic", Json.bool semE),
        ("execSelfUpdate", Json.bool selfE),
        ("execCopyThrough", Json.bool copyE),
        ("propSemantic", Json.bool semP),
        ("proofTypeUsed", Json.bool proofUsed)
      ])
  return (rows.qsort (fun a b => a.1 < b.1)).map (·.2)

end TraceExportCore
