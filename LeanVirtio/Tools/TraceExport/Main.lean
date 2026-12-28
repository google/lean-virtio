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
Kernel-Environment Reflection Exporter (`trace_export`):
Loads the compiled `LeanVirtio` environment directly from Lean's kernel
`Environment`, computes binder-alpha-invariant and metadata-stripped Merkle-DAG
SHA-256 digests (`typeHash`, `valueHash`), extracts transitive axiom footprints,
`native_decide` / `partial` / `unsafe` / `extern` / `implemented_by` hygiene flags,
source declaration ranges, docstrings, and `@[oasis]` / `@[oasis_condition]` tags,
and emits deterministic JSON to `build/export.json`.
-/

module

public import Lean
meta import Lean
public import LeanVirtio.Trace.Attr
public meta import LeanVirtio.Trace.Attr
import all LeanVirtio.Trace.Attr
public import LeanVirtio.Tools.TraceExport.Core
import all LeanVirtio.Tools.TraceExport.Core
public import LeanVirtio.Tools.TraceExport.Enrich
import all LeanVirtio.Tools.TraceExport.Enrich

public section

open Lean TraceExportCore

namespace TraceExport

def isTrackedModule (modName : Name) : Bool :=
  modName.getRoot == `LeanVirtio &&
  !(`LeanVirtio.Oracle).isPrefixOf modName &&
  !(`LeanVirtio.Tools).isPrefixOf modName

private def parseOutPath : List String → Except String System.FilePath
  | [] => .ok (System.FilePath.mk "build/export.json")
  | ["--out", p] => .ok (System.FilePath.mk p)
  | args => .error s!"usage: trace_export [--out <path>], got {args}"

/-- Preserve argument positions. An application such as `spec true` is not a bare `spec`. -/
private def constantArgs (e : Expr) : Array (Option String) :=
  e.getAppArgs.map fun arg => arg.consumeMData.constName?.map Name.toString

#guard constantArgs (mkApp2 (mkConst `cert) (mkConst `spec) (mkConst `contract)) ==
  #[some "spec", some "contract"]
#guard constantArgs (mkApp2 (mkConst `cert) (mkApp (mkConst `spec) (mkConst `true)) (mkConst `contract)) ==
  #[none, some "contract"]

private def peelHeadMeta (env : Environment) (fuel : Nat) (e : Expr) :
    MetaM (Option String × Array (Option String) × Bool × Nat) := do
  let e := e.consumeMData
  match fuel with
  | 0 =>
    return (e.getAppFn.consumeMData.constName?.map Name.toString, constantArgs e, false, 0)
  | fuel' + 1 =>
    match e with
    | .letE _ _ v b _ =>
      peelHeadMeta env fuel' (b.instantiate1 v)
    | _ =>
      Meta.forallTelescope e fun fvars body => do
        let mut anyProp := false
        for fv in fvars do
          let fvTy ← Meta.inferType fv
          if ← Meta.withTransparency .reducible (Meta.isProp fvTy) then
            anyProp := true
        let body := body.consumeMData
        if let .letE _ _ v b _ := body then
          let (hc?, hArgs, subProp, subBinders) ← peelHeadMeta env fuel' (b.instantiate1 v)
          return (hc?, hArgs, anyProp || subProp, fvars.size + subBinders)
        if let .const c _ := body.getAppFn.consumeMData then
          if let some (.defnInfo _) := env.find? c then
            let unfolded? ←
              if let some u ← Meta.withTransparency .reducible (Meta.unfoldDefinition? body) then
                pure (some u)
              else if body.isConstOf c && fvars.isEmpty then
                Meta.unfoldDefinition? body
              else
                pure none
            if let some u := unfolded? then
              let (hc?, hArgs, subProp, subBinders) ← peelHeadMeta env fuel' u
              return (hc?, hArgs, anyProp || subProp, fvars.size + subBinders)
        let hc? := body.getAppFn.consumeMData.constName?.map Name.toString
        return (hc?, constantArgs body, anyProp, fvars.size)

def runExport (outPath : System.FilePath) : IO UInt32 := do
  if !(← verifySha256SelfTest) then
    return 2

  Lean.initSearchPath (← Lean.findSysroot)
  let imports : Array Import := #[
    { module := `LeanVirtio }
  ]
  let env ← Lean.importModules imports {} (loadExts := true) (level := .private)

  -- Ledgers cite source names, not the module-specific names Lean gives private
  -- proofs. Only use an alias if it identifies exactly one named theorem.
  let mut trackedDecls : Array (String × Name × Name × ConstantInfo) := #[]
  let mut proofs : Std.HashMap Name (Option Name) := {}
  for i in [0:env.header.moduleNames.size] do
    let modName := env.header.moduleNames[i]!
    if !isTrackedModule modName then continue
    for cinfo in env.header.moduleData[i]!.constants do
      let nm := cinfo.name
      trackedDecls := trackedDecls.push (nm.toString, modName, nm, cinfo)
      let some user := Lean.privateToUserName? nm | continue
      unless cinfo.isTheorem && !user.isInternalDetail && !user.hasMacroScopes &&
          !isAutoGeneratedDecl cinfo user && !env.contains user do continue
      proofs := proofs.insert user (if proofs.contains user then none else some nm)
  let mut aliases : Std.HashMap String String := {}
  for (user, unique) in proofs do
    let some nm := unique | continue
    aliases := aliases.insert nm.toString user.toString
  let key := fun (s : String) => aliases.getD s s
  trackedDecls := trackedDecls.qsort (fun a b => key a.1 < key b.1)

  -- Index @[oasis] and @[oasis_condition] tags by declaration Name
  let rawOasisTags := LeanVirtio.Trace.getOasisTags env
  let rawCondTags := LeanVirtio.Trace.getOasisConditionTags env

  let mut oasisByDecl : Std.HashMap Name (Array Json) := {}
  let mut allOasisJson : Array (String × String × String × Json) := #[]
  for tag in rawOasisTags do
    let roleStr := tag.role.asString
    let entry := Json.mkObj [
      ("reqId", Json.str tag.reqId),
      ("role", Json.str roleStr)
    ]
    let cur := oasisByDecl.getD tag.declName #[]
    oasisByDecl := oasisByDecl.insert tag.declName (cur.push entry)
    allOasisJson := allOasisJson.push (
      tag.reqId,
      roleStr,
      key tag.declName.toString,
      Json.mkObj [
        ("decl", Json.str (key tag.declName.toString)),
        ("reqId", Json.str tag.reqId),
        ("role", Json.str roleStr)
      ]
    )

  let mut condByDecl : Std.HashMap Name (Array String) := {}
  let mut allCondJson : Array (String × String × Json) := #[]
  for ctag in rawCondTags do
    let cur := condByDecl.getD ctag.declName #[]
    condByDecl := condByDecl.insert ctag.declName (cur.push ctag.feature)
    allCondJson := allCondJson.push (
      ctag.feature,
      key ctag.declName.toString,
      Json.mkObj [
        ("decl", Json.str (key ctag.declName.toString)),
        ("feature", Json.str ctag.feature)
      ]
    )

  let axiomMap ← collectBatchAxioms env (trackedDecls.map (·.2.2.1))
  let mut nativeDecideMemo : Std.HashMap Name Bool := {}
  let mut exprHashMemo : MonoExprMemo := {}
  let mut declJsons : Array Json := Array.mkEmpty trackedDecls.size
  let mut trackedModules : Std.HashSet String := {}

  let baseCoreCtx : Core.Context := { fileName := "<trace_export>", fileMap := default, maxRecDepth := 4096 }
  let shortCoreCtxFor (nm : Name) : Core.Context :=
    let baseOpen := [OpenDecl.simple `LeanVirtio []]
    let (currNs, openDecls) :=
      if (`LeanVirtio.Transport).isPrefixOf nm then
        (`LeanVirtio.Transport, OpenDecl.simple `LeanVirtio.Transport [] :: baseOpen)
      else if (`LeanVirtio.Device).isPrefixOf nm then
        (`LeanVirtio.Device, OpenDecl.simple `LeanVirtio.Device [] :: OpenDecl.simple `LeanVirtio.Transport [] :: baseOpen)
      else if (`LeanVirtio.Strong).isPrefixOf nm then
        (`LeanVirtio.Strong, OpenDecl.simple `LeanVirtio.Strong [] :: baseOpen)
      else if (`LeanVirtio.Ambiguities).isPrefixOf nm then
        (`LeanVirtio.Ambiguities, OpenDecl.simple `LeanVirtio.Ambiguities [] :: baseOpen)
      else if (`LeanVirtio.Memory.RC11).isPrefixOf nm then
        (`LeanVirtio.Memory.RC11, OpenDecl.simple `LeanVirtio.Memory.RC11 [] :: OpenDecl.simple `LeanVirtio.Memory [] :: baseOpen)
      else
        (`LeanVirtio, baseOpen)
    { fileName := "<trace_export>", fileMap := default,
      maxRecDepth := 4096,
      currNamespace := currNs,
      openDecls := openDecls }
  let mut baseCoreState : Core.State := { env := env }
  let mut baseMetaState : Meta.State := {}
  let shortEnv := Enrich.addStructUpdateDelabs env
  let mut shortCoreState : Core.State := { env := shortEnv }
  let mut shortMetaState : Meta.State := {}

  for (nameStr, modName, nm, cinfo) in trackedDecls do
    let modStr := modName.toString
    trackedModules := trackedModules.insert modStr
    let kind := constKind cinfo
    let internal := isInternalDecl env nm && !aliases.contains nameStr
    let autoGen := isAutoGeneratedDecl cinfo nm
    let userName := canonConstNameStr nm
    let (typeHash, hm1) := hashExprHexMemo cinfo.levelParams cinfo.type exprHashMemo
    let (valueHashJson, hm2) := constValueHashJsonMemo env cinfo hm1
    exprHashMemo := hm2

    let typeDeps := exprDepsSorted env [cinfo.type]
    let valueDeps : Array String := match cinfo with
      | .defnInfo val => exprDepsSorted env [val.value]
      | .thmInfo val => (val.value.getUsedConstants.map Name.toString).qsort (· < ·)
      | .opaqueInfo val => exprDepsSorted env [val.value]
      | .inductInfo val =>
        let ctorExprs := val.ctors.filterMap fun c => (env.find? c).map (·.type)
        exprDepsSorted env ctorExprs val.ctors
      | .ctorInfo val => #[val.induct.toString]
      | .recInfo val => (val.all.map Name.toString).toArray.qsort (· < ·)
      | _ => #[]

    let flags := declHygieneFlags env nm cinfo
    let (usesND0, nextMemo) := (hasTransitiveNativeDecide isTrackedModule env nm).run nativeDecideMemo
    nativeDecideMemo := nextMemo

    let rawAxioms := axiomMap.getD nm #[]
    let axioms := (rawAxioms.map Name.toString).qsort (· < ·)
    let usesND := usesND0 || rawAxioms.any isNativeDecideConst

    let oTags := oasisByDecl.getD nm #[]
    let cTags := (condByDecl.getD nm #[]).qsort (· < ·)

    -- Extract source ranges, docstrings, pretty-printed signatures, and kernel-exact
    -- return-head / hypothesis metadata for user-facing declarations (skipping
    -- compiler-synthesized recursors/casesOn/inj lemmas while preserving persistent MetaM caches).
    -- A suffix alone cannot distinguish a user theorem from a generated one.
    let namedProof := cinfo.isTheorem && (Lean.declRangeExt.find? (level := .server) env nm).isSome
    let needsPresentation := (!internal && (!autoGen || namedProof)) || !oTags.isEmpty || !cTags.isEmpty
    let (lineStartJson, lineEndJson, docJson, ppTypeJson, retHeadConstJson, retHeadArgsJson, hasPropHypJson, binderCountJson) ←
      if needsPresentation then
        let (((range?, ppTy, headConst?, headArgs, hasPropHyp, binderCnt), nextMeta), nextCore) ←
          ((do
            let r ← Lean.findDeclarationRanges? nm
            let fmt ← Meta.ppExpr cinfo.type
            let (hc?, hArgs, hProp, bCnt) ← peelHeadMeta env 8 cinfo.type
            return (r, fmt.pretty 100, hc?, hArgs, hProp, bCnt) : MetaM _).run {} baseMetaState).toIO baseCoreCtx baseCoreState
        baseMetaState := nextMeta
        baseCoreState := nextCore
        let doc? ← Lean.findDocString? env nm (includeBuiltin := false)
        let ls := match range? with | some dr => Json.num dr.range.pos.line | none => Json.null
        let le := match range? with | some dr => Json.num dr.range.endPos.line | none => Json.null
        let dj := match doc? with | some d => Json.str d | none => Json.null
        let hcJson := match headConst? with | some s => Json.str s | none => Json.null
        pure (ls, le, dj, Json.str ppTy, hcJson, toJson headArgs, Json.bool hasPropHyp, Json.num binderCnt)
      else
        pure (Json.null, Json.null, Json.null, Json.null, Json.null, Json.arr #[], Json.bool false, Json.num 0)
    -- Viewer enrichment (additive; never part of the semantic lock surface):
    -- computed for all user-facing declarations (`LeanVirtio`) so both `@[oasis]`
    -- requirement cards and unlocked protocol/algorithm walkthroughs receive
    -- constant-linked signatures, `Iff` shapes, and kernel-reduced trace tables.
    let shouldEnrich := needsPresentation
    let enrichFields ←
      if shouldEnrich then
        try
          let ((ef, nextMeta), nextCore) ←
            ((Enrich.enrich nm cinfo).run {} shortMetaState).toIO (shortCoreCtxFor nm) shortCoreState
          shortMetaState := nextMeta
          shortCoreState := nextCore
          pure ef
        catch _ => pure []
      else
        pure []

    let kernelName := if aliases.contains nameStr then [("kernelName", Json.str nameStr)] else []
    let declObj := Json.mkObj (kernelName ++ [
      ("name", Json.str (key nameStr)),
      ("isHelper", Json.bool (LeanVirtio.Trace.oasisHelperAttr.hasTag env nm)),
      ("isPrivate", Json.bool (Lean.privateToUserName? nm).isSome),
      ("isProjection", Json.bool (env.isProjectionFn nm)),
      ("userName", Json.str userName),
      ("module", Json.str modStr),
      ("kind", Json.str kind),
      ("isInternal", Json.bool internal),
      ("lineStart", lineStartJson),
      ("lineEnd", lineEndJson),
      ("docString", docJson),
      ("ppType", ppTypeJson),
      ("returnHeadConst", retHeadConstJson),
      ("returnHeadArgs", retHeadArgsJson),
      ("hasPropHypotheses", hasPropHypJson),
      ("binderCount", binderCountJson),
      ("typeHash", Json.str typeHash),
      ("valueHash", valueHashJson),
      ("typeDeps", toJson ((typeDeps.map key).qsort (· < ·))),
      ("valueDeps", toJson ((valueDeps.map key).qsort (· < ·))),
      ("axioms", Json.arr (axioms.map Json.str)),
      ("usesNativeDecide", Json.bool usesND),
      ("isPartial", Json.bool flags.isPartial),
      ("isUnsafe", Json.bool flags.isUnsafe),
      ("isExtern", Json.bool flags.isExtern),
      ("implementedBy", match flags.implementedBy with | some s => Json.str s | none => Json.null),
      ("oasisTags", Json.arr oTags),
      ("oasisConditions", Json.arr (cTags.map Json.str))
    ] ++ enrichFields)
    declJsons := declJsons.push declObj

  let sortedModules := trackedModules.toArray.qsort (· < ·)
  let sortedOasis := (allOasisJson.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1
    else if a.2.1 != b.2.1 then a.2.1 < b.2.1
    else a.2.2.1 < b.2.2.1).map (·.2.2.2)
  let sortedCond := (allCondJson.qsort fun a b =>
    if a.1 != b.1 then a.1 < b.1 else a.2.1 < b.2.1).map (·.2.2)

  let fieldLivenessJson := collectFieldLivenessJson env

  let rootJson := Json.mkObj [
    ("schemaVersion", Json.num 1),
    ("leanVersion", Json.str Lean.versionString),
    ("modules", Json.arr (sortedModules.map Json.str)),
    ("oasisTags", Json.arr sortedOasis),
    ("oasisConditionTags", Json.arr sortedCond),
    ("fieldLiveness", Json.arr fieldLivenessJson),
    ("declarations", Json.arr declJsons)
  ]

  if let some parent := outPath.parent then
    IO.FS.createDirAll parent
  IO.FS.writeFile outPath (rootJson.pretty 2 ++ "\n")
  return 0

end TraceExport

unsafe def main (args : List String) : IO UInt32 := do
  Lean.enableInitializersExecution
  match TraceExport.parseOutPath args with
  | .ok outPath => TraceExport.runExport outPath
  | .error msg =>
    IO.eprintln msg
    return 1
