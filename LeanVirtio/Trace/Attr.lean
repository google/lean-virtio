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
Machine-Checked OASIS Traceability Attributes (`@[oasis]` and `@[oasis_condition]`):
Registers persistent environment extensions linking Lean declarations (declarative `Prop`
definitions, executable decision procedures, public obligations, model refinements, witnesses,
and ambiguity counterexamples) to requirement IDs in `traceability/ledgers/*.toml`.
-/

module

public import Lean

@[expose] public section

namespace LeanVirtio.Trace

open Lean

/-- Role played by an annotated Lean declaration in formalizing an OASIS requirement. -/
inductive OasisRole where
  | definition
  | decision
  | refinement
  | witness
  | ambiguity
  | interpretation
  | obligation
  deriving DecidableEq, Repr, Inhabited, BEq

def OasisRole.asString : OasisRole → String
  | .definition => "definition"
  | .decision => "decision"
  | .obligation => "obligation"
  | .refinement => "refinement"
  | .witness => "witness"
  | .ambiguity => "ambiguity"
  | .interpretation => "interpretation"

def OasisRole.ofString? : String → Option OasisRole
  | "definition" => some .definition
  | "decision" => some .decision
  | "obligation" => some .obligation
  | "refinement" => some .refinement
  | "witness" => some .witness
  | "ambiguity" => some .ambiguity
  | "interpretation" => some .interpretation
  | _ => none

/-- Single `(declName, reqId, role)` annotation stored in the Lean `Environment`. -/
structure OasisTag where
  declName : Name
  reqId : String
  role : OasisRole
  deriving Repr, Inhabited, BEq

/-- Single `(declName, feature)` annotation marking a negotiated VIRTIO feature flag field. -/
structure OasisConditionTag where
  declName : Name
  feature : String
  deriving Repr, Inhabited, BEq

syntax (name := oasisAttr) "oasis" str ident : attr
syntax (name := oasisConditionAttr) "oasis_condition" str : attr
syntax (name := modelCheckAttr) "model_check" str : attr

/-- Public library theorems that do not state normative obligations. -/
initialize oasisHelperAttr : TagAttribute ←
  registerTagAttribute `oasis_helper "Reusable theorem, not an OASIS obligation." fun name => do
    if isPrivateName name then
      throwError "oasis_helper requires a public theorem"

initialize oasisTagExt : SimplePersistentEnvExtension OasisTag (Array OasisTag) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
    addEntryFn := Array.push
  }

initialize oasisCondExt : SimplePersistentEnvExtension OasisConditionTag (Array OasisConditionTag) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun as => as.foldl (· ++ ·) #[]
    addEntryFn := Array.push
  }

initialize registerBuiltinAttribute {
  name := `oasisAttr
  descr := "Link a Lean declaration to an OASIS requirement ID and role."
  applicationTime := .afterTypeChecking
  add := fun declName stx _attrKind => do
    match stx with
    | `(attr| oasis $reqStx:str $roleStx:ident) =>
      let reqId := reqStx.getString
      if reqId.isEmpty then
        throwErrorAt reqStx "OASIS requirement ID must be non-empty"
      let roleStr := roleStx.getId.toString
      let some role := OasisRole.ofString? roleStr
        | throwErrorAt roleStx
            s!"invalid @[oasis] role '{roleStr}'; expected definition, decision, obligation, refinement, witness, ambiguity, or interpretation"
      if role == .obligation && isPrivateName declName then
        throwErrorAt roleStx "a normative obligation must be public"
      if role == .witness && !isPrivateName declName then
        throwErrorAt roleStx "a witness must be private"
      if role == .refinement && isPrivateName declName then
        throwErrorAt roleStx "use model_check for private refinement evidence"
      modifyEnv fun env => oasisTagExt.addEntry env { declName, reqId, role }
    | _ => throwError "expected @[oasis \"<req.id>\" <role>]"
}

-- These proofs link model definitions and executable checks for the R3 audit.
-- They are not statements of what a conforming implementation must do.
initialize registerBuiltinAttribute {
  name := `modelCheckAttr
  descr := "Register model evidence for a traceability check."
  applicationTime := .afterTypeChecking
  add := fun declName stx _attrKind => do
    let `(attr| model_check $req:str) := stx | throwError "expected a requirement ID"
    if req.getString.isEmpty then throwErrorAt req "OASIS requirement ID must be non-empty"
    modifyEnv fun env => oasisTagExt.addEntry env { declName, reqId := req.getString, role := .refinement }
}

initialize registerBuiltinAttribute {
  name := `oasisConditionAttr
  descr := "Mark a feature-flag projection with its OASIS VIRTIO feature name."
  applicationTime := .afterTypeChecking
  add := fun declName stx _attrKind => do
    match stx with
    | `(attr| oasis_condition $featStx:str) =>
      let feature := featStx.getString
      if feature.isEmpty then
        throwErrorAt featStx "OASIS feature name must be non-empty"
      modifyEnv fun env => oasisCondExt.addEntry env { declName, feature }
    | _ => throwError "expected @[oasis_condition \"<FEATURE_NAME>\"]"
}

def getOasisTags (env : Environment) : Array OasisTag :=
  oasisTagExt.getState env

def getOasisConditionTags (env : Environment) : Array OasisConditionTag :=
  oasisCondExt.getState env

end LeanVirtio.Trace
