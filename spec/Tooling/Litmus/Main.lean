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
# Executable RC11 Litmus Enumerator (`rc11_litmus`)

Exhaustively enumerates all valid candidate `(rf, mo)` edge assignments for small
RC11 litmus execution graphs in `LeanVirtio.Memory.RC11.Litmus.allLitmusCases` and
evaluates `ConsistentNoNTA`, `Consistent`, and `SCConsistent`.
-/

module

public import LeanVirtio.Memory.RC11.Litmus
import all LeanVirtio.Memory.RC11.Litmus

public section

namespace Tooling.Litmus

open LeanVirtio.Memory.RC11
open LeanVirtio.Memory.RC11.Litmus

private def insertEverywhere {α : Type} (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: (insertEverywhere x ys).map (y :: ·)

private def permutations {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => (permutations xs).flatMap (insertEverywhere x)

private def listProduct {α : Type} : List (List α) → List (List α)
  | [] => [[]]
  | xs :: xss => xs.flatMap fun x => (listProduct xss).map (x :: ·)

private def strictOrderEdges : List Event → List (Event × Event)
  | [] => []
  | x :: xs => xs.map (fun y => (x, y)) ++ strictOrderEdges xs

private def dedupNats : List Nat → List Nat
  | [] => []
  | x :: xs =>
    let rest := dedupNats xs
    if rest.contains x then rest else x :: rest

/-- Distinct write locations occurring in `events`. -/
def writeLocs (events : List Event) : List Nat :=
  dedupNats <| events.filterMap fun e =>
    if e.lab.isWrite then e.lab.loc? else none

/-- Enumerates all same-location `rf` edge lists assigning one write to each read. -/
def enumerateRf (events : List Event) : List (List (Event × Event)) :=
  let writes := events.filter fun e => e.lab.isWrite
  let reads := events.filter fun e => e.lab.isRead
  let choices := reads.map fun r =>
    (writes.filter fun w => w.sameLoc r).map fun w => (w, r)
  listProduct choices

/-- Enumerates all per-location strict total modification orders on `events`. -/
def enumerateMo (events : List Event) : List (List (Event × Event)) :=
  let writes := events.filter fun e => e.lab.isWrite
  let locs := writeLocs events
  let perLoc := locs.map fun loc =>
    let ws := writes.filter fun w => w.lab.loc? == some loc
    (permutations ws).map strictOrderEdges
  (listProduct perLoc).map List.flatten

/-- Checks whether every `(loc, reqW)` in `moMaxReq` is maximal in `moEdges`. -/
def satisfiesMoMax (events : List Event) (moMaxReq : List (Nat × Event))
    (moEdges : List (Event × Event)) : Bool :=
  moMaxReq.all fun (loc, reqW) =>
    events.all fun w' =>
      !(w'.lab.isWrite && w'.lab.loc? == some loc && w' != reqW) ||
      moEdges.contains (w', reqW)

/-- Result of enumerating all `(rf, mo)` candidates for a single `LitmusCase`. -/
structure CaseResult where
  name : String
  expectNoNTA : Bool
  expectConsistent : Bool
  expectSC : Bool
  observedNoNTA : Bool
  observedConsistent : Bool
  observedSC : Bool
  witnessNoNTA : Nat
  witnessConsistent : Nat
  witnessSC : Nat
  enumeratedPairs : Nat
  outcomePairs : Nat
  pass : Bool

/-- Evaluates a single `LitmusCase` over all `(rf, mo)` pairs. -/
def evaluateCase (c : LitmusCase) : CaseResult := Id.run do
  let rfs := enumerateRf c.events
  let mos := enumerateMo c.events
  let mut totalPairs : Nat := 0
  let mut outcomePairs : Nat := 0
  let mut wNoNTA : Nat := 0
  let mut wCons : Nat := 0
  let mut wSC : Nat := 0
  for rfEdges in rfs do
    for moEdges in mos do
      totalPairs := totalPairs + 1
      if satisfiesMoMax c.events c.moMaxReq moEdges then
        outcomePairs := outcomePairs + 1
        if checkListsConsistentNoNTA c.events rfEdges moEdges c.rmwEdges then
          wNoNTA := wNoNTA + 1
        if checkListsConsistent c.events rfEdges moEdges c.rmwEdges then
          wCons := wCons + 1
        if checkListsSCConsistent c.events rfEdges moEdges c.rmwEdges then
          wSC := wSC + 1
  let obsNoNTA := wNoNTA > 0
  let obsCons := wCons > 0
  let obsSC := wSC > 0
  let ok :=
    (obsNoNTA == c.expectNoNTA) &&
    (obsCons == c.expectConsistent) &&
    (obsSC == c.expectSC)
  return {
    name := c.name
    expectNoNTA := c.expectNoNTA
    expectConsistent := c.expectConsistent
    expectSC := c.expectSC
    observedNoNTA := obsNoNTA
    observedConsistent := obsCons
    observedSC := obsSC
    witnessNoNTA := wNoNTA
    witnessConsistent := wCons
    witnessSC := wSC
    enumeratedPairs := totalPairs
    outcomePairs := outcomePairs
    pass := ok
  }

private def jsonEscapeChar (c : Char) : String :=
  match c with
  | '"' => "\\\""
  | '\\' => "\\\\"
  | '\n' => "\\n"
  | '\r' => "\\r"
  | '\t' => "\\t"
  | _ => String.singleton c

private def jsonStr (s : String) : String :=
  "\"" ++ String.join (s.toList.map jsonEscapeChar) ++ "\""

private def boolStr (b : Bool) : String :=
  if b then "true" else "false"

private def resultToJson (r : CaseResult) : String :=
  "{" ++
    s!"\"name\": {jsonStr r.name}, " ++
    s!"\"expectNoNTA\": {boolStr r.expectNoNTA}, " ++
    s!"\"expectConsistent\": {boolStr r.expectConsistent}, " ++
    s!"\"expectSC\": {boolStr r.expectSC}, " ++
    s!"\"observedNoNTA\": {boolStr r.observedNoNTA}, " ++
    s!"\"observedConsistent\": {boolStr r.observedConsistent}, " ++
    s!"\"observedSC\": {boolStr r.observedSC}, " ++
    s!"\"witnessNoNTA\": {r.witnessNoNTA}, " ++
    s!"\"witnessConsistent\": {r.witnessConsistent}, " ++
    s!"\"witnessSC\": {r.witnessSC}, " ++
    s!"\"enumeratedPairs\": {r.enumeratedPairs}, " ++
    s!"\"outcomePairs\": {r.outcomePairs}, " ++
    s!"\"pass\": {boolStr r.pass}" ++
  "}"

private def printHelp : IO Unit := do
  IO.println "rc11_litmus: Executable RC11 (rf, mo) enumerator for LeanVirtio.Memory.RC11"
  IO.println "Usage: rc11_litmus [--check | --json | --help]"

private def padRight (s : String) (w : Nat) : String :=
  if s.length >= w then s
  else s ++ String.ofList (List.replicate (w - s.length) ' ')

private def renderTable (results : List CaseResult) : IO Unit := do
  IO.println "Name                 | NoNTA | RC11  | SC    | Witnesses(N/R/S) | Pairs | Status"
  IO.println "---------------------+-------+-------+-------+------------------+-------+-------"
  for r in results do
    let vStr (b : Bool) := if b then "allow" else "forbd"
    let status := if r.pass then "PASS" else "FAIL"
    let wSummary := padRight s!"{r.witnessNoNTA}/{r.witnessConsistent}/{r.witnessSC}" 16
    let pSummary := padRight s!"{r.enumeratedPairs}" 5
    IO.println
      s!"{padRight r.name 20} | {vStr r.observedNoNTA} | {vStr r.observedConsistent} | {vStr r.observedSC} | {wSummary} | {pSummary} | {status}"

end Tooling.Litmus

open Tooling.Litmus

def main (args : List String) : IO UInt32 := do
  if args.contains "--help" || args.contains "-h" then
    printHelp
    return 0
  if args.any fun a => a != "--json" && a != "--check" then
    IO.eprintln s!"unknown arguments: {args}"
    printHelp
    return 2
  let results := LeanVirtio.Memory.RC11.Litmus.allLitmusCases.map evaluateCase
  let total := results.length
  let passed := (results.filter fun r => r.pass).length
  if args.contains "--json" then
    let items := String.intercalate ",\n    " (results.map resultToJson)
    IO.println "{"
    IO.println "  \"schema\": \"rc11_litmus_v1\","
    IO.println s!"  \"total\": {total},"
    IO.println s!"  \"passed\": {passed},"
    IO.println s!"  \"results\": [\n    {items}\n  ]"
    IO.println "}"
  else
    renderTable results
    IO.println s!"Summary: {passed}/{total} RC11 litmus enumeration checks passed."
  return if passed == total then 0 else 1
