module

import Lake.CLI.Check
import Lean.Data.Json

/-!
Local export comparison using the pinned Lake APIs. This program checks exported
statements, definition records, and axiom dependencies. Kernel replay is a separate step.
-/

open Lean

private def primitiveNames : Array Name :=
  (#["Nat.add", "Nat.sub", "Nat.mul", "Nat.pow", "Nat.gcd", "Nat.div", "Nat.mod", "Nat.beq",
     "Nat.ble", "Nat.land", "Nat.lor", "Nat.xor", "Nat.shiftLeft", "Nat.shiftRight",
     "String.ofList", "Char.ofNat", "List", "eagerReduce", "Nat", "String", "String.mk",
     "Char", "optParam", "autoParam", "semiOutParam", "outParam"] : Array String).map String.toName

public def main (args : List String) : IO Unit := do
  let [configPath, definitionsPath, challengePath, solutionPath] := args
    | throw (IO.userError "usage: CompareProofExports <comparator.json> <definitions.json> <challenge.ndjson> <solution.ndjson>")
  let cfg ← IO.ofExcept <| Json.parse (← IO.FS.readFile configPath) >>= fromJson? (α := Lake.Check.Config)
  let audited ← IO.ofExcept <| Json.parse (← IO.FS.readFile definitionsPath) >>= fromJson? (α := Array String)
  let theorems := cfg.theorem_names.map String.toName
  let definitions := audited.map String.toName
  let axioms := cfg.permitted_axioms.map String.toName
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk challengePath .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk solutionPath .read)
  IO.ofExcept <| Lake.Check.compareAt challenge solution (theorems ++ axioms) #[] primitiveNames
  IO.ofExcept <| Lake.Check.checkAxioms solution theorems definitions axioms
  for name in definitions do
    let some expected := challenge.constMap[name]?
      | throw (IO.userError s!"Missing definition record in challenge: {name}")
    unless solution.constMap[name]? == some expected do
      throw (IO.userError s!"Different definition record in solution: {name}")
  IO.println s!"Export comparison PASS: {theorems.size} statements, {definitions.size} exact definition records, and axiom allowlist"
