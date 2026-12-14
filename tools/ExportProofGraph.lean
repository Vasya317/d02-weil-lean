import Lean

open Lean

private structure ProofNode where
  name : String
  moduleName : Option String
  isAxiom : Bool
  dependencies : Array String

private instance : ToJson ProofNode where
  toJson node := Json.mkObj [
    ("name", toJson node.name),
    ("module", toJson node.moduleName),
    ("axiom", toJson node.isAxiom),
    ("dependencies", toJson node.dependencies)]

/-- Traverse the declarations referenced by the type or body of each root. -/
private def reachable (env : Environment) (roots : Array Name) : IO (Array ProofNode) := do
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut nodes := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    let some info := env.find? name
      | throw (IO.userError s!"Unknown declaration: {name}")
    seen := seen.insert name
    let dependencies := info.getUsedConstantsAsSet.toArray.qsort Name.quickLt
    pending := pending ++ dependencies
    let origin := (env.getModuleIdxFor? name).map fun idx => env.header.moduleNames[idx.toNat]!.toString
    let isAxiom := match info with | .axiomInfo _ => true | _ => false
    nodes := nodes.push {
      name := name.toString
      moduleName := origin
      isAxiom := isAxiom
      dependencies := dependencies.map Name.toString
    }
  return nodes.qsort (fun a b => a.name < b.name)

def main (args : List String) : IO Unit := do
  let [moduleName, rootsFile, output] := args
    | throw (IO.userError "usage: ExportProofGraph <module> <roots.json> <output.json>")
  let roots ← IO.ofExcept <| Json.parse (← IO.FS.readFile rootsFile) >>= fromJson? (α := Array String)
  if roots.isEmpty || roots.toList.eraseDups.length != roots.size then
    throw (IO.userError "Proof roots must be nonempty and distinct")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := moduleName.toName}] {}
  let nodes ← reachable env (roots.map String.toName)
  let edgeCount := nodes.foldl (fun total node => total + node.dependencies.size) 0
  let report := Json.mkObj [
    ("schema", toJson "lean-companion-proof-dependencies-v1"),
    ("import", toJson moduleName),
    ("roots", toJson roots),
    ("node_count", toJson nodes.size),
    ("edge_count", toJson edgeCount),
    ("nodes", toJson nodes)]
  IO.FS.writeFile output (report.compress ++ "\n")
  IO.println s!"Proof graph: {roots.size} roots, {nodes.size} declarations, {edgeCount} direct dependencies"
