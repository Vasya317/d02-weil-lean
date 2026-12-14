module

import LeanExport.Parse

/-!
Check a target-specific Lean export against the fixed export on the same side.
The comparison covers declaration bodies as well as types.
-/

open Lean

private def loadExport (path : String) : IO LeanExport.ExportedEnv :=
  IO.FS.withFile path .read fun handle =>
    LeanExport.parseStream (.ofHandle handle)

public def main (args : List String) : IO Unit := do
  let fullPath :: files := args
    | throw (IO.userError "usage: CompareExportSubset full.ndjson theorem subset.ndjson [theorem subset.ndjson ...]")
  unless !files.isEmpty && files.length % 2 == 0 do
    throw (IO.userError "expected one or more theorem and subset path pairs")
  let full ← loadExport fullPath
  let rec comparePairs : List String → IO Unit
    | target :: path :: rest => do
      let subset ← loadExport path
      match subset.constMap[target.toName]? with
      | some (.thmInfo _) => pure ()
      | _ => throw (IO.userError s!"Subset is missing theorem {target}: {path}")
      for (name, info) in subset.constMap.toList do
        unless full.constMap[name]? == some info do
          throw (IO.userError s!"Declaration {name} differs from the fixed export: {path}")
      IO.println s!"Exact export subset PASS: {target}, {subset.constMap.size} declarations"
      comparePairs rest
    | _ => pure ()
  comparePairs files
