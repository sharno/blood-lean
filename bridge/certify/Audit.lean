import Tests
import LeanExport.Basic
import Lean.Util.CollectAxioms
import Lean.Data.Json
import Lean.Elab.Command

/-! Enumerate by defining module, including private and compiler-generated
declarations that would disappear from a namespace-based search. -/
open Lean

private def projectModule (n : Name) : Bool :=
  n.getRoot == `Blood || n.getRoot == `Tests || n == `Revision

private def permitted : List Name := [`propext, `Classical.choice, `Quot.sound]

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames.filter projectModule
  let owner := fun name => (env.getModuleIdxFor? name).bind (fun idx => env.allImportedModuleNames[idx]?)
  let decls := env.constants.fold (fun xs name info =>
    if (owner name).any projectModule then info :: xs else xs) []
  let used ← decls.foldlM (fun seen info => do
    let axioms ← collectAxioms info.name
    let bad := axioms.filter (!permitted.contains ·)
    unless bad.isEmpty do
      throwError "unexpected dependencies of {info.name}: {bad}"
    return axioms.foldl (fun names n => if names.contains n then names else n :: names) seen)
    ([] : List Name)
  let roots := decls.filter (·.isTheorem)
  let some file ← IO.getEnv "BLOOD_LEAN_EXPORT" | throwError "missing export path"
  -- The command line cannot hold all private and generated names.
  -- Feed real Name values to the bundled exporter in one traversal.
  let order := (roots.map (·.name)).mergeSort Name.lt
  IO.FS.withFile file .write fun out =>
    IO.withStdout (IO.FS.Stream.ofHandle out) do
      LeanExport.dumpEnv env (some order)
  let entry := fun (info : ConstantInfo) => info.name.toString false
  let groups := roots.partition fun info => (owner info.name).any (·.getRoot == `Blood)
  let checks := groups.2.partition fun info => (owner info.name).any (·.getRoot == `Tests)
  let names := fun (xs : List ConstantInfo) => (xs.map entry).mergeSort
  IO.println (Json.mkObj [
    ("declarations", toJson decls.length),
    ("modules", toJson (modules.map (·.toString false)).toList.mergeSort),
    ("axioms", toJson (used.map (·.toString false)).mergeSort),
    ("blood", toJson (names groups.1)),
    ("tests", toJson (names checks.1)),
    ("revision", toJson (names checks.2))]).compress
