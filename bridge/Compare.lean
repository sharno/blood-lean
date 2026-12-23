import Blood.Compiler.Machine
import Tests.Fixtures
import Tests.SourceText
import Tests.MoreGraphs
import Lean.Data.Json

/-! See bridge/README.md for the command. Expected results
come from executing the exported graph. The native test package reuses the
same Blood definitions as the compiler probe. -/
open Blood.Compiler Blood.Compiler.Fixtures Blood.Compiler.Machine

namespace Compare

/-- Corresponding invocations in Blood and the model. -/
structure Case where
  /-- Name in the compiler exporter. -/
  name : String
  /-- The compiler output for that name. -/
  graph : Body
  /-- One self-contained invocation. -/
  expr : String
  /-- Formal arguments in the machine. -/
  inputs : Memory

private def zeros : Memory := ⟨fun _ => 0, fun _ => 0⟩

private def unary (name : String) (graph : Body) (x : Nat) : Case :=
  ⟨name, graph, s!"{name}({x}u64)", zeros.write (slot 0) x⟩

private def binary (name : String) (graph : Body) (xy : Nat × Nat) : Case :=
  ⟨name, graph, s!"{name}({xy.1}u64, {xy.2}u64)",
    (zeros.write (slot 0) xy.1).write (slot 1) xy.2⟩

private def readAt (i : Nat) : Case :=
  let m : Memory := ⟨fun a => match a.root, a.steps with
    | .local 0, [.index n] => if n.position = 0 then 4 else 9
    | .local 1, [] => i
    | _, _ => 0, fun _ => 2⟩
  ⟨"sliceRead", sliceRead, s!"sliceRead([4u64, 9u64], {i}u64)", m⟩

private def extraCases (row : Blood.Scalar.Definition × Body) : List Case :=
  let (f, graph) := row
  let edge := modulus - 1
  match f.abi with
  | .unary => [0, 1, edge].map (unary f.name graph)
  | .binary => [(0, 1), (9, 3), (2, 5), (edge, 2), (edge, 64), (1, 0)].map (binary f.name graph)
  | .slice => [0, 1, 2, 3].map fun i =>
    let m : Memory := ⟨fun a => match a.root, a.steps with
      | .local 0, [.index n] => if n.position = 0 then 1 else if n.position = 1 then 0 else 3
      | .local 1, [] => i
      | _, _ => 0, fun _ => 3⟩
    ⟨f.name, graph, s!"{f.name}([1u64, 0u64, 3u64], {i}u64)", m⟩

private def cases : List Case :=
  let edge := modulus - 1
  let inputs := [0, 41, edge - 1, edge]
  inputs.map (unary "wrapped" wrapped) ++
  inputs.map (unary "checkedAdd" checkedAdd) ++
  [(0, 1), (122, 4), (edge, 1), (1, 0)].map (binary "quotient" quotient) ++
  [(5, 6), (42, 6), (3, 3), (0, edge)].map (binary "maximum" maximum) ++
  [(7, 2), (edge, 63), (2, 64)].map (binary "shifted" shifted) ++
  [0, 1, 2].map readAt ++ Blood.Scalar.Sample.more.flatMap extraCases

/-- A native test either asserts the exact value or deliberately reaches
a particular runtime trap. -/
inductive Expected where
  /-- Ordinary result. -/
  | normal (n : Nat)
  /-- Blood trap code. -/
  | trap (code : String)

private def expected (c : Case) : Except String Expected := do
  let some outcome := Machine.run c.graph 12 (start c.graph c.inputs)
    | throw s!"model stuck in {c.expr}"
  match Machine.observe outcome with
  | .running _ => throw s!"model still running in {c.expr}"
  | .value n => return .normal n
  | .trap .overflow => return .trap "integer_overflow"
  | .trap .shift => return .trap "shift_out_of_bounds"
  | .trap .zeroDivisor => return .trap "division_by_zero"
  | .trap (.bounds _) => return .trap "bounds_check"
  | .trap .explicit => throw s!"unclassified explicit trap in {c.expr}"

private def trial (i : Nat) (c : Case) : Except String (String × String × Expected) := do
  let want ← expected c
  let name := s!"probe_{i}"
  let body := match want with
    | .normal n => s!"assert {c.expr} == {n}u64"
    | .trap _ => s!"let _ = {c.expr}"
  return ("probe." ++ name, "test \"" ++ name ++ "\" { " ++ body ++ " }", want)

-- A case in the export table is a single pair of string literals. Decode
-- the source string, including line escapes, before compiling it normally.
private def source (lines : List String) (name : String) : Except String String := do
  let key := "(\"" ++ name ++ "\", "
  let [line] := lines.filter (·.startsWith key) | throw s!"expected exactly one source for {name}"
  unless line.endsWith ")," do throw s!"malformed source for {name}"
  let json ← Lean.Json.parse ((line.dropPrefix key).dropEnd 2).toString
  Lean.fromJson? json

private structure ObservationRow where
  engine : String
  stop : String
  ran : Nat
  detail : String
deriving Lean.FromJson

private structure Choice where
  name : String
  observation : ObservationRow
deriving Lean.FromJson

private structure Report where
  choices : List Choice
  executed : Nat
  skipped : Nat
  refused : Nat
  failed : Nat
deriving Lean.FromJson

private def agrees (want : Expected) (got : ObservationRow) : Bool :=
  got.engine == "native" && got.ran == 1 &&
  match want with
  | .normal _ => got.stop == "Complete"
  | .trap code => got.stop == "Failed" && got.detail.startsWith ("blood trap: " ++ code ++ " ")

private def comparison (compiler : String) (dir : System.FilePath) : IO Unit := do
  let lines := (← IO.FS.readFile "bridge/lean_export_tests.blood").splitOn "\n"
  let rows := lines.map (·.trimAscii.toString)
  let originals := Blood.Scalar.Sample.definitions ++ Blood.Scalar.Sample.more.map Prod.fst
  let definitions ← originals.mapM fun f => do
    let actual ← IO.ofExcept (source rows f.name)
    unless actual == f.probe do
      throw (IO.userError s!"compiler probe differs from the proved source for {f.name}")
    pure actual
  let trials ← IO.ofExcept (cases.mapIdxM trial)
  let tests := trials.map (·.2.1)
  let traps := trials.countP (fun t => match t.2.2 with | .trap _ => true | .normal _ => false)
  let program := String.intercalate "\n" (["namespace probe;"] ++ definitions ++ tests)
  IO.FS.writeFile (dir / "package.blood") "Package {\n    name: \"probe\"\n    version: \"0.1.0\"\n}\n"
  IO.FS.writeFile (dir / "cases.blood") (program ++ "\n")
  let result ← IO.Process.output {
    cmd := compiler
    cwd := some dir
    args := #["--json", "test", "--engine", "native", "--no-color"] }
  let report : Report ← match Lean.Json.parse result.stdout >>= Lean.fromJson? with
    | .ok report => pure report
    | .error err => throw (IO.userError s!"{err}\n{result.stdout.take 1400}\n{result.stderr}")
  for (name, stmt, want) in trials do
    let [test] := report.choices.filter (·.name == name)
      | throw (IO.userError s!"missing or repeated result for {stmt}")
    unless agrees want test.observation do
      throw (IO.userError s!"disagreement in {stmt}\n{test.observation.detail}")
  unless report.executed == trials.length && report.skipped == 0 && report.refused == 0 &&
      report.failed == traps && result.exitCode == (if traps == 0 then 0 else 1) do
    throw (IO.userError s!"unexpected test counts or exit status\n{result.stderr}")
  IO.println s!"Matched {trials.length - traps} values and {traps} traps."

end Compare

/-- Compare the compiler on PATH, or an explicit absolute executable path. -/
def main (args : List String) : IO Unit := do
  let compiler ← match args with
    | [] => pure "blood"
    | [path] => pure path
    | _ => throw (IO.userError "pass one Blood executable path")
  IO.FS.withTempDir (Compare.comparison compiler)
