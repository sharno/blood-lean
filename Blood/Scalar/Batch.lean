import Blood.Scalar.Read
import Blood.Scalar.Validate

/-! A replayable certificate for a whole file of exports. The input is
parsed by Lean, separately from both compiler invocations. Coverage of
the source, graph rows and emitted definitions is checked explicitly. -/
namespace Blood.Scalar.Batch

/-- Calls keep all exports reachable during IR generation. The proof
does not execute this driver or ascribe source semantics to it. -/
private def keep (d : Definition) : String :=
  let args := match d.abi with
    | .unary => "1u64"
    | .binary => "6u64, 2u64"
    | .slice => "[1u64, 0u64], 0u64"
  "    let _ = " ++ d.name ++ "(" ++ args ++ ")\n"

/-- The complete source used in the backend compilation. -/
def program (defs : List Definition) : String :=
  Read.render defs ++ "pub fn main() {\n" ++ String.join (defs.map keep) ++ "    ()\n}\n"

/-- The list of exported symbols in the package. -/
def manifest (defs : List Definition) : String :=
  "Package {\n    name: \"probe\"\n    version: \"0.1.0\"\n    ffi: Ffi { symbols: [" ++
    String.intercalate ", " (defs.map (fun d => "\"" ++ d.name ++ "\"")) ++ "] }\n}\n"

/-- Plain records consumed by the compiler test harness. Names and
declarations are separated by a newline, records by a blank line. -/
def probes (defs : List Definition) : String :=
  String.intercalate "\n" (defs.map (fun d => d.name ++ "\n" ++ d.probe ++ "\n"))

/-- Named checked graphs in the order printed by the probe. -/
abbrev Graphs := List (String × Compiler.Body)

/-- The complete set of inputs for a batch proof. -/
structure Files where
  /-- Original canonical exports. -/
  source : String
  /-- Full input to the backend including a small driver. -/
  compiled : String
  /-- Blood package declaration with the exported names. -/
  packageText : String
  /-- Individual definitions passed to the compiler probe. -/
  probed : String
  /-- Selected LLVM definitions byte for byte. -/
  ir : String
  /-- Graph transcript decoded as named terms. -/
  graphs : Graphs
  /-- LLVM syntax in extraction order. -/
  functions : List LLVM.Function

/-- Recover the bijection by name and reject an incompatible ABI. -/
def assemble (files : Files) : Option (List Translation) := do
  let defs ← Read.parse files.source
  defs.mapM fun src => do
    let body ← files.graphs.lookup src.name
    let target ← files.functions.find? (·.name == src.name)
    if signature : src.abi = target.abi then
      return ⟨src, body, target, signature⟩
    else none

/-- The exact checked-body row consumed by a translation. -/
def row (t : Translation) := (t.src.name, t.ir)

/-- The proof checks even the input strings sent to the two compiler
invocations. Extra, missing or repeated definitions cannot be ignored. -/
def check (budget : Budget) (files : Files) (ts : List Translation) : Bool :=
  let defs := ts.map Translation.src
  decide (Read.parse files.source = some defs) &&
    program defs == files.compiled && manifest defs == files.packageText &&
    probes defs == files.probed &&
    decide (ts.map row = files.graphs) &&
    decide ((ts.map Translation.dst).Perm files.functions) &&
    String.join (files.functions.map LLVM.Function.render) == files.ir &&
    ts.all (Translation.check budget)

/-- An exact, nonempty file validation under the bridge's transcription
assumptions. The final field quantifies over every source function. -/
structure Certified (budget : Budget) (files : Files) (ts : List Translation) : Prop where
  /-- Source parsing succeeds. -/
  parsed : Read.parse files.source = some (ts.map Translation.src)
  /-- The definitions reproduce the entire input. -/
  spelling : Read.render (ts.map Translation.src) = files.source
  /-- A source file must contain at least one export. -/
  nonempty : ts ≠ []
  /-- An export name identifies just one source definition. -/
  unique : ((ts.map Translation.src).map Definition.name).Nodup
  /-- Backend source agreement. -/
  driver : program (ts.map Translation.src) = files.compiled
  /-- Public names agree with the package. -/
  exports : manifest (ts.map Translation.src) = files.packageText
  /-- Every graph probe contains the corresponding definition. -/
  inputs : probes (ts.map Translation.src) = files.probed
  /-- All and only the checked graph rows. -/
  rows : ts.map row = files.graphs
  /-- All emitted functions, with multiplicity. -/
  emitted : (ts.map Translation.dst).Perm files.functions
  /-- The selected target text includes every represented instruction. -/
  printed : String.join (files.functions.map LLVM.Function.render) = files.ir
  /-- Every triple agrees on all inputs. -/
  valid : ∀ t ∈ ts, t.ValidAt budget

theorem correct {files : Files} {budget : Budget} {ts : List Translation}
    (ok : check budget files ts = true) : Certified budget files ts := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨parsed, driver⟩, exports⟩, inputs⟩, graphs⟩, emitted⟩, ir⟩, checks⟩ := ok
  obtain ⟨spelling, nonempty, unique⟩ := Read.exact_input parsed
  exact ⟨parsed, spelling, fun eq => nonempty (by rw [eq, List.map_nil]), unique, driver,
    exports, inputs, graphs, emitted, ir, fun t member => Translation.correct (checks t member)⟩

/-- One decision to replay in the kernel, with no external code execution. -/
def verify (budget : Budget) (files : Files) : Bool :=
  (assemble files).any (check budget files)

/-- The validator supplies its own translation witnesses. -/
theorem verified {files : Files} {budget : Budget} (ok : verify budget files = true) :
    ∃ ts, Certified budget files ts := by
  simp only [verify, Option.any_eq_true] at ok
  obtain ⟨ts, _, accepted⟩ := ok
  exact ⟨ts, correct accepted⟩

end Blood.Scalar.Batch
