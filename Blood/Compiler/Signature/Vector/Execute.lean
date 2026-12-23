import Blood.Compiler.Signature.Vector.Scan

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)
open Prove.Source.Typed.Control (unbind thenDo)

variable {eq : Equality} {lib : Calls} {sorter : Sorter} {imports : Imports}
    {f : Form} (job : Job f)

/-- The complete parameter values that remain on entry and return. -/
abbrev args (ps moved : List ParamPath) : Env (params f) :=
  (ps, job.argument moved, ())

/-- Entering the range uses the sorted table at the original length. -/
theorem sorted_range (ok : Code.Comparisons lib)
    (ps : List ParamPath) (cap : job.reserved + ps.length < 2^64) :
    let out := Compact.normalize job.mode ps
    unbind (unbind ((compactRange f).run (runtime eq lib sorter imports) ps.length
      (state ps.length 0 [] (sort ps) (job.argument [])))) =
      some (.normal, ps.length, out.kept, job.argument out.moved, ()) := by
  have length := (sorted ps).perm.length_eq
  have run := run_range (eq := eq) (sorter := sorter) (imports := imports)
    ok job (sort ps) (by rwa [length])
  rw [length] at run
  exact run

/-- The local declarations and the sorted table reach the same final
state as the pure model, including early returns at lengths 0 and 1. -/
theorem exec_compact (ok : Code.Ordered lib) (sorts : Sorts sorter)
    (ps : List ParamPath) (cap : job.reserved + ps.length < 2^64) :
    let out := Compact.normalize job.mode ps
    (compact f).exec (runtime eq lib sorter imports) ps.length (args job ps []) =
      some (args job out.kept out.moved) := by
  by_cases small : ps.length ≤ 1
  · match ps with
    | [] => rfl
    | [_] => rfl
    | _ :: _ :: _ => simp at small
  have scan := sorted_range (eq := eq) (sorter := sorter) (imports := imports)
    job ok.toComparisons ps cap
  rw [Prove.Source.Typed.Control.Routine.exec]
  unfold compact
  simp [Stmt.run, Prove.Source.Typed.Term.eval, Code.read, slot, Slot.get, Slot.set,
    resolve, Ref.get, runtime, meaning, Code.unary, Code.binary, Code.literal,
    mutate, thenDo, args, small, sorts.exact ok]
  erw [scan]
  rfl

end Blood.Compiler.Signature.Vector
