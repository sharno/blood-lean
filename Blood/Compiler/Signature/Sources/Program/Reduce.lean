import Blood.Compiler.Signature.Sources.Program.Emit

namespace Blood.Compiler.Signature.Sources.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Routine Alternatives unbind forList resume thenDo)
open Prove.Source.Typed (prepend)

set_option maxRecDepth 8192
set_option maxHeartbeats 3500000

variable {lib : Code.Calls} {imp : Imports} {xs ys : List Origin}

/-- The storage call may have appended many promoted paths to held.
The combined bound on kept and promoted paths keeps that append and
the next compaction in range. -/
theorem run_reduce {copied : Bool} (linked : Linked imp) (g : Groups)
    (cap : g.size + (if copied then 1 else 0) < 2^64) :
    reduce.run (runtime lib imp) 0 (buffers copied g xs ys) =
      some (.normal, buffers copied g.clean (finish g.clean copied) ys) := by
  have total := Nat.lt_of_le_of_lt (Nat.add_le_add g.size_clean (Nat.le_refl _)) cap
  have fit : g.clean.size < 2^64 := by omega
  have reserve := run_capacity (copied := copied) (lib := lib) (xs := xs) (ys := ys) g.clean fit
  have emitAll := run_emit (copied := copied) (lib := lib) (imp := imp) (xs := xs) (ys := ys) g.clean total
  unfold Groups.size at cap
  have own := linked.storage g.args (by omega)
  have held := linked.paths .through
    (g.args.held ++ (Compact.normalize .plain g.args.storage).moved) (by
      rw [List.length_append]
      have := Compact.normalize_length .plain g.args.storage
      omega)
  have slots := linked.paths .plain g.slots (by omega)
  have captures := linked.paths .plain g.captures (by omega)
  simp only [reduce, Stmt.run, thenDo, runtime, mutate, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  erw [own]
  simp only [Option.bind_some]
  erw [held]
  simp only [Option.bind_some]
  erw [slots]
  simp only [Option.bind_some]
  erw [captures]
  simp only [Option.bind_some, Prove.Source.Typed.Term.eval]
  erw [reserve]
  simp only [Option.bind_eq_bind, Option.bind_some, meaning]
  erw [emitAll]
  rfl

/-- The batch procedure's empty input branch has no normalization
obligation. The nonempty branch rebuilds from the concatenation. -/
theorem exec_merge (linked : Linked imp) (cap : xs.length + ys.length < 2^64) :
    merge.exec (runtime lib imp) 0 (xs, ys, ()) =
      some ((if ys = [] then xs else normalize (xs ++ ys)), ys, ()) := by
  cases ys with
  | nil => rfl
  | cons y ys =>
    let row := xs ++ y :: ys
    let copied := decide (Origin.copiedReadOnly ∈ row)
    have bound : (Groups.collect row).size + (if copied then 1 else 0) < 2^64 := by
      simp only [copied, decide_eq_true_eq]
      exact Nat.lt_of_le_of_lt (Groups.size_with_marker row) (by
        rw [show row = xs ++ y :: ys from rfl, List.length_append]
        exact cap)
    have run := run_collect (lib := lib) (copied := copied) linked cap
    rw [run_reduce linked _ bound] at run
    simp only [merge, Routine.exec, Stmt.run, Prove.Source.Typed.Term.eval, read,
      resolve, runtime, meaning, items, Option.bind_eq_bind, Option.bind_some]
    have marker : (if decide (Origin.copiedReadOnly ∈ xs) then some (decide (.copiedReadOnly ∈ xs))
        else some (decide (Origin.copiedReadOnly ∈ y :: ys))) = some copied := by
      by_cases h : Origin.copiedReadOnly ∈ xs <;> simp [copied, row, h]
    erw [marker]
    simp only [Option.bind_some]
    erw [run]
    rfl

end Blood.Compiler.Signature.Sources.Program
