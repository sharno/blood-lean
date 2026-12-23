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
theorem run_reduce (linked : Linked imp) (g : Groups) (cap : g.size < 2^64) :
    reduce.run (runtime lib imp) 0 (buffers g xs ys) =
      some (.normal, buffers g.clean g.clean.emit ys) := by
  have fit := Nat.lt_of_le_of_lt g.size_clean cap
  have reserve := run_capacity (lib := lib) (xs := xs) (ys := ys) g.clean fit
  have emitAll := run_emit (lib := lib) (imp := imp) (xs := xs) (ys := ys) g.clean fit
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
    have run := run_collect (lib := lib) linked cap
    rw [run_reduce linked _ (by rw [Groups.size_collect, List.length_append]; exact cap)] at run
    simp only [merge, Routine.exec, Stmt.run, Prove.Source.Typed.Term.eval, read,
      resolve, runtime, meaning, items, Option.bind_eq_bind, Option.bind_some]
    erw [run]
    rfl

end Blood.Compiler.Signature.Sources.Program
