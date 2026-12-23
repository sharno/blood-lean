import Blood.Compiler.Signature.Sources.Program.Batch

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

/-- A collection loop that appends one projected origin per input,
preserving the rest of its environment. -/
theorem buildRow {α σ β : Type} (step : α → (List Origin × σ) → Outcome (List Origin × σ) β)
    (f : α → Origin) (env : σ)
    (one : ∀ x row, row.length + 1 < 2^64 →
      step x (row, env) = some (.normal, row ++ [f x], env))
    (xs : List α) (row : List Origin) (cap : row.length + xs.length < 2^64) :
    forList step xs (row, env) = some (.normal, row ++ xs.map f, env) := by
  induction xs generalizing row with
  | nil => simp [forList]
  | cons x xs ih =>
    rw [List.length_cons] at cap
    have bound : (row ++ [f x]).length + xs.length < 2^64 := by
      rw [List.length_append, List.length_singleton]
      omega
    rw [forList, one x row (by omega)]
    simpa [resume] using ih (row ++ [f x]) bound

variable {lib : Code.Calls} {imp : Imports} {Γ : Scope} {r : Option Kind}

/-- Execution of a path-bearing output statement, dropping the loop variable. -/
def fromPath (lib : Code.Calls) (imp : Imports) (tag : Tag) (p : ParamPath)
    (env : List Origin × Env Γ) : Outcome (List Origin × Env Γ) (Output Value r) :=
  unbind ((emitPath (r := r) (Γ := Γ) tag).run (runtime lib imp) 0 (p, env))

theorem map_paths (tag : Tag) (env : Env Γ) (xs : List ParamPath) (row : List Origin)
    (cap : row.length + xs.length < 2^64) :
    forList (fromPath (r := r) (Γ := Γ) lib imp tag) xs (row, env) =
      some (.normal, row ++ xs.map tag.make, env) := by
  refine buildRow _ tag.make env ?_ xs row cap
  intro x out fit
  simp [fromPath, emitPath, Stmt.run, unbind, Prove.Source.Typed.Term.eval,
    read, ref, Ref.get, Ref.set, resolve, runtime, meaning, mutate, append,
    Vector.appendOne, fit]

/-- Execution of a service output statement, dropping the loop variable. -/
def fromSlot (lib : Code.Calls) (imp : Imports) (s : Service) (env : Env output) :
    Outcome (Env output) Unit :=
  unbind (emitService.run (runtime lib imp) 0 (s, env))

theorem map_services (env : Env groups) (xs : List Service) (row : List Origin)
    (cap : row.length + xs.length < 2^64) :
    forList (fromSlot lib imp) xs (row, env) =
      some (.normal, row ++ xs.map Origin.scopedService, env) := by
  refine buildRow (fromSlot lib imp) Origin.scopedService env ?_ xs row cap
  intro x out fit
  simp [fromSlot, emitService, Stmt.run, unbind, Prove.Source.Typed.Term.eval,
    read, ref, Ref.get, Ref.set, resolve, runtime, meaning, mutate, append,
    Vector.appendOne, fit]

theorem run_params (xs : List ParamPath) (cap : xs.length < 2^64) :
    params.run (runtime lib imp) 0 (xs, ()) = some (xs.map Origin.storage) := by
  have run := map_paths (lib := lib) (imp := imp) (r := some .origins)
    (Γ := [("paths", .paths)]) .storage (xs, ()) xs [] (by simpa)
  rw [List.nil_append] at run
  simp only [Routine.run, params, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve,
    runtime, meaning, items, Option.bind_eq_bind, Option.bind_some]
  erw [run]
  rfl

end Blood.Compiler.Signature.Sources.Program
