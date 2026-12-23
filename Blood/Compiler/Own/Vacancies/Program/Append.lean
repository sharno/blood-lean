import Blood.Compiler.Own.Vacancies.Program.Find

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Imports}

/-- Iteration of the final pass, with the candidate local removed. -/
def addLoop (lib : Imports) (v : Row) (env : Environment Value priorArgs) :=
  unbind (addStep.run (runtime lib) 0 (v, env))

theorem add_step (ok : Comparisons lib) (f : Frame) (xs prior : List Row)
    (flag : Bool) (v : Row) :
    addLoop lib v (prior.length, flag, f.args xs) =
      if contains xs v.key then some (.skip, prior.length, flag, f.args xs)
      else unbind (unbind (find.run (runtime lib) 0 (false, addEnv f xs prior.length flag v))) := by
  simp [addLoop, addStep, duplicate, rows, Frame.args, Stmt.run,
    Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get,
    runtime, meaning, unary, binary, literal, invoke, ok.same, Frame.read, thenDo, any_same]
  cases contains xs v.key <;> rfl

theorem add_appends (ok : Comparisons lib) (f : Frame) (prior : List Row) :
    Appends (addLoop lib) (fun xs flag => (prior.length, flag, f.args xs)) prior (weaken prior) := by
  constructor
  · intro xs _ flag v hit
    right
    rw [add_step ok]
    exact ite_eq_left hit
  · intro xs pre room flag v miss
    change contains xs v.key = false at miss
    rw [add_step ok, miss, run_find ok f prior pre flag v room]
    rfl

/-- Marking leaves the length unchanged. Any subsequent append increases
it, so no earlier flag flip can be cancelled by a later insertion. -/
theorem change_eq (xs ys : List Row) :
    let prior := xs.map (weaken ys)
    (decide (prior ≠ xs) || decide (Vacancies.join xs ys ≠ prior)) =
      decide (Vacancies.join xs ys ≠ xs) := by
  intro prior
  have pre : prior <+: Vacancies.join xs ys := merge_prefix ..
  have len : prior.length = xs.length := List.length_map _
  by_cases eq : Vacancies.join xs ys = xs
  · have same : prior = xs := pre.eq_of_length_le (by simp [eq, len]) |>.trans eq
    simp [eq, same]
  · by_cases same : prior = xs <;> simp [same, eq]

/-- The two sequential passes, with their shared change flag. -/
theorem run_passes (ok : Comparisons lib) (f : Frame) (xs : List Row)
    (room : xs.length + f.src.length < 2^64) :
    passes.run (runtime lib) 0 (xs.length, false, f.args xs) =
      some (.returned (decide (Vacancies.join xs f.src ≠ xs)),
        xs.length, decide (Vacancies.join xs f.src ≠ xs), f.args (Vacancies.join xs f.src)) := by
  let prior := xs.map (weaken f.src)
  have later := (add_appends ok f prior).loop prior f.src (decide (prior ≠ xs))
    (List.prefix_refl _) (by simpa [prior] using room)
  have len : prior.length = xs.length := List.length_map _
  erw [len, change_eq xs f.src] at later
  rw [passes, Stmt.run, Stmt.run]
  simp [Prove.Source.Typed.Term.eval, read, ref, resolve, Ref.get, runtime, meaning, literal]
  erw [mark_all ok f xs]
  simp only [thenDo, Option.bind_eq_bind, Option.bind_some, Stmt.run]
  simp [Prove.Source.Typed.Term.eval, Ref.get, Frame.args]
  erw [later]
  rfl

end Blood.Compiler.Own.Vacancies.Program
