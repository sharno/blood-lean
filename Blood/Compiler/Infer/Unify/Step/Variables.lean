import Blood.Compiler.Infer.Unify.Step.Views

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Unify.Source (read)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Guard)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty)

/-- Test the left head, retaining the variable ID if present. -/
theorem expected_variable :
    Guard.eval (runtime lib).toMeaning (f.loaded s m a b)
      (.matchTag (read "na") (.variable "va")) = some ((variableOf a).map (·, ())) := rfl

/-- The right variable is looked up in the outer scope on a left miss. -/
theorem supplied_variable :
    Guard.eval (runtime lib).toMeaning (f.loaded s m a b)
      (.matchTag (read "nb") (.variable "vb")) = some ((variableOf b).map (·, ())) := rfl

/-- A successful first match shifts every outer binding by one. -/
theorem second_variable (v : Var) :
    Guard.eval (runtime lib).toMeaning (Γ := ("va", Source.Kind.var) :: rows) (v, f.loaded s m a b)
      (.matchTag (read "nb") (.variable "vb")) = some ((variableOf b).map (·, ())) := rfl

theorem variables_run : observe fromRows (variables.run (runtime lib) 0 (f.loaded s m a b)) =
    operation lib f.goal s m (onVariables f.goal a b) := by
  rw [variables, Fallible.run, expected_variable, onVariables]
  cases left : variableOf a with
  | some v =>
    dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, prepend]
    rw [project_local, leftVar, Fallible.run, second_variable]
    cases right : variableOf b with
    | some w =>
      dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, prepend, operation]
      rw [project_local]
      exact propagation lib _ _ _ _ (reuse m) (fun x => (w, v, f.loaded x.2 m a b)) rfl
        (fun _ => rfl) (fun _ => rfl)
    | none =>
      dsimp only [Option.map_none, Option.bind_eq_bind, Option.bind_some, operation]
      exact propagation lib _ _ _ _ (reuse m) (fun x => (v, f.loaded x.2 m a b)) rfl
        (fun _ => rfl) (fun _ => rfl)
  | none =>
    dsimp only [Option.map_none, Option.bind_eq_bind, Option.bind_some]
    rw [Fallible.run, supplied_variable]
    cases right : variableOf b with
    | none => exact views_run lib f s m a b
    | some w =>
      dsimp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, prepend, operation]
      rw [project_local]
      exact propagation lib _ _ _ _ (reuse m) (fun x => (w, f.loaded x.2 m a b)) rfl
        (fun _ => rfl) (fun _ => rfl)

end Blood.Compiler.Infer.Unify.Step
