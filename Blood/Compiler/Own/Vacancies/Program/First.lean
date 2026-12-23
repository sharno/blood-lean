import Blood.Compiler.Own.Vacancies.Program.Block

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Imports}

/-- Drop the loop variable at the end of each iteration. -/
def firstLoop (lib : Imports) (v : Row) (env : Environment Value changedArgs) :=
  unbind (firstStep.run (runtime lib) 0 (v, env))

theorem first_step (ok : Comparisons lib) (f : Frame) (xs : List Row) (flag : Bool) (v : Row) :
    firstLoop lib v (flag, f.args xs) =
      if contains xs v.key then some (.normal, flag, f.args xs)
      else (appendOne xs v).map fun ys => (.normal, true, f.args ys) := by
  simp [firstLoop, firstStep, duplicate, rows, Frame.args, Stmt.run,
    Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get,
    Ref.set, runtime, meaning, unary, binary, literal, invoke, ok.same, act, Frame.read,
    Frame.modify, unbind, thenDo, any_same]
  cases contains xs v.key <;> cases appendOne xs v <;> rfl

theorem first_appends (ok : Comparisons lib) (f : Frame) :
    Appends (firstLoop lib) (fun xs flag => (flag, f.args xs)) [] id := by
  constructor
  · intro xs _ flag v hit
    left
    rw [first_step ok]
    exact ite_eq_left hit
  · intro xs _ room flag v miss
    rw [first_step ok]
    change contains xs v.key = false at miss
    simp [miss, appendOne, room]

theorem run_first (ok : Comparisons lib) (f : Frame) (xs : List Row)
    (room : xs.length + f.src.length < 2^64) :
    first.run (runtime lib) 0 (false, f.args xs) =
      some (.returned (decide (merge xs f.src ≠ xs)), decide (merge xs f.src ≠ xs),
        f.args (merge xs f.src)) := by
  have loop := (first_appends ok f).loop xs f.src false List.nil_prefix room
  simp only [List.map_id, Bool.false_or] at loop
  rw [first, Stmt.run, Stmt.run]
  simp [Prove.Source.Typed.Term.eval, read, ref, resolve, Ref.get, Frame.args, runtime, meaning]
  erw [loop]
  rfl

end Blood.Compiler.Own.Vacancies.Program
