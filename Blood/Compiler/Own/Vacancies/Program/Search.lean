import Blood.Compiler.Own.Vacancies.Program.First

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Imports} {i : Nat} {xs : List Row} {old : Row}

/-- The selected block and retained length remain in the outer scope. -/
def markEnv (f : Frame) (xs : List Row) (i prior : Nat) (flag : Bool) :
    Environment Value markArgs := (i, prior, flag, f.args xs)

/-- Source iteration while considering a particular destination row. -/
def searchLoop (lib : Imports) (v : Row) (env : Environment Value searchArgs) :=
  unbind (searchStep.run (runtime lib) 0 (v, env))

theorem search_step (ok : Comparisons lib) (f : Frame) (hit : xs[i]? = some old)
    (n : Nat) (flag found : Bool) (v : Row) :
    searchLoop lib v (false, found, markEnv f xs i n flag) =
      some (if v.key.slot == old.key.slot then
        (if v.maybe then .stop else .normal, v.maybe, true, markEnv f xs i n flag)
      else (.normal, false, found, markEnv f xs i n flag)) := by
  simp [searchLoop, searchStep, matchesSlot, rows, markEnv, Frame.args, Stmt.run,
    Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get,
    Ref.set, runtime, meaning, unary, binary, literal, invoke, ok.slot, Frame.read, hit,
    thenDo]
  rw [show Slot.mk old.key.slot.path old.key.slot.indices = old.key.slot from rfl]
  split <;> cases v.maybe <;> rfl

theorem search_loop (ok : Comparisons lib) (f : Frame) (hit : xs[i]? = some old)
    (n : Nat) (flag found : Bool) (src : List Row) :
    forList (searchLoop lib) src (false, found, markEnv f xs i n flag) =
      some (.normal, uncertain src old.key.slot, found || present src old.key.slot,
        markEnv f xs i n flag) := by
  induction src generalizing found with
  | nil => simp [forList, uncertain, present]
  | cons v vs ih =>
    rw [forList, search_step ok f hit]
    cases eq : (v.key.slot == old.key.slot) <;> cases h : v.maybe <;>
      simp [resume, ih, uncertain, present, eq, h]

/-- The result of a flagged write to a single row, with the rest of
the table including other blocks unchanged. -/
theorem mark_write (f : Frame) (hit : xs[i]? = some old) :
    modifyBlock (f.blocks xs) f.front.length (setFlag · i true) =
      some (f.blocks (xs.set i { old with maybe := true })) := by
  rw [Frame.modify]
  simp [setFlag, hit]

/-- The old row is known to be definite when the scan starts. -/
theorem run_search (ok : Comparisons lib) (f : Frame) (hit : xs[i]? = some old)
    (n : Nat) (flag : Bool) :
    search.run (runtime lib) 0 (false, false, markEnv f xs i n flag) =
      some (.normal, uncertain f.src old.key.slot, present f.src old.key.slot,
        if definite f.src old.key.slot then markEnv f xs i n flag
        else markEnv f (xs.set i { old with maybe := true }) i n true) := by
  rw [search, Stmt.run, Stmt.run]
  simp [Prove.Source.Typed.Term.eval, read, ref, resolve, Ref.get, markEnv, Frame.args, runtime,
    meaning]
  erw [search_loop ok f hit]
  cases hp : present f.src old.key.slot <;> cases hu : uncertain f.src old.key.slot <;>
    simp [Stmt.run, Prove.Source.Typed.Term.eval, Ref.get, Ref.set, runtime, meaning,
      act, thenDo, markEnv, Frame.args, unary, literal, definite, hp, hu, mark_write f hit]

end Blood.Compiler.Own.Vacancies.Program
