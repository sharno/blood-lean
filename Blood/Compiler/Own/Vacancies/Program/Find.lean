import Blood.Compiler.Own.Vacancies.Program.Mark

namespace Blood.Compiler.Own.Vacancies.Program
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine inject thenDo unbind resume forList forRange Exit)
open Signature.Vector (appendOne)

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

variable {lib : Imports} {i : Nat} {xs : List Row} {old : Row}

/-- Environment in the second pass. The original bound stays fixed
even when the destination table has already grown. -/
def addEnv (f : Frame) (xs : List Row) (n : Nat) (flag : Bool) (v : Row) :
    Environment Value addArgs := (v, n, flag, f.args xs)

/-- One indexed comparison under a borrowed source row. -/
def findLoop (lib : Imports) (i : Nat) (env : Environment Value findArgs) :=
  unbind (findStep.run (runtime lib) 0 (i, env))

theorem find_step (ok : Comparisons lib) (f : Frame) (hit : xs[i]? = some old)
    (n : Nat) (flag found : Bool) (v : Row) :
    findLoop lib i (found, addEnv f xs n flag v) =
      some (if old.key.slot == v.key.slot then
        (if old.maybe then .stop else .normal, !old.maybe, addEnv f xs n flag v)
      else (.normal, found, addEnv f xs n flag v)) := by
  simp [findLoop, findStep, matchesSlot, rows, addEnv, Frame.args, Stmt.run,
    Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, read, ref, resolve, Ref.get,
    Ref.set, runtime, meaning, unary, binary, literal, invoke, ok.slot, Frame.read, hit, thenDo]
  rw [show Slot.mk v.key.slot.path v.key.slot.indices = v.key.slot from rfl]
  split <;> cases old.maybe <;> rfl

theorem find_loop (ok : Comparisons lib) (f : Frame) (n : Nat) (flag found : Bool)
    (v : Row) (before rest extra : List Row) :
    forRange (findLoop lib) before.length rest.length
      (found, addEnv f (before ++ (rest ++ extra)) n flag v) =
      some (.normal, (found || present rest v.key.slot) && !uncertain rest v.key.slot,
        addEnv f (before ++ (rest ++ extra)) n flag v) := by
  induction rest generalizing before found with
  | nil => simp [forRange, uncertain, present]
  | cons old rest ih =>
    have hit : (before ++ ((old :: rest) ++ extra))[before.length]? = some old :=
      get_boundary before old (rest ++ extra)
    rw [List.length_cons, forRange, find_step ok f hit]
    have cont (b : Bool) := ih b (before ++ [old])
    simp only [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append] at cont
    cases eq : (old.key.slot == v.key.slot) <;> cases h : old.maybe <;>
      simp [resume, cont, uncertain, present, eq, h]

theorem find_prior (ok : Comparisons lib) (f : Frame) (prior : List Row) (pre : prior <+: xs)
    (flag : Bool) (v : Row) :
    forRange (findLoop lib) 0 prior.length (false, addEnv f xs prior.length flag v) =
      some (.normal, definite prior v.key.slot, addEnv f xs prior.length flag v) := by
  obtain ⟨extra, rfl⟩ := pre
  simpa [definite] using find_loop ok f prior.length flag false v [] prior extra

/-- Appending a row that is already uncertain skips the prefix entirely. -/
theorem run_find (ok : Comparisons lib) (f : Frame) (prior : List Row) (pre : prior <+: xs)
    (flag : Bool) (v : Row) (room : xs.length + 1 < 2^64) :
    find.run (runtime lib) 0 (false, addEnv f xs prior.length flag v) =
      some (.normal, (!v.maybe && definite prior v.key.slot),
        addEnv f (xs ++ [weaken prior v]) prior.length true v) := by
  rw [find, Stmt.run, Stmt.run]
  simp [Prove.Source.Typed.Term.eval, read, ref, resolve, Ref.get, addEnv, Frame.args, runtime,
    meaning, unary]
  cases h : v.maybe
  · simp only [↓reduceIte, Bool.not_false, Stmt.run,
      Prove.Source.Typed.Term.eval, Ref.get, literal, id, Option.bind_eq_bind, Option.bind_some,
      Nat.sub_zero]
    erw [find_prior ok f prior pre flag v]
    simp [Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, Ref.get,
      Ref.set, act, thenDo, addEnv, Frame.args, newRow, invoke, unary, Frame.modify,
      appendOne, room, weaken, h, read, ref, resolve, meaning, runtime]
  · simp [Stmt.run, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, Ref.get,
      Ref.set, act, thenDo, newRow, invoke, unary, literal, Frame.modify,
      appendOne, room, weaken, read, ref, resolve, meaning, h]

end Blood.Compiler.Own.Vacancies.Program
