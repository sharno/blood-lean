import Blood.Compiler.Infer.Unify.Step.Cache

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Unify.Source (seen meaning select)
open Prove.Source (Ref)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty)

/-- Spend only for exact comparisons. A failed import is distinguishable
from refusing to memoize this pair. -/
def allow (lib : Library) (m : Memo) (rel : Types.Rel) : Option (Bool × Memo) :=
  if rel = .exact then lib.spend m else some (false, m)

/-- Project separately the key creation, the effectful condition
and the early return. -/
def consult (lib : Library) (s : State) (m : Memo) (g : Goal) : Option Result := do
  let (use, next) ← allow lib m g.rel
  tryPair lib s next g use

theorem charge_run :
    charge.run (runtime lib) 0 (f.pair, f.loaded s m a b) = do
      let (use, next) ← allow lib m f.goal.rel
      return (.value use, f.pair, f.loaded s next a b) := by
  have spend : (runtime lib).act (Γ := ("pair", .pair) :: rows) (.spend seen)
      (f.pair, f.loaded s m a b) = (do
        let (use, next) ← lib.spend m
        return (use, f.pair, f.loaded s next a b)) := rfl
  rw [charge, Fallible.run, spend, allow]
  obtain ⟨⟨ns, sigs, x, y, rel⟩, pair⟩ := f
  cases rel <;> cases h : lib.spend m <;> rfl

theorem structural_run : observe fromRows (structural.run (runtime lib) 0 (f.loaded s m a b)) =
    consult lib s m f.goal := by
  change observe fromRows (Fallible.pop (L := Source.language) (A := actions)
    (M := runtime lib) (err := Source.Kind.error) (Γ := rows) (k := none)
    [("pair", Source.Kind.pair)]
    (Fallible.run (runtime lib) 0 (.bind "memoize" .infer charge cached)
      (f.pair, f.loaded s m a b))) = _
  rw [Fallible.run, charge_run, consult]
  cases allow lib m f.goal.rel with
  | none => rfl
  | some pair =>
    obtain ⟨use, next⟩ := pair
    dsimp only [Option.bind_eq_bind, Option.bind_some]
    rw [← cached_run lib f s next a b use]
    simp only [observe, Fallible.proceed, Fallible.pop, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.map_map]
    rfl

/-- A typed diagnostic contains the two resolved IDs. -/
def message (lib : Library) (s : State) (m : Memo) (g : Goal) : Option Result := do
  let (close, post) ← lib.sameRead s g.nodes g.sigs g.left g.right
  let err := if close then UnifyErr.viewMismatch g.left g.right else .mismatch g.left g.right
  return ⟨.error err, post, m⟩

theorem diagnose_run : observe fromRows (diagnose.run (runtime lib) 0 (f.loaded s m a b)) =
    message lib s m f.goal := by
  have call : (runtime lib).act probe (f.loaded s m a b) = (do
    let (close, post) ← lib.sameRead s f.goal.nodes f.goal.sigs f.goal.left f.goal.right
    return (close, f.loaded post m a b)) := rfl
  rw [diagnose, Fallible.run, Fallible.run, call, message]
  cases lib.sameRead s f.goal.nodes f.goal.sigs f.goal.left f.goal.right with
  | none => rfl
  | some pair =>
    obtain ⟨close, post⟩ := pair
    cases close <;> rfl

theorem differs_eval : differs.eval (runtime lib).toMeaning (f.loaded s m a b) =
    some (decide (f.goal.rel ≠ .read) && decide ((view a).isSome ≠ (view b).isSome)) := by
  obtain ⟨⟨ns, sigs, x, y, rel⟩, pair⟩ := f
  cases rel <;> simp [differs, runtime, meaning, Source.read, Prove.Source.resolve,
    Ref.get, Prove.Source.Typed.Term.eval, select, Frame.loaded, Frame.indexed, Frame.resolved,
    env, Frame.goal, Goal.atPair]
  all_goals cases (view a).isSome <;> cases (view b).isSome <;> decide

end Blood.Compiler.Infer.Unify.Step
