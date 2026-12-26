import Blood.Compiler.Infer.Unify.Step.Frame

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Compare exactly one concrete pair. The incoming allowance has
already been charged, if this relation uses it. -/
def tryPair (lib : Library) (s : State) (m : Memo) (g : Goal) (memoize : Bool) : Option Result :=
  if memoize && decide (g.pair ∈ m.solved) then some ⟨.ok (), s, m⟩
  else if memoize then (lib.compare .concrete s m g).map (Result.remember g.pair)
  else lib.compare .concrete s m g

/-- Reduce local lookups before asking Lean to reason about an unknown
child. The child's complete return value is installed before propagation. -/
theorem comparePair_act (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty) (use : Bool) :
    (runtime lib).act comparePair (use, f.pair, f.loaded s m a b) = do
      let out ← lib.compare .concrete s m f.goal
      return (out.answer, use, f.pair, f.loaded out.state out.memo a b) := by
  rfl

theorem cached_run (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty) (use : Bool) :
    observe fromCache (cached.run (runtime lib) 0 (use, f.pair, f.loaded s m a b)) =
      tryPair lib s m f.goal use := by
  have test : hit.eval (runtime lib).toMeaning (use, f.pair, f.loaded s m a b) =
      some (use && decide (f.goal.pair ∈ m.solved)) := by cases use <;> rfl
  rw [cached, Fallible.run, test, tryPair]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq]
  split
  · rfl
  rw [Fallible.run, Fallible.run, comparePair_act]
  cases lib.compare .concrete s m f.goal with
  | none => cases use <;> rfl
  | some value =>
    obtain ⟨out, post, next⟩ := value
    cases use <;> cases out <;> rfl

end Blood.Compiler.Infer.Unify.Step
