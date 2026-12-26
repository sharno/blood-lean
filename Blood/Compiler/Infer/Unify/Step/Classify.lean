import Blood.Compiler.Infer.Unify.Step.Variables

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Unify.Source (read meaning select)
open Prove.Source (Ref)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty)

/-- A bottom value is accepted in directional comparisons, including
a write, before inspecting the expected head. -/
theorem supplied_bottom :
    Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.both (.one .neg (.isTag (read "rel") .exactRel)) (.isTag (read "nb") .never))
      (f.loaded s m a b) = some (decide (f.goal.rel ≠ .exact ∧ b = .never)) := by
  obtain ⟨⟨ns, sigs, x, y, rel⟩, pair⟩ := f
  cases rel <;> by_cases hb : b = .never <;>
    simp [runtime, meaning, Source.read, Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval,
      select, Frame.loaded, Frame.indexed, Frame.resolved, env, Frame.goal, Goal.atPair, hb]

/-- A bottom expected head is accepted only in read mode at this point. -/
theorem expected_bottom :
    Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.both (.isTag (read "rel") .readRel) (.isTag (read "na") .never))
      (f.loaded s m a b) = some (decide (f.goal.rel = .read ∧ a = .never)) := by
  obtain ⟨⟨ns, sigs, x, y, rel⟩, pair⟩ := f
  cases rel <;> by_cases ha : a = .never <;>
    simp [runtime, meaning, Source.read, Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval,
      select, Frame.loaded, Frame.indexed, Frame.resolved, env, Frame.goal, Goal.atPair, ha]

theorem bottom :
    Prove.Source.Typed.Term.eval (runtime lib).toMeaning (.isTag (read "na") .never)
      (f.loaded s m a b) = some (decide (a = .never)) := by
  by_cases ha : a = .never <;>
    simp [runtime, meaning, Source.read, Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval,
      select, Frame.loaded, Frame.indexed, ha]

theorem classify_run : observe fromRows (classify.run (runtime lib) 0 (f.loaded s m a b)) =
    operation lib f.goal s m (Unify.classify f.goal a b) := by
  rw [classify, Fallible.run, supplied_bottom, classify_eq]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq, decide_eq_true_eq]
  split
  · rfl
  rw [Fallible.run, expected_bottom]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq, decide_eq_true_eq]
  split
  · rfl
  rw [Fallible.run, bottom]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq, decide_eq_true_eq]
  split
  · rfl
  exact variables_run lib f s m a b

end Blood.Compiler.Infer.Unify.Step
