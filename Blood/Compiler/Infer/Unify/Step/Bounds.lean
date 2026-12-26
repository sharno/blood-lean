import Blood.Compiler.Infer.Unify.Step.Classify

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Unify.Source (read meaning)
open Prove.Source (Ref)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty)

/-- A missing node is an ordinary mismatch of the resolved IDs. -/
def inspect (lib : Library) (s : State) (m : Memo) (g : Goal) : Option Result :=
  match g.nodes[g.left.index]?, g.nodes[g.right.index]? with
  | some x, some y => operation lib g s m (Unify.classify g x y)
  | none, _ | _, none => operation lib g s m .mismatch

theorem bounds_eval :
    Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.either (.two .ge (read "ia") (.one .count (read "types")))
        (.two .ge (read "ib") (.one .count (read "types"))))
      (f.indexed s m) = some (decide (f.goal.nodes.length ≤ f.goal.left.index ∨
        f.goal.nodes.length ≤ f.goal.right.index)) := by
  simp [runtime, meaning, Source.read, Prove.Source.resolve, Ref.get, Prove.Source.Typed.Term.eval,
    Frame.indexed, Frame.resolved, env, Frame.goal, Goal.atPair, ge_iff_le]
  split <;> rename_i h <;> simp [h]

theorem checkedRows_run :
    observe fromOffsets (checkedRows.run (runtime lib) 0 (f.indexed s m)) =
    inspect lib s m f.goal := by
  rw [checkedRows, Fallible.run, Fallible.run, bounds_eval, inspect]
  dsimp only [Option.bind_eq_bind, Option.bind_some, id_eq]
  by_cases bad : f.goal.nodes.length ≤ f.goal.left.index ∨ f.goal.nodes.length ≤ f.goal.right.index
  · rw [decide_eq_true bad, ite_eq_left rfl]
    rcases bad with missing | missing
    · rw [List.getElem?_eq_none missing]
      rfl
    · rw [List.getElem?_eq_none missing]
      cases f.goal.nodes[f.goal.left.index]? <;> rfl
  rw [decide_eq_false bad, ite_eq_right (by decide)]
  obtain ⟨inside, other⟩ := not_or.mp bad
  have lhs := List.getElem?_eq_getElem (Nat.lt_of_not_ge inside)
  have rhs := List.getElem?_eq_getElem (Nat.lt_of_not_ge other)
  have left : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.two .atNode (read "types") (read "ia")) (f.indexed s m) = _ := lhs
  have right : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (Γ := ("na", Source.Kind.node) :: offsets) (.two .atNode (read "types") (read "ib"))
      (f.goal.nodes[f.goal.left.index], f.indexed s m) = _ := rhs
  rw [lhs, rhs]
  simp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [Fallible.run, Fallible.run, left]
  simp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [project_local, Fallible.run, Fallible.run, right]
  simp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [project_local]
  exact classify_run lib f s m _ _

theorem resolved_run :
    observe fromHeads (resolved.run (runtime lib) 0 (f.resolved s m)) =
    operation lib f.goal s m (plan f.goal) := by
  have same : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.two .same (read "ra") (read "rb")) (f.resolved s m) =
      some (decide (f.goal.left = f.goal.right)) := rfl
  rw [resolved, Fallible.run, same, plan]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq, decide_eq_true_eq]
  split
  · rfl
  have lhs : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.one .index (read "ra")) (f.resolved s m) = some f.goal.left.index := rfl
  have rhs : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (Γ := ("ia", Source.Kind.size) :: heads) (.one .index (read "rb"))
      (f.goal.left.index, f.resolved s m) = some f.goal.right.index := rfl
  rw [Fallible.run, Fallible.run, lhs]
  simp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [project_local, Fallible.run, Fallible.run, rhs]
  simp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
  rw [project_local]
  refine (checkedRows_run lib f s m).trans ?_
  unfold inspect
  cases f.goal.nodes[f.goal.left.index]? <;> cases f.goal.nodes[f.goal.right.index]? <;> rfl

end Blood.Compiler.Infer.Unify.Step
