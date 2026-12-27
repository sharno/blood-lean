import Blood.Compiler.Infer.Unify.Step.Policy

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty)

/-- Preserve the caller's memo on any nonrecursive fallible operation. -/
def reuse (m : Memo) (x : Response) : Result := ⟨x.1, x.2, m⟩

/-- A single operation before closing over the recursive imports. The
concrete call reads both actual nodes through their IDs. -/
def operation (lib : Library) (g : Goal) (s : State) (m : Memo) : Plan → Option Result
  | .done => some ⟨.ok (), s, m⟩
  | .mismatch => some ⟨.error (.mismatch g.left g.right), s, m⟩
  | .hint => message lib s m g
  | .union x y => (lib.union s x y).map (reuse m)
  | .bind v t => (lib.bind s g.nodes v t).map (reuse m)
  | .peel p => lib.compare .child s m (g.atPair p .read)
  | .borrow x => lib.compare .child s m (g.atPair ⟨x, g.right⟩ .exact)
  | .concrete _ _ => consult lib s m g

/-- The branch after failed view peeling. -/
def policy (g : Goal) (a b : Ty) : Plan :=
  if decide (g.rel ≠ .read) && decide ((view a).isSome ≠ (view b).isSome)
  then .hint else .concrete a b

theorem policy_run : observe fromRows (viewPolicy.run (runtime lib) 0 (f.loaded s m a b)) =
    operation lib f.goal s m (policy f.goal a b) := by
  rw [viewPolicy, Fallible.run, differs_eval, policy]
  simp only [Option.bind_eq_bind, Option.bind_some, id_eq]
  split
  · exact diagnose_run lib f s m a b
  · exact structural_run lib f s m a b

/-- Which leading view is available under the requested comparison. -/
def peel (rel : Types.Rel) (t : Ty) : Option TypeId :=
  if rel = .read then view t else none

/-- The expected view takes priority over a free supplied head. -/
def onViews (g : Goal) (a b : Ty) : Plan :=
  match peel g.rel a with
  | some x => match view b with
    | some y => .peel ⟨x, y⟩
    | none => .borrow x
  | none => match variableOf b with
    | some y => .bind y g.left
    | none => match peel g.rel b with
      | some child => .peel ⟨g.left, child⟩
      | none => policy g a b

/-- A free expected type is handled before borrowing. -/
def onVariables (g : Goal) (a b : Ty) : Plan :=
  match variableOf a with
  | some x => match variableOf b with
    | some y => .union x y
    | none => .bind x (strip g.nodes g.right g.rel)
  | none => onViews g a b

theorem classify_eq (g : Goal) : Unify.classify g a b =
    if g.rel ≠ .exact ∧ b = .never then .done
    else if g.rel = .read ∧ a = .never then .done
    else if a = .never then .mismatch else onVariables g a b := by
  unfold Unify.classify onVariables
  split
  · rfl
  split
  · rfl
  split
  · rfl
  cases variableOf a with
  | some => cases variableOf b <;> rfl
  | none =>
    simp only [onViews, peel, policy]
    cases h : variableOf b with
    | some v =>
      rw [variableOf_iff.mp h]
      cases g.rel <;> cases view a <;> rfl
    | none => cases g.rel <;> cases view a <;> cases view b <;> rfl

end Blood.Compiler.Infer.Unify.Step
