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

/-- Source order of the two view tests. -/
def onViews (g : Goal) (a b : Ty) : Plan :=
  match peel g.rel a, peel g.rel b with
  | some child, _ => .peel ⟨child, g.right⟩
  | none, some child => .peel ⟨g.left, child⟩
  | none, none => policy g a b

/-- Whether a variable is assigned, merged, or absent on either side. -/
def onVariables (g : Goal) (a b : Ty) : Plan :=
  match variableOf a, variableOf b with
  | some x, some y => .union x y
  | some x, none => .bind x (strip g.nodes g.right g.rel)
  | none, some y => .bind y (strip g.nodes g.left g.rel)
  | none, none => onViews g a b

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
  cases variableOf a <;> cases variableOf b <;> try rfl
  unfold onViews peel policy
  cases g.rel <;> cases view a <;> cases view b <;> rfl

end Blood.Compiler.Infer.Unify.Step
