import Blood.Compiler.Infer.Unify.Step.Bounds

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)
open Unify.Source (read dest)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

variable (lib : Library) (f : Frame) (s : State) (m : Memo) (a b : Ty)

/-- All imports are explicit in the characterization of this body.
The second resolver sees the state produced by the first resolver. -/
def run (lib : Library) : Go := fun s m g => do
  let (l, first) ← lib.resolve s g.nodes g.left
  let (r, post) ← lib.resolve first g.nodes g.right
  let resolved := g.atPair ⟨l, r⟩ g.rel
  operation lib resolved post m (plan resolved)

theorem left_resolve (g : Goal) :
    (runtime lib).act (Γ := args) (.resolve dest (read "types") (read "left")) (env s m g) = do
      let (l, first) ← lib.resolve s g.nodes g.left
      return (l, env first m g) := by rfl

theorem right_resolve (g : Goal) (l : TypeId) :
    (runtime lib).act (Γ := ("ra", Source.Kind.ty) :: args)
      (.resolve dest (read "types") (read "right")) (l, env s m g) = do
      let (r, post) ← lib.resolve s g.nodes g.right
      return (r, l, env post m g) := by rfl

/-- This equivalence covers every input, every imported operation,
every early exit and every propagated diagnostic. -/
theorem execute_run (g : Goal) : execute lib s m g = run lib s m g := by
  rw [execute, code, Fallible.run, Fallible.run, left_resolve, run]
  cases lib.resolve s g.nodes g.left with
  | none => rfl
  | some pair =>
    obtain ⟨l, first⟩ := pair
    simp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [project_local, Fallible.run, Fallible.run, right_resolve]
    cases lib.resolve first g.nodes g.right with
    | none => rfl
    | some pair =>
      obtain ⟨r, post⟩ := pair
      simp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [project_local]
      exact resolved_run lib ⟨g, ⟨l, r⟩⟩ post m

end Blood.Compiler.Infer.Unify.Step
