import Blood.Compiler.Infer.Unify.Concrete.Dispatch
import Blood.Compiler.Infer.Unify.Step.Model

namespace Blood.Compiler.Infer.Unify.Concrete
open Occurs (State)
open Unify.Vector (encode Params)
open Unify.Source (Kind Scope)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

variable (lib : Library) (g : Goal) (s : State) (m : Memo)

/-- A bad ID causes a failed read, distinct from a successful read of
two incompatible nodes. The caller checks both bounds in advance. -/
theorem run_eq (ok : Ready lib) :
    code.run (runtime lib) 0 (initial g s m) =
      encode (initial g) (Step.concrete lib.child s m g) := by
  have left : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
      (.two .atNode (Source.read "types") (.one .index (Source.read "ra"))) (initial g s m) =
      g.nodes[g.left.index]? := rfl
  rw [code, Fallible.run, Fallible.run, left, Step.concrete]
  cases g.nodes[g.left.index]? with
  | none => rfl
  | some a =>
    have right : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
        (Γ := ("na", Source.Kind.node) :: args)
        (.two .atNode (Source.read "types") (.one .index (Source.read "rb"))) (a, initial g s m) =
        g.nodes[g.right.index]? := rfl
    dsimp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    rw [Fallible.run, Fallible.run, right]
    cases g.nodes[g.right.index]? with
    | none => rfl
    | some b =>
      have matchEq : Fallible.run (runtime lib) 0
          (.casesOf (Source.read "na") arms) (frame g a b s m) =
          encode (frame g a b) (compareChildren lib.child g s m a b) := by
        rw [← choose_eq ok]
        exact dispatch_eq lib g s m a b
      dsimp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      rw [Fallible.run, Fallible.run]
      have diagnostic : Prove.Source.Typed.Term.eval (runtime lib).toMeaning
          (Γ := [("nb", Source.Kind.node), ("na", Source.Kind.node)] ++ args)
          (.call (.diff .type) (.cons (Source.read "ra") (.cons (Source.read "rb") .nil)))
          (b, a, initial g s m) = some (.mismatch g.left g.right) := rfl
      erw [diagnostic]
      dsimp only [Fallible.proceed, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      erw [matchEq]
      cases compareChildren lib.child g s m a b <;> rfl

/-- The result observed by infer_unify_go includes the updated cache. -/
def execute (lib : Library) : Go := fun s m g =>
  (code.exec (runtime lib) 0 (initial g s m)).map fun (answer, post) =>
    ⟨answer, post.1, post.2.2.2.1⟩

theorem execute_eq (ok : Ready lib) : execute lib = Step.concrete lib.child := by
  funext s m g
  rw [execute, Fallible.exec, run_eq lib g s m ok]
  cases Step.concrete lib.child s m g with
  | none => rfl
  | some out =>
    obtain ⟨answer, _, _⟩ := out
    cases answer <;> rfl

end Blood.Compiler.Infer.Unify.Concrete
