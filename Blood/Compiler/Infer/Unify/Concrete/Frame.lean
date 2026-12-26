import Blood.Compiler.Infer.Unify.Concrete.Code
import Blood.Compiler.Infer.Unify.Vector.Walk

namespace Blood.Compiler.Infer.Unify.Concrete
open Occurs (State)
open Unify.Source (Scope Kind)
open Unify.Step (Env)
open Unify.Vector (encode)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Fallible Transfer Execution dropBindings)

/-- Order of the seven source arguments. -/
def initial (g : Goal) (s : State) (m : Memo) : Env args :=
  (s, g.nodes, g.sigs, m, g.left, g.right, g.rel, ())

/-- Locals live at the start of the multi-arm match. -/
def frame (g : Goal) (a b : Ty) (s : State) (m : Memo) : Env rows :=
  (.mismatch g.left g.right, b, a, initial g s m)

/-- Run the source arms in order, preserving the complete environment. -/
def dispatch (lib : Library) (g : Goal) (s : State) (m : Memo) (a b : Ty) :=
  Fallible.runArms (runtime lib) 0 arms a (frame g a b s m)

/-- Agreement at a pair of loaded nodes, including all local and mutable values. -/
def Agrees (lib : Library) (g : Goal) (s : State) (m : Memo) (a b : Ty) : Prop :=
  dispatch lib g s m a b = encode (frame g a b) (perform lib g s m (choose g.sigs g.rel a b))

private theorem drop_prepend {Γ : Scope} (Δ : Scope) (locals : Env Δ) (env : Env Γ) :
    dropBindings Δ (prepend locals env) = env := by
  induction Δ with
  | nil => rfl
  | cons head tail ih => exact ih locals.2

/-- The left pattern has matched. The right pattern is still a guard
and may yet fail, in which case the left bindings also go out of scope. -/
def selected {Δ : Scope} (lib : Library) (base : Env rows) (left : Env Δ)
    (body : Block (Δ ++ rows)) : Execution (runtime lib) .error rows none :=
  Fallible.pop (M := runtime lib) (err := Kind.error) (Γ := rows) (k := none) Δ <|
    body.run (runtime lib) 0 (prepend left base)

/-- Enter two pattern scopes and then discard their bindings on either
exit, preserving changes to the mutable arguments. -/
def inArms {Δ Ξ : Scope} (lib : Library) (left : Env Δ) (right : Env Ξ)
    (run : (State → Memo → Env (Ξ ++ (Δ ++ rows))) →
      Execution (runtime lib) .error (Ξ ++ (Δ ++ rows)) none)
    (base : State → Memo → Env rows) : Execution (runtime lib) .error rows none :=
  Fallible.pop (M := runtime lib) (err := Kind.error) (Γ := rows) (k := none) Δ <|
    Fallible.pop (M := runtime lib) (err := Kind.error) (Γ := Δ ++ rows) (k := none) Ξ <|
      run fun s m => prepend right (prepend left (base s m))

/-- The caller's two nested patterns go out of scope on both success
and propagation. The action equality accounts for all argument reads. -/
theorem applied {Δ Ξ : Scope} (lib : Library) (left : Env Δ) (right : Env Ξ)
    (base : State → Memo → Env rows) (s : State) (m : Memo)
    (op : Effect (Ξ ++ (Δ ++ rows)) (some .outcome)) (result : Option Result)
    (effect : (runtime lib).act op (prepend right (prepend left (base s m))) = (do
      let out ← result
      return (out.answer, prepend right (prepend left (base out.state out.memo))))) :
    inArms lib left right
      (fun scope => Fallible.run (runtime lib) 0
        (Fallible.propagate (A := actions) (err := Kind.error) .reason op) (scope s m)) base =
      encode base result := by
  rw [inArms, Fallible.run, effect]
  cases result with
  | none => rfl
  | some out =>
    obtain ⟨answer, post, next⟩ := out
    cases answer <;> simp [encode, Vector.flag, Fallible.pop, runtime, drop_prepend]

/-- A second question-mark call can only observe the state returned
by a successful first one. On the other two paths its body is unused. -/
theorem applied_twice {Δ Ξ : Scope} (lib : Library) (left : Env Δ) (right : Env Ξ)
    (base : State → Memo → Env rows) (s : State) (m : Memo)
    (first last : Effect (Ξ ++ (Δ ++ rows)) (some .outcome))
    (result : Option Result) (next : State → Memo → Option Result)
    (firstEq : (runtime lib).act first (prepend right (prepend left (base s m))) = (do
      let out ← result
      return (out.answer, prepend right (prepend left (base out.state out.memo)))))
    (lastEq : ∀ t n, (runtime lib).act last (prepend right (prepend left (base t n))) = (do
      let out ← next t n
      return (out.answer, prepend right (prepend left (base out.state out.memo))))) :
    inArms lib left right
      (fun scope => Fallible.run (runtime lib) 0
        (Fallible.seq (A := actions) (err := Kind.error)
          (.propagate .reason first) (.propagate .reason last)) (scope s m)) base =
      encode base (Vector.follow result next) := by
  rw [inArms, Fallible.run, Fallible.run, firstEq, Vector.follow]
  cases result with
  | none => rfl
  | some out =>
    obtain ⟨answer, t, n⟩ := out
    cases answer with
    | ok => exact applied lib left right base t n last (next t n) (lastEq t n)
    | error e =>
      simp [Fallible.proceed, encode, Vector.flag, Fallible.pop, runtime, drop_prepend]

end Blood.Compiler.Infer.Unify.Concrete
