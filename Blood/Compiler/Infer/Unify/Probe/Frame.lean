import Blood.Compiler.Infer.Unify.Probe.Plan

namespace Blood.Compiler.Infer.Unify.Probe
open Occurs (State)
open Unify.Source (Scope)
open Unify.Step (Env)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Query dropBindings)

/-- The incoming arguments, before spending one unit of depth. -/
def initial (g : Goal) (n : Nat) (s : State) (m : Memo) : Env args :=
  (s, g.nodes, g.sigs, m, g.left, g.right, n, ())

/-- The two probed heads may differ from the original arguments. -/
structure Frame where
  /-- Original table, signatures and type IDs. -/
  goal : Goal
  /-- The budget supplied to a child. -/
  below : Nat
  /-- Already resolved and stripped. -/
  pair : Pair

namespace Frame

/-- Local values after nested resolver and strip calls. -/
def stripped (f : Frame) (s : State) (m : Memo) : Env heads :=
  (f.pair.right, f.pair.left, f.below, initial f.goal (f.below+1) s m)

/-- Both table reads succeeded. -/
def loaded (f : Frame) (a b : Ty) (s : State) (m : Memo) : Env rows :=
  (b, a, f.stripped s m)

/-- The pair and the allowance decision are local to this comparison. -/
def charged (f : Frame) (a b : Ty) (use : Bool) (s : State) (m : Memo) : Env cache :=
  (use, f.pair, f.loaded a b s m)

end Frame

/-- Evaluate the actual ordered alternatives before running the postlude. -/
def dispatch (lib : Library) (f : Frame) (a b : Ty) (use : Bool) (s : State) (m : Memo) :=
  Query.select (runtime lib) arms a (f.charged a b use s m)

/-- Exact result, including the two mutable arguments and all saved locals. -/
def Agrees (lib : Library) (f : Frame) (use : Bool) (s : State) (m : Memo) (a b : Ty) : Prop :=
  dispatch lib f a b use s m =
    encode (f.charged a b use) (perform lib f.goal f.below s m (choose f.goal.sigs a b))

/-- Interpret the selected arm, removing its bindings on exit. -/
def selected {Δ : Scope} (lib : Library) (base : Env cache) (locals : Env Δ)
    (q : Query actions (Δ ++ cache)) : Option (Bool × Env cache) := do
  let (v, post) ← q.run (runtime lib) (prepend locals base)
  return (v, dropBindings Δ post)

private theorem drop_prepend {Γ : Scope} (Δ : Scope) (locals : Env Δ) (env : Env Γ) :
    dropBindings Δ (prepend locals env) = env := by
  induction Δ with
  | nil => rfl
  | cons head tail ih => exact ih locals.2

/-- Both patterns have contributed bindings. Only mutations to the
outer arguments escape their scopes on either Boolean result. -/
def underPatterns {Δ Ξ : Scope} (lib : Library) (base : Env cache) (left : Env Δ) (right : Env Ξ)
    (op : Effect (Ξ ++ (Δ ++ cache)) (some .bool)) : Option (Bool × Env cache) := do
  let (v, post) ← (do
    let (x, next) ← (runtime lib).act op (prepend right (prepend left base))
    return (x, dropBindings Ξ next))
  return (v, dropBindings Δ post)

theorem applied {Δ Ξ : Scope} (lib : Library) (left : Env Δ) (right : Env Ξ)
    (base : State → Memo → Env cache) (s : State) (m : Memo)
    (op : Effect (Ξ ++ (Δ ++ cache)) (some .bool)) (result : Option Answer)
    (effect : (runtime lib).act op (prepend right (prepend left (base s m))) = (do
      let (yes, post, next) ← result
      return (yes, prepend right (prepend left (base post next))))) :
    underPatterns lib (base s m) left right op = encode base result := by
  unfold underPatterns
  rw [effect]
  cases result with
  | none => rfl
  | some out =>
    obtain ⟨yes, after, next⟩ := out
    simp [encode, drop_prepend]

end Blood.Compiler.Infer.Unify.Probe
