import Blood.Compiler.Infer.Unify.Step.Model
import Blood.Compiler.Infer.Unify.Limits

/-! Linking the checked primitives requires hypotheses about their
actual arguments. Preserve those hypotheses through a whole sibling
sequence, even when the recursive depth is too small to finish. -/
namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)

/-- A recursive implementation agrees at every admissible call site. -/
def Matches (go : Go) (n : Nat) : Prop :=
  ∀ {s : State} {g : Goal} {m : Memo}, Active g.nodes s → Limits g.nodes s.arena →
    go s m g = solve n s m g

variable {go : Go} {n : Nat} {s : State} {g : Goal} {m : Memo} {x y : Ty}

namespace Matches

theorem list (eq : Matches go n) (ok : Active g.nodes s) (room : Limits g.nodes s.arena)
    (r : Types.Rel) (ps : List Pair) :
    siblings go g r ps s m = siblings (solve n) g r ps s m := by
  induction ps generalizing s m with
  | nil => rfl
  | cons p ps ih =>
    rw [siblings, siblings, eq (g := g.atPair p r) ok room]
    cases ran : solve n s m (g.atPair p r) with
    | none => rfl
    | some first =>
      have step := solve_progress (g := g.atPair p r) ok ran
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases first.answer with
      | error => rfl
      | ok => exact ih step.toActive (room.after step)

theorem children (eq : Matches go n) (ok : Active g.nodes s) (room : Limits g.nodes s.arena) :
    compareChildren go g s m x y = compareChildren (solve n) g s m x y := by
  unfold compareChildren
  cases decompose g.sigs x y with
  | none => rfl
  | some => exact eq.list ok room _ _

theorem heads (eq : Matches go n) (ok : Active g.nodes s) (room : Limits g.nodes s.arena) :
    compareHeads go g s m x y = compareHeads (solve n) g s m x y := by
  unfold compareHeads
  cases m.visit g.pair g.rel with
  | hit => rfl
  | direct => exact eq.children ok room
  | record => rw [eq.children ok room]

theorem perform_eq (eq : Matches go n) (ok : Active g.nodes s) (room : Limits g.nodes s.arena)
    (op : Plan) : perform go g s m op = perform (solve n) g s m op := by
  cases op with
  | done | mismatch | hint | bind | union => rfl
  | peel p => exact eq (g := g.atPair p .read) ok room
  | borrow x => exact eq (g := g.atPair ⟨x, g.right⟩ .exact) ok room
  | concrete => exact eq.heads ok room

end Matches

/-- The comparisons and cache routine are unconditional. The other
four calls may depend on the validity of the active transaction. -/
structure Linked (lib : Library) (go : Go) : Prop where
  /-- The two resolver calls have the same body table. -/
  resolve : ∀ {ns : List Ty} {s : State}, Active ns s → Limits ns s.arena → ∀ t,
    lib.resolve s ns t = some (norm ns s.arena t, s)
  /-- Both arguments have just been resolved. -/
  union : ∀ {ns : List Ty} {s : State} {v w : Var} {k h : Constraint},
    Active ns s → Limits ns s.arena → Free s.arena v v k → Free s.arena w w h →
    lib.union s v w = some (s.liftArena (s.arena.unionVars v w))
  /-- No assumption about the other type, which can be an absent ID. -/
  bind : ∀ {ns : List Ty} {s : State} {v : Var} {k : Constraint},
    Active ns s → Limits ns s.arena → Free s.arena v v k → ∀ t,
    lib.bind s ns v t = s.bindVar ns v t
  /-- No diagnostic side effects escape the call. -/
  hint : ∀ {ns : List Ty} {s : State}, Active ns s → Limits ns s.arena → ∀ sigs l r,
    lib.sameRead s ns sigs l r = (imports go).sameRead s ns sigs l r
  /-- Exact allowance, including the zero case. -/
  spend : lib.spend = (imports go).spend
  /-- The child procedure and the concrete dispatcher using that procedure. -/
  compare : lib.compare = (imports go).compare

namespace Linked
variable {lib : Library} {op : Plan} {depth : Nat}

private theorem choose (link : Linked lib go) (ok : Active g.nodes s) (room : Limits g.nodes s.arena)
    (allowed : Supported s.arena g depth op) :
    operation lib g s m op = operation (imports go) g s m op := by
  cases allowed with
  | done | mismatch => rfl
  | hint => simp only [operation, message, link.hint ok room]
  | union _ _ left right =>
    rw [operation, link.union ok room left right]
    rfl
  | bindLeft _ free | bindRight _ free =>
    rw [operation, link.bind ok room free]
    rfl
  | borrow | peelBoth | peelRight => simp only [operation, link.compare]
  | concrete => simp only [operation, consult, allow, tryPair, link.spend, link.compare]

/-- The support proof uses the body's uniform bound to identify free
roots. The chosen execution depth may be smaller, even zero below here. -/
theorem step (link : Linked lib go) (ih : Matches go n) : Matches (execute lib) (n+1) := by
  intro s g m ok room
  simp only [execute_run, solve, ok.resolve g, run, link.resolve ok room,
    Option.bind_eq_bind, Option.bind_some]
  have allowed := supported (g := g) ok (.start _ _ _ (Nat.lt_succ_self _))
  change operation lib (normalized s.arena g) s m (plan (normalized s.arena g)) = _
  rw [link.choose (g := normalized s.arena g) ok room allowed, operation_eq]
  exact ih.perform_eq (g := normalized s.arena g) ok room _

end Linked
end Blood.Compiler.Infer.Unify.Step
