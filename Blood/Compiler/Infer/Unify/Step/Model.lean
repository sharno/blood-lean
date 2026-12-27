import Blood.Compiler.Infer.Unify.Step.Execute

namespace Blood.Compiler.Infer.Unify.Step
open Occurs (State)

/-- The concrete helper receives IDs. Its two indexing operations are
partial even though this caller establishes both bounds first. -/
def concrete (go : Go) : Go := fun s m g => do
  let a ← g.nodes[g.left.index]?
  let b ← g.nodes[g.right.index]?
  compareChildren go g s m a b

/-- Model imports of the parsed recursion step. The separate diagnostic
probe has its own budget and memo and cannot modify a marked arena. -/
def imports (go : Go) : Library where
  resolve := fun s ns t => some (s.resolve ns t)
  union := fun s v w => some (s.liftArena (s.arena.unionVars v w))
  bind := State.bindVar
  sameRead := fun s ns sigs l r =>
    some ((Hint.probe s.arena ns.length .fresh ⟨ns, sigs, l, r, .read⟩).isSome, s)
  spend := fun m => some m.spend
  compare := fun
    | .child => go
    | .concrete => concrete go

variable {s : State} {g : Goal} {a b : Ty} {m : Memo} {go : Go}

/-- The caller always uses read semantics for a diagnostic even when
the outer equation was a write or an exact comparison. -/
theorem probe_read (arena : Arena) (n : Nat) (cache : Memo) (goal : Goal) :
    Hint.probe arena n cache { goal with rel := .read } = Hint.probe arena n cache goal := by
  cases n <;> rfl

theorem message_eq : message (imports go) s m g = perform go g s m .hint := by
  change some (Result.mk (.error (if (Hint.probe s.arena g.nodes.length .fresh
    { g with rel := .read }).isSome then .viewMismatch g.left g.right else
    .mismatch g.left g.right)) s m) = _
  rw [probe_read]
  rfl

theorem consult_eq (lhs : g.nodes[g.left.index]? = some a) (rhs : g.nodes[g.right.index]? = some b) :
    consult (imports go) s m g = compareHeads go g s m a b := by
  obtain ⟨ns, sigs, x, y, rel⟩ := g
  obtain ⟨n, solved⟩ := m
  dsimp only at lhs rhs
  cases rel <;> cases n <;>
    simp [consult, allow, imports, tryPair, concrete, compareHeads, Memo.visit, Memo.spend, lhs, rhs]
  split <;> rfl

/-- Recover the rows from the concrete plan before using the two
physical accesses of infer_unify_concrete. -/
theorem plan_concrete (eq : plan g = .concrete a b) :
    g.nodes[g.left.index]? = some a ∧ g.nodes[g.right.index]? = some b := by
  unfold plan at eq
  split at eq
  · contradiction
  split at eq <;> try contradiction
  next l r lhs rhs =>
    rw [classify_eq] at eq
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    unfold onVariables at eq
    split at eq
    · split at eq <;> contradiction
    unfold onViews at eq
    split at eq
    · split at eq <;> contradiction
    split at eq <;> try contradiction
    split at eq <;> try contradiction
    unfold policy at eq
    split at eq <;> try contradiction
    cases eq
    exact ⟨lhs, rhs⟩

theorem operation_eq (go : Go) (g : Goal) (s : State) (m : Memo) :
    operation (imports go) g s m (plan g) = perform go g s m (plan g) := by
  cases chosen : plan g with
  | done | mismatch | union | bind | peel | borrow => rfl
  | hint => exact message_eq
  | concrete a b =>
    obtain ⟨lhs, rhs⟩ := plan_concrete chosen
    exact consult_eq lhs rhs

/-- One parsed step and one unfolding of the recursive model dispatch
identically, with no restrictions on the implementation of child calls. -/
theorem step_eq (go : Go) (s : State) (m : Memo) (g : Goal) :
    execute (imports go) s m g =
      let (heads, next) := resolvePair s g
      perform go heads next m (plan heads) := by
  rw [execute_run]
  dsimp only
  rw [← operation_eq]
  rfl

end Blood.Compiler.Infer.Unify.Step
