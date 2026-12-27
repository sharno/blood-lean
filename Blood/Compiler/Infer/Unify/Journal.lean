import Blood.Compiler.Infer.Bind.Effects
import Blood.Compiler.Infer.Unify.Solve

namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- All writes in this execution have a reversible journal. This property
is stated for every memo and input, including a child of a failed call. -/
def Reversible (go : Go) : Prop :=
  ∀ {s m g out}, go s m g = some out → ∃ n, Arena.Edits s.arena out.state.arena n

variable {go : Go} {s : State} {g : Goal} {m : Memo} {out : Result} {a b : Ty}

theorem siblings_edits (safe : Reversible go) {rel : Types.Rel} {xs : List Pair}
    (ran : siblings go g rel xs s m = some out) : ∃ n, Arena.Edits s.arena out.state.arena n := by
  induction xs generalizing s m with
  | nil =>
    cases ran
    exact ⟨0, .refl _ _⟩
  | cons p ps ih =>
    simp only [siblings, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran
    obtain ⟨first, call, rest⟩ := ran
    obtain ⟨cost, edits⟩ := safe call
    cases answer : first.answer with
    | error e =>
      rw [answer] at rest
      cases rest
      exact ⟨cost, edits⟩
    | ok u =>
      rw [answer] at rest
      obtain ⟨tail, changes⟩ := ih rest
      exact ⟨cost + tail, edits.trans changes⟩

theorem children_edits (safe : Reversible go)
    (ran : compareChildren go g s m a b = some out) : ∃ n, Arena.Edits s.arena out.state.arena n := by
  unfold compareChildren at ran
  split at ran
  · cases ran
    exact ⟨0, .refl _ _⟩
  · exact siblings_edits safe ran

theorem Result.remember_state (p : Pair) (x : Result) : (x.remember p).state = x.state := by
  unfold remember
  split <;> rfl

theorem heads_edits (safe : Reversible go)
    (ran : compareHeads go g s m a b = some out) : ∃ n, Arena.Edits s.arena out.state.arena n := by
  unfold compareHeads at ran
  split at ran
  · cases ran
    exact ⟨0, .refl _ _⟩
  · exact children_edits safe ran
  · obtain ⟨x, call, rfl⟩ := Option.map_eq_some_iff.mp ran
    rw [Result.remember_state]
    exact children_edits safe call

theorem perform_edits (safe : Reversible go) {op : Plan}
    (ran : perform go g s m op = some out) : ∃ n, Arena.Edits s.arena out.state.arena n := by
  cases op with
  | done | mismatch | hint =>
    cases ran
    exact ⟨0, .refl _ _⟩
  | union x y =>
    cases ran
    exact ⟨2, s.arena.union_edits x y⟩
  | bind v t =>
    obtain ⟨_, call, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact ⟨2, State.bind_edits call⟩
  | peel | borrow => exact safe ran
  | concrete x y => exact heads_edits safe ran

theorem resolve_preserves (s : State) (g : Goal) :
    Arena.Preserved s.arena (resolvePair s g).2.arena :=
  (s.arena.resolve_preserves g.nodes g.left).trans
    ((s.resolve g.nodes g.left).2.arena.resolve_preserves g.nodes g.right)

/-- Every completed depth-bounded run is reversible. A late error may
still have written many rows across completed siblings. -/
theorem reversible (depth : Nat) : Reversible (solve depth) := by
  induction depth with
  | zero =>
    intro s m g out ran
    contradiction
  | succ n ih =>
    intro s m g out ran
    rw [solve] at ran
    dsimp only at ran
    obtain ⟨cost, edits⟩ := perform_edits ih ran
    exact ⟨cost, (resolve_preserves s g).thenEdits edits⟩

theorem journaled (depth : Nat) (s : State) (g : Goal) : Journaled (solve depth) s g :=
  fun call => reversible depth call

end Blood.Compiler.Infer.Unify
