import Blood.Compiler.Infer.Unify.Solve

/-! Increasing the depth allowance cannot change a completed result.
This includes early diagnostics, the precise memo and all scratch effects. -/
namespace Blood.Compiler.Infer.Unify
open Occurs (State)

/-- A refinement can only supply formerly missing results. -/
def Refines (go more : Go) : Prop :=
  ∀ {s m g out}, go s m g = some out → more s m g = some out

variable {go more : Go} {s : State} {g : Goal} {m : Memo} {out : Result} {l r : Ty}
  {xs : List Pair} {rel : Types.Rel} {op : Plan} {i j : Nat} {response : Response}

theorem Refines.list (h : Refines go more) (ran : siblings go g rel xs s m = some out) :
    siblings more g rel xs s m = some out := by
  induction xs generalizing s m with
  | nil => exact ran
  | cons p ps ih =>
    simp only [siblings, Option.bind_eq_bind, Option.bind_eq_some_iff] at ran ⊢
    obtain ⟨first, call, rest⟩ := ran
    refine ⟨first, h call, ?_⟩
    cases ans : first.answer <;> rw [ans] at rest <;> first | exact rest | exact ih rest

theorem Refines.children (h : Refines go more) (ran : compareChildren go g s m l r = some out) :
    compareChildren more g s m l r = some out := by
  unfold compareChildren at ran ⊢
  generalize decompose g.sigs l r = pairs at ran ⊢
  cases pairs <;> first | exact ran | exact h.list ran

theorem Refines.heads (h : Refines go more) (ran : compareHeads go g s m l r = some out) :
    compareHeads more g s m l r = some out := by
  unfold compareHeads at ran ⊢
  generalize m.visit g.pair g.rel = choice at ran ⊢
  cases choice with
  | hit => exact ran
  | direct next => exact h.children ran
  | record =>
    obtain ⟨x, call, rfl⟩ := Option.map_eq_some_iff.mp ran
    exact Option.map_eq_some_iff.mpr ⟨x, h.children call, rfl⟩

theorem Refines.operation (h : Refines go more) (ran : perform go g s m op = some out) :
    perform more g s m op = some out := by
  cases op with
  | done | mismatch | union | bind | hint => exact ran
  | peel | borrow => exact h ran
  | concrete => exact h.heads ran

/-- This proof does not require a well-formed input. -/
theorem stable (le : i ≤ j) : Refines (solve i) (solve j) := by
  induction i generalizing j with
  | zero =>
    intro s m g out ran
    contradiction
  | succ i ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      intro s m g out ran
      rw [solve] at ran ⊢
      exact Refines.operation (ih (Nat.le_of_succ_le_succ le)) ran

theorem Refines.wrapper (h : Refines go more) (ran : transaction go s g = some response) :
    transaction more s g = some response := by
  unfold transaction at ran ⊢
  by_cases eq : g.left = g.right
  · simp only [eq, ↓reduceIte] at ran ⊢
    exact ran
  simp only [eq, ↓reduceIte, Option.map_eq_some_iff] at ran ⊢
  obtain ⟨out, call, rfl⟩ := ran
  exact ⟨out, h call, rfl⟩

end Blood.Compiler.Infer.Unify
