import Blood.Compiler.Own.Raw.Source.Loop

namespace Blood.Compiler.Own.Raw.Source
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation)
open Overlap (Key)
open Intern (Base base)
open Surface (Expr)

variable {s : State} {i : Id} {out : Answer} {budget : Nat}

theorem Ready.restrict (ok : Ready s budget) {n : Nat} (le : n ≤ budget) : Ready s n :=
  ⟨ok.align, ok.ordered, Nat.lt_of_le_of_lt (Nat.add_le_add_left le _) ok.room⟩

theorem Ready.extend {xs : List Key} (ok : Ready s (budget + xs.length))
    (done : s.extend i xs = some out) : Ready out.state budget := by
  induction xs generalizing s i with
  | nil => cases done; exact ok
  | cons x xs ih =>
    rw [State.extend, List.foldlM_cons] at done
    obtain ⟨first, hit, tail⟩ := Option.bind_eq_some_iff.mp done
    rw [List.length_cons, ← Nat.add_assoc] at ok
    exact ih (i := first.id) (ok.child hit) tail

theorem Ready.intern {a : Address} (ok : Ready s (budget + a.steps.length + 1))
    (done : s.intern a = some out) : Ready out.state budget :=
  (ok.root a.root).extend (xs := a.steps) (i := (s.root a.root).id) done

/-- The driver records returned ids in order. This extra push belongs
to the caller of own_path_intern. -/
def collect (call : State → Address → Option Answer) (s : State) :
    List Address → Option State
  | [] => some s
  | a :: rest => do
    let first ← call s a
    let next := { first.state with mapping := first.state.mapping ++ [first.id] }
    collect call next rest

/-- Equality of the driver and the physical model, retaining enough
invariants to start another batch on the resulting tree. -/
theorem collect_exact {call : State → Address → Option Answer}
    (correct : ∀ s a, Sized a.root → Ready s (a.steps.length + 1) →
      call s a = s.intern a)
    {xs : List Address} (ok : Ready s (budget + Intern.cost xs))
    (fits : ∀ a ∈ xs, Sized a.root) :
    collect call s xs = s.seed xs ∧
    ∀ last, s.seed xs = some last → Ready last budget := by
  induction xs generalizing s with
  | nil =>
    simp only [Intern.cost, List.map_nil, List.sum_nil, Nat.add_zero] at ok
    exact ⟨rfl, fun last h => by cases h; exact ok⟩
  | cons a rest ih =>
    have cost : Intern.cost (a :: rest) = 1 + a.steps.length + Intern.cost rest :=
      by simp [Intern.cost]
    rw [cost] at ok
    rw [collect, State.seed, correct s a (fits a (by simp)) (ok.restrict (by omega))]
    cases hit : s.intern a with
    | none => exact ⟨rfl, fun last h => by cases h⟩
    | some first =>
      have ready := (ok.restrict (n := budget + Intern.cost rest + a.steps.length + 1)
        (by omega)).intern hit
      let next := { first.state with mapping := first.state.mapping ++ [first.id] }
      exact ih (s := next) ⟨ready.align, ready.ordered, ready.room⟩
        fun item mem => fits item (by simp [mem])

end Blood.Compiler.Own.Raw.Source
