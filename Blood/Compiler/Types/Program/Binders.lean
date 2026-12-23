import Blood.Compiler.Types.Program.Helpers

namespace Blood.Compiler.Types.Program
open Prove.Source (Ref)
open Prove.Source.Typed (Block firstIndex)
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

/-- A vector of signature parameters. -/
abbrev Params := List (Binder × Nat)

/-- The actual condition evaluated inside the for-else search. -/
def unequal (ps qs : Params) (i : Nat) : Option Bool := do
  let x ← ps[i]?
  let y ← qs[i]?
  return !(decide (x.1 = y.1))

/-- Compare a range of equal-sized suffixes. The returned index is the
first mismatch, or a successful fallthrough. Neither can fail to evaluate. -/
theorem first_diff {ps qs xs ys : Params} {start : Nat} (left : ps.drop start = xs)
    (right : qs.drop start = ys) (len : xs.length = ys.length) :
    ∃ out, firstIndex (unequal ps qs) start xs.length = some out ∧
      (out = none ↔ xs.map Prod.fst = ys.map Prod.fst) := by
  induction xs generalizing start ys with
  | nil =>
    have empty : ys = [] := List.length_eq_zero_iff.mp len.symm
    rw [empty]
    exact ⟨none, rfl, by simp⟩
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      have hx : ps[start]? = some x := by rw [← List.head?_drop, left]; rfl
      have hy : qs[start]? = some y := by rw [← List.head?_drop, right]; rfl
      have tx : ps.drop (start + 1) = xs := by rw [← List.tail_drop, left]; rfl
      have ty : qs.drop (start + 1) = ys := by rw [← List.tail_drop, right]; rfl
      by_cases same : x.1 = y.1
      · obtain ⟨out, eq, done⟩ := ih tx ty (Nat.succ.inj len)
        refine ⟨out, ?_, by simpa [same] using done⟩
        simp only [List.length_cons, firstIndex, unequal, hx, hy, same, decide_true,
          Bool.not_true, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        exact eq
      · exact ⟨some start, by simp [firstIndex, unequal, hx, hy, same], by simp [same]⟩

theorem binders_exact (ps qs : Params) (lib : Imports) :
    binders.body.run (meaning lib) (ps, qs, ()) =
      some (decide (ps.map Prod.fst = qs.map Prod.fst)) := by
  simp [binders, Block.run, Prove.Source.Typed.Term.eval, mode, read, ref,
    Prove.Source.resolve, Ref.get, meaning, literal, unary, binary, Option.bind_assoc]
  by_cases eq : ps.length = qs.length
  · obtain ⟨out, answer, result⟩ := first_diff (ps := ps) (qs := qs)
      (start := 0) (List.drop_zero) (List.drop_zero) eq
    rw [ite_eq_left eq]
    erw [answer]
    rw [Option.bind_some]
    cases out <;> simp_all
  · have no : ps.map Prod.fst ≠ qs.map Prod.fst :=
      fun h => eq (by simpa using congrArg List.length h)
    simp [eq, no]

end Blood.Compiler.Types.Program
