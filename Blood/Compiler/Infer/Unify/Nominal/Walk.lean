import Blood.Compiler.Infer.Unify.Nominal.Program

namespace Blood.Compiler.Infer.Unify.Nominal
open Prove.Source (Ref)
open Prove.Source.Typed (Block)
open Prove.Source.Typed.Control

private abbrev Locals := Prove.Source.Environment Value active

private def visit (i : Nat) (env : Locals) : Outcome Locals (Option Nat) :=
  unbind (step.run (runtime imports) 0 (i, env))

private def exhaust (env : Locals) : Option (Option Nat) := some (some env.1)

private def valid (s : Table) : Option Nat → Option Nat
  | none => none
  | some r => if r < s.count then some r else none

private theorem visit_eq (s : Table) (start skip r i j : Nat) (p : Types.Path)
    (atSlot : p.slots[i]? = some j) :
    visit i (r, s, start, p, skip, ()) =
      (if r < s.count then
        match s.hop r j with
        | some u => some (.normal, u, s, start, p, skip, ())
        | none => some (.yielded none, r, s, start, p, skip, ())
      else some (.yielded none, r, s, start, p, skip, ())) := by
  simp [visit, step, Stmt.run, runtime, Nominal.read, Prove.Source.resolve, Ref.get,
    Ref.set, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, meaning,
    call, imports, inject, thenDo, unbind]
  by_cases h : r < s.count
  · simp [h, Nat.not_le.mpr h]
    erw [atSlot]
    simp only [Option.bind_some]
    cases s.hop r j <;> rfl
  · simp [h, Nat.le_of_not_lt h]

private theorem finish_eq (s : Table) (start skip r : Nat) (p : Types.Path) (out : Option Nat) :
    finish.run (runtime imports) 0 (out, r, s, start, p, skip, ()) =
      some (.returned (valid s out), out, r, s, start, p, skip, ()) := by
  cases out with
  | none => rfl
  | some u =>
    simp [finish, Stmt.run, runtime, Guard.eval, Nominal.read, Prove.Source.resolve, Ref.get,
      Prove.Source.Typed.Term.eval, meaning, imports, inject, Prove.Source.Typed.prepend,
      dropBindings, valid]
    by_cases h : u < s.count
    · simp [h, Nat.not_le.mpr h]
    · simp [h, Nat.le_of_not_lt h]

-- Yielding an invalid final row is distinct from yielding no row. They
-- coincide only after the enclosing final guard, represented by valid.
private theorem traverse (s : Table) (start skip : Nat) (p : Types.Path)
    (xs : List Nat) (i r : Nat) (rest : p.slots.drop i = xs) :
    ∃ out last, rangeValue visit exhaust i xs.length (r, s, start, p, skip, ()) =
      some (.yielded out, last, s, start, p, skip, ()) ∧ valid s out = s.follow r xs := by
  induction xs generalizing i r with
  | nil => exact ⟨some r, r, rfl, rfl⟩
  | cons j js ih =>
    have head : p.slots[i]? = some j := by rw [← List.head?_drop, rest]; rfl
    have tail : p.slots.drop (i+1) = js := by rw [← List.tail_drop, rest]; rfl
    rw [List.length_cons, rangeValue, visit_eq s start skip r i j p head, Table.follow]
    by_cases inside : r < s.count
    · rw [ite_eq_left inside, ite_eq_left inside]
      cases s.hop r j with
      | none => exact ⟨none, r, rfl, rfl⟩
      | some u => exact ih (i+1) u tail
    · rw [ite_eq_right inside, ite_eq_right inside]
      exact ⟨none, r, rfl, rfl⟩

/-- Every path and skip count is safe, including overshooting the end
and following an edge outside the range of known signatures. -/
theorem walk_eq (s : Table) (start : Nat) (p : Types.Path) (skip : Nat) :
    sigWalk.run (runtime imports) 0 (s, start, p, skip, ()) = some (s.walk start p skip) := by
  obtain ⟨slots, f⟩ := p
  cases f with
  | true => rfl
  | false =>
    let p : Types.Path := ⟨slots, false⟩
    obtain ⟨out, last, loop, eq⟩ := traverse s start skip p (p.slots.drop skip) skip start rfl
    rw [List.length_drop] at loop
    have run : sigWalk.body.run (runtime imports) 0 (s, start, p, skip, ()) =
        some (.returned (valid s out), s, start, p, skip, ()) := by
      simp [sigWalk, Stmt.run, Nominal.read, Prove.Source.resolve, Ref.get,
        Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, meaning, call, inject, p]
      erw [loop, Option.bind_some]
      change unbind (unbind (finish.run (runtime imports) 0 (out, last, s, start, p, skip, ()))) = _
      rw [finish_eq]
      rfl
    rw [Routine.run, run, eq]
    rfl

end Blood.Compiler.Infer.Unify.Nominal
