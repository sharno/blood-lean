import Blood.Compiler.Infer.Find.Code

namespace Blood.Compiler.Infer.Program
open Prove.Source (resolve Ref)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Alternatives Exit thenDo unbind inject dropBindings repeatValue)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

/-- All locals of the first pass, including the unchanged caller variable. -/
abbrev ascending (t : Table) (input cur : Var) (hops : Nat) :=
  (cur, hops, t.rows.slots.length, t, input, ())

variable {t : Table} {v : Var} {row : Slot}

theorem climb_stop (fuel : Nat) (input : Var) (hops : Nat)
    (stop : v.index ≥ t.rows.slots.length ∨ hops = 0) :
    climbBody.run localRuntime fuel (ascending t input v hops) =
      some (.yielded v, ascending t input v hops) := by
  rcases stop with out | rfl
  · simp [climbBody, ascending, Stmt.run, thenDo, unbind, inject, Prove.Source.Typed.Term.eval,
      localRuntime, runtime, meaning, unary, binary, read, resolve, Ref.get, out]
  · by_cases out : v.index ≥ t.rows.slots.length <;>
      simp [climbBody, ascending, Stmt.run, thenDo, unbind, inject, Prove.Source.Typed.Term.eval,
        localRuntime, runtime, meaning, unary, binary, read, resolve, Ref.get, out]

/-- One successful lookup consumes exactly one hop, including at a root. -/
def follow (t : Table) (input cur : Var) (n : Nat) (s : Slot) :=
  match s with
  | .link p => (Exit.skip, ascending t input p n)
  | .unbound .. | .bound .. => (Exit.yielded cur, ascending t input cur n)

theorem climb_step (fuel : Nat) (input : Var) (n : Nat)
    (hit : t.rows.slots[v.index]? = some row) :
    climbBody.run localRuntime fuel (ascending t input v (n+1)) =
      some (follow t input v n row) := by
  obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp hit
  cases row <;>
    simp [climbBody, ascending, Stmt.run, Alternatives.run, thenDo, unbind, inject, dropBindings,
      prepend, Prove.Source.Typed.Term.eval, localRuntime, runtime, meaning, unary, binary, select,
      read, ref, resolve, Ref.get, Ref.set, Nat.not_le.mpr within, within, Column.read, eq, follow]

/-- One extra guard visit after the last hop covers malformed chains and
cycles. Well-formed chains can finish on a representative earlier. -/
theorem climb_exact (fuel : Nat) (t : Table) (input v : Var) (hops budget : Nat)
    (enough : hops < budget) :
    let root := climb t.rows.slots hops v
    ∃ left, repeatValue (climbBody.run localRuntime fuel) budget (ascending t input v hops) =
      some (.yielded root, ascending t input root left) := by
  induction hops generalizing budget v with
  | zero =>
    cases budget with
    | zero => omega
    | succ budget =>
      refine ⟨0, ?_⟩
      rw [repeatValue, climb_stop _ _ _ (.inr rfl)]
      rfl
  | succ n ih =>
    cases budget with
    | zero => omega
    | succ budget =>
      dsimp only
      rw [repeatValue, climb]
      cases hit : t.rows.slots[v.index]? with
      | none =>
        refine ⟨n+1, ?_⟩
        rw [climb_stop _ _ _ (.inl (List.getElem?_eq_none_iff.mp hit))]
        rfl
      | some s =>
        rw [climb_step _ _ _ hit]
        cases s with
        | link p => exact ih p budget (by omega)
        | unbound | bound => exact ⟨n, rfl⟩

end Blood.Compiler.Infer.Program
