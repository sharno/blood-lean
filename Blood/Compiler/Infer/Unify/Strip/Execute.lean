import Blood.Compiler.Infer.Unify.Strip

namespace Blood.Compiler.Infer.Unify.Strip
open Unify.Source (meaning select)
open Prove.Source (Ref)
open Prove.Source.Typed (prepend)
open Prove.Source.Typed.Control (Stmt Alternatives Exit thenDo unbind inject dropBindings
  repeatValue localOnly Routine)
open Types.Floyd (point point_step stationary)
open Types.Views (link link_iff)
set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

/-- Execution at the head of a read-mode loop. -/
abbrev frame (ns : List Ty) (input cur : TypeId) (left : Nat) :=
  (cur, left, ns.length, ns, input, Types.Rel.read, ())

variable {ns : List Ty} {t : TypeId} {row : Ty}

theorem stop (fuel : Nat) (input : TypeId) (n : Nat) (done : ns.length ≤ t.index ∨ n = 0) :
    body.run machine fuel (frame ns input t n) = some (.yielded t, frame ns input t n) := by
  rcases done with out | rfl
  · simp [body, frame, Stmt.run, thenDo, unbind, inject, Prove.Source.Typed.Term.eval,
      machine, localOnly, meaning, Source.read, Prove.Source.resolve, Ref.get, out]
  · by_cases out : ns.length ≤ t.index <;>
      simp [body, frame, Stmt.run, thenDo, unbind, inject, Prove.Source.Typed.Term.eval,
        machine, localOnly, meaning, Source.read, Prove.Source.resolve, Ref.get, out]

private theorem view_index (node : Ty) :
    Types.Program.Element.view.get node = (view node).map TypeId.index := by
  cases node <;> rfl

theorem step (fuel : Nat) (input : TypeId) (n : Nat) (hit : ns[t.index]? = some row) :
    body.run machine fuel (frame ns input t (n+1)) =
      match view row with
      | some u => some (.skip, frame ns input u n)
      | none => some (.yielded t, frame ns input t n) := by
  obtain ⟨within, eq⟩ := List.getElem?_eq_some_iff.mp hit
  cases h : view row <;>
    simp [body, frame, Stmt.run, Alternatives.run, thenDo, unbind, inject, dropBindings,
      prepend, Prove.Source.Typed.Term.eval, machine, localOnly, meaning, select, Source.read,
      ref, Prove.Source.resolve, Ref.get, Ref.set, Nat.not_le.mpr within, within, eq, view_index, h]

theorem walk (fuel : Nat) (ns : List Ty) (input t : TypeId) (hops budget : Nat)
    (enough : hops < budget) :
    let target := TypeId.mk (point (link ns) t.index hops)
    ∃ left, repeatValue (body.run machine fuel) budget (frame ns input t hops) =
      some (.yielded target, frame ns input target left) := by
  induction hops generalizing t budget with
  | zero =>
    cases budget with
    | zero => omega
    | succ budget =>
      refine ⟨0, ?_⟩
      rw [repeatValue, stop _ _ _ (.inr rfl)]
      rfl
  | succ n ih =>
    cases budget with
    | zero => omega
    | succ budget =>
      dsimp only
      rw [repeatValue]
      cases hit : ns[t.index]? with
      | none =>
        have endAt : link ns t.index = none := by simp [link, hit]
        rw [stop _ _ _ (.inl (List.getElem?_eq_none_iff.mp hit)),
          stationary (i := 0) (x := t.index) endAt (Nat.zero_le _)]
        exact ⟨n+1, rfl⟩
      | some r =>
        rw [step _ _ _ hit]
        cases shape : view r with
        | none =>
          have endAt : link ns t.index = none := by
            cases r <;> simp_all [link, view]
          rw [stationary (i := 0) (x := t.index) endAt (Nat.zero_le _)]
          exact ⟨n, rfl⟩
        | some u =>
          have next : link ns t.index = some u.index := by
            apply link_iff.mpr
            cases r <;> simp [view] at shape
            subst u
            exact hit
          rw [point_step next]
          exact ih u budget (by omega)

theorem run (ns : List Ty) (t : TypeId) (rel : Types.Rel) :
    code.run machine (ns.length+1) (ns, t, rel, ()) = some (strip ns t rel) := by
  cases rel with
  | exact | write => rfl
  | read =>
    obtain ⟨n, result⟩ := walk (ns.length+1) ns t t ns.length (ns.length+1) (Nat.lt_succ_self _)
    simp only [code, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval, machine, localOnly,
      meaning, select, Source.read, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, id_eq] at *
    erw [result]
    rfl

end Blood.Compiler.Infer.Unify.Strip
