import Blood.Compiler.Infer.Resolve.Step

namespace Blood.Compiler.Infer.Program
open Prove.Source (Ref resolve)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind repeatValue)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

variable {lib : Lookup}

/-- At an ordinary return, both the type id and the full post-state
agree with the functional walk. A final guard visit costs one unit. -/
theorem walk_exact (linked : Implements lib) (fuel : Nat) (r : Request)
    (a : Arena) (cur : TypeId) (n budget : Nat) (enough : n < budget) :
    let (id, post) := Arena.walk r.nodes n a cur
    ∃ last left, repeatValue (walkBody.run (linkedRuntime lib) fuel) budget (r.args a cur n) =
      some (.yielded id, r.args post last left) := by
  induction n generalizing a cur budget with
  | zero =>
    cases budget with
    | zero => omega
    | succ budget =>
      refine ⟨cur, 0, ?_⟩
      rw [repeatValue, walk_stop _ _ _ _ _ _ (.inr rfl)]
      rfl
  | succ n ih =>
    cases budget with
    | zero => omega
    | succ budget =>
      rw [repeatValue, Arena.walk]
      cases hit : r.nodes[cur.index]? with
      | none =>
        refine ⟨cur, n+1, ?_⟩
        rw [walk_stop _ _ _ _ _ _ (.inl (List.getElem?_eq_none_iff.mp hit))]
        rfl
      | some node =>
        have step := walk_step linked fuel r a cur n hit
        dsimp only at step ⊢
        rw [step]
        cases a.next cur node with
        | mk motion post =>
          cases motion with
          | done => exact ⟨cur, n, rfl⟩
          | follow t => exact ih post t budget (by omega)

/-- A u64 bound on the combined length justifies the one addition in
the source. The loop itself handles every out-of-range reference. -/
theorem resolve_exact (linked : Implements lib) (nodes : List Ty) (a : Arena) (id : TypeId)
    (fuel : Nat) (fits : nodes.length + a.table.rows.slots.length < 2^64)
    (enough : nodes.length + a.table.rows.slots.length < fuel) :
    resolveCode.runMut (linkedRuntime lib) fuel (a, nodes, id, ()) =
      some ((a.resolve nodes id).1, (a.resolve nodes id).2, nodes, id, ()) := by
  obtain ⟨last, left, run⟩ :=
    walk_exact linked fuel ⟨nodes, id⟩ a id (nodes.length + a.table.rows.slots.length) fuel enough
  simp only [Request.args, linkedRuntime, runtime, meaning] at run
  simp [resolveCode, Routine.runMut, Stmt.run, Prove.Source.Typed.Term.eval, linkedRuntime, runtime,
    meaning, unary, binary, read, resolve, Ref.get, fits, unbind, run, Arena.resolve]

end Blood.Compiler.Infer.Program
