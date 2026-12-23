import Blood.Compiler.Infer.Find.Compress

namespace Blood.Compiler.Infer.Program
open Prove.Source (resolve Ref)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind inject repeatValue)

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

/-- Entering compression or returning immediately at a checkpoint. -/
def Walk.post (w : Walk) (t : Table) :=
  if t.marks.isEmpty then compressed w t w.input t.rows.slots.length else t

theorem after_exact (w : Walk) (t : Table) (fuel : Nat) (room : t.rows.slots.length < fuel) :
    afterClimb.run localRuntime fuel (w.root, ascending t w.input w.root w.rest) =
      some (.returned w.root, w.root, ascending (w.post t) w.input w.root w.rest) := by
  by_cases openMark : t.marks = []
  · obtain ⟨last, left, done⟩ := path_exact fuel w t w.input t.rows.slots.length fuel room
    simp only [descend, Walk.args, ascending, localRuntime, runtime, meaning] at done
    simp [afterClimb, Stmt.run, thenDo, ascending, localRuntime, runtime, meaning, read, dest, length,
      Prove.Source.Typed.Term.eval, resolve, Ref.get, unary, binary, Column.read, inject, unbind,
      openMark, Walk.post]
    erw [done]
    rfl
  · simp [afterClimb, Stmt.run, ascending, localRuntime, runtime, meaning, read, dest, length,
      Prove.Source.Typed.Term.eval, resolve, Ref.get, unary, binary, Column.read, inject,
      openMark, Walk.post]

/-- Both passes are bounded even if a link is cyclic or out of range.
The result includes the mutated parameter and the untouched input. -/
theorem find_exact (t : Table) (v : Var) (fuel : Nat) (room : t.rows.slots.length < fuel) :
    find.runMut localRuntime fuel (t, v, ()) =
      some ((t.find v).1, (t.find v).2, v, ()) := by
  obtain ⟨hops, done⟩ := climb_exact fuel t v v t.rows.slots.length fuel room
  let w : Walk := ⟨v, climb t.rows.slots t.rows.slots.length v, hops⟩
  have post := after_exact w t fuel room
  simp only [ascending, w, localRuntime, runtime, meaning] at post done
  simp [find, Routine.runMut, Stmt.run, length, localRuntime, runtime, meaning, read, dest,
    Prove.Source.Typed.Term.eval, resolve, Ref.get, unary, Column.read, unbind, done, post]
  by_cases e : t.marks = [] <;> simp [Walk.post, compressed, Table.find, e]

theorem ty_exact (a : Arena) (v : Var) :
    tyOf.run localRuntime 0 (a, v, ()) = a.tys[v.index]? := by
  simp [tyOf, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
    localRuntime, runtime, meaning, unary, binary, inject]
  cases a.tys[v.index]? <;> rfl

theorem origin_exact (a : Arena) (v : Var) :
    originOf.run localRuntime 0 (a, v, ()) = a.origins[v.index]? := by
  simp [originOf, Routine.run, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
    localRuntime, runtime, meaning, unary, binary, inject]
  cases a.origins[v.index]? <;> rfl

end Blood.Compiler.Infer.Program
