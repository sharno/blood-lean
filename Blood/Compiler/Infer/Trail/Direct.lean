import Blood.Compiler.Infer.Trail.Code
import Blood.Compiler.Infer.Trail.Changes

namespace Blood.Compiler.Infer.Program
open Prove.Source (resolve Ref)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo inject)
open Signature.Vector (appendOne)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem create_exact : create.run localRuntime 0 () = some Table.empty := rfl

/-- Room for the new mark suffices even when the undo stack is at capacity. -/
theorem mark_exact (t : Table) (room : t.marks.length + 1 < 2^64) :
    mark.runMut localRuntime 0 (t, ()) = some (t.mark, t.beginTx, ()) := by
  simp [Routine.runMut, mark, Stmt.run, thenDo, length, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, localRuntime, runtime, meaning, act, unary, make,
    dest, resolve, Ref.get, Ref.set, Column.read, Column.write, appendOne, room,
    Table.mark, Table.beginTx, inject]

/-- Pop at most one mark and check emptiness after the pop, even on a
malformed table that entered the close operation with no active mark. -/
theorem close_exact (t : Table) :
    close.exec localRuntime 0 (t, ()) = some (t.close, ()) := by
  obtain ⟨j, _ | ⟨n, _ | ⟨m, rest⟩⟩⟩ := t <;>
    simp [Routine.exec, close, Stmt.run, thenDo, length, Prove.Source.Typed.Term.eval,
      localRuntime, runtime, meaning, act, unary, binary, dest, resolve, Ref.get, Ref.set,
      Column.read, Column.write, Table.close, List.take_reverse]
  simpa using (List.take_left (l₁ := rest.reverse ++ [m]) (l₂ := [n]))

/-- At a valid physical row, an unmarked write needs no capacity in the
undo log. Only a marked write can extend it. -/
theorem set_exact {t : Table} {i : Nat} {old : Cell} (hit : t.rows.read i = some old)
    (next : Slot) (room : t.marks ≠ [] → t.undo.length + 1 < 2^64) :
    setSlot.exec localRuntime 0 (t, i, next, ()) =
      (t.setSlot i next).map (fun post => (post, i, next, ())) := by
  rw [Table.setSlot_eq hit]
  obtain ⟨slot, rank⟩ := Rows.read_iff.mp hit
  obtain ⟨fits, row⟩ := List.getElem?_eq_some_iff.mp slot
  by_cases openMark : t.marks = []
  · simp [Routine.exec, setSlot, Stmt.run, thenDo, length, Prove.Source.Typed.Term.eval,
      localRuntime, runtime, meaning, act, unary, binary, dest, read, resolve, Ref.get, Ref.set,
      Column.read, Column.write, openMark, fits]
  · simp [Routine.exec, setSlot, Stmt.run, thenDo, length, saved, Prove.Source.Typed.Term.eval,
      Prove.Source.Typed.Actuals.eval, localRuntime, runtime, meaning, act, unary, binary, make,
      dest, read, resolve, Ref.get, Ref.set, Column.read, Column.write, openMark, fits,
      row, rank, appendOne, room openMark]

end Blood.Compiler.Infer.Program
