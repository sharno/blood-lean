import Blood.Compiler.Infer.Trail.Direct

namespace Blood.Compiler.Infer.Program
open Prove.Source (resolve Ref)
open Prove.Source.Typed.Control (Stmt Routine Exit thenDo unbind)

set_option maxHeartbeats 2500000
set_option maxRecDepth 16384

/-- A read of a length is independent of how the stack is represented. -/
theorem more_exact (t : Table) (m : Mark) :
    more.eval meaning (t, m, ()) = some (decide (t.undo.length > m.trail)) := by
  simp [more, length, Prove.Source.Typed.Term.eval, read, dest, resolve, Ref.get, meaning, unary,
    binary, Column.read]

/-- Truncating at the last physical index removes only the top entry. -/
theorem truncate_last (e : Undo) (log : List Undo) :
    ((e :: log).reverse.take log.length).reverse = log := by
  simp only [List.take_reverse, List.reverse_reverse, List.length_cons, Nat.add_sub_cancel_left]
  rfl

/-- Continue from the state following an ordinary undo iteration. -/
def restored (marks : List Nat) (m : Mark) (j : Journal) :
    Exit Unit × Table × Mark × Unit := (.normal, ⟨j, marks⟩, m, ())

/-- A single iteration either restores both columns or has no result.
There is no state containing the new slot with the wrong rank. -/
theorem step_exact (lib : Close) (fuel : Nat) (r : Rows) (e : Undo) (log : List Undo)
    (marks : List Nat) (m : Mark) :
    undoStep.run (runtime lib) fuel (⟨⟨r, e :: log⟩, marks⟩, m, ()) =
      (Journal.mk r (e :: log)).pop.map (restored marks m) := by
  simp [undoStep, restore, Stmt.run, thenDo, unbind, length, Prove.Source.Typed.Term.eval,
    runtime, meaning, act, unary, binary, dest, read, resolve, Ref.get, Ref.set, Column.read,
    Column.write, truncate_last, -List.reverse_cons, Journal.pop, Rows.read, Rows.set]
  by_cases left : e.index < r.slots.length
  · by_cases right : e.index < r.ranks.length <;> simp [left, right, restored]
  · simp [left]

end Blood.Compiler.Infer.Program
