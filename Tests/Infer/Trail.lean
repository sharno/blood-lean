import Tests.Infer.TrailSource
import Blood.Compiler.Infer.Trail.Execute

namespace Blood.Compiler.Infer.Tests
open Surface.Tests (excerpt)
open Prove.Source.Typed.Control (Routine)
open Program (localRuntime)

set_option maxRecDepth 32768
set_option maxHeartbeats 2500000

/-- Execute each source declaration only after a successful parse and
comparison of the full signature and body. -/
def create := Program.create.checked (excerpt trail 1 1) localRuntime 0 ()

/-- Return the handle and the changed table together. -/
def mark (t : Table) : Option (Mark × Table) :=
  (Program.mark.checkedMut (excerpt trail 4 7) localRuntime 0 (t, ())).map
    (fun (m, post, _) => (m, post))

/-- Mutate only the selected slot and any required trail entry. -/
def setSlot (t : Table) (i : Nat) (s : Slot) : Option Table :=
  (Program.setSlot.execute (excerpt trail 11 14) localRuntime 0 (t, i, s, ())).map Prod.fst

/-- Procedure imported by the rollback loop. -/
def close (t : Table) : Option Table :=
  (Program.close.execute (excerpt trail 18 21) localRuntime 0 (t, ())).map Prod.fst

/-- Execute rollback with a caller-supplied iteration budget. -/
def rollback (t : Table) (m : Mark) (fuel : Nat) : Option Table :=
  (Program.rollback.execute (excerpt trail 24 33) (Program.runtime close) fuel
    (t, m, ())).map Prod.fst

theorem create_eq : create = some Table.empty := by
  rw [create, Routine.checked_eq (fn := Program.create) create_source]
  exact Program.create_exact

theorem mark_eq (t : Table) (room : t.marks.length + 1 < 2^64) :
    mark t = some (t.mark, t.beginTx) := by
  rw [mark, Routine.checkedMut_eq (fn := Program.mark) mark_source, Program.mark_exact t room]
  rfl

theorem set_eq {t : Table} {i : Nat} {old : Cell} (read : t.rows.read i = some old)
    (next : Slot) (room : t.marks ≠ [] → t.undo.length + 1 < 2^64) :
    setSlot t i next = t.setSlot i next := by
  rw [setSlot, Routine.execute_eq (fn := Program.setSlot) set_source, Program.set_exact read next room]
  cases t.setSlot i next <;> rfl

theorem close_eq (t : Table) : close t = some t.close := by
  rw [close, Routine.execute_eq (fn := Program.close) close_source, Program.close_exact]
  rfl

theorem rollback_eq (t : Table) (m : Mark) (fuel : Nat)
    (enough : t.undo.length - m.trail ≤ fuel) :
    rollback t m fuel = t.rollback m := by
  rw [rollback, Routine.execute_eq (fn := Program.rollback) rollback_source,
    Program.rollback_exact close_eq t m fuel enough]
  cases t.rollback m <;> rfl

theorem insufficient (t : Table) (m : Mark) (fuel : Nat)
    (short : fuel < t.undo.length - m.trail) : rollback t m fuel = none := by
  have loop : (Prove.Source.Typed.Control.Stmt.whileLoop (A := Program.actions) (r := none)
      Program.more Program.undoStep).run (Program.runtime close) fuel (t, m, ()) = none :=
    Program.short_loop close fuel t.marks m fuel t.toJournal short
  rw [rollback, Routine.execute_eq (fn := Program.rollback) rollback_source]
  unfold Routine.exec
  dsimp only [Program.rollback]
  rw [Prove.Source.Typed.Control.Stmt.run, loop]
  rfl

/-- From an actual parsed mark to an actual parsed rollback. The hypothesis
allows any number of writes, rank changes and closed child probes. -/
theorem transaction {a b c : Table} {m : Mark} (ok : a.Clean)
    (room : a.marks.length + 1 < 2^64) (opened : mark a = some (m, b))
    (updates : Table.Changes b c) :
    rollback c m (c.undo.length - m.trail) = some a ∧
      ∃ d, close c = some d ∧ Table.Changes a d ∧ d.rows = c.rows := by
  rw [mark_eq a room] at opened
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj opened)
  rw [rollback_eq _ _ _ (Nat.le_refl _)]
  exact ⟨updates.rollback ok, c.close, close_eq c, updates.commit ok, rfl⟩

/-- One source write contributes exactly one reversible row if marked. -/
theorem write {a b : Table} {i : Nat} {old : Cell} {s : Slot}
    (hit : a.rows.read i = some old) (room : a.marks ≠ [] → a.undo.length + 1 < 2^64)
    (updated : setSlot a i s = some b) :
    Table.Changes a b ∧ b.rows.read i = some ⟨s, old.rank⟩ ∧
      b.undo.length = a.undo.length + (if a.marks.isEmpty then 0 else 1) := by
  rw [set_eq hit s room] at updated
  have changes := Table.edit_changes updated
  simp [Table.setSlot, Table.edit, hit] at updated
  subst b
  refine ⟨changes, Rows.read_set hit _, ?_⟩
  cases h : a.marks.isEmpty <;> simp only [Table.wrote, h] <;> rfl

end Blood.Compiler.Infer.Tests
