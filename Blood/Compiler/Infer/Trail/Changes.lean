import Blood.Compiler.Infer.Trail.Operations

namespace Blood.Compiler.Infer.Table

/-- A computation between checkpoints. It preserves the open-mark stack.
Under a mark, undoing just its own suffix recovers the entire old journal.
Outside a mark there can be no retained writes to the trail. -/
structure Changes (a b : Table) : Prop where
  /-- The same transactions are in scope. -/
  marks : b.marks = a.marks
  /-- Outermost writes cost no undo entries. -/
  closed : a.marks = [] → b.undo = a.undo
  /-- No prefix of an existing undo buffer has been consumed. -/
  length : a.undo.length ≤ b.undo.length
  /-- Restore every slot and rank, including overwritten intermediate states. -/
  rewind : a.marks ≠ [] →
    b.toJournal.rewind (b.undo.length - a.undo.length) = some a.toJournal

variable {a b c : Table}

theorem Changes.refl (a : Table) : Changes a a := by
  exact ⟨rfl, fun _ => rfl, Nat.le_refl _, by simp [Journal.rewind]⟩

theorem Changes.trans (ab : Changes a b) (bc : Changes b c) : Changes a c := by
  refine ⟨bc.marks.trans ab.marks, fun h => (bc.closed (ab.marks.trans h)).trans (ab.closed h),
    Nat.le_trans ab.length bc.length, ?_⟩
  intro openMark
  have left := ab.length
  have right := bc.length
  rw [show c.undo.length - a.undo.length =
    c.undo.length - b.undo.length + (b.undo.length - a.undo.length) by omega,
    Journal.rewind_add, bc.rewind (ab.marks ▸ openMark)]
  exact ab.rewind openMark

theorem Changes.clean (ab : Changes a b) (ok : a.Clean) : b.Clean := by
  intro closed
  have h := ab.marks.symm.trans closed
  exact (ab.closed h).trans (ok h)

theorem wrote_changes {i : Nat} {old : Cell} (hit : a.rows.read i = some old) (next : Cell) :
    Changes a (a.wrote i old next) := by
  refine ⟨rfl, by simp [wrote], ?_, ?_⟩
  · by_cases e : a.marks = [] <;> simp [wrote, e]
  · intro active
    simp [wrote, active, Journal.rewind, Journal.pop_push hit]

theorem edit_changes {i : Nat} {f : Cell → Cell} (ok : a.edit i f = some b) : Changes a b := by
  simp [edit, Option.bind_eq_some_iff] at ok
  obtain ⟨old, hit, rfl⟩ := ok
  exact wrote_changes hit _

/-- Any read-only change of representation, such as path compression,
is legal when the caller has no rollback point. -/
theorem outside (empty : a.marks = []) (rows : Rows) :
    Changes a { a with rows := rows } := by
  exact ⟨rfl, fun _ => rfl, Nat.le_refl _, fun active => False.elim (active empty)⟩

/-- The key transaction law. No bound on the write count or restriction
on repeated indices is needed. -/
theorem Changes.rollback (ab : Changes a.beginTx b) (ok : a.Clean) :
    b.rollback a.mark = some a := by
  have undo := ab.rewind (by simp [beginTx])
  unfold Table.rollback
  change (b.toJournal.rewind (b.undo.length - a.beginTx.undo.length)).bind _ = _
  rw [undo, ab.marks]
  exact congrArg some (close_begin ok)

/-- Committing inside an outer transaction keeps all its undo information.
At depth one it drops it. The next outer rollback can use the same law. -/
theorem Changes.commit (ab : Changes a.beginTx b) (ok : a.Clean) : Changes a b.close := by
  have marks : b.marks.tail = a.marks := by rw [ab.marks]; rfl
  refine ⟨marks, ?_, ?_, ?_⟩
  · intro empty
    simp [Table.close, marks, empty, ok empty]
  · by_cases h : a.marks = []
    · simp [ok h]
    · simpa [Table.close, marks, h, beginTx] using ab.length
  · intro active
    have saved : b.close.toJournal = b.toJournal := by simp [Table.close, marks, active]
    change b.close.toJournal.rewind (b.close.toJournal.undo.length - a.undo.length) = _
    rw [saved]
    exact ab.rewind (by simp [beginTx])

/-- A child transaction can commit and still be wholly undone by the
outer transaction, including if both checkpoint offsets coincide. -/
theorem nested (ok : a.Clean) (first : Changes a.beginTx b) (inner : Changes b.beginTx c) :
    c.close.rollback a.mark = some a := by
  exact (first.trans (inner.commit (first.clean a.clean_begin))).rollback ok

end Blood.Compiler.Infer.Table
