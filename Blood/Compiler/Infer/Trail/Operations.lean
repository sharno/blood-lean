import Blood.Compiler.Infer.Table

namespace Blood.Compiler.Infer

namespace Journal

/-- Remove exactly one undo entry. Both saved indices must be writable. -/
def pop (j : Journal) : Option Journal := do
  let e :: rest := j.undo | none
  let _ ← j.rows.read e.index
  return ⟨j.rows.set e.index e.prior, rest⟩

/-- Each iteration restores the last write, including the previous rank. -/
def rewind : Nat → Journal → Option Journal
  | 0, j => some j
  | n + 1, j => j.pop.bind (rewind n)

theorem rewind_add (a b : Nat) (j : Journal) :
    rewind (a + b) j = (rewind a j).bind (rewind b) := by
  induction a generalizing j with
  | zero => simp [rewind]
  | succ a ih =>
    rw [Nat.succ_add, rewind, rewind, Option.bind_assoc, funext ih]

theorem pop_push {rows : Rows} {i : Nat} {old : Cell} (hit : rows.read i = some old)
    (next : Cell) (log : List Undo) :
    (Journal.mk (rows.set i next) (⟨i, old⟩ :: log)).pop = some ⟨rows, log⟩ := by
  simp [pop, Rows.read_set hit, Rows.restore hit]

end Journal

namespace Table

/-- Closed tables have no unreachable undo records. -/
def Clean (t : Table) : Prop := t.marks = [] → t.undo = []

/-- Open a checkpoint even if the immediately enclosing mark has the
same trail offset. -/
def beginTx (t : Table) : Table := { t with marks := t.undo.length :: t.marks }

/-- Handle returned by InferTable.mark. -/
def mark (t : Table) : Mark := ⟨t.undo.length⟩

/-- Pop a single mark. Release the undo buffer at the outermost close. -/
def close (t : Table) : Table :=
  let outer := t.marks.tail
  ⟨⟨t.rows, if outer.isEmpty then [] else t.undo⟩, outer⟩

/-- A rollback performs exactly the number of iterations implied by the
current length and the saved offset. -/
def rollback (t : Table) (m : Mark) : Option Table := do
  let j ← t.toJournal.rewind (t.undo.length - m.trail)
  return (Table.mk j t.marks).close

/-- One slot/rank replacement, with an undo record only inside a mark.
Callers read the pair once and pass the same value as the saved row. -/
def wrote (t : Table) (i : Nat) (old next : Cell) : Table :=
  ⟨⟨t.rows.set i next, if t.marks.isEmpty then t.undo else ⟨i, old⟩ :: t.undo⟩, t.marks⟩

/-- Checked update at a variable index. -/
def edit (t : Table) (i : Nat) (f : Cell → Cell) : Option Table := do
  let prior ← t.rows.read i
  return t.wrote i prior (f prior)

/-- A slot-only update, used for binds and parent links. -/
def setSlot (t : Table) (i : Nat) (next : Slot) : Option Table :=
  t.edit i fun prior => { prior with slot := next }

theorem clean_close (t : Table) : t.close.Clean := by
  intro h
  change t.marks.tail = [] at h
  simp [close, h]

theorem clean_begin (t : Table) : t.beginTx.Clean := by simp [Clean, beginTx]

theorem close_begin {t : Table} (h : t.Clean) : t.beginTx.close = t := by
  by_cases openMark : t.marks = []
  · simp only [close, beginTx, List.tail_cons, List.isEmpty_iff.mpr openMark, ↓reduceIte]
    rw [← h openMark]
  · simp [close, beginTx, openMark]

theorem shared_offset (t : Table) : t.beginTx.mark = t.mark ∧
    t.beginTx.beginTx.close = t.beginTx := ⟨rfl, close_begin (clean_begin t)⟩

/-- The rank vector is byte-for-byte unchanged by a slot-only update. -/
theorem setSlot_eq {t : Table} {i : Nat} {old : Cell} (hit : t.rows.read i = some old)
    (s : Slot) : t.setSlot i s = some
      ⟨⟨⟨t.rows.slots.set i s, t.rows.ranks⟩,
        if t.marks.isEmpty then t.undo else ⟨i, old⟩ :: t.undo⟩, t.marks⟩ := by
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp (Rows.read_iff.mp hit).2
  simp [setSlot, edit, hit, wrote, Rows.set, ← eq]

end Table
end Blood.Compiler.Infer
