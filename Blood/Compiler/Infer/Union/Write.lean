import Blood.Compiler.Infer.Union.Model

namespace Blood.Compiler.Infer

theorem Var.index_ne {a b : Var} (ne : a ≠ b) : a.index ≠ b.index :=
  fun eq => ne (congrArg Var.mk eq)

theorem Rows.set_same {rows : Rows} {i : Nat} {old : Cell} (h : rows.read i = some old) :
    rows.set i old = rows := by
  obtain ⟨slot, rank⟩ := Rows.read_iff.mp h
  obtain ⟨_, hs⟩ := List.getElem?_eq_some_iff.mp slot
  obtain ⟨_, hr⟩ := List.getElem?_eq_some_iff.mp rank
  simp [set, ← hs, ← hr]

namespace Pairing

/-- Evidence needed for the two physical writes. Both row lookups
precede all mutations, and the two writes cannot alias. -/
structure Loaded (p : Pairing) (a : Arena) : Prop where
  /-- The parent exists and both components were read together. -/
  parent : a.table.rows.read p.parent.index = some p.high
  /-- The child exists and both components were read together. -/
  child : a.table.rows.read p.child.index = some p.low
  /-- Equality has already been checked. -/
  apart : p.parent ≠ p.child
  /-- Rank comparison completed. -/
  ordered : p.low.rank ≤ p.high.rank

variable {p : Pairing} {a : Arena} {l r : Var} {x y : Cell}

theorem loaded (ne : l ≠ r) (left : a.table.rows.read l.index = some x)
    (right : a.table.rows.read r.index = some y) : (order l r x y).Loaded a := by
  unfold order
  split
  · exact ⟨right, left, Ne.symm ne, by rename_i win; exact UInt8.le_of_lt win⟩
  · exact ⟨left, right, ne, by rename_i win; exact UInt8.not_lt.mp win⟩

theorem update_rows (h : p.Loaded a) (next : Option Slot) :
    (p.update a next).rows = a.table.rows.set p.parent.index (p.winner next) := by
  unfold update
  split
  · rfl
  · rename_i unchanged
    cases next with
    | some => simp at unchanged
    | none =>
      simp at unchanged
      have same : p.winner none = p.high := by simp [winner, unchanged]
      rw [same, Rows.set_same h.parent]

theorem rows (h : p.Loaded a) (next : Option Slot) :
    (p.attach a next).table.rows = (a.table.rows.set p.parent.index (p.winner next)).set
      p.child.index ⟨.link p.parent, p.low.rank⟩ := by
  unfold attach Table.wrote
  simp only [update_rows h]

theorem changes (h : p.Loaded a) (next : Option Slot) :
    Table.Changes a.table (p.attach a next).table := by
  have first : Table.Changes a.table (p.update a next) := by
    unfold update
    split
    · exact Table.wrote_changes h.parent _
    · exact .refl _
  have retained : (p.update a next).rows.read p.child.index = some p.low := by
    rw [update_rows h, Rows.other (Var.index_ne h.apart), h.child]
  exact first.trans (Table.wrote_changes retained _)

/-- At most two saved rows. The parent's new rank and new constraint
are never logged as separate changes. -/
theorem undo_length (p : Pairing) (a : Arena) (next : Option Slot) :
    (p.attach a next).table.undo.length = a.table.undo.length +
      if a.table.marks.isEmpty then 0 else
        if next.isSome || decide (p.high.rank = p.low.rank) then 2 else 1 := by
  by_cases openTx : a.table.marks = [] <;>
    by_cases changed : (next.isSome || decide (p.high.rank = p.low.rank)) = true <;>
    simp only [attach, update, changed, ↓reduceIte, Table.wrote] <;> simp [openTx]

theorem parent_after (h : p.Loaded a) (next : Option Slot) :
    (p.attach a next).table.rows.read p.parent.index = some (p.winner next) := by
  rw [rows h, Rows.other (Var.index_ne h.apart.symm), Rows.read_set h.parent]

theorem child_after (h : p.Loaded a) (next : Option Slot) :
    (p.attach a next).table.rows.read p.child.index = some ⟨.link p.parent, p.low.rank⟩ := by
  rw [rows h]
  exact Rows.read_set (prev := p.low) (by rw [Rows.other (Var.index_ne h.apart), h.child]) _

theorem other_slot (h : p.Loaded a) (next : Option Slot) {i : Nat} (left : p.parent.index ≠ i)
    (right : p.child.index ≠ i) :
    (p.attach a next).table.rows.slots[i]? = a.table.rows.slots[i]? := by
  rw [rows h]
  simp only [Rows.set, List.getElem?_set_ne left, List.getElem?_set_ne right]

theorem other_rank (h : p.Loaded a) (next : Option Slot) {i : Nat} (left : p.parent.index ≠ i)
    (right : p.child.index ≠ i) :
    (p.attach a next).table.rows.ranks[i]? = a.table.rows.ranks[i]? := by
  rw [rows h]
  simp only [Rows.set, List.getElem?_set_ne left, List.getElem?_set_ne right]

end Pairing
end Blood.Compiler.Infer
