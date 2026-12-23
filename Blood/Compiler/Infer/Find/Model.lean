import Blood.Compiler.Infer.Trail.Changes

namespace Blood.Compiler.Infer

/-- Link traversal runs for at most the number of rows. A malformed
parent is returned directly on the next out-of-range test. -/
def climb (slots : List Slot) : Nat → Var → Var
  | 0, v => v
  | steps+1, v =>
    match slots[v.index]? with
    | some (.link p) => climb slots steps p
    | some (.unbound ..) | some (.bound _) | none => v

/-- Walk the original parents while redirecting only indirect links.
Stop before the root even on malformed cyclic input. -/
def compress (root : Var) : Nat → Var → List Slot → List Slot
  | 0, _, slots => slots
  | steps+1, v, slots =>
    if v = root then slots else
      match slots[v.index]? with
      | some (.link p) =>
        let changed := if p = root then slots else slots.set v.index (.link root)
        compress root steps p changed
      | some (.unbound ..) | some (.bound _) | none => slots

/-- A closed table allows direct link updates. An open mark forces a
read-only lookup. No path compression write needs an undo entry. -/
def Table.find (t : Table) (v : Var) : Var × Table :=
  let slots := t.rows.slots
  let root := climb slots slots.length v
  if t.marks.isEmpty then
    (root, { t with rows.slots := compress root slots.length v slots })
  else (root, t)

theorem compress_length (root : Var) (n : Nat) (v : Var) (xs : List Slot) :
    (compress root n v xs).length = xs.length := by
  induction n generalizing v xs with
  | zero => rfl
  | succ n ih =>
    rw [compress]
    split
    · rfl
    · split
      · rw [ih]
        split <;> simp
      all_goals rfl

theorem Table.find_root (t : Table) (v : Var) :
    (t.find v).1 = climb t.rows.slots t.rows.slots.length v := by
  simp [find]
  split <;> rfl

theorem Table.find_marked {t : Table} (openMark : t.marks ≠ []) (v : Var) :
    t.find v = (climb t.rows.slots t.rows.slots.length v, t) := by
  simp [find, openMark]

theorem Table.find_changes (t : Table) (v : Var) : t.Changes (t.find v).2 := by
  by_cases e : t.marks = []
  · simp only [find, List.isEmpty_iff.mpr e, ↓reduceIte]
    exact outside e _
  · rw [find_marked e]
    exact Changes.refl _

theorem Table.find_shape (t : Table) (v : Var) :
    let post := (t.find v).2
    post.rows.slots.length = t.rows.slots.length ∧ post.rows.ranks = t.rows.ranks ∧
      post.undo = t.undo ∧ post.marks = t.marks := by
  by_cases e : t.marks = [] <;> simp [find, e, compress_length]

end Blood.Compiler.Infer
