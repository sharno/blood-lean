import Tests.Infer.Trail

namespace Blood.Compiler.Infer.Tests

/-- A rank-changing root update followed by a second write to that root. -/
private def start : Table :=
  ⟨⟨⟨[.unbound ⟨14, 9⟩ .general, .unbound ⟨15, 2⟩ (.intLit 0 3)], [0, 0]⟩, []⟩, []⟩

private def nested : Option (Table × Table) := do
  let outer := start.beginTx
  let inner := outer.beginTx
  let promoted ← inner.edit 0 fun row => ⟨.unbound ⟨14, 9⟩ (.intLit 0 3), row.rank + 1⟩
  let joined ← promoted.setSlot 1 (.link ⟨0⟩)
  let bound ← joined.setSlot 0 (.bound ⟨12⟩)
  let committed := bound.close
  return (committed, ← committed.rollback start.mark)

example : nested.map Prod.snd = some start := by decide +kernel
example : nested.map (fun p => (p.1.marks, p.1.undo.length, p.1.rows.ranks)) =
    some ([0], 3, [1, 0]) := by decide +kernel

/-- Repeated offsets do not identify which stack entry to pop. -/
example : start.beginTx.beginTx.rollback start.mark = some start.beginTx := by decide +kernel

/-- The non-transactional path never pushes an undo record. -/
example : (start.setSlot 1 (.link ⟨0⟩)).map Table.toJournal =
    some ⟨⟨[.unbound ⟨14, 9⟩ .general, .link ⟨0⟩], [0, 0]⟩, []⟩ := by decide +kernel

/-- One vector lacks the index of an otherwise well-formed entry. -/
private def missingRank : Table :=
  ⟨⟨⟨start.rows.slots, [0]⟩, [⟨1, ⟨.bound ⟨4⟩, 2⟩⟩]⟩, [0]⟩

example : rollback missingRank ⟨0⟩ 1 = none := by
  rw [rollback_eq _ _ _ (by decide)]
  decide +kernel

/-- An impossible undo offset above the current length has no entries to
pop. The source still closes one mark. Legal callers use the returned mark. -/
example : rollback start.beginTx ⟨3⟩ 0 = some start := by
  rw [rollback_eq _ _ _ (by decide)]
  decide +kernel

example : rollback missingRank ⟨0⟩ 0 = none := insufficient _ _ _ (by decide)

end Blood.Compiler.Infer.Tests
