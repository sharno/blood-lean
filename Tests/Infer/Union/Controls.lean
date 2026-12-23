import Tests.Infer.Union.Cross

namespace Blood.Compiler.Infer.Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Even an absent rank column is detected before any indexed load of
the ranks. The final slot update is never attempted. -/
private def shortRanks : Arena :=
  { Fixtures.tieNarrow.before with table.rows.ranks := [] }

example : unionVars shortRanks ⟨0⟩ ⟨1⟩ = some (.ok (), shortRanks) := by
  rw [union_eq (by intro; decide) (checked_safe _ _ _ (by simp [shortRanks]))]
  rfl

/-- Neither missing canonical name changes whether merging is legal. -/
private def missingNames : Arena := { Fixtures.conflict.before with tys := [] }

example : unionVars missingNames ⟨3⟩ ⟨5⟩ = some (.error (.mismatch ⟨0⟩ ⟨0⟩), missingNames) := by
  rw [union_eq (by intro; decide) (checked_safe _ _ _ (by
    simp [missingNames, Fixtures.conflict]))]
  rfl

/-- Invalid equal maximum ranks trigger a failed primitive in the
interpreter. A wrapped zero would produce a false certificate. -/
private def badRanks : Arena :=
  { Fixtures.tieNarrow.before with table.rows.ranks := [255, 255, 0, 0, 0, 0] }

example : unionVars badRanks ⟨0⟩ ⟨1⟩ = none := by
  unfold unionVars Prove.Source.Typed.Control.Fallible.checked
  rw [ite_eq_left union_source]
  change (Rule.unionCode.exec (Rule.runtime helpers) 0 (badRanks, ⟨0⟩, ⟨1⟩, ())).map _ = none
  have linked : helpers.find = fun t v => some (t.find v) := funext fun t => funext (find_eq t)
  have joined : helpers.join = fun p c => some (p.join c) := funext fun p => funext (join_eq p)
  change (Rule.unionCode.exec (Rule.runtime ⟨helpers.find, helpers.join, helpers.setSlot⟩)
    0 (badRanks, ⟨0⟩, ⟨1⟩, ())).map _ = none
  rw [linked, joined]
  rfl

end Blood.Compiler.Infer.Tests
