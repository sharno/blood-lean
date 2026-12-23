import Blood.Compiler.Infer.Union.Rank

namespace Blood.Compiler.Infer

namespace Arena

/-- The shared effect of inference operations inside an open transaction.
The bound counts possible new undo entries, not all physical writes. -/
structure Edits (a b : Arena) (limit : Nat) : Prop where
  /-- Canonical names never change. -/
  tys : b.tys = a.tys
  /-- The original expectation column never changes. -/
  origins : b.origins = a.origins
  /-- No allocation under this operation. -/
  count : b.table.rows.slots.length = a.table.rows.slots.length
  /-- The transaction can be rolled back. -/
  changes : Table.Changes a.table b.table
  /-- Space needed on the undo stack. -/
  budget : b.table.undo.length ≤ a.table.undo.length + limit

variable {a b c : Arena} {n m : Nat} {x y : Var} {p : Pairing}

theorem Edits.refl (a : Arena) (n : Nat) : Edits a a n :=
  ⟨rfl, rfl, rfl, .refl _, Nat.le_add_right _ _⟩

theorem Edits.trans (ab : Edits a b n) (bc : Edits b c m) : Edits a c (n + m) := by
  refine ⟨bc.tys.trans ab.tys, bc.origins.trans ab.origins, bc.count.trans ab.count,
    ab.changes.trans bc.changes, ?_⟩
  exact Nat.le_trans bc.budget (by rw [← Nat.add_assoc]; exact Nat.add_le_add_right ab.budget _)

theorem Edits.weaken (ab : Edits a b n) (le : n ≤ m) : Edits a b m :=
  { ab with budget := Nat.le_trans ab.budget (Nat.add_le_add_left le _) }

theorem Preserved.edits (h : Preserved a b) : Edits a b 0 :=
  ⟨h.tys, h.origins, h.count, h.changes, by simp [h.undo]⟩

/-- Strip a pair of lookups from the front of an operation. -/
theorem Preserved.thenEdits (ab : Preserved a b) (bc : Edits b c n) : Edits a c n := by
  simpa only [Nat.zero_add] using ab.edits.trans bc

theorem attach_edits (loaded : p.Loaded a) (next : Option Slot) : Edits a (p.attach a next) 2 := by
  refine ⟨rfl, rfl, ?_, Pairing.changes loaded next, ?_⟩
  · rw [Pairing.rows loaded]
    simp [Rows.set]
  · rw [Pairing.undo_length]
    split <;> first | omega | split <;> omega

theorem combine_edits (l r : Var) (loaded : p.Loaded a) : Edits a (a.combine l r p).2 2 := by
  unfold combine
  cases p.plan with
  | error _ => exact .refl _ _
  | ok next => exact attach_edits loaded next

theorem unionRoots_edits (a : Arena) (l r : Var) : Edits a (a.unionRoots l r).2 2 := by
  unfold unionRoots
  split
  · exact .refl _ _
  · rename_i ne
    split
    · rename_i _ _ left right
      exact combine_edits l r (Pairing.loaded ne left right)
    all_goals exact .refl _ _

/-- The journal law and its two-entry upper bound are independent of
forest well-formedness, the input kinds and the returned error. -/
theorem union_edits (a : Arena) (x y : Var) : Edits a (a.unionVars x y).2 2 :=
  (lookup_preserves a x).thenEdits ((lookup_preserves (a.lookup x).2 y).thenEdits
    (unionRoots_edits _ _ _))

/-- Mismatched literal families leave no writes under a checkpoint,
even when either argument is far below its representative. -/
theorem union_failed {e : UnifyErr} (failed : a.unionVars x y = (.error e, b)) :
    Preserved a b := by
  have both := (lookup_preserves a x).trans (lookup_preserves (a.lookup x).2 y)
  unfold unionVars unionRoots at failed
  simp only at failed
  split at failed
  · cases (Prod.mk.inj failed).1
  split at failed
  · unfold combine at failed
    split at failed
    · exact (Prod.mk.inj failed).2 ▸ both
    · cases (Prod.mk.inj failed).1
  all_goals cases (Prod.mk.inj failed).1

end Arena
end Blood.Compiler.Infer
