import Blood.Compiler.Infer.Bind.Install
import Blood.Compiler.Infer.Bind.Model

namespace Blood.Compiler.Infer

variable {nodes : List Ty} {a b c : Arena} {x v r l : Var} {k kl kr : Constraint}
  {t u y z : TypeId} {o : Origin} {row : Ty}

namespace Arena

theorem install_missing (miss : a.table.rows.read r.index = none) (t : TypeId) :
    a.install r t = a := by simp [install, Table.setSlot, Table.edit, miss]

theorem install_eq {old : Cell} (hit : a.table.rows.read r.index = some old) (t : TypeId) :
    a.install r t =
      { a with table :=
        ⟨⟨⟨a.table.rows.slots.set r.index (.bound t), a.table.rows.ranks⟩,
          if a.table.marks.isEmpty then a.table.undo else ⟨r.index, old⟩ :: a.table.undo⟩,
          a.table.marks⟩ } := by rw [install, Table.setSlot_eq hit]

/-- The logged row saves the previous constraint and the physical rank,
including when there are already earlier entries for this root. -/
theorem install_edits (a : Arena) (r : Var) (t : TypeId) : Edits a (a.install r t) 1 := by
  cases hit : a.table.rows.read r.index with
  | none => rw [install_missing hit]; exact .refl _ _
  | some old =>
    have changed : Table.Changes a.table (a.install r t).table := by
      rw [install]
      simp only [Table.setSlot, Table.edit, hit, Option.bind_eq_bind, Option.bind_some]
      exact Table.wrote_changes hit _
    refine ⟨?_, ?_, ?_, changed, ?_⟩ <;> rw [install_eq hit] <;> simp
    split <;> simp

/-- A successful update is the partition-preserving substitution used
by the dependency graph proof. -/
theorem installs (ranked : Ranked a) (free : Free a r r k) (t : TypeId) :
    Installs a (a.install r t) r t := by
  obtain ⟨_, _, path, old⟩ := free
  obtain ⟨_, hit⟩ := ranked.read old
  have present := (List.getElem?_eq_some_iff.mp old).choose
  have assigned : (a.install r t).table.rows.slots[r.index]? = some (.bound t) := by
    rw [install_eq hit]
    exact List.getElem?_set_self present
  have other {i : Nat} (ne : r.index ≠ i) :
      (a.install r t).table.rows.slots[i]? = a.table.rows.slots[i]? := by
    rw [install_eq hit]
    exact List.getElem?_set_ne ne
  refine ⟨⟨(a.install_edits r t).count, ?_⟩, (a.install_edits r t).tys,
    by rw [install_eq hit], assigned, fun ne _ => by rw [other ne]⟩
  intro v xs q reach
  induction reach with
  | @here q root =>
    by_cases eq : r = q
    · subst q
      exact ⟨[], .here ⟨.bound t, assigned, rfl⟩⟩
    · obtain ⟨s, label, terminal⟩ := root
      exact ⟨[], .here ⟨s, (other (Var.index_ne eq)).trans label, terminal⟩⟩
  | @via v p _ _ edge _ ih =>
    have ne : r ≠ v := by rintro rfl; exact path.root.not_link edge
    obtain ⟨ys, rest⟩ := ih
    exact ⟨_, .via ((other (Var.index_ne ne)).trans edge) rest⟩

end Arena
end Blood.Compiler.Infer
