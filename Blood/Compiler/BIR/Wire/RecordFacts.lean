import Blood.Compiler.BIR.Wire.Sound

namespace Blood.Compiler.BIR.Wire

private theorem unique_key {α β : Type} {xs : List α} {x y : α} {key : α → β}
    (ok : (xs.map key).Nodup) (left : x ∈ xs) (right : y ∈ xs) (same : key x = key y) :
    x = y := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem left
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem right
  have eq : (xs.map key)[i]'(by simpa) = (xs.map key)[j]'(by simpa) := by
    simpa only [List.getElem_map] using same
  cases (ok.getElem_inj.mp eq)
  rfl

namespace Checked
open Layout

variable {abi : ABI} {bytes : Bytes} (c : Checked abi bytes)
  {d : RecordDef} {field : Field} {ref : Id .reference} {i : Nat}

/-- There is one layout order, a permutation of the distinct definitions. -/
theorem records :
    c.program.order.Nodup ∧ (c.program.records.map RecordDef.ref).Nodup ∧
    c.program.order.Perm (c.program.records.map RecordDef.ref) ∧
    ∀ d ∈ c.program.records, recordOK c.program d = true := by
  have ok := c.layout
  simp only [valid, Bool.and_eq_true] at ok
  have tables : recordsOK c.program = true := ok.1.1.1.1.1.2
  simp only [recordsOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at tables
  exact ⟨tables.1.2.nodup_iff.mpr tables.1.1, tables.1.1, tables.1.2, tables.2⟩

/-- Every nominal type points to a unique struct, a layout reference,
and a position in the explicit order. -/
theorem record_at (get : c.program.types[i]? = some (.record ref)) :
    ∃ d, d ∈ c.program.records ∧ d.ref = ref ∧ ref ∈ c.program.order ∧
      (∃ digest, c.program.refs[ref.index]? = some (.layout digest)) ∧
      ∀ e ∈ c.program.records, e.ref = ref → d = e := by
  have ok := c.layout
  simp only [valid, Bool.and_eq_true] at ok
  have edge := numbered_get ok.1.1.1.1.2 get
  simp only [earlier, List.contains_iff_mem] at edge
  obtain ⟨_, unique, perm, fields⟩ := c.records
  obtain ⟨d, mem, rfl⟩ := List.mem_map.mp edge
  refine ⟨d, mem, rfl, perm.mem_iff.mpr edge, ?_,
    fun _ hit same => unique_key unique mem hit same.symm⟩
  have row := fields _ mem
  simp only [recordOK, Bool.and_eq_true] at row
  have role := row.1.1
  split at role
  · exact ⟨_, by assumption⟩
  · contradiction

/-- Both the physical index and the field's spelling identify an
existing child type. -/
theorem field_at (mem : d ∈ c.program.records) (get : d.fields[i]? = some field) :
    (∃ ty, c.program.types[field.ty.index]? = some ty) ∧
    ∀ other ∈ d.fields, other.name = field.name → other = field := by
  have row := c.records.2.2.2 _ mem
  simp only [recordOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at row
  have found := List.mem_of_getElem? get
  exact ⟨⟨_, List.getElem?_eq_getElem (row.2 _ found)⟩,
    fun _ hit => unique_key row.1.2 hit found⟩

end Checked
end Blood.Compiler.BIR.Wire
