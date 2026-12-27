import Blood.Compiler.BIR.Ownership.Expiration

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}

/-- Resolving duplicates preserves the complete physical type node.
Only view numbers can change. -/
theorem graphType_preserves {m : Wire.Module} {id : Nat} :
    m.types[graphType m id]? = m.types[id]? ∧
    (graphType m id = id ∨ ∃ elem, m.types[id]? = some (.view elem)) := by
  unfold graphType
  split
  · next elem hit =>
    have bound := List.idxOf_lt_length_iff.mpr (List.mem_of_getElem? hit)
    exact ⟨(List.getElem?_eq_some_iff.mpr ⟨bound, List.getElem_idxOf bound⟩).trans hit.symm,
      .inr ⟨elem, hit⟩⟩
  · exact ⟨rfl, .inl rfl⟩

/-- A typed field remains justified by the real, ordered declaration.
A view's original type number in that declaration is retained in `field`. -/
theorem graph_field {abi : Wire.ABI} {bytes : Wire.Bytes} (wire : Wire.Checked abi bytes)
    {parent index child : Nat}
    (member : ⟨parent, .field index, child⟩ ∈ graphFields wire.program) :
    ∃ d field ty, declaration wire.program parent = some d ∧ d.fields[index]? = some field ∧
      wire.program.types[field.ty.index]? = some ty ∧ wire.program.types[child]? = some ty ∧
      (child = field.ty.index ∨ ∃ elem, ty = .view elem) := by
  obtain ⟨⟨p, step, ordinal⟩, physical, eq⟩ := List.mem_map.mp member
  cases eq
  obtain ⟨d,field,get,hit,rfl⟩ := projected.mp physical
  obtain ⟨ty, actual⟩ := (wire.field_at (declared get).2 hit).1
  have same := graphType_preserves (m := wire.program) (id := field.ty.index)
  refine ⟨d, field, ty, get, hit, actual, same.1.trans actual, ?_⟩
  rcases same.2 with exactId | ⟨elem, alias⟩
  · exact .inl exactId
  · exact .inr ⟨elem, Option.some.inj (actual.symm.trans alias)⟩

/-- Even if the field declaration, access and checked graph each
use different numbers, the borrowed element is exactly the same. -/
theorem Linked.view_field (v : Linked bytes graph duty)
    {id : Wire.Id .slot} {k : Wire.Codec.Word} {child elem : Wire.Id .type} {pos : Place}
    (view : v.wire.program.types[child.index]? = some (.view elem))
    (access : v.program.storage.address ⟨id, [.field k child]⟩ = some pos) :
    pos = ⟨.local id.index, [.field k.val]⟩ ∧
    ∃ parent d field, v.program.storage.locals[id.index]? = some parent ∧
      declaration v.wire.program parent = some d ∧ d.fields[k.val]? = some field ∧
      v.wire.program.types[field.ty.index]? = some (.view elem) ∧
      v.wire.program.types[graphType v.wire.program field.ty.index]? = some (.view elem) := by
  have physical := (Storage.original v.layout).2.2.1
  simp only [Storage.address, physical, view, ↓reduceIte] at access
  obtain ⟨parent, localId, more⟩ := Option.bind_eq_some_iff.mp access
  obtain ⟨d, row, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨field, atIndex, more⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_, valid, done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  simp [guard] at valid
  obtain ⟨x, fieldTy, opTy⟩ := viewField_same valid
  cases opTy.symm.trans view
  exact ⟨rfl, parent, d, field, localId, row, atIndex, fieldTy,
    graphType_preserves.1.trans fieldTy⟩

end Blood.Compiler.BIR.Ownership
