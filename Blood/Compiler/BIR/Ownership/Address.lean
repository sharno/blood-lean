import Blood.Compiler.BIR.Ownership.Release

namespace Blood.Compiler.BIR.Ownership
open Blood.Compiler.BIR.Wire (Bytes)
open Compiler.Ownership (Subject Duties beginState advance standalone Reached Sound Discharged)
open Cleanup (State)
variable {bytes : Bytes} {graph : Body} {duty : Duties}
  {v : Linked bytes graph duty} {p : Program} {trace : List Op} {pc i j : Nat}
  {s t u : State} {b : Wire.Block} {c : Code} {ins : Wire.Instruction} {a : Action}
variable {f : Storage} {r : Wire.Id .reg} {id : Wire.Id .slot} {pos : Place}
  {wire : Wire.Place} {src : Nat}

/-- Every possible destination is a slot or a declared direct field.
In particular no dynamic subscript can bypass the store policy. -/
theorem destination_cases (read : f.destination wire = some pos) :
    (wire.steps = [] ∧ f.root wire.root = some pos) ∨
      ∃ k child parent, wire.steps = [.field k child] ∧
        f.locals[wire.root.index]? = some parent ∧
        ⟨parent, .field k.val, child.index⟩ ∈ fields f.physical ∧
        pos = ⟨.local wire.root.index, [.field k.val]⟩ := by
  obtain ⟨base, root, hit⟩ := Option.bind_eq_some_iff.mp read
  split at hit
  · next empty => cases hit; exact .inl ⟨empty, root⟩
  · next k child steps =>
      obtain ⟨parent, loc, rest⟩ := Option.bind_eq_some_iff.mp hit
      obtain ⟨_, existsField, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      simp [guard] at existsField
      exact .inr ⟨k, child, parent, steps, loc, existsField, rfl⟩
  · contradiction

/-- For a field operand the slot, declaration and child node are
selected by the exact indices read from the wire. -/
theorem Linked.field (cert : Linked bytes graph duty)
    {k : Wire.Codec.Word} {child : Wire.Id .type}
    (address : cert.program.storage.destination ⟨id, [.field k child]⟩ = some pos) :
    pos = ⟨.local id.index, [.field k.val]⟩ ∧
    ∃ parent d f ty,
      cert.program.storage.locals[id.index]? = some parent ∧
      cert.wire.program.types[parent]? = some (.record d.ref) ∧
      d ∈ cert.wire.program.records ∧ d.fields[k.val]? = some f ∧ f.ty.index = child.index ∧
      cert.wire.program.types[child.index]? = some ty ∧
      ∀ other ∈ cert.wire.program.records, other.ref = d.ref → other = d := by
  rcases destination_cases address with ⟨impossible, _⟩ |
    ⟨k', child', parent, steps, loc, mem, same⟩
  · contradiction
  · cases steps
    rw [(Storage.original cert.layout).2.2.1] at mem
    exact ⟨same, parent, by
      obtain ⟨d, f, ty, more⟩ := field_layout cert.wire mem
      exact ⟨d, f, ty, loc, more⟩⟩

end Blood.Compiler.BIR.Ownership
