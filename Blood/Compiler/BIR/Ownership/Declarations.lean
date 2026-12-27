import Blood.Compiler.BIR.Wire.RecordFacts
import Blood.Compiler.Ownership.Replay

namespace Blood.Compiler.BIR.Ownership

/-- The binder ordinal of a closed struct comes from the explicit
layout order. Definition, type and binder indices need not agree. -/
def nominal (m : Wire.Module) (ref : Wire.Id .reference) : Option Ty := do
  return .named [← m.order.idxOf? ref] false []

/-- Resolve a physical type to the declaration that owns its fields. -/
def declaration (m : Wire.Module) (parent : Nat) : Option Wire.RecordDef := do
  let .record ref ← m.types[parent]? | none
  m.records.find? (·.ref == ref)

/-- A linear struct with only scalar fields still carries a unique
right even when its register needs no reference counting. -/
def ticket (m : Wire.Module) (id : Wire.Id .type) : Bool :=
  (declaration m id.index).any fun d =>
    d.discipline == .linear && d.fields.all fun f =>
      m.types[f.ty.index]?.any fun ty =>
        ty == .unit || ty == .bool || ty == .scalar .u64

/-- The field table is reconstructed without using the graph's paths. -/
def fields (m : Wire.Module) : List Projection :=
  (List.range m.types.length).flatMap fun parent =>
    (declaration m parent).toList.flatMap fun d =>
      d.fields.zipIdx.map fun (f, i) => ⟨parent, .field i, f.ty.index⟩

/-- The graph may list a field more than once in access order. Each
such row must agree with the independently decoded layout. Indices
derive their element type from the slice node in the ordinary checker. -/
def acceptsProjection (m : Wire.Module) (p : Projection) : Bool :=
  match p.step with
  | .field _ => (fields m).contains p
  | .index _ => true
  | .unionField _ | .payload .. | .deref => false

variable {m : Wire.Module} {p i child : Nat} {d : Wire.RecordDef} {f : Wire.Field}

/-- Resolving a declaration witnesses both its exact type edge and
its physical row. -/
theorem declared (get : declaration m p = some d) :
    m.types[p]? = some (.record d.ref) ∧ d ∈ m.records := by
  unfold declaration at get
  obtain ⟨ty, atType, rest⟩ := Option.bind_eq_some_iff.mp get
  split at rest <;> try contradiction
  have same := List.find?_some rest
  simp only [beq_iff_eq] at same
  exact ⟨by rw [same]; exact atType, List.mem_of_find?_eq_some rest⟩

/-- A lifted projection has exactly its declaration's child type,
including when several fields have the same type. -/
theorem projected :
    ⟨p, .field i, child⟩ ∈ fields m ↔
      ∃ d f, declaration m p = some d ∧ d.fields[i]? = some f ∧ f.ty.index = child := by
  simp only [fields, List.mem_flatMap, List.mem_range, Option.mem_toList, List.mem_map,
    Prod.exists, Projection.mk.injEq, Step.field.injEq, List.mk_mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨parent, _, row, hit, field, index, atIndex, rfl, rfl, rfl⟩
    exact ⟨row, field, hit, atIndex, rfl⟩
  · rintro ⟨row, field, hit, atIndex, rfl⟩
    have bound := (List.getElem?_eq_some_iff.mp (declared hit).1).choose
    exact ⟨p, bound, row, hit, field, i, atIndex, rfl, rfl, rfl⟩

/-- A lifted field is backed by a unique, originally encoded declaration. -/
theorem field_layout {abi : Wire.ABI} {bytes : Wire.Bytes} (c : Wire.Checked abi bytes)
    (mem : ⟨p, .field i, child⟩ ∈ fields c.program) :
    ∃ d f ty, c.program.types[p]? = some (.record d.ref) ∧ d ∈ c.program.records ∧
      d.fields[i]? = some f ∧ f.ty.index = child ∧ c.program.types[child]? = some ty ∧
      ∀ other ∈ c.program.records, other.ref = d.ref → other = d := by
  obtain ⟨row, field, found, hit, rfl⟩ := projected.mp mem
  obtain ⟨edge, present⟩ := declared found
  obtain ⟨_, _, _, _, _, unique⟩ := c.record_at edge
  obtain ⟨ty, known⟩ := (c.field_at present hit).1
  refine ⟨row, field, ty, edge, present, hit, rfl, known, ?_⟩
  intro other actual same
  exact (unique other actual same).symm.trans (unique row present rfl)

end Blood.Compiler.BIR.Ownership
