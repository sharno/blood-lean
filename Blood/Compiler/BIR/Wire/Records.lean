import Blood.Compiler.BIR.Wire.Schema

namespace Blood.Compiler.BIR.Wire
open Codec

/-- Physical field identity in declaration order. The supported
fragment uses default alignment, retaining field visibility. -/
structure Field where
  /-- Exact UTF-8 field name. -/
  name : String
  /-- Physical module type. -/
  ty : Id .type
  /-- Visibility recorded by the compiler. -/
  hidden : Bool
deriving Repr, DecidableEq

/-- Field alignment must be the default. -/
def field : Codec Field :=
  (text ⊗ (idOf .type).before [0] ⊗ flag).record
    (fun (n, t, h) => ⟨n, t, h⟩) (fun f => (f.name, f.ty, f.hidden))

/-- Plain or linear structures without interior mutability. -/
inductive Discipline where
  /-- No written linearity constraint. -/
  | plain
  /-- Declared linear even if all the fields are scalars. -/
  | linear
deriving Repr, DecidableEq

/-- A default-layout struct, with one unconstrained range per field. -/
structure RecordDef where
  /-- A layout reference, distinct from the type ID. -/
  ref : Id .reference
  /-- Fields in source order. -/
  fields : List Field
  /-- Whether an instance is a linear resource. -/
  discipline : Discipline
deriving Repr, DecidableEq

/-- Default representation and alignment, no interior mutability and no
copy attribute. Regenerating the range vector forces exactly one absent
range per field. -/
def recordDef : Codec RecordDef :=
  let discipline : Codec Discipline := enumeration [.plain, .linear]
  let ranges := ((literal [0]).vector).before [0, 0]
  (idOf .reference ⊗ field.vector ⊗ ranges ⊗ discipline.before [0, 0]).refineAs
    (fun (r, fs, _, d) => some ⟨r, fs, d⟩)
    (fun x => (x.ref, x.fields, List.replicate x.fields.length (), x.discipline))

end Blood.Compiler.BIR.Wire
