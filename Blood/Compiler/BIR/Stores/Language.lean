import Blood.Compiler.BIR.Stores.Vocabulary

namespace Blood.Compiler.BIR.Stores.Program
open Prove.Source (resolve)
open Prove.Source.Typed (Language)
open Surface (Expr)

/-- Record projections in the grouped match of proj_ty. -/
def binding (tag binding : String) (tail : Surface.Fields := .nil) : Expr :=
  .record (.field (.var "BirProj") tag) (.cons binding (.var binding) tail)

/-- Surface interpretation of the signatures. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Call := Call
  Collection := Collection
  Pattern := Pattern
  name := fun
    | .proj => "proj_ty"
    | .linear => "own_linear_kind"
    | .origin => "own_origin"
    | .make => "OwnInvalid"
    | .fail => "own_fail"
    | .bound => "own_slot_bound"
  recordHead := fun
    | .make => some (.var "OwnInvalid")
    | .proj | .linear | .origin | .fail | .bound => none
  constant := fun
    | .zero => .number "0"
    | .one => .number "1"
    | .byte n => .number (toString n ++ "u8")
    | .rule .dimensions => .field (.var "OwnRule") "Dimensions"
    | .rule .fillOccupied => .field (.var "OwnRule") "FillOccupied"
  unary := fun
    | .steps, x => .field x "projections"
    | .root, x => .field x "root"
    | .length, x | .count, x => .call (.field x "len") .nil
    | .widen, x => .call (.field x "to_u64") .nil
    | .narrow, x => .call (.field x "to_u32") .nil
    | .slots, x => .field x "slots"
    | .ty, x => .field x "ty"
    | .flags, x => .field x "linear_types"
    | .tags, x => .field x "op_tag"
    | .op, x => .field x "op"
  binary := fun
    | .eq, x, y | .same, x, y => .binary .eq x y
    | .lt, x, y => .binary .lt x y
    | .ge, x, y => .binary .ge x y
    | .sub, x, y => .binary .sub x y
    | .slot, x, y | .hop, x, y | .flag, x, y => .index x y
    | .tag, x, y => .call (.field x "get") (.cons y .nil)
    | .placeTy, x, y => .call (.field (.var "compiler") "place_ty") (.cons x (.cons y .nil))
  pattern := fun
    | .field => .binary .bitOr
        (.binary .bitOr (binding "Field" "field_ty") (binding "UnionField" "field_ty"))
        (binding "Variant" "field_ty")
    | .elem => .binary .bitOr (binding "Index" "elem_ty") (binding "Deref" "elem_ty" .rest)
    | .projected => .field (.var "OwnOpTag") "StoreProjected"
    | .store => .record (.field (.field (.var "compiler") "BirOp") "StorePlace")
        (.cons "place" (.var "place") .nil)
    | .index => .field (.field (.var "compiler") "BirProj") "Index"

/-- Typed, scoped expression. -/
abbrev Term := Prove.Source.Typed.Term language
/-- Value-returning function. -/
abbrev Function := Prove.Source.Typed.Function language
/-- A verifier statement propagates only OwnInvalid failures. -/
abbrev Check := Prove.Source.Typed.Check language .error .check

/-- Source names must resolve at the expected type in the given scope. -/
def read {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Term Γ k :=
  .var ((resolve name k Γ).get ok)

end Blood.Compiler.BIR.Stores.Program
