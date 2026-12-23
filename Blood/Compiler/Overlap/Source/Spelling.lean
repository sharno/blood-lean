import Blood.Compiler.Overlap.Source.Primitives

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Blood.Surface (Expr Fields)

/-- A constructor belonging to the shared path type. -/
def path (member : String) : Expr :=
  .field (.field (.var "blood") "PathStep") member

/-- One CFG case in a match. -/
def cfg (member : String) : Expr :=
  .field (.field (.field (.var "blood") "cfg") "Step") member

/-- One BIR case in a match. -/
def bir (member : String) : Expr :=
  .field (.field (.var "compiler") "BirProj") member

/-- The four result constructors. -/
def verdict (v : Verdict) : Expr :=
  .field (.var "Overlap") (match v with
    | .equal => "Equal"
    | .proper => "Prefix"
    | .disjoint => "DisjointField"
    | .unknown => "MayAlias")

/-- Apply a function by its qualified name. -/
def call (fn x : Expr) := Expr.call fn (.cons x .nil)

/-- A binary helper in the same module. -/
def call₂ (fn : String) (a b : Expr) := Expr.call (.var fn) (.cons a (.cons b .nil))

/-- A receiver with no explicit arguments. -/
def method (x : Expr) (name : String) : Expr := .call (.field x name) .nil

/-- A PathStep field with no omitted fields. -/
def single (head x : Expr) := Expr.record head (.cons "index" x .nil)

/-- A variant and its field ordinal. -/
def variant (head v i : Expr) := Expr.record head (.cons "variant" v (.cons "index" i .nil))

/-- Recover the exact literal syntax. -/
def Const.erase {k : Kind} : Const k → Expr
  | .zero => .number "0"
  | .tag n => .number (toString n.toNat ++ "u8")
  | .truth true => .var "true"
  | .truth false => .var "false"
  | .result v => verdict v
  | .absent => .field (.specialize "Option" (.named "u32")) "None"
  | .deref => path "Deref"
  | .element => path "Element"

/-- Preserve field access versus method call, including the exact receiver. -/
def Unary.erase {a b : Kind} : Unary a b → Expr → Expr
  | .invert, x => .unary .not x
  | .length, x => .field x "len"
  | .root, x => .field x "root"
  | @Unary.steps .cfg, x => .field x "steps"
  | @Unary.steps .bir, x => .field x "projections"
  | .view, x => method x "view_of"
  | @Unary.project .cfg, x => call (.var "cfg_step") x
  | @Unary.project .bir, x => call (.var "bir_step") x
  | .base, x => .field x "step"
  | .register, x => .field x "index"
  | .index, x => call (.field (.field (.var "blood") "Ordinal") "index") x
  | .narrow, x | .ordinal, x => method x "to_u32"
  | .present, x => call (.field (.var "Option") "Some") x
  | .field, i => single (path "Field") i
  | .unionField, i => single (path "UnionField") i

/-- Exact representation of constructors, comparison and binary calls. -/
def Binary.erase {a b c : Kind} : Binary a b c → Expr → Expr → Expr
  | .pair, x, y => .pair x y
  | .variant, x, y => Source.variant (path "VariantField") x y
  | .hole, x, y => .record (.var "HoleStep") (.cons "step" x (.cons "index" y .nil))
  | .less, x, y => .binary .lt x y
  | .lengths, x, y | .same, x, y | .equal, x, y | .registers, x, y | .roots, x, y =>
    .binary .eq x y
  | .different, x, y | .tagsDiffer, x, y => .binary .ne x y
  | .get, x, y => .index x y
  | .split, x, y => call₂ "step_disjoint" x y
  | .compare, x, y => call₂ "steps_overlap" x y
  | @Binary.alias .cfg, x, y => call₂ "cfg_steps_alias" x y
  | @Binary.alias .bir, x, y => call₂ "bir_steps_alias" x y

end Blood.Compiler.Overlap.Source
