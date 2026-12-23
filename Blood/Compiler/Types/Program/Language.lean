import Blood.Compiler.Types.Program.Vocabulary

namespace Blood.Compiler.Types.Program
open Prove.Source (Ref resolve)
open Prove.Source.Typed (Language)
open Surface (Expr)

/-- The exact enum tags in the checked sources. -/
def ruleName : Rule → String
  | .collapse => "Collapse"
  | .distinct => "Distinct"
  | .exact => "Exact"

/-- Names in `Rel`. -/
def relName : Rel → String
  | .read => "Read"
  | .write => "Write"
  | .exact => "Exact"

/-- Names in `Binder`. -/
def binderName : Binder → String
  | .view => "View"
  | .mut => "Mut"
  | .move => "Move"

/-- Names in `compiler.ParamConvention`. -/
def conventionName : Convention → String
  | .read => "Read"
  | .inout => "Inout"
  | .move => "Move"

/-- Application to one actual argument. -/
def call (f x : Expr) : Expr := .call f (.cons x .nil)

/-- Nullary method call. -/
def method (v : Expr) (s : String) : Expr := .call (.field v s) .nil

/-- The first-order type library and all its primitive syntax. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Call := Call
  Pattern := Pattern
  Collection := Collection
  name := Call.name
  recordHead := Call.recordHead
  constant := fun
    | .bool b => .var (if b then "true" else "false")
    | .zero => .number "0"
    | .one => .number "1"
    | .max => .field (.field (.var "std") "u32") "MAX"
    | .missing => .implicitTag "None"
    | .empty => .vector .nil
    | .convention k => .field (.field (.var "compiler") "ParamConvention") (conventionName k)
    | .rel r => .field (.var "Rel") (relName r)
    | .rule m r => .field (enumName m "ViewRule") (ruleName r)
    | .differ => .field (.var "TyStep") "Differ"
    | .same => .field (.var "TyStep") "Same"
  unary := fun
    | .nodes, x => .field x "nodes"
    | .wide, x => method x "to_u64"
    | .ofSize, x => call (.field (.var "Ordinal") "of") x
    | .index, x => call (.field (.var "Ordinal") "index") x
    | .neg, x => .unary .not x
    | .nodeCount, x | .paramCount, x | .count, x => method x "len"
    | .mode, x => .field x "binder"
    | .ty, x => .field x "ty"
    | .present, x => call (.implicitTag "Some") x
    | .clone _, x => method x "clone"
  binary := fun
    | .eqSize, x, y | .eqWord, x, y | .eqFlag, x, y => .binary .eq x y
    | .neq, x, y => .binary .ne x y
    | .lt, x, y | .narrower, x, y => .binary .lt x y
    | .ge, x, y => .binary .ge x y
    | .plus, x, y => .binary .add x y
    | .noWider, x, y => .binary .le x y
    | .eqNode, x, y | .eqBinder, x, y => call (.field x "eq") y
    | .pair, x, y => .pair x y
    | .nodeAt, x, y | .atId, x, y | .paramAt, x, y => .index x y
  pattern := fun
    | .node p => p.erase
    | .pair p q => .pair p.erase q.erase
    | .any => .var "_"
    | .rule r => .field (.var "ViewRule") (ruleName r)
    | .rel r => .field (.var "Rel") (relName r)
    | .binder m b => .field (enumName m "Binder") (binderName b)
    | .writable => .binary .bitOr (.field (enumName .checker "Binder") "Mut")
        (.field (enumName .checker "Binder") "Move")
    | .present => call (.implicitTag "Some") (.var "child")

/-- A typed term in this vocabulary. -/
abbrev Term := Prove.Source.Typed.Term language

/-- Branches indexed by subject and result type. -/
abbrev Choices := Prove.Source.Typed.Choices language

/-- A pure function of a statically checked argument list. -/
abbrev Query := Prove.Source.Typed.Function language

/-- Resolve the innermost binding and check its type. -/
def ref {Γ : Scope} {k : Kind} (name : String)
    (ok : (Prove.Source.resolve name k Γ).isSome = true := by rfl) : Ref name k Γ :=
  (Prove.Source.resolve name k Γ).get ok

/-- Variables use the source spelling and must resolve. -/
def read {Γ : Scope} {k : Kind} (name : String)
    (ok : (Prove.Source.resolve name k Γ).isSome = true := by rfl) : Term Γ k :=
  .var (ref name ok)

end Blood.Compiler.Types.Program
