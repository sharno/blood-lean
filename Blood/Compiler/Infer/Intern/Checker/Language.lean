import Blood.Compiler.Infer.Intern.Checker.Types

namespace Blood.Compiler.Infer.Intern.Checker
open Fresh.Source (Unsupported)
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Language Meaning)

/-- Literals used on the diagnostic and entry-checking paths. -/
inductive Literal : Kind → Type where
  /-- Largest unsigned 32-bit value after widening. -/
  | max : Literal .size
  /-- Failure category. -/
  | malformed : Literal .what
  /-- Failure site. -/
  | whole : Literal .site

/-- Projections and predicates have their written spelling. -/
inductive Unary : Kind → Kind → Type where
  /-- Physical count of nodes. -/
  | count : Unary .types .size
  /-- Three-way tag test. -/
  | aggregate : Unary .node .bool
  /-- Invoke the checked shape classifier. -/
  | compound : Unary .node .bool
  /-- Predicate negation. -/
  | neg : Unary .bool .bool
  /-- Imported diagnostic constructor. -/
  | gap : Unary .what .error

/-- The count check is strictly greater than the largest representable ID. -/
inductive Binary : Kind → Kind → Kind → Type where
  /-- Unsigned greater-than. -/
  | gt : Binary .size .size .bool

/-- The two records constructed by sig_gap. -/
inductive Make : Scope → Kind → Type where
  /-- A construct failure. -/
  | construct : Make [("what", .what)] .feature
  /-- Full diagnostic. -/
  | unsupported : Make [("feature", .feature), ("site", .site)] .error

private def qualified (ty member : String) : Surface.Expr :=
  .field (.field (.var "blood") ty) member

private def aggregates : Surface.Expr :=
  .binary .bitOr (.binary .bitOr (.implicitTag "Array") (.implicitTag "Tuple"))
    (.implicitTag "Simd")

/-- Preserve the qualified names, the widening of the maximum and
the exact association of the tag alternatives. -/
abbrev language : Language where
  Kind := Kind
  spell := spell
  truth := .bool
  size := .size
  Const := Literal
  Unary := Unary
  Binary := Binary
  Call := Make
  name := fun | .construct => "Construct" | .unsupported => "Unsupported"
  recordHead := fun
    | .construct => some (qualified "Feature" "Construct")
    | .unsupported => some (.field (.var "blood") "Unsupported")
  Pattern := fun _ _ => Empty
  constant := fun
    | .max => .call (.field (.field (.field (.var "std") "u32") "MAX") "to_u64") .nil
    | .malformed => qualified "Construct" "Malformed"
    | .whole => qualified "Site" "Whole"
  unary := fun
    | .count, t => .call (.field (.field t "nodes") "len") .nil
    | .aggregate, x => .isTag x aggregates
    | .compound, x => .call (.var "sig_type_has_compound_size") (.cons x .nil)
    | .neg, x => .unary .not x
    | .gap, x => .call (.var "sig_gap") (.cons x .nil)
  binary := fun | .gt, x, y => .binary .gt x y
  pattern := Empty.elim

/-- Evaluate all operands at the caller's cache type. -/
abbrev meaning {σ : Type} (lib : Library σ) : Meaning language where
  Value := Value σ
  test := id
  boolean := id
  bound := id
  index := id
  constant := fun
    | .max => (2^32 : Nat) - 1
    | .malformed => .malformed
    | .whole => .whole
  unary := fun
    | .count, ns => some ns.length
    | .aggregate, node => some (aggregate node)
    | .compound, node => lib.compound node
    | .neg, b => some (!b)
    | .gap, what => lib.gap what
  binary := fun | .gt, x, y => some (decide (x > y))
  invoke := fun
    | .construct, (what, ()) => some (.construct what)
    | .unsupported, (.construct .malformed, .whole, ()) => some .malformed
  select := Empty.elim
  collect := Empty.elim
  elements := Empty.elim

end Blood.Compiler.Infer.Intern.Checker
