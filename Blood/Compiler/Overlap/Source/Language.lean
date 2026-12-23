import Blood.Compiler.Overlap.Source.Pattern

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

/-- A single primitive vocabulary for the twelve helpers and Eq. -/
abbrev language : Language where
  Kind := Kind
  Call := fun _ _ => Empty
  name := Empty.elim
  spell := spelling
  truth := .bool
  size := .size
  Const := Const
  Unary := Unary
  Binary := Binary
  Pattern := Pattern
  constant := Const.erase
  unary := Unary.erase
  binary := Binary.erase
  pattern := Pattern.erase

/-- The interpretation differs only by its imported function bodies. -/
abbrev meaning (calls : Imports) : Meaning language where
  Value := Value
  invoke := Empty.elim
  test := id
  boolean := id
  bound := id
  index := id
  constant := literal
  unary := unary calls
  binary := binary calls
  collect := Empty.elim
  elements := Empty.elim
  select := Pattern.select

/-- Typed expressions in this module. -/
abbrev Term := Prove.Source.Typed.Term language

/-- A checked body with explicit result and arguments. -/
abbrev Routine := Prove.Source.Typed.Function language

/-- A proof-carrying local reference in any of the following contexts. -/
def read {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by first | decide | simp [resolve]) : Term Γ k :=
  .var ((resolve name k Γ).get ok)

/-- A repeated pair of parameter names at a given type. -/
abbrev pair (k : Kind) : Scope := [("a", k), ("b", k)]

/-- Run an implementation with both arguments, without assuming it succeeds. -/
def invoke {k r : Kind} (fn : Routine (pair k) r) (deps : Imports) (a b : Value k) :
    Option (Value r) := fn.body.run (meaning deps) (a, b, ())

end Blood.Compiler.Overlap.Source
