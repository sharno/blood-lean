import Blood.Compiler.Infer.Intern.Checker.Actions
import Blood.Prove.Source.Typed.Block

namespace Blood.Compiler.Infer.Intern.Checker
open Fresh.Source (Unsupported)
open Prove.Source (Environment Ref)
open Prove.Source.Typed (Function Term)
open Prove.Source.Typed.Control (Passing Fallible)

/-- All checker declarations use the same failure type. -/
abbrev Code := Fallible actions .error

/-- Classify array, tuple and SIMD rows for the size computation. -/
def compound : Function language [("node", .node)] .bool :=
  ⟨.priv, "sig_type_has_compound_size", .value (.one .aggregate (.var .head))⟩

/-- Diagnostic constructor including both nested records. -/
def gap : Function language [("what", .what)] .error :=
  ⟨.pub, "sig_gap", .value <| .call .unsupported
    (.cons (.call .construct (.cons (.var .head) .nil)) (.cons (.lit .whole) .nil))⟩

/-- Read-only count check. -/
def rows : Code [("table", .types)] none :=
  .whenTrue (.two .gt (.one .count (.var .head)) (.lit .max))
    (.raise (.one .gap (.lit .malformed)))

/-- The signature for both the layout check and the final method. -/
abbrev args : Scope := [("table", .types), ("ix", .index), ("node", .node)]

/-- The guard returns on all but three aggregate types. -/
def size (tail : Surface.Expr) : Code args none :=
  .leaveIf (.one .neg (.one .compound (.var (.tail (by decide) (.tail (by decide) .head)))))
    (.act (.layout tail))

/-- Source-ordered guard calls followed by the borrowed method. -/
def intern : Code args (some .ty) :=
  .seq (.propagate .reason (.rows .head)) <|
  .seq (.propagate .reason (.size .head (.tail (by decide) .head)
    (.tail (by decide) (.tail (by decide) .head)))) <|
  .act (.borrow .head (.tail (by decide) .head) (.tail (by decide) (.tail (by decide) .head)))

/-- Only the checker interner is mutable during layout checking. -/
def sizeModes (n : String) : Passing := if n = "ix" then .mutable else .value

/-- Interning can also update the type table. -/
def modes (n : String) : Passing := if n = "table" then .mutable else sizeModes n

/-- Read the parsed continuation, preserving the entire declaration
for checking by Fallible.checked. An unrelated function cannot pass
that comparison even if it happens to have a similar continuation. -/
def tailOf (text : String) : Option Surface.Expr := do
  let fn ← Surface.parse text
  let .fails _ _ (.early _ _ tail) := fn.body | none
  return tail

end Blood.Compiler.Infer.Intern.Checker
