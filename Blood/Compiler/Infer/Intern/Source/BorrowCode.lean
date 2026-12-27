import Blood.Compiler.Infer.Intern.Source.Loops

namespace Blood.Compiler.Infer.Intern.Source.Borrow
open Prove.Source.Typed.Control (Routine)

/-- The two mutable parameters are disjoint. -/
abbrev args : Scope := [("ix", .ix), ("table", .types), ("node", .node)]

/-- Bind the full probe result even though the slot matters only on a miss. -/
abbrev probed : Scope := [("found", .found), ("slot", .size), ("h", .hash)] ++ args

/-- Linear mode can return before evaluating a hash or updating the cache. -/
def scan : Code (some .ty) args :=
  .earlyLet rfl (.two .find (.one .nodes (read "table")) (read "node"))
    (.found "i") (.one .ordinal (read "i")) <|
    .bind "n" .infer (.one .length (.one .nodes (read "table"))) <|
    .seq (.act (.pushNode (ref "table" .types) (.one .clone (read "node"))))
      (.exitValue rfl (.one .ordinal (read "n")))

/-- On a miss the node vector grows before the hash is published. -/
def finish : Code (some .ty) probed :=
  .earlyLet rfl (read "found") (.found "c") (.one .ordinal (read "c")) <|
    .bind "n" .infer (.one .length (.one .nodes (read "table"))) <|
    .seq (.act (.pushNode (ref "table" .types) (.one .clone (read "node")))) <|
    .seq (.act (.record (.one .nodes (read "table")) (ref "ix" .ix) (read "h")
      (read "slot") (read "n"))) (.result rfl (.one .ordinal (read "n")))

/-- Compute the query hash exactly once. -/
def lookup : Code (some .ty) args :=
  .bind "h" .infer (.one .hash (read "node")) <|
    .bindPair "found" "slot" (.call .probe (.cons (.one .nodes (read "table")) <|
      .cons (read "ix") <| .cons (read "node") <| .cons (read "h") .nil)) .pair rfl finish

/-- The guard itself has a mutable receiver on both paths. -/
def useScan : Effect args (some .bool) :=
  .scan (.one .nodes (read "table")) (ref "ix" .ix)

/-- Complete public method, with mutability recorded on both arguments. -/
def code : Routine actions args (some .ty) where
  visibility := .pub
  name := "TypeInterner.intern_borrowed"
  passing := fun n => if n = "ix" ∨ n = "table" then .mutable else .value
  body := .seq (.whenEffect useScan scan) lookup

end Blood.Compiler.Infer.Intern.Source.Borrow
