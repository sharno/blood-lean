import Blood.Compiler.Infer.Unify.Language

namespace Blood.Compiler.Infer.Unify.Strip
open Unify.Source (Scope Kind language meaning read)
open Prove.Source (Ref)
open Prove.Source.Typed.Control (Stmt Routine pureActions localOnly)

/-- The declaration uses only local writes. -/
abbrev actions := pureActions language

/-- No external mutable operations are available to the loop. -/
abbrev machine := localOnly meaning

/-- A resolved assignment place. -/
def ref {Γ : Scope} {k : Kind} (name : String)
    (ok : (Prove.Source.resolve name k Γ).isSome = true := by rfl) : Ref name k Γ :=
  (Prove.Source.resolve name k Γ).get ok

/-- Body type table, starting ID and relation. -/
abbrev args : Scope := [("types", .types), ("id", .ty), ("rel", .rel)]

/-- The remaining allowance is the only other mutable local. -/
abbrev locals : Scope := [("cur", .ty), ("hops", .size), ("rows", .size)] ++ args

/-- Even when the next row is missing, the loop first assigns the
view element, then yields it at the following bounds check. -/
def body : Stmt actions (some .ty) locals :=
  .bind "i" .infer (.one .index (read "cur")) <|
  .seq (.whenTrue (.either (.two .ge (read "i") (read "rows"))
    (.two .sizeEq (read "hops") (.lit .zero64))) (.yieldValue rfl (read "cur"))) <|
  .seq (.assign (ref (k := .size) "hops") (.two .sub (read "hops") (.lit .one64))) <|
  .matchOn (.two .atNode (read "types") (read "i")) <|
    .cons (.element .view "elem") (.seq (.assign (ref (k := .ty) "cur") (read "elem")) .next) <|
    .cons .anyNode (.yieldValue rfl (read "cur")) .nil

/-- Read mode initializes the guard from the physical row count. -/
def code : Routine actions args (some .ty) where
  visibility := .pub
  name := "infer_strip_view"
  body :=
    .early rfl (.one .neg (.isTag (read "rel") .readRel)) (read "id") <|
    .bind "rows" .infer (.one .count (read "types")) <|
    .bind "hops" .infer (read "rows") <|
    .bind "cur" .infer (read "id") <|
    .loopResult rfl body

end Blood.Compiler.Infer.Unify.Strip
