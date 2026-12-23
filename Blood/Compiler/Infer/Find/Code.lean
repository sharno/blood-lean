import Blood.Compiler.Infer.Trail.Code
import Blood.Compiler.Infer.Find.Model

namespace Blood.Compiler.Infer.Program
open Prove.Source (resolve Ref)
open Prove.Source.Typed.Control (Routine Stmt)

/-- Resolved local assignment target. -/
def ref {Γ : Scope} {k : Kind} (name : String)
    (ok : (resolve name k Γ).isSome = true := by rfl) : Ref name k Γ :=
  (resolve name k Γ).get ok

/-- The first pass has an integer hop counter and the current variable. -/
abbrev findArgs : Scope := [("inf", .table), ("var", .uvar)]
/-- Locals shared by both passes. -/
abbrev climbArgs : Scope := [("cur", .uvar), ("hops", .size), ("rows", .size)] ++ findArgs
/-- Cursor for the second walk, retaining the first pass's result. -/
abbrev pathArgs : Scope := [("walk", .uvar), ("left", .size), ("root", .uvar)] ++ climbArgs
/-- Variable-returning statement. -/
abbrev FindStmt := Stmt actions (some .uvar)

/-- First follow parents, consulting each physical row only after checking
the index and the remaining budget. -/
def climbBody : FindStmt climbArgs :=
  .bind "i" .infer (.one .varIndex (read "cur")) <|
  .seq (.whenTrue (.either (.two .ge (read "i") (read "rows"))
    (.two .eq (read "hops") (.lit .zero64))) (.yieldValue rfl (read "cur"))) <|
  .seq (.assign (ref "hops") (.two .sub (read "hops") (.lit .one64))) <|
  .matchOn (.two .get (.one (.column .slots) (read "inf")) (read "i")) <|
    .cons .parent (.seq (.assign (ref (k := .uvar) "cur") (read "parent")) .next) <|
    .cons .root (.yieldValue rfl (read "cur")) .nil

/-- The writer keeps walking via the old parent after replacing its link. -/
def redirect : FindStmt (("parent", .uvar) :: ("w", .size) :: pathArgs) :=
  .seq (.whenTrue (.two .different (read "parent") (read "root"))
    (.act (.set dest .slots (read "w") (.one .link (read "root"))))) <|
  .seq (.assign (ref (k := .uvar) "walk") (read "parent")) .next

/-- Read the final root only as a comparison target during compression. -/
def pathBody : FindStmt pathArgs :=
  .bind "w" .infer (.one .varIndex (read "walk")) <|
  .seq (.whenTrue (.either (.either (.two .same (read "walk") (read "root"))
    (.two .ge (read "w") (read "rows"))) (.two .eq (read "left") (.lit .zero64))) .stop) <|
  .seq (.assign (ref "left") (.two .sub (read "left") (.lit .one64))) <|
  .matchOn (.two .get (.one (.column .slots) (read "inf")) (read "w")) <|
    .cons .parent redirect <| .cons .root .stop .nil

/-- An open mark skips the entire second pass. -/
def afterClimb : FindStmt (("root", .uvar) :: climbArgs) :=
  .early rfl (.two .ne (length .marks dest) (.lit .zero)) (read "root") <|
  .bind "left" .infer (read "rows") <|
  .bind "walk" .infer (read "var") <|
  .seq (.forever pathBody) (.result rfl (read "root"))

/-- Complete two-pass lookup. -/
def find : Routine actions findArgs (some .uvar) where
  visibility := .pub
  name := "InferTable.find"
  passing := fun name => if name = "inf" then .mutable else .value
  body :=
    .bind "rows" .infer (length .slots dest) <|
    .bind "hops" .infer (read "rows") <|
    .bind "cur" .infer (read "var") <|
    .bindLoop rfl "root" .infer climbBody afterClimb

/-- Both immutable columns use the original variable, including non-roots. -/
abbrev accessorArgs : Scope := [("inf", .arena), ("var", .uvar)]

/-- Canonical node id of a variable at creation time. -/
def tyOf : Routine actions accessorArgs (some .ty) where
  visibility := .pub
  name := "InferTable.ty_of"
  body := .result rfl <| .two .get (.one .tys (read "inf")) (.one .varIndex (read "var"))

/-- Original expectation, retained through linking and assignment. -/
def originOf : Routine actions accessorArgs (some .origin) where
  visibility := .pub
  name := "InferTable.origin_of"
  body := .result rfl <| .two .get (.one .origins (read "inf")) (.one .varIndex (read "var"))

end Blood.Compiler.Infer.Program
