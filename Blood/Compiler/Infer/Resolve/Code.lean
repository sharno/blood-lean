import Blood.Compiler.Infer.Find.Code
import Blood.Compiler.Infer.Resolve.Model

namespace Blood.Compiler.Infer.Program
open Prove.Source.Typed.Control (Routine Stmt)

/-- Function arguments of InferTable.resolve. -/
abbrev resolveArgs : Scope := [("inf", .arena), ("types", .types), ("id", .ty)]
/-- The main walk and its two counters. -/
abbrev walkArgs : Scope := [("cur", .ty), ("hops", .size), ("rows", .size)] ++ resolveArgs
/-- Additional bindings of the Infer arm. -/
abbrev inferArgs : Scope := [("var", .uvar), ("i", .size)] ++ walkArgs
/-- After calling find and before consulting the root's state. -/
abbrev routeArgs : Scope := [("r", .size), ("root", .uvar)] ++ inferArgs

/-- Statements of a type-valued routine. -/
abbrev TypeStmt := Stmt actions (some .ty)

/-- Test both physical columns before selecting the root state. -/
def routeBody : TypeStmt routeArgs :=
  .seq (.whenTrue (.either
      (.two .ge (read "r") (.one .len (.one .slots (read "inf"))))
      (.two .ge (read "r") (.one .len (.one .tys (read "inf")))))
    (.yieldValue rfl (read "cur"))) <|
  .matchOn (.two .get (.one .slots (read "inf")) (read "r")) <|
    .cons .bound (.seq (.assign (ref (k := .ty) "cur") (read "ty")) .next) <|
    .cons .unassigned
      (.yieldValue rfl (.two .get (.one .tys (read "inf")) (read "r"))) .nil

/-- Both the result and the mutations of find enter the subsequent code. -/
def inferBody : TypeStmt inferArgs :=
  .effect "root" .infer (.find (ref "inf") (read "var")) <|
  .bind "r" .infer (.one .varIndex (read "root")) routeBody

/-- Bound the walk before indexing the type table. -/
def walkBody : TypeStmt walkArgs :=
  .bind "i" .infer (.one .tyIndex (read "cur")) <|
  .seq (.whenTrue (.either (.two .ge (read "i") (read "rows"))
    (.two .eq (read "hops") (.lit .zero64))) (.yieldValue rfl (read "cur"))) <|
  .seq (.assign (ref "hops") (.two .sub (read "hops") (.lit .one64))) <|
  .matchOn (.two .get (.one .nodes (read "types")) (read "i")) <|
    .cons .infer inferBody <| .cons .anyNode (.yieldValue rfl (read "cur")) .nil

/-- The declared source body, including its checked initial addition. -/
def resolveCode : Routine actions resolveArgs (some .ty) where
  visibility := .pub
  name := "InferTable.resolve"
  passing := fun name => if name = "inf" then .mutable else .value
  body :=
    .bind "rows" .infer (.one .len (.one .nodes (read "types"))) <|
    .bind "hops" .infer (.two .add (read "rows") (.one .len (.one .slots (read "inf")))) <|
    .bind "cur" .infer (read "id") <|
    .loopResult rfl walkBody

end Blood.Compiler.Infer.Program
