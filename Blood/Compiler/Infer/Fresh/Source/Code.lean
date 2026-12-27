import Blood.Compiler.Infer.Fresh.Source.Actions
import Blood.Prove.Source.Typed.Block

namespace Blood.Compiler.Infer.Fresh.Source
open Prove.Source (Environment Ref resolve)
open Occurs (State)
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Passing Fallible)

/-- Lookup receiver and original variable. -/
abbrev lookup : Scope := [("inf", .state), ("var", .var)]

/-- Both lookups refer to the original variable, even after a link. -/
def position : Term lookup .size := .one .index (read "var")

/-- Read the original name. -/
def tyOf : Function language lookup .ty :=
  ⟨.pub, "InferTable.ty_of", .value (.two .ty (read "inf") position)⟩

/-- Read the original provenance. -/
def originOf : Function language lookup .origin :=
  ⟨.pub, "InferTable.origin_of", .value (.two .origin (read "inf") position)⟩

/-- The first three parameters may be written. -/
abbrev args : Scope := [("inf", .state), ("types", .types), ("ix", .index),
  ("origin", .origin), ("kind", .kind)]

/-- Mode of each formal in the checked allocator. -/
def passing (n : String) : Passing :=
  if n ∈ ["inf", "types", "ix"] then .mutable else .value

/-- Scope of the interning call. -/
abbrev request : Scope := [("at", .site), ("var", .var)] ++ args

/-- Scope after successful interning. -/
abbrev locals : Scope := ("ty", Kind.ty) :: request

/-- The receiver of the four pushes. -/
def dest : Ref "inf" Kind.state locals := (resolve "inf" Kind.state locals).get (by decide)

/-- The question mark lies inside the initializer. -/
def intern : Fallible actions .error request (some .ty) :=
  .tryValue .reason .id <| .intern ((resolve "types" Kind.types request).get (by decide))
    ((resolve "ix" Kind.index request).get (by decide)) (.call .infer (.cons (read "var") .nil))

/-- Four separate statements followed by the pair-valued tail. -/
def pushes : Fallible actions .error locals (some .pair) :=
  .seq (.act (.push dest .origins (read "origin"))) <|
  .seq (.act (.push dest .slots (.call .unbound
    (.cons (read "at") (.cons (read "origin") (.cons (read "kind") .nil)))))) <|
  .seq (.act (.push dest .ranks (.lit .zero))) <|
  .seq (.act (.push dest .tys (read "ty"))) <|
  .value (.two .pair (read "var") (read "ty"))

/-- Typed body of InferTable.fresh. -/
def code : Fallible actions .error args (some .pair) :=
  .bind "var" .explicit (.value (.one .ofSize (.one .slots (read "inf")))) <|
  .bind "at" .infer (.value (.one .site (read "origin"))) <|
  .bind "ty" .infer intern pushes

end Blood.Compiler.Infer.Fresh.Source
