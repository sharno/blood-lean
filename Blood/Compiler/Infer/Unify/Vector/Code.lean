import Blood.Compiler.Infer.Unify.Step.Code
import Blood.Compiler.Infer.Unify.Vector.Pairs

namespace Blood.Compiler.Infer.Unify.Vector
open Unify.Source (Scope read dest seen)

/-- Shared portion of the signatures. -/
abbrev prefixArgs : Scope :=
  [("inf", .state), ("types", .types), ("sigs", .sigs), ("seen", .memo)]

/-- Arbitrary vectors with a supplied comparison policy. -/
abbrev listArgs : Scope := prefixArgs ++ [("xs", .ids), ("ys", .ids), ("rel", .rel)]

/-- Parameters are always compared under the exact policy. -/
abbrev paramArgs : Scope := prefixArgs ++ [("ps", .params), ("qs", .params)]

/-- Index both type vectors at the loop variable. -/
def listCall : Step.Effect (("i", .size) :: listArgs) (some .outcome) :=
  .compare .child dest (read "types") (read "sigs") seen
    (.two .idAt (read "xs") (read "i")) (.two .idAt (read "ys") (read "i")) (read "rel")

/-- One iteration of infer_unify_list. -/
def listBody : Step.Block (("i", .size) :: listArgs) none := .propagate .reason listCall

/-- A count from the first vector, regardless of the second vector. -/
def list : Step.Block listArgs none :=
  .range "i" .infer (.lit .zero) (.one .idCount (read "xs")) listBody

/-- Index both parameters, then read their type fields. -/
def paramCall : Step.Effect (("i", .size) :: paramArgs) (some .outcome) :=
  .compare .child dest (read "types") (read "sigs") seen
    (.one .paramType (.two .paramAt (read "ps") (read "i")))
    (.one .paramType (.two .paramAt (read "qs") (read "i"))) (.lit .exactRel)

/-- One iteration of infer_unify_params. -/
def paramBody : Step.Block (("i", .size) :: paramArgs) none := .propagate .reason paramCall

/-- The caller checks conventions and lengths before this loop. -/
def params : Step.Block paramArgs none :=
  .range "i" .infer (.lit .zero) (.one .paramCount (read "ps")) paramBody

end Blood.Compiler.Infer.Unify.Vector
