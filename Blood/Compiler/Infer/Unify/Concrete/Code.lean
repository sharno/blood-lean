import Blood.Compiler.Infer.Unify.Concrete.Actions

namespace Blood.Compiler.Infer.Unify.Concrete
open Unify.Source (Scope read)
open Prove.Source.Typed.Control (Fallible Branches Guard)

/-- The head IDs here are the results of resolution in the caller. -/
abbrev args : Scope := [("inf", .state), ("types", .types), ("sigs", .sigs), ("seen", .memo),
  ("ra", .ty), ("rb", .ty), ("rel", .rel)]

/-- Both nodes and the diagnostic are bound before the match. -/
abbrev rows : Scope := [("bad", .error), ("nb", .node), ("na", .node)] ++ args

/-- All arms return unit or propagate a typed error. -/
abbrev Block (Γ : Scope) := Fallible actions .error Γ none

/-- A reference to the common precomputed diagnostic in an arm. -/
def bad {Γ : Scope} (ok : (Prove.Source.resolve "bad" Source.Kind.error Γ).isSome = true := by rfl) :
    Block Γ := .raise (read "bad" ok)

/-- Make each recursive call with the two mutable parameters in scope. -/
def invoke {Γ : Scope} (request : Request Γ)
    (inf : Prove.Source.Ref "inf" Source.Kind.state Γ := by exact Unify.Source.dest)
    (ns : Source.Term Γ .types := by exact Unify.Source.read "types")
    (sigs : Source.Term Γ .sigs := by exact Unify.Source.read "sigs")
    (cache : Prove.Source.Ref "seen" Source.Kind.memo Γ := by exact Unify.Source.seen) : Block Γ :=
  .propagate .reason (.invoke inf ns sigs cache request)

/-- An arity mismatch short-circuits even before nominal lookup. -/
def namedGuard : Guard Source.language ([("p1", .path), ("a1", .ids)] ++ rows)
    [("p2", .path), ("a2", .ids)] :=
  .after (.after (.matchTag (read "nb") (.named "p2" "a2"))
        (.two .sizeEq (.one .idCount (read "a1")) (.one .idCount (read "a2"))))
      (.call .nominal (.cons (read "sigs") (.cons (read "p1") (.cons (read "p2") .nil))))

/-- Body of the named arm. -/
def named : Block ([("p1", .path), ("a1", .ids)] ++ rows) :=
  .guarded namedGuard
    (invoke (.list (read "a1") (read "a2") (.lit .exactRel))) bad

/-- A successful variant comparison never makes a child call. -/
def variantGuard : Guard Source.language ([("p1", .path), ("v1", .word)] ++ rows)
    [("p2", .path), ("v2", .word)] :=
  .after (.after (.matchTag (read "nb") (.variant "p2" "v2"))
        (.two .wordEq (read "v1") (read "v2")))
      (.call .nominal (.cons (read "sigs") (.cons (read "p1") (.cons (read "p2") .nil))))

/-- Body of the variant arm. -/
def variant : Block ([("p1", .path), ("v1", .word)] ++ rows) :=
  .unlessGuard variantGuard bad

/-- Both elements are visible only on a tag match. -/
abbrev elements : Scope := [("e2", .ty), ("e1", .ty)] ++ rows

/-- The view arm passes the current relation. The other three use Exact. -/
def unary (how : Types.Program.Element) (policy : Source.Term elements .rel) :
    Block (("e1", .ty) :: rows) :=
  .guarded (.matchTag (read "nb") (.element how "e2"))
    (invoke (.child (read "e1") (read "e2") policy)) bad

/-- Check length before comparing the elements. -/
def arrayGuard : Guard Source.language ([("l1", .word), ("e1", .ty)] ++ rows)
    [("l2", .word), ("e2", .ty)] :=
  .after (.matchTag (read "nb") (.array "l2" "e2"))
      (.two .wordEq (read "l1") (read "l2"))

/-- Body of the array arm. -/
def array : Block ([("l1", .word), ("e1", .ty)] ++ rows) :=
  .guarded arrayGuard
    (invoke (.child (read "e1") (read "e2") (.lit .exactRel))) bad

/-- SIMD stores the lane first. -/
def simdGuard : Guard Source.language ([("l1", .ty), ("w1", .word)] ++ rows)
    [("l2", .ty), ("w2", .word)] :=
  .after (.matchTag (read "nb") (.simd "l2" "w2"))
      (.two .wordEq (read "w1") (read "w2"))

/-- Compare the two lane types under the exact relation. -/
def simd : Block ([("l1", .ty), ("w1", .word)] ++ rows) :=
  .guarded simdGuard
    (invoke (.child (read "l1") (read "l2") (.lit .exactRel))) bad

/-- Only equal-length tuples enter the vector comparison. -/
def tupleGuard : Guard Source.language (("x1", .ids) :: rows)
    [("x2", .ids)] :=
  .after (.matchTag (read "nb") (.tuple "x2"))
      (.two .sizeEq (.one .idCount (read "x1")) (.one .idCount (read "x2")))

/-- Body of the tuple arm. -/
def tuple : Block (("x1", .ids) :: rows) :=
  .guarded tupleGuard
    (invoke (.list (read "x1") (read "x2") (.lit .exactRel))) bad

/-- A return type is visited only after all parameters have succeeded. -/
def functionGuard : Guard Source.language ([("ps", .params), ("r1", .ty)] ++ rows)
    [("qs", .params), ("r2", .ty)] :=
  .after (.matchTag (read "nb") (.fn "qs" "r2"))
      (.call .binders (.cons (read "ps") (.cons (read "qs") .nil)))

/-- Parameter comparisons precede the result comparison. -/
def function : Block ([("ps", .params), ("r1", .ty)] ++ rows) :=
  .guarded functionGuard
    (.seq (invoke (.params (read "ps") (read "qs")))
      (invoke (.child (read "r1") (read "r2") (.lit .exactRel)))) bad

/-- Failure propagation must agree before the parameter list is inspected. -/
def closureGuard : Guard Source.language ([("ps", .params), ("r1", .ty), ("f1", .bool)] ++ rows)
    [("qs", .params), ("r2", .ty), ("f2", .bool)] :=
  .after (.after (.matchTag (read "nb") (.closure "qs" "r2" "f2"))
        (.two .boolEq (read "f1") (read "f2")))
      (.call .binders (.cons (read "ps") (.cons (read "qs") .nil)))

/-- The extra closure fields remain in scope for both calls. -/
def closure : Block ([("ps", .params), ("r1", .ty), ("f1", .bool)] ++ rows) :=
  .guarded closureGuard
    (.seq (invoke (.params (read "ps") (read "qs")))
      (invoke (.child (read "r1") (read "r2") (.lit .exactRel)))) bad

/-- The wildcard checks the complete node. -/
def fallback : Block rows :=
  .whenTrue (.one .neg (.two .nodeEq (read "na") (read "nb"))) bad

/-- The source order of all eleven explicit patterns and its wildcard. -/
def arms : Branches actions .error .node rows none :=
  .cons (.named "p1" "a1") named <|
  .cons (.variant "p1" "v1") variant <|
  .cons (.element .slice "e1") (unary .slice (.lit .exactRel)) <|
  .cons (.element .buf "e1") (unary .buf (.lit .exactRel)) <|
  .cons (.element .view "e1") (unary .view (read "rel")) <|
  .cons (.element .mut "e1") (unary .mut (.lit .exactRel)) <|
  .cons (.array "l1" "e1") array <|
  .cons (.simd "l1" "w1") simd <|
  .cons (.tuple "x1") tuple <|
  .cons (.fn "ps" "r1") function <|
  .cons (.closure "ps" "r1" "f1") closure <|
  .cons .anyNode fallback .nil

/-- The table reads precede construction of the shared error. -/
def code : Block args :=
  .bind "na" .explicit (.value (.two .atNode (read "types") (.one .index (read "ra")))) <|
  .bind "nb" .explicit (.value (.two .atNode (read "types") (.one .index (read "rb")))) <|
  .bind "bad" .infer (.value (.call (.diff .type) (.cons (read "ra") (.cons (read "rb") .nil)))) <|
  .casesOf (read "na") arms

end Blood.Compiler.Infer.Unify.Concrete
