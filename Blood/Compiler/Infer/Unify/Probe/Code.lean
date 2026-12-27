import Blood.Compiler.Infer.Unify.Probe.Actions
import Blood.Compiler.Infer.Unify.Vector.Code

namespace Blood.Compiler.Infer.Unify.Probe
open Unify.Source (Scope read dest seen)
open Prove.Source.Typed.Control (Query QueryArms Routine Stmt)

/-- The outer comparison owns its private memo. -/
abbrev outerArgs : Scope :=
  [("inf", .state), ("types", .types), ("sigs", .sigs), ("a", .ty), ("b", .ty)]

/-- The two recursive declarations pass the same four leading parameters. -/
abbrev args : Scope := Vector.prefixArgs ++ [("a", .ty), ("b", .ty), ("budget", .size)]

/-- Vectors of body offsets in the two argument positions. -/
abbrev listArgs : Scope := Vector.prefixArgs ++ [("xs", .ids), ("ys", .ids), ("budget", .size)]

/-- First resolve and strip both sides. -/
abbrev heads : Scope := [("rb", .ty), ("ra", .ty), ("below", .size)] ++ args

/-- Rows can be read only after the common bounds check. -/
abbrev rows : Scope := [("nb", .node), ("na", .node)] ++ heads

/-- The pair and allowance decision precede the comparison. -/
abbrev cache : Scope := [("memoize", .bool), ("pair", .pair)] ++ rows

/-- All three functions return a Boolean without a typed failure. -/
abbrev Body := Stmt (Query.actions actions) (some .bool)

/-- Make an ordered child call at the reduced depth. -/
def descend {Γ : Scope} (request : Request Γ)
    (inf : Prove.Source.Ref "inf" Source.Kind.state Γ := by exact Unify.Source.dest)
    (ns : Source.Term Γ .types := by exact Unify.Source.read "types")
    (sigs : Source.Term Γ .sigs := by exact Unify.Source.read "sigs")
    (m : Prove.Source.Ref "seen" Source.Kind.memo Γ := by exact Unify.Source.seen)
    (n : Source.Term Γ .size := by exact Unify.Source.read "below") : Query actions Γ :=
  .call (.invoke inf ns sigs m request n)

/-- The helper checks arity after comparing names. -/
def namedGuard : Prove.Source.Typed.Control.Guard Source.language ([("p1", .path), ("a1", .ids)] ++ cache)
    [("p2", .path), ("a2", .ids)] :=
  (.after (.matchTag (read "nb") (.named "p2" "a2"))
    (.call .nominal (.cons (read "sigs") (.cons (read "p1") (.cons (read "p2") .nil)))))

/-- Evaluate the named alternative after selecting the left tag. -/
def named : Query actions ([("p1", .path), ("a1", .ids)] ++ cache) :=
  .andGuard namedGuard
    (descend (.list (read "a1") (read "a2")))

/-- Variant IDs must agree before name lookup. -/
def variantGuard : Prove.Source.Typed.Control.Guard Source.language ([("p1", .path), ("v1", .word)] ++ cache)
    [("p2", .path), ("v2", .word)] :=
  (.after (.after (.matchTag (read "nb") (.variant "p2" "v2"))
    (.two .wordEq (read "v1") (read "v2")))
    (.call .nominal (.cons (read "sigs") (.cons (read "p1") (.cons (read "p2") .nil)))))

/-- Evaluate the variant alternative after selecting the left tag. -/
def variant : Query actions ([("p1", .path), ("v1", .word)] ++ cache) :=
  .matchesGuard variantGuard

/-- Slices, buffers and mutable references share this arm shape. -/
def unary (how : Types.Program.Element) : Query actions (("e1", .ty) :: cache) :=
  .andGuard (.matchTag (read "nb") (.element how "e2"))
    (descend (.child (read "e1") (read "e2")))

/-- Test array length before comparing the elements. -/
def arrayGuard : Prove.Source.Typed.Control.Guard Source.language ([("l1", .word), ("e1", .ty)] ++ cache)
    [("l2", .word), ("e2", .ty)] :=
  (.after (.matchTag (read "nb") (.array "l2" "e2"))
    (.two .wordEq (read "l1") (read "l2")))

/-- Evaluate the array alternative after selecting the left tag. -/
def array : Query actions ([("l1", .word), ("e1", .ty)] ++ cache) :=
  .andGuard arrayGuard
    (descend (.child (read "e1") (read "e2")))

/-- SIMD lanes appear before their widths. -/
def simdGuard : Prove.Source.Typed.Control.Guard Source.language ([("l1", .ty), ("w1", .word)] ++ cache)
    [("l2", .ty), ("w2", .word)] :=
  (.after (.matchTag (read "nb") (.simd "l2" "w2"))
    (.two .wordEq (read "w1") (read "w2")))

/-- Evaluate the simd alternative after selecting the left tag. -/
def simd : Query actions ([("l1", .ty), ("w1", .word)] ++ cache) :=
  .andGuard simdGuard
    (descend (.child (read "l1") (read "l2")))

/-- A tuple does not need a separate head test. -/
def tuple : Query actions (("x1", .ids) :: cache) :=
  .andGuard (.matchTag (read "nb") (.tuple "x2"))
    (descend (.list (read "x1") (read "x2")))

/-- The wildcard includes function and closure signatures. -/
def arms : QueryArms actions cache .node :=
  .cons (.named "p1" "a1") named <|
  .cons (.variant "p1" "v1") variant <|
  .cons (.element .slice "e1") (unary .slice) <|
  .cons (.element .buf "e1") (unary .buf) <|
  .cons (.element .mut "e1") (unary .mut) <|
  .cons (.array "l1" "e1") array <|
  .cons (.simd "l1" "w1") simd <|
  .cons (.tuple "x1") tuple <|
  .cons .anyNode (.term (.two .nodeEq (read "na") (read "nb"))) .nil

/-- Only successful comparisons can be recorded. -/
def finish : Body (("same", .bool) :: cache) :=
  .seq (.whenTrue (.both (read "memoize") (read "same"))
    (.effect "_" .infer (.base (.insert seen (read "pair"))) .skip))
    (.result rfl (read "same"))

/-- Cache hits short-circuit the entire match. -/
def compare : Body cache :=
  .early rfl (.both (read "memoize") (.two .known (read "seen") (read "pair"))) (.lit (.bool true)) <|
  .effect "same" .infer (.ask (.casesOf (read "na") arms)) finish

/-- Both wildcard tests precede the mutable allowance test. -/
def inspect : Body rows :=
  .early rfl (.either (.either (.either (.isTag (read "na") .never) (.isTag (read "nb") .never))
    (.isTag (read "na") .inferTag)) (.isTag (read "nb") .inferTag)) (.lit (.bool true)) <|
  .bind "pair" .infer (.call .pair (.cons (read "ra") (.cons (read "rb") .nil))) <|
  .effect "memoize" .infer (.base (.spend seen)) compare

/-- A missing ID is allowed when both IDs agree. -/
def resolved : Body heads :=
  .early rfl (.two .same (read "ra") (read "rb")) (.lit (.bool true)) <|
  .early rfl (.either (.two .ge (.one .index (read "ra")) (.one .count (read "types")))
    (.two .ge (.one .index (read "rb")) (.one .count (read "types")))) (.lit (.bool false)) <|
  .bind "na" .infer (.two .atNode (read "types") (.one .index (read "ra"))) <|
  .bind "nb" .infer (.two .atNode (read "types") (.one .index (read "rb"))) inspect

/-- Complete body of the scalar probe, including both calls nested in strips. -/
def scalar : Routine (Query.actions actions) args (some .bool) where
  visibility := .priv
  name := "infer_same_read_at"
  passing := Step.passing
  body :=
    .early rfl (.two .sizeEq (read "budget") (.lit .zero64)) (.lit (.bool false)) <|
    .bind "below" .infer (.two .sub (read "budget") (.lit .one64)) <|
    .effect "ra" .infer (.base (.head dest (read "types") (read "a"))) <|
    .effect "rb" .infer (.base (.head dest (read "types") (read "b"))) resolved

/-- Single iteration of the checked vector call. -/
def atIndex : Effect (("i", .size) :: listArgs) (some .bool) :=
  .invoke dest (read "types") (read "sigs") seen
    (.child (.two .idAt (read "xs") (read "i")) (.two .idAt (read "ys") (read "i")))
    (read "budget")

/-- The equal-length test protects the access to the second vector. -/
def vector : Routine (Query.actions actions) listArgs (some .bool) where
  visibility := .priv
  name := "infer_same_read_all_at"
  passing := Step.passing
  body := .resultEffect rfl (.ask (.andThen
    (.two .sizeEq (.one .idCount (read "xs")) (.one .idCount (read "ys")))
    (.every "i" (.lit .zero) (.one .idCount (read "xs")) atIndex)))

/-- Only the receiver and Boolean escape this wrapper. -/
def outer : Routine (Query.actions actions) outerArgs (some .bool) where
  visibility := .priv
  name := "infer_same_read"
  passing := Step.passing
  body :=
    .bind "seen" .infer (.call .fresh .nil) <|
    .resultEffect rfl (.base (.invoke dest (read "types") (read "sigs") seen
      (.child (read "a") (read "b")) (.one .count (read "types"))))

end Blood.Compiler.Infer.Unify.Probe
