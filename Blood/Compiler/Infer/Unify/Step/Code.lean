import Blood.Compiler.Infer.Unify.Step.Actions

namespace Blood.Compiler.Infer.Unify.Step
open Unify.Source (Kind Scope Difference dest seen read)
open Prove.Source.Typed.Control (Fallible Guard Passing)

/-- Both recursive procedures expose the same two mutable receivers. -/
def passing (name : String) : Passing :=
  if name = "inf" ∨ name = "seen" then .mutable else .value

/-- Reconstruct the formal parameter list of infer_unify_go. -/
abbrev args : Scope := [("inf", .state), ("types", .types), ("sigs", .sigs), ("seen", .memo),
  ("left", .ty), ("right", .ty), ("rel", .rel)]

/-- The two heads are observed left to right. -/
abbrev heads : Scope := [("rb", .ty), ("ra", .ty)] ++ args

/-- Scope in which a bounds diagnostic can be raised. -/
abbrev offsets : Scope := [("ib", .size), ("ia", .size)] ++ heads

/-- Both node accesses have succeeded. -/
abbrev rows : Scope := [("nb", .node), ("na", .node)] ++ offsets

/-- Only the structural case sees the cache key and memoization bit. -/
abbrev cache : Scope := [("memoize", .bool), ("pair", .pair)] ++ rows

/-- A recursive call can propagate UnifyErr. -/
abbrev Block := Fallible actions .error

/-- A diagnostic mentions the resolved IDs, even if the original
arguments were aliases of those IDs. -/
def reject (k : Difference) : Block rows none :=
  .raise (.call (.diff k) (.cons (read "ra") (.cons (read "rb") .nil)))

/-- The guarded insertion discards the Boolean returned by the set. -/
def recordPair : Block cache none :=
  .whenTrue (read "memoize") <|
  .bind "_" .infer (.act (.insert seen (read "pair"))) (.plain .skip)

/-- One call at the resolved heads. -/
def comparePair : Effect cache (some .outcome) :=
  .compare .concrete dest (read "types") (read "sigs") seen (read "ra") (read "rb") (read "rel")

/-- The membership lookup is short-circuited by the memoization bit. -/
def hit : Source.Term cache .bool :=
  .both (read "memoize") (.two .known (read "seen") (read "pair"))

/-- An insertion is skipped on both a hit and a failing child. -/
def cached : Block cache none :=
  .leaveIf hit (.seq (.propagate .reason comparePair) recordPair)

/-- Short-circuit before spending the shared allowance. -/
def charge : Block (("pair", .pair) :: rows) (some .bool) :=
  .andEffect (.isTag (read "rel") .exactRel) (.spend seen)

/-- Exact mode alone can spend the shared allowance. -/
def structural : Block rows none :=
  .bind "pair" .infer (.value (.call .pair (.cons (read "ra") (.cons (read "rb") .nil)))) <|
  .bind "memoize" .infer charge cached

/-- A separate, read-only comparison is used solely for the message. -/
def probe : Effect rows (some .bool) :=
  .sameRead dest (read "types") (read "sigs") (read "ra") (read "rb")

/-- Only the more specific diagnostic bypasses the final mismatch. -/
def diagnose : Block rows none :=
  .seq (.whenEffect probe (reject .view)) (reject .type)

/-- Only one side is a view, and the policy requires matching viewness. -/
def differs : Source.Term rows .bool :=
  .both (.one .neg (.isTag (read "rel") .readRel))
    (.two .different (.isTag (read "na") .viewTag) (.isTag (read "nb") .viewTag))

/-- Non-read mismatches are diagnosed before consulting the cache. -/
def viewPolicy : Block rows none := .branch differs diagnose structural

/-- The read policy is checked before pattern matching the expected type. -/
def expectedView : Guard Source.language rows [("elem", .ty)] :=
  .before (.isTag (read "rel") .readRel) (.matchTag (read "na") (.element .view "elem"))

/-- The supplied type is tested only if the first match fails. -/
def suppliedView : Guard Source.language rows [("elem", .ty)] :=
  .before (.isTag (read "rel") .readRel) (.matchTag (read "nb") (.element .view "elem"))

/-- Matching views retain the read policy. A borrow of a plain actual
switches to Exact before any variable on that side is bound. -/
def borrow : Block (("elem", .ty) :: rows) none :=
  .guarded (.matchTag (read "nb") (.element .view "inner"))
    (.propagate .reason (.compare .child dest (read "types") (read "sigs") seen
      (read "elem") (read "inner") (read "rel")))
    (.propagate .reason (.compare .child dest (read "types") (read "sigs") seen
      (read "elem") (read "rb") (.lit .exactRel)))

/-- Only a non-borrowing comparison reaches the actual-variable test. -/
def views : Block rows none :=
  .guarded expectedView borrow <|
  .guarded (.matchTag (read "nb") (.variable "vb"))
    (.propagate .reason (.bind dest (read "types") (read "vb") (read "ra"))) <|
  .guarded suppliedView
    (.propagate .reason (.compare .child dest (read "types") (read "sigs") seen
      (read "ra") (read "elem") (read "rel"))) viewPolicy

/-- The left variable is still in scope when the second pattern succeeds. -/
def leftVar : Block (("va", .var) :: rows) none :=
  .guarded (.matchTag (read "nb") (.variable "vb"))
    (.propagate .reason (.union dest (read "va") (read "vb")))
    (.propagate .reason (.bind dest (read "types") (read "va")
      (.call .strip (.cons (read "types") (.cons (read "rb") (.cons (read "rel") .nil))))))

/-- The expected-variable branch precedes both view tests. -/
def variables : Block rows none :=
  .guarded (.matchTag (read "na") (.variable "va")) leftVar views

/-- The two directional Never checks precede the expected-side failure. -/
def classify : Block rows none :=
  .branch (.both (.one .neg (.isTag (read "rel") .exactRel)) (.isTag (read "nb") .never))
    .unitValue <|
  .branch (.both (.isTag (read "rel") .readRel) (.isTag (read "na") .never)) .unitValue <|
  .branch (.isTag (read "na") .never) (reject .type) variables

/-- Neither row can be indexed before the combined bounds check. -/
def checkedRows : Block offsets none :=
  .seq (.whenTrue (.either (.two .ge (read "ia") (.one .count (read "types")))
    (.two .ge (read "ib") (.one .count (read "types"))))
    (.raise (.call (.diff .type) (.cons (read "ra") (.cons (read "rb") .nil))))) <|
  .bind "na" .explicit (.value (.two .atNode (read "types") (read "ia"))) <|
  .bind "nb" .explicit (.value (.two .atNode (read "types") (read "ib"))) classify

/-- Equal resolved IDs return unit before computing offsets. -/
def resolved : Block heads none :=
  .branch (.two .same (read "ra") (read "rb")) .unitValue <|
  .bind "ia" .infer (.value (.one .index (read "ra"))) <|
  .bind "ib" .infer (.value (.one .index (read "rb"))) checkedRows

/-- The entire private declaration, with no elided arms. -/
def code : Block args none :=
  .bind "ra" .explicit (.act (.resolve dest (read "types") (read "left"))) <|
  .bind "rb" .explicit (.act (.resolve dest (read "types") (read "right"))) resolved

end Blood.Compiler.Infer.Unify.Step
