import Blood.Compiler.Signature.Code.Library
import Blood.Prove.Source.Typed.Control.Eval

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

/-- Mutable locals with read-only imports. -/
abbrev Local (r : Kind) := Stmt (pureActions language) (some r)

/-- A returning query may mutate its locals. -/
abbrev Query (Γ : Scope) (r : Kind) := Prove.Source.Typed.Control.Routine (pureActions language) Γ (some r)

/-- Read-only imports retain the same contracts in a mutable context. -/
abbrev runtime (eq : Equality) (lib : Calls) := localOnly (meaning eq lib)

/-- Resolve a write at the same lexical depth as reads of that name. -/
def store {Γ : Scope} {r k : Kind} (name : String) (value : Term Γ k)
    (ok : (resolve name k Γ).isSome = true := by decide) : Local r Γ :=
  .assign ((resolve name k Γ).get ok) value

/-- The upper bound is introduced after the lower one. -/
abbrev span (Γ : Scope) : Scope := ("hi", .size) :: ("lo", .size) :: Γ

/-- Let-bound midpoint inside each iteration. -/
abbrev middle (Γ : Scope) : Scope := ("mid", .size) :: span Γ

/-- Use the difference before adding, preserving the source evaluation order. -/
def midpoint {Γ : Scope} : Term (span Γ) .size :=
  .two .add (.var (.tail (by decide) (.head (name := "lo"))))
    (.two .div (.two .sub (.var .head) (.var (.tail (by decide) (.head (name := "lo")))))
      (.lit .two))

/-- Half-open window predicate. -/
def nonempty {Γ : Scope} : Term (span Γ) .bool :=
  .two .lt (.var (.tail (by decide) (.head (name := "lo")))) (.var .head)

/-- One comparison against a whole path, updating one bound. -/
def advance : Local .size (middle query) :=
  .branch (.call .before (.cons (.two .get (read "set") (read "mid")) (.cons (read "p") .nil)))
    (store "lo" (.two .add (read "mid") (.lit .one)))
    (store "hi" (read (k := .size) "mid"))

/-- Compare inputs first. The second branch passes the caller's bound
on the virtual key to the checked prefix comparator. -/
def virtualBefore : Term (middle subquery) .bool :=
  let found : Term (middle subquery) .path := .two .get (read "set") (read "mid")
  .choose (.two .other (.one .input found) (read "input"))
    (.two .earlier (.one .input found) (read "input"))
    (.call .prefixBefore (.cons (.one .steps found) (.cons (read "steps") (.cons (read "plen") .nil))))

/-- The source names its prefix comparison before taking the branch. -/
def advancePrefix : Local .size (middle subquery) :=
  .bind "before" .infer virtualBefore <|
  .branch (read "before")
    (store "lo" (.two .add (read "mid") (.lit .one)))
    (store "hi" (read (k := .size) "mid"))

/-- The two functions share their loop, differing only in how the
upper bound is initialized and how they compare against a key. -/
def seek {Γ : Scope} (name : String) (init : Term (("lo", .size) :: Γ) .size)
    (step : Local .size (middle Γ)) : Query Γ .size where
  visibility := .priv
  name := name
  body :=
    .bind "lo" .explicit (.lit .zero) <|
    .bind "hi" .explicit init <|
    .seq (.whileLoop nonempty (.bind "mid" .infer midpoint step))
      (.result rfl (.var (.tail (by decide) (.head (name := "lo")))))

/-- Whole path lower bound. -/
def lower : Query query .size :=
  seek Call.lower.name (.one .count (read "set")) advance

/-- Lower bound on a restricted window against a prefix key. -/
def lowerPrefix : Query subquery .size :=
  seek Call.lowerPrefix.name (read "hi_in") advancePrefix

/-- Exact membership uses a short-circuiting check at the right endpoint. -/
def contains : Routine query .bool :=
  ⟨.priv, "sg_path_contains",
    .bind "pos" .infer (.call .lower (.cons (read "set") (.cons (read "p") .nil))) <|
    .value (.both (.two .lt (read "pos") (.one .count (read "set")))
      (.call .pathEq (.cons (.two .get (read "set") (read "pos")) (.cons (read "p") .nil))))⟩

/-- Lookup mode accompanies the query. -/
abbrev request : Scope := query ++ [("through", .bool)]

/-- The test at the insertion position runs only after lower-bound search. -/
def subsumed : Routine request .bool :=
  ⟨.priv, "sg_path_subsumed",
    .bind "pos" .infer (.call .lower (.cons (read "set") (.cons (read "p") .nil))) <|
    .value (.call .atPos (.cons (read "set") (.cons (read "p")
      (.cons (read "pos") (.cons (read "through") .nil)))))⟩

end Blood.Compiler.Signature.Code
