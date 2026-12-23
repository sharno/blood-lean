import Blood.Compiler.Signature.Code.Meaning

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

set_option maxRecDepth 8192

/-- Scope for the equality and exact prefix loops. -/
abbrev pairAt (k : Kind) : Scope := ("i", .size) :: pair k

/-- A typed iteration with the function's eventual result. -/
abbrev Visit (k : Kind) (Γ : Scope) := Prove.Source.Typed.Block language k Γ .iteration

/-- The first failed element comparison returns false. -/
def checkPair {Γ : Scope} (a b : Term Γ .steps) (i : Term Γ .size) : Visit .bool Γ :=
  .returnIf (.one .neg (.two .equal (.two .step a i) (.two .step b i))) (.lit (.flag false))

/-- Pair of step vectors compared under a local index. -/
def checkSteps : Visit .bool (pairAt .steps) := checkPair (read "a") (read "b") (read "i")

/-- Exact equality also requires equal vector lengths. -/
def stepsEq : Routine (pair .steps) .bool :=
  ⟨.priv, Call.stepsEq.name,
    .early (.two .ne (.one .len (read "a")) (.one .len (read "b"))) (.lit (.flag false)) <|
    .range "i" .explicit (.lit .zero) (.one .len (read "a"))
      checkSteps (.value (.lit (.flag true)))⟩

/-- The prefix helper in compiler/own/sig/ceiling.blood has an inferred
counter and a different length guard. -/
def starts : Routine (pair .steps) .bool :=
  ⟨.priv, Call.starts.name,
    .early (.two .gt (.one .len (read "a")) (.one .len (read "b"))) (.lit (.flag false)) <|
    .range "i" .infer (.lit .zero) (.one .len (read "a"))
      checkSteps (.value (.lit (.flag true)))⟩

/-- Path comparison reads the two fields in the loop. -/
def checkPaths : Visit .bool (pairAt .path) :=
  checkPair (.one .steps (read "a")) (.one .steps (read "b")) (read "i")

/-- Input equality is required before any matched path prefix counts. -/
def covers : Routine (pair .path) .bool :=
  ⟨.priv, Call.covers.name,
    .early (.either (.two .other (.one .input (read "a")) (.one .input (read "b")))
      (.two .gt (.one .len (.one .steps (read "a"))) (.one .len (.one .steps (read "b")))))
      (.lit (.flag false)) <|
    .range "i" .explicit (.lit .zero) (.one .len (.one .steps (read "a")))
      checkPaths (.value (.lit (.flag true)))⟩

/-- Short-circuit minimum without an intrinsic min primitive. -/
def limit {Γ : Scope} (a b : Term Γ .size) : Term Γ .size :=
  .choose (.two .lt a b) a b

/-- Scope inside the bounded comparison. -/
abbrev compareAt : Scope :=
  ("i", .size) :: ("m", .size) :: ("lim", .size) :: bounded "n"

/-- The equal branch falls through without returning. -/
def visitOrder : Visit .order compareAt :=
  .matchOn (.two .stepCmp (.two .step (read "a") (read "i"))
    (.two .step (read "b") (read "i"))) <|
      .cons (.order .lt) (.leave (.lit (.ordering .lt))) <|
      .cons (.order .gt) (.leave (.lit (.ordering .gt))) <|
      .cons (.order .eq) .unit .nil

/-- The prefix comparator iterates up to both lengths and the supplied bound. -/
def compareN : Routine (bounded "n") .order :=
  ⟨.priv, Call.compareN.name,
    .bind "lim" .infer (limit (.one .len (read "a")) (read "n")) <|
    .bind "m" .infer (limit (read "lim") (.one .len (read "b"))) <|
    .range "i" .explicit (.lit .zero) (read "m")
      visitOrder (.value (.lit (.ordering .eq)))⟩

/-- Query whether a suffix step crosses a handle. -/
def crossing {Γ : Scope} (x : Term Γ .step) : Term Γ .bool :=
  .either (.isTag x .element) (.isTag x .deref)

/-- Iteration at the suffix index k. -/
def checkHandle : Visit .bool (("k", .size) :: relation) :=
  .returnIf (crossing (.two .step (.one .steps (read "b")) (read "k"))) (.lit (.flag false))

/-- Explicit subsumption scan begins only after the prefix comparison. -/
def subsumes : Routine relation .bool :=
  ⟨.priv, Call.subsumes.name,
    .early (.one .neg (.call .covers (.cons (read "a") (.cons (read "b") .nil))))
      (.lit (.flag false)) <|
    .early (.one .neg (read "through")) (.lit (.flag true)) <|
    .range "k" .explicit (.one .len (.one .steps (read "a"))) (.one .len (.one .steps (read "b")))
      checkHandle (.value (.lit (.flag true)))⟩

end Blood.Compiler.Signature.Code
