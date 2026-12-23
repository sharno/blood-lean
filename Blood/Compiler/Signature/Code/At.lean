import Blood.Compiler.Signature.Code.Lower

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

set_option maxRecDepth 8192

/-- Scope of the backward scan for a handle. -/
abbrev floorScope : Scope := ("lo_k", .size) :: ("plen", .size) :: positioned

/-- Scope at the head of each through-mode iteration. -/
abbrev roundScope : Scope := ("k", .size) :: ("hi", .size) :: floorScope

/-- The loaded predecessor and the two common-prefix locals. -/
abbrev lcpScope : Scope :=
  ("lcp", .size) :: ("lim", .size) :: ("prev", .path) :: roundScope

/-- The last binding before another binary search. -/
abbrev retryScope : Scope := ("has_handle", .bool) :: lcpScope

/-- Source shorthands for read-only projections and checked decrements. -/
def stepsOf {Γ : Scope} (x : Term Γ .path) : Term Γ .steps := .one .steps x

/-- Checked decrement. -/
def pred {Γ : Scope} (x : Term Γ .size) : Term Γ .size := .two .sub x (.lit .one)

/-- Stop at zero without attempting the decrement or indexed access. -/
def aboveFloor : Term floorScope .bool :=
  .both (.two .gt (read "lo_k") (.lit .zero))
    (.one .neg (crossing (.two .step (stepsOf (read "p")) (pred (read "lo_k")))))

/-- The first element or dereference seen from the right sets the lower bound. -/
def scanFloor : Local .bool floorScope :=
  .whileLoop aboveFloor (store "lo_k" (pred (read "lo_k")))

/-- Invoke PathStep.eq only inside both vectors. -/
def commonTest : Term lcpScope .bool :=
  .both (.two .lt (read "lcp") (read "lim"))
    (.two .equal (.two .step (stepsOf (read "prev")) (read "lcp"))
      (.two .step (stepsOf (read "p")) (read "lcp")))

/-- Increase the current common prefix exactly when the guard holds. -/
def scanCommon : Local .bool lcpScope :=
  .whileLoop commonTest (store "lcp" (.two .add (read "lcp") (.lit .one)))

/-- The final equality test at a newly computed position. -/
def exactPrefix : Term retryScope .bool :=
  let found : Term retryScope .path := .two .get (read "set") (read "hi")
  .both (.both (.two .lt (read "hi") (.one .count (read "set")))
    (.two .same (.one .input found) (.one .input (read "p"))))
    (.call .prefixEq (.cons (stepsOf found) (.cons (stepsOf (read "p")) (.cons (read "k") .nil))))

/-- A successful equality test takes priority over exhaustion. -/
def finishJump : Local .bool retryScope :=
  .early rfl exactPrefix (.lit (.flag true)) <|
  .whenTrue (.two .eq (read "k") (read "lo_k")) (.exitValue rfl (.lit (.flag false)))

/-- Update both locals before checking for an exact key or exhausting the range. -/
def jump : Local .bool retryScope :=
  .seq (store "k" (read (k := .size) "lcp")) <|
  .seq (store "hi" (.call .lowerPrefix (.cons (read "set") (.cons (pred (read "hi"))
    (.cons (.one .input (read "p")) (.cons (stepsOf (read "p")) (.cons (read "k") .nil)))))))
    finishJump

/-- A suffix handle allows a retry only on a strictly shorter key. -/
def retry : Local .bool retryScope :=
  .early rfl (.one .neg (read "has_handle")) (.lit (.flag false)) <|
  .early rfl (.two .ge (read "lcp") (read "k")) (.lit (.flag false)) jump

/-- The break test in the value-producing range. -/
def suffixHandle : Term (("m", .size) :: lcpScope) .bool :=
  crossing (.two .step (stepsOf (read "prev")) (read "m"))

/-- Reject short matches before accepting an exact prefix. The suffix
test returns its value to the range expression. -/
def afterCommon : Local .bool lcpScope :=
  .early rfl (.two .lt (read "lcp") (read "lo_k")) (.lit (.flag false)) <|
  .early rfl (.two .eq (.one .len (stepsOf (read "prev"))) (read "lcp")) (.lit (.flag true)) <|
  .find "has_handle" "m" (read "lcp") (.one .len (stepsOf (read "prev")))
    suffixHandle (.lit (.flag true)) (.lit (.flag false)) retry

/-- One complete iteration of the through-mode loop. -/
def round : Local .bool roundScope :=
  .early rfl (.two .eq (read "hi") (.lit .zero)) (.lit (.flag false)) <|
  .bind "prev" .infer (.two .get (read "set") (pred (read "hi"))) <|
  .early rfl (.two .other (.one .input (read "prev")) (.one .input (read "p"))) (.lit (.flag false)) <|
  .bind "lim" .infer (limit (.one .len (stepsOf (read "prev"))) (read "k")) <|
  .bind "lcp" .explicit (.lit .zero) <|
  .seq scanCommon afterCommon

/-- The backward scan and the repeated predecessor search. -/
def throughBody : Local .bool positioned :=
  .bind "plen" .infer (.one .len (stepsOf (read "p"))) <|
  .bind "lo_k" .infer (read (k := .size) "plen") <|
  .seq scanFloor <|
  .bind "hi" .infer (read (k := .size) "pos") <|
  .bind "k" .infer (read (k := .size) "plen") <|
  .forever round

/-- The short-circuiting exact path case. -/
def exactKey : Term positioned .bool :=
  .both (.two .lt (read "pos") (.one .count (read "set")))
    (.call .pathEq (.cons (.two .get (read "set") (read "pos")) (.cons (read "p") .nil)))

/-- At a precomputed lower bound, ordinary subsumption needs only a
predecessor. Through-mode subsumption may repeat with shorter keys. -/
def atPos : Query positioned .bool where
  visibility := .priv
  name := Call.atPos.name
  body :=
    .early rfl exactKey (.lit (.flag true)) <|
    .early rfl (.two .eq (read "pos") (.lit .zero)) (.lit (.flag false)) <|
    .early rfl (.one .neg (read "through"))
      (.call .covers (.cons (.two .get (read "set") (pred (read "pos")))
        (.cons (read "p") .nil))) throughBody

end Blood.Compiler.Signature.Code
