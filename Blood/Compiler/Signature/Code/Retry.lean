import Blood.Compiler.Signature.Code.Jump

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls}
    {ps : List ParamPath} {p prev : ParamPath} {pos k hi j : Nat}

/-- The handle test and the strict length test both precede any further search. -/
def afterScan (ps : List ParamPath) (p : ParamPath) (k hi j : Nat) (seen : Bool) :
    Option Search.Next :=
  if !seen then some (.done false)
  else if j ≥ k then some (.done false)
  else Search.jump ps p hi j

theorem run_retry (ok : Comparisons lib) (bounds : Bounds lib) (cap : ps.length < 2^64)
    (within : hi ≤ ps.length) (positive : 0 < hi) (high : j ≤ p.steps.length)
    (fuel : Nat) (seen : Bool) :
    Follows (retryState ps p prev pos k j seen)
      (retry.run (runtime eq lib) fuel (retryState ps p prev pos k j seen k hi))
      (afterScan ps p k hi j seen) := by
  cases seen with
  | false => exact ⟨_, rfl⟩
  | true =>
    simp [afterScan, retry, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
      runtime, localOnly, meaning, unary, binary, literal, retryState, commonState, roundEnv]
    split
    · exact ⟨_, rfl⟩
    · exact run_jump ok bounds cap within positive high prev pos k fuel true

/-- The exact priority of the two returns after the common-prefix loop. -/
def afterMatch (ps : List ParamPath) (p prev : ParamPath) (k hi j : Nat) : Option Search.Next :=
  if j < floor p.steps then some (.done false)
  else if prev.steps.length = j then some (.done true)
  else afterScan ps p k hi j (Search.crosses prev j)

theorem run_afterCommon (ok : Comparisons lib) (bounds : Bounds lib)
    (cap : ps.length < 2^64) (within : hi ≤ ps.length) (positive : 0 < hi)
    (left : j ≤ prev.steps.length) (high : j ≤ p.steps.length) (fuel : Nat) :
    Follows (commonState ps p prev pos k j)
      (afterCommon.run (runtime eq lib) fuel (commonEnv ps p prev pos k hi j))
      (afterMatch ps p prev k hi j) := by
  simp [afterMatch, afterCommon, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
    runtime, localOnly, meaning, unary, binary, literal, stepsOf, commonEnv, roundEnv, floorEnv]
  split
  · exact ⟨_, rfl⟩
  split
  · exact ⟨_, rfl⟩
  have suffix := run_suffix (eq := eq) (lib := lib) ps p prev pos k hi j left
  erw [suffix]
  have tail := run_retry (eq := eq) (prev := prev) (pos := pos) (k := k)
    ok bounds cap within positive high fuel (Search.crosses prev j)
  have pop := Follows.pop (state := commonState ps p prev pos k j) (Search.crosses prev j) tail
  cases h : Search.crosses prev j <;> rw [h] at pop <;> exact pop

end Blood.Compiler.Signature.Code
