import Blood.Compiler.Signature.Code.Exact
import Blood.Compiler.Signature.Search.Total

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)
open Prove.Source.Typed.Control (inject)

variable {eq : Equality} {lib : Calls}
    {ps : List ParamPath} {p : ParamPath} {hi j : Nat}

/-- The decision after the second lower bound, in the same priority
order as the two source returns. -/
def afterJump (ps : List ParamPath) (p : ParamPath) (j i : Nat) : Option Search.Next :=
  if ps[i]? = some (Search.key p j) then some (.done true)
  else if j = floor p.steps then some (.done false)
  else some (.retry j i)

theorem run_finishJump (ok : Comparisons lib) (high : j ≤ p.steps.length)
    (prev : ParamPath) (pos k i fuel : Nat) (seen : Bool) :
    Follows (retryState ps p prev pos k j seen)
      (finishJump.run (runtime eq lib) fuel (retryState ps p prev pos k j seen j i))
      (afterJump ps p j i) := by
  rw [finishJump, Stmt.run]
  erw [exact_prefix (eq := eq) ps p prev pos k j seen ok high i]
  by_cases found : ps[i]? = some (Search.key p j)
  · rw [afterJump, ite_eq_left found, decide_eq_true found]
    exact ⟨_, rfl⟩
  · rw [afterJump, ite_eq_right found, decide_eq_false found]
    by_cases endAt : j = floor p.steps
    · rw [ite_eq_left endAt]
      apply Exists.intro (retryState ps p prev pos k j seen j i)
      simp [Stmt.run, Prove.Source.Typed.Term.eval, read, resolve, Ref.get, runtime, localOnly,
        meaning, binary, literal, retryState, commonState, roundEnv, floorEnv, endAt]
      rfl
    · rw [ite_eq_right endAt]
      simp [Follows, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
        runtime, localOnly, meaning, binary, literal, retryState, commonState, roundEnv,
        floorEnv, endAt]

/-- The two assignments use the old hi and the newly assigned k. -/
theorem run_jump (ok : Comparisons lib) (bounds : Bounds lib) (cap : ps.length < 2^64)
    (within : hi ≤ ps.length) (positive : 0 < hi) (high : j ≤ p.steps.length)
    (prev : ParamPath) (pos k fuel : Nat) (seen : Bool) :
    Follows (retryState ps p prev pos k j seen)
      (jump.run (runtime eq lib) fuel (retryState ps p prev pos k j seen k hi))
      (Search.jump ps p hi j) := by
  have le : hi - 1 ≤ ps.length := by omega
  obtain ⟨i, result, _⟩ := Search.restricted_total (Search.key p j) cap le
  have call := bounds.lowerPrefix ps (hi-1) p.input p.steps j cap le high
  change _ = Search.restricted ps (Search.key p j) (hi-1) at call
  rw [result] at call
  rw [Search.jump, result]
  simp [jump, Stmt.run, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, read, store,
    resolve, Ref.get, Ref.set, runtime, localOnly, meaning, unary, binary, literal, thenDo, stepsOf, pred,
    retryState, commonState, roundEnv, floorEnv, entry, show 1 ≤ hi by omega, call]
  exact run_finishJump ok high prev pos k i fuel seen

end Blood.Compiler.Signature.Code
