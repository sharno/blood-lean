import Blood.Compiler.Signature.Code.Forever

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls} {ps : List ParamPath} {p : ParamPath} {pos : Nat}

/-- No sortedness assumption is used in proving the body returns
successfully and follows the abstract position query. -/
theorem run_position (exact : Exact eq) (ok : Comparisons lib) (bounds : Bounds lib)
    (cap : ps.length < 2^64) (fits : p.steps.length < 2^64) (within : pos ≤ ps.length)
    (m : Mode) :
    Returns (atPos.body.run (runtime eq lib) (p.steps.length + 1) (entry ps p pos (throughFlag m)))
      (Search.atPosition m ps p pos) := by
  rw [atPos, Stmt.run]
  erw [exact_key (eq := eq) ps p pos ok (throughFlag m)]
  unfold Search.atPosition
  by_cases hit : ps[pos]? = some p
  · rw [ite_eq_left hit, decide_eq_true hit]
    exact ⟨true, _, rfl, rfl⟩
  rw [ite_eq_right hit, decide_eq_false hit]
  by_cases zero : pos = 0
  · subst pos
    rw [ite_eq_left rfl]
    exact ⟨false, _, rfl, rfl⟩
  have positive : 1 ≤ pos := by omega
  have readAt : pos - 1 < ps.length := by omega
  cases m with
  | plain =>
    simp [throughFlag, Stmt.run, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
      read, resolve, Ref.get, runtime, localOnly, meaning, unary, literal, binary, pred,
      entry, zero, positive, readAt, ok.covers]
    exact ⟨_, _, rfl, rfl⟩
  | through =>
    simp [throughFlag, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve,
      Ref.get, runtime, localOnly, meaning, unary, literal, binary, entry, zero]
    exact run_through exact ok bounds cap fits within

theorem run_atPos (exact : Exact eq) (ok : Comparisons lib) (bounds : Bounds lib)
    (cap : ps.length < 2^64) (fits : p.steps.length < 2^64) (within : pos ≤ ps.length)
    (m : Mode) :
    atPos.run (runtime eq lib) (p.steps.length + 1) (entry ps p pos (throughFlag m)) =
      Search.atPosition m ps p pos := by
  obtain ⟨_, _, expected, result⟩ := run_position exact ok bounds cap fits within m
  rw [Prove.Source.Typed.Control.Routine.run, result, expected]
  rfl

/-- Abstract contract of the subroutine called from both the wrapper
and in-place insertion. -/
def Positions (lib : Calls) : Prop :=
  ∀ (ps : List ParamPath) (p : ParamPath) pos m, ps.length < 2^64 → p.steps.length < 2^64 →
    pos ≤ ps.length → lib .atPos (entry ps p pos (throughFlag m)) = Search.atPosition m ps p pos

theorem run_subsumed (bounds : Bounds lib) (positions : Positions lib)
    (cap : ps.length < 2^64) (fits : p.steps.length < 2^64) (m : Mode) :
    subsumed.body.run (meaning eq lib) (ps, p, throughFlag m, ()) = Search.subsumed m ps p := by
  obtain ⟨pos, result, within⟩ := Search.restricted_total p cap (Nat.le_refl _)
  change Search.lower ps p = some pos at result
  simp [subsumed, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval,
    Prove.Source.Typed.Actuals.eval, read, resolve, Ref.get, meaning,
    bounds.lower ps p cap, Search.subsumed, result]
  exact positions ps p pos m cap fits within

end Blood.Compiler.Signature.Code
