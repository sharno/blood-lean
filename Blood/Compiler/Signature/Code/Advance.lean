import Blood.Compiler.Signature.Code.Search

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls} {Γ : Scope}

/-- A single source iteration changes exactly one bound. -/
def Advances (eq : Equality) (lib : Calls) (fuel : Nat)
    (step : Local .size (middle Γ)) (args : Environment Value Γ)
    (ps : List ParamPath) (p : ParamPath) : Prop :=
  ∀ lo hi, lo < hi → hi ≤ ps.length → ∀ q, ps[Search.midpoint lo hi]? = some q →
    step.run (runtime eq lib) fuel (Search.midpoint lo hi, hi, lo, args) =
      some (.normal, Search.midpoint lo hi,
        if Before q p then (hi, Search.midpoint lo hi + 1, args)
        else (Search.midpoint lo hi, lo, args))

theorem advance_ok (ok : Comparisons lib) (ps : List ParamPath) (p : ParamPath)
    (cap : ps.length < 2^64) (fuel : Nat) :
    Advances eq lib fuel advance (ps, p, ()) ps p := by
  intro lo hi test within q found
  have fits := (Search.inside test (Nat.lt_of_le_of_lt within cap)).fits
  simp [advance, Stmt.run, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval, read, store,
    resolve, Ref.get, Ref.set, runtime, localOnly, meaning, binary, literal, found, ok.before, fits]
  split <;> rfl

/-- Compare a materialized path against the prefix without allocating it. -/
theorem run_virtual (ok : Comparisons lib) (ps : List ParamPath)
    (hiIn input : Nat) (steps : List Key) (plen : Nat) (bound : plen ≤ steps.length)
    (lo hi i : Nat) {q : ParamPath} (found : ps[i]? = some q) :
    virtualBefore.eval (meaning eq lib) (i, hi, lo, ps, hiIn, input, steps, plen, ()) =
      some (decide (Before q ⟨input, steps.take plen⟩)) := by
  simp [virtualBefore, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
    read, resolve, Ref.get, meaning, unary, binary, found, ok.prefixBefore _ _ _ bound,
    Before, path_order]
  by_cases same : q.input = input
  · simp [same]
  · by_cases lt : q.input < input
    · simp [same, lt, Nat.compare_eq_lt.mpr lt, Ordering.then]
    · have gt : q.input > input := by omega
      simp [same, lt, Nat.compare_eq_gt.mpr gt, Ordering.then]

theorem advance_prefix_ok (ok : Comparisons lib) (ps : List ParamPath) (cap : ps.length < 2^64)
    (hiIn input : Nat) (steps : List Key) (plen : Nat) (bound : plen ≤ steps.length) (fuel : Nat) :
    Advances eq lib fuel advancePrefix (ps, hiIn, input, steps, plen, ()) ps
      ⟨input, steps.take plen⟩ := by
  intro lo hi test within q found
  have fits := (Search.inside test (Nat.lt_of_le_of_lt within cap)).fits
  rw [advancePrefix, Stmt.run]
  erw [run_virtual (eq := eq) ok ps hiIn input steps plen bound lo hi _ found]
  simp [Stmt.run, Prove.Source.Typed.Term.eval, read, store, resolve, Ref.get, Ref.set,
    runtime, localOnly, meaning, binary, literal, unbind, fits]
  split <;> simp_all

end Blood.Compiler.Signature.Code
