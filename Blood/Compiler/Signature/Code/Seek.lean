import Blood.Compiler.Signature.Code.Advance

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls} {Γ : Scope}
    {ps : List ParamPath} {p : ParamPath} {lo hi : Nat}
    {step : Local .size (middle Γ)} {args : Environment Value Γ} {fuel : Nat}

/-- The typed midpoint expression never fails in a nonempty u64 window. -/
theorem midpoint_eq (test : lo < hi) (cap : hi < 2^64) (args : Environment Value Γ) :
    midpoint.eval (meaning eq lib) (hi, lo, args) = some (Search.midpoint lo hi) := by
  have safe := (Search.inside test cap).fits
  unfold Search.midpoint at *
  have fits : lo + (hi - lo) / 2 < 2^64 := by omega
  simp [midpoint, Prove.Source.Typed.Term.eval, Ref.get, meaning, binary, literal, Nat.le_of_lt test, fits]

/-- Run precisely the source body's guard and step functions. -/
def searchLoop (eq : Equality) (lib : Calls) (step : Local .size (middle Γ))
    (fuel count : Nat) (env : Environment Value (span Γ)) :=
  repeatWhile (fun s => (nonempty.eval (meaning eq lib) s).map id)
    ((Stmt.bind "mid" .infer midpoint step).run (runtime eq lib) fuel) count env

/-- Instantiation of the generic while semantics. The fuel available
to nested bodies is independent of the remaining number of comparisons. -/
theorem loop_eq (adv : Advances eq lib fuel step args ps p) (cap : ps.length < 2^64)
    (count : Nat) (order : lo ≤ hi) (within : hi ≤ ps.length) :
    searchLoop eq lib step fuel count (hi, lo, args) =
      (Search.seek ps (fun q => some (decide (Before q p))) count lo hi).map
        (fun pos => (.normal, pos, pos, args)) := by
  induction count generalizing lo hi with
  | zero =>
    have e : ¬lo < hi → hi = lo := by omega
    by_cases h : lo < hi
    · simp [searchLoop, repeatWhile, nonempty, Prove.Source.Typed.Term.eval, Ref.get,
        meaning, binary, h, Search.seek]
    · simp [searchLoop, repeatWhile, nonempty, Prove.Source.Typed.Term.eval, Ref.get,
        meaning, binary, Search.seek, e h]
  | succ n ih =>
    rw [Search.seek]
    split
    next h =>
      have valid := Search.inside h (Nat.lt_of_le_of_lt within cap)
      have validIndex := Nat.lt_of_lt_of_le valid.upper within
      have readAt := List.getElem?_eq_getElem validIndex
      have advanceAt :
          (Stmt.bind "mid" .infer midpoint step).run (runtime eq lib) fuel (hi, lo, args) =
            some (.normal, if Before ps[Search.midpoint lo hi] p then
              (hi, Search.midpoint lo hi + 1, args) else (Search.midpoint lo hi, lo, args)) := by
        rw [Stmt.run]
        erw [midpoint_eq (eq := eq) (lib := lib) h (Nat.lt_of_le_of_lt within cap) args]
        simp only [Option.bind_eq_bind, Option.bind_some, adv lo hi h within _ readAt]
        rfl
      unfold searchLoop at *
      rw [repeatWhile]
      simp only [readAt, Option.bind_eq_bind, Option.bind_some]
      have guardAt : (nonempty.eval (meaning eq lib) (hi, lo, args)).map id = some true := by
        simp [nonempty, Prove.Source.Typed.Term.eval, Ref.get, meaning, binary, h]
      rw [guardAt, advanceAt]
      simp only [Option.bind_eq_bind, Option.bind_some, ite_true, resume, decide_eq_true_eq]
      split
      · exact ih valid.upper within
      · exact ih valid.lower (Nat.le_trans (Nat.le_of_lt valid.upper) within)
    next h =>
      have e : hi = lo := by omega
      subst hi
      simp [searchLoop, repeatWhile, nonempty, Prove.Source.Typed.Term.eval, Ref.get,
        meaning, binary]

end Blood.Compiler.Signature.Code
