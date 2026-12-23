import Blood.Compiler.Signature.Code.Seek

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls} {Γ : Scope}
    {ps : List ParamPath} {p : ParamPath} {hi : Nat}
    {step : Local .size (middle Γ)} {args : Environment Value Γ}

/-- The loop is guaranteed to finish for any physical vector length.
No ordering assumption is needed to simulate its iterations. -/
theorem run_seek (name : String) {init : Term (("lo", .size) :: Γ) .size}
    (start : init.eval (meaning eq lib) (0, args) = some hi)
    (adv : Advances eq lib 64 step args ps p) (cap : ps.length < 2^64)
    (within : hi ≤ ps.length) :
    (seek name init step).run (runtime eq lib) 64 args = Search.restricted ps p hi := by
  have loop :
      (Stmt.whileLoop nonempty (.bind "mid" .infer midpoint step)).run (runtime eq lib) 64
        (hi, 0, args) =
        (Search.restricted ps p hi).map (fun pos => (.normal, pos, pos, args)) :=
    loop_eq adv cap 64 (Nat.zero_le _) within
  rw [Prove.Source.Typed.Control.Routine.run, seek]
  simp only [Stmt.run, Prove.Source.Typed.Term.eval, Option.bind_eq_bind, Option.bind_some]
  erw [start]
  simp only [Option.bind_some]
  rw [Stmt.run] at loop
  erw [loop]
  cases Search.restricted ps p hi <;> rfl

theorem run_lower (ok : Comparisons lib) (cap : ps.length < 2^64) (p : ParamPath) :
    lower.run (runtime eq lib) 64 (ps, p, ()) = Search.lower ps p :=
  run_seek _ rfl (advance_ok ok ps p cap _) cap (Nat.le_refl _)

theorem run_lowerPrefix (ok : Comparisons lib) (cap : ps.length < 2^64)
    (within : hi ≤ ps.length) (input : Nat) (steps : List Key) (n : Nat)
    (bound : n ≤ steps.length) :
    lowerPrefix.run (runtime eq lib) 64 (ps, hi, input, steps, n, ()) =
      Search.restricted ps ⟨input, steps.take n⟩ hi :=
  run_seek _ rfl (advance_prefix_ok ok ps cap hi input steps n bound _) cap within

/-- The callable binary searches of this module. -/
structure Bounds (lib : Calls) : Prop where
  /-- Whole-vector insertion point. -/
  lower : ∀ (ps : List ParamPath) p, ps.length < 2^64 →
    lib .lower (ps, p, ()) = Search.lower ps p
  /-- Restricted prefix search. -/
  lowerPrefix : ∀ (ps : List ParamPath) hi input (steps : List Key) n, ps.length < 2^64 →
    hi ≤ ps.length → n ≤ steps.length →
    lib .lowerPrefix (ps, hi, input, steps, n, ()) = Search.restricted ps ⟨input, steps.take n⟩ hi

theorem run_contains (ok : Comparisons lib) (bounds : Bounds lib)
    (cap : ps.length < 2^64) (p : ParamPath) :
    contains.body.run (meaning eq lib) (ps, p, ()) = Search.contains ps p := by
  simp [contains, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read,
    resolve, Ref.get, meaning, unary, binary, Prove.Source.Typed.Actuals.eval, bounds.lower ps p cap, Search.contains]
  cases Search.lower ps p with
  | none => rfl
  | some i =>
    by_cases h : i < ps.length <;> simp [h, ok.pathEq]

end Blood.Compiler.Signature.Code
