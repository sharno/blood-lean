import Blood.Compiler.Signature.Code.Round
import Blood.Compiler.Signature.Search.Termination

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)
open Prove.Source.Typed.Control (Outcome)

variable {σ τ : Type}

/-- A value-returning query exits with a value, leaving no live local
state. Unhandled continue, break and fallthrough are all excluded. -/
def Returns (actual : Outcome σ Bool) (answer : Option Bool) : Prop :=
  ∃ value finalState, answer = some value ∧ actual = some (.returned value, finalState)

theorem Returns.pop {actual : Outcome (τ × σ) Bool} {answer : Option Bool}
    (run : Returns actual answer) : Returns (unbind actual) answer := by
  obtain ⟨value, ⟨_, rest⟩, expected, done⟩ := run
  exact ⟨value, rest, expected, by rw [done]; rfl⟩

variable {eq : Equality} {lib : Calls}
    {ps : List ParamPath} {p : ParamPath} {pos k hi fuel n : Nat}

/-- Every successful round either returns a value or hands both
updated locals to a strictly smaller remaining search. -/
theorem run_forever (exact : Exact eq) (ok : Comparisons lib) (bounds : Bounds lib)
    (cap : ps.length < 2^64) (fits : p.steps.length < 2^64)
    (within : hi ≤ ps.length) (high : k ≤ p.steps.length)
    (enough : k ≤ fuel) (outer : min k hi < n) :
    Returns (repeatWhile (fun _ => some true) (round.run (runtime eq lib) fuel)
        n (roundEnv ps p pos k hi)) (Search.loop ps p n k hi) := by
  induction n generalizing k hi with
  | zero => omega
  | succ n ih =>
    obtain ⟨next, run, shrinks⟩ := Search.round_shrinks cap within p k
    have refines := run_round (pos := pos) exact ok bounds cap fits within high enough
    rw [run] at refines
    rw [repeatWhile, Search.loop, run]
    simp only [Option.bind_eq_bind, Option.bind_some, ite_true]
    cases next with
    | done answer =>
      obtain ⟨s, finished⟩ := refines
      rw [finished]
      exact ⟨answer, s, rfl, rfl⟩
    | retry j i =>
      obtain ⟨smaller, earlier⟩ := shrinks
      change round.run (runtime eq lib) fuel (roundEnv ps p pos k hi) =
        some (.normal, roundEnv ps p pos j i) at refines
      rw [refines]
      exact ih (hi := i) (k := j) (by omega) (by omega) (by omega) (by omega)

/-- One budget suffices for the backward scan, all common-prefix scans
and the outer retry loop. Binary searches have their own u64 budget. -/
theorem run_through (exact : Exact eq) (ok : Comparisons lib) (bounds : Bounds lib)
    (cap : ps.length < 2^64) (fits : p.steps.length < 2^64) (within : pos ≤ ps.length) :
    Returns (throughBody.run (runtime eq lib) (p.steps.length + 1) (entry ps p pos true))
      (Search.loop ps p (p.steps.length + 1) p.steps.length pos) := by
  have scan := run_floor (eq := eq) (lib := lib) ps p pos true
    (p.steps.length + 1) (Nat.le_succ _)
  simp [throughBody, Stmt.run, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
    runtime, localOnly, meaning, unary, stepsOf, entry]
  erw [scan]
  simp only [thenDo, Option.bind_eq_bind, Option.bind_some]
  apply Returns.pop
  apply Returns.pop
  apply Returns.pop
  apply Returns.pop
  exact run_forever (pos := pos) (k := p.steps.length) (fuel := p.steps.length + 1)
    exact ok bounds cap fits within (Nat.le_refl _) (Nat.le_succ _) (by omega)

end Blood.Compiler.Signature.Code
