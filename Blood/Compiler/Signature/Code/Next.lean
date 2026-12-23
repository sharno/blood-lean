import Blood.Compiler.Signature.Code.Common

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)
open Prove.Source.Typed.Control (Outcome)

variable {σ τ : Type}

/-- Interpret the abstract round's answer in the mutable environment.
Only a retry has a live successor. A return discards its local values. -/
def Follows (state : Nat → Nat → σ) (actual : Outcome σ Bool) :
    Option Search.Next → Prop
  | none => actual = none
  | some (.done answer) => ∃ last, actual = some (.returned answer, last)
  | some (.retry k hi) => actual = some (.normal, state k hi)

/-- Leaving a lexical scope removes its local on every outcome. -/
theorem Follows.pop {state : Nat → Nat → σ} {actual : Outcome (τ × σ) Bool}
    {result : Option Search.Next} (localValue : τ)
    (run : Follows (fun k hi => (localValue, state k hi)) actual result) :
    Follows state (unbind actual) result := by
  cases result with
  | none =>
    change actual = none at run
    rw [run]
    rfl
  | some result =>
    cases result with
    | done answer =>
      obtain ⟨⟨_, rest⟩, h⟩ := run
      exact ⟨rest, by rw [h]; rfl⟩
    | retry k hi =>
      change actual = some (.normal, localValue, state k hi) at run
      rw [run]
      rfl

/-- The comparison limit and predecessor stay fixed during a bound update.
The new k and hi are the only live values after these locals leave scope. -/
abbrev commonState (ps : List ParamPath) (p prev : ParamPath) (pos limitKey j k hi : Nat) :
    Environment Value lcpScope :=
  (j, min prev.steps.length limitKey, prev, roundEnv ps p pos k hi)

/-- Supply an already evaluated break result to the remaining statements. -/
abbrev retryState (ps : List ParamPath) (p prev : ParamPath) (pos limitKey j : Nat)
    (seen : Bool) (k hi : Nat) : Environment Value retryScope :=
  (seen, commonState ps p prev pos limitKey j k hi)

variable {eq : Equality} {lib : Calls} (ps : List ParamPath) (p prev : ParamPath)
    (pos k hi j : Nat)

/-- One iteration of the suffix expression. It either breaks with true
or continues. An invalid read remains a failed evaluation. -/
def tryHandle (eq : Equality) (lib : Calls) (env : Environment Value lcpScope)
    (i : Nat) : Option (Iteration Bool) := do
  if ← suffixHandle.eval (meaning eq lib) (i, env) then return .leave true
  return .next

theorem tryHandle_eq (i : Nat) (right : i < prev.steps.length) :
    tryHandle eq lib (commonEnv ps p prev pos k hi j) i =
      some (if handle prev.steps[i] then .leave true else .next) := by
  simp [tryHandle, suffixHandle, crossing, stepsOf, Prove.Source.Typed.Term.eval, read, resolve,
    Ref.get, meaning, binary, unary, commonEnv, right]
  cases prev.steps[i] <;> rfl

theorem run_suffix (bound : j ≤ prev.steps.length) :
    iterate (tryHandle eq lib (commonEnv ps p prev pos k hi j)) j (prev.steps.length - j) =
      some (if Search.crosses prev j then .leave true else .next) := by
  rw [handle_range true bound (fun i _ h => tryHandle_eq ps p prev pos k hi j i h)]
  simp only [Search.crosses_iff, ← Nat.not_le, ite_not]

end Blood.Compiler.Signature.Code
