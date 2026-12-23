import Blood.Compiler.Signature.Code.Next

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls} {p q : ParamPath} {j : Nat}

/-- Equality with a virtual key requires both the exact prefix
length and matching inputs. -/
theorem key_eq_iff (high : j ≤ p.steps.length) :
    q = Search.key p j ↔ q.input = p.input ∧ q.steps.length = j ∧ q.steps <+: p.steps := by
  constructor
  · rintro rfl
    exact ⟨rfl, Search.key_size high, List.take_prefix _ _⟩
  · rintro ⟨same, len, pre⟩
    rw [List.prefix_iff_eq_take, len] at pre
    cases q
    simp_all [Search.key]

variable (ps : List ParamPath) (p prev : ParamPath) (pos limitKey index : Nat) (seen : Bool)

/-- An out-of-bounds position is an ordinary miss without an access.
A wrong input suppresses the call to the prefix helper. -/
theorem exact_prefix (ok : Comparisons lib) (high : j ≤ p.steps.length) (i : Nat) :
    exactPrefix.eval (meaning eq lib) (retryState ps p prev pos limitKey index seen j i) =
      some (decide (ps[i]? = some (Search.key p j))) := by
  by_cases right : i < ps.length
  · simp [exactPrefix, stepsOf, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
      read, resolve, Ref.get, meaning, binary, unary, retryState, commonState, roundEnv,
      floorEnv, entry, right, ok.prefixEq, key_eq_iff high]
    split <;> simp_all
  · simp [exactPrefix, Prove.Source.Typed.Term.eval, read, resolve, Ref.get, meaning, binary,
      unary, retryState, commonState, roundEnv, floorEnv, entry, right]

/-- Full path equality has its own short-circuiting guard. -/
theorem exact_key (ok : Comparisons lib) (through : Bool) :
    exactKey.eval (meaning eq lib) (entry ps p pos through) = some (decide (ps[pos]? = some p)) := by
  by_cases right : pos < ps.length <;>
    simp [exactKey, Prove.Source.Typed.Term.eval, Prove.Source.Typed.Actuals.eval,
      read, resolve, Ref.get, meaning, binary, unary, entry, right, ok.pathEq]

end Blood.Compiler.Signature.Code
