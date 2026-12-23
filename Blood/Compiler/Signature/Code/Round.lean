import Blood.Compiler.Signature.Code.Retry

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls}
    {ps : List ParamPath} {p prev : ParamPath} {pos k hi fuel : Nat}

/-- Combine the comparison and handle scans, then remove their two
locals. Neither can overwrite the cursor pair. -/
theorem run_scans (exact : Exact eq) (ok : Comparisons lib) (bounds : Bounds lib)
    (cap : ps.length < 2^64) (fits : p.steps.length < 2^64)
    (within : hi ≤ ps.length) (positive : 0 < hi)
    (high : k ≤ p.steps.length) (enough : k ≤ fuel) :
    Follows (fun a b => (prev, roundEnv ps p pos a b))
      (unbind (unbind ((Stmt.seq scanCommon afterCommon).run (runtime eq lib) fuel
        (commonEnv ps p prev pos k hi 0))))
      (afterMatch ps p prev k hi (Search.shared prev p k)) := by
  rw [Stmt.run, run_common ps p prev pos hi exact high fits fuel enough]
  simp only [thenDo, Option.bind_eq_bind, Option.bind_some]
  apply Follows.pop (min prev.steps.length k)
  apply Follows.pop (Search.shared prev p k)
  exact run_afterCommon ok bounds cap within positive (shared_left _ _ _)
    (Nat.le_trans (Search.shared_le _ high) high) fuel

/-- The source and model agree on every bounded cursor, even before
assuming a canonical and ordered table. -/
theorem run_round (exact : Exact eq) (ok : Comparisons lib) (bounds : Bounds lib)
    (cap : ps.length < 2^64) (fits : p.steps.length < 2^64)
    (within : hi ≤ ps.length) (high : k ≤ p.steps.length) (enough : k ≤ fuel) :
    Follows (roundEnv ps p pos)
      (round.run (runtime eq lib) fuel (roundEnv ps p pos k hi))
      (Search.round ps p k hi) := by
  by_cases zero : hi = 0
  · subst hi
    rw [Search.round, ite_eq_left rfl]
    exact ⟨_, rfl⟩
  have positive : 0 < hi := Nat.pos_of_ne_zero zero
  have idx : hi - 1 < ps.length := by omega
  let prev := ps[hi - 1]
  have readAt : ps[hi - 1]? = some prev := List.getElem?_eq_getElem idx
  have lim : (if prev.steps.length < k then some prev.steps.length else some k) =
      some (min prev.steps.length k) := by split <;> congr 1 <;> omega
  simp [round, Search.round, zero, pred, stepsOf, Stmt.run, Prove.Source.Typed.Term.eval,
    read, resolve, Ref.get, runtime, localOnly, meaning, unary, binary, literal, roundEnv,
    floorEnv, entry, show 1 ≤ hi by omega, readAt, limit, lim]
  by_cases same : prev.input = p.input
  · simp only [same, ite_true]
    apply Follows.pop prev
    simpa [afterMatch, afterScan, Stmt.run] using!
      run_scans (pos := pos) (prev := prev) exact ok bounds cap fits within positive high enough
  · simp [same, unbind, Follows]
    rfl

end Blood.Compiler.Signature.Code
