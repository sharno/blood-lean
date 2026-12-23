import Blood.Compiler.Signature.Code.Floor

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)
open Prove.Source.Typed.Control (Stmt repeatWhile localOnly pureActions thenDo unbind resume Exit)

variable {eq : Equality} {lib : Calls} {xs ys : List Key} {n i k : Nat}

/-- At a reachable offset the loop's equality test is equivalent
to not having reached the end of the longest common prefix. -/
theorem common_next (h : Search.Common xs ys n) (left : i < xs.length) (right : i < ys.length)
    (reached : i ≤ n) : xs[i] = ys[i] ↔ i < n := by
  constructor
  · intro eq
    by_cases before : i < n
    · exact before
    have equal : n = i := by omega
    subst n
    have longer : xs.take (i + 1) = ys.take (i + 1) := by
      rw [List.take_succ_eq_append_getElem left, List.take_succ_eq_append_getElem right,
        eq, h.same]
    have bound := h.longest (List.take_prefix (i+1) xs) (longer.symm ▸ List.take_prefix (i+1) ys)
    rw [List.length_take_of_le left] at bound
    omega
  · intro lt
    have agree := congrArg (fun zs => zs[i]?) h.same
    simpa [List.getElem?_take, lt, left, right] using agree

/-- Locals at the back edge of the outer loop. -/
abbrev roundEnv (ps : List ParamPath) (p : ParamPath) (pos k hi : Nat) :
    Environment Value roundScope := (k, hi, floorEnv ps p pos true (floor p.steps))

/-- Locals at the common-prefix test. -/
abbrev commonEnv (ps : List ParamPath) (p prev : ParamPath) (pos k hi i : Nat) :
    Environment Value lcpScope :=
  (i, min prev.steps.length k, prev, roundEnv ps p pos k hi)

variable (ps : List ParamPath) (p prev : ParamPath) (pos hi : Nat)

theorem shared_left (k : Nat) : Search.shared prev p k ≤ prev.steps.length :=
  (Search.common prev.steps (p.steps.take k)).left

theorem common_guard (exact : Exact eq) (high : k ≤ p.steps.length)
    (reached : i ≤ Search.shared prev p k) :
    commonTest.eval (meaning eq lib) (commonEnv ps p prev pos k hi i) =
      some (decide (i < Search.shared prev p k)) := by
  by_cases lt : i < min prev.steps.length k
  · have left : i < prev.steps.length := by omega
    have right : i < p.steps.length := by omega
    have short : i < (p.steps.take k).length := by rw [List.length_take_of_le high]; omega
    have iff := common_next (Search.common prev.steps (p.steps.take k)) left short reached
    rw [List.getElem_take] at iff
    simp [commonTest, stepsOf, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
      meaning, unary, binary, commonEnv, roundEnv, floorEnv, entry, left, right, lt, exact _ _]
    exact iff
  · have endAt : ¬i < Search.shared prev p k := by
      have := shared_left p prev k
      have := Search.shared_le prev high
      omega
    simp [commonTest, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
      meaning, binary, commonEnv, lt, endAt]

theorem run_common (exact : Exact eq) (high : k ≤ p.steps.length)
    (cap : p.steps.length < 2^64) (fuel : Nat) (enough : k ≤ fuel) :
    scanCommon.run (runtime eq lib) fuel (commonEnv ps p prev pos k hi 0) =
      some (.normal, commonEnv ps p prev pos k hi (Search.shared prev p k)) := by
  have small := Search.shared_le prev high
  rw [scanCommon, Stmt.run]
  apply Prove.Source.Typed.Control.repeat_count (commonEnv ps p prev pos k hi) (by omega)
  · intro i le
    erw [common_guard (lib := lib) ps p prev pos hi exact high le]
    rfl
  · intro i lt
    have fits : i + 1 < 2^64 := by omega
    simp [store, Stmt.run, Prove.Source.Typed.Term.eval, commonEnv,
      read, resolve, Ref.get, Ref.set, runtime, localOnly, meaning, binary, literal, fits]

end Blood.Compiler.Signature.Code
