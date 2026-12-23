import Blood.Compiler.Signature.Code.Compare

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

attribute [local simp] Prove.Source.Typed.Context.leave

/-- The bounded scan, followed by a length tie-breaker, gives the full
lexicographic order. -/
theorem full_cmp (xs ys : List Key) :
    (boundedCmp xs ys (min xs.length ys.length)).then (compare xs.length ys.length) =
      compare xs ys := by
  have size : count xs ys (min xs.length ys.length) = min xs.length ys.length := by
    unfold count; omega
  unfold boundedCmp
  rw [size]
  exact List.compare_eq_compare_take_min_then.symm

/-- Prefix keys compare identically without constructing the slice,
provided the advertised prefix actually exists. -/
theorem prefix_cmp (xs ys : List Key) {k : Nat} (len : k ≤ ys.length) :
    (boundedCmp xs ys (min xs.length k)).then (compare xs.length k) =
      compare xs (ys.take k) := by
  have size : count xs ys (min xs.length k) = min xs.length k := by unfold count; omega
  conv => rhs; rw [List.compare_eq_compare_take_min_then, List.length_take_of_le len,
    List.take_take, Nat.min_eq_left (Nat.min_le_right xs.length k)]
  simp [boundedCmp, size]

theorem equal_prefix (xs ys : List Key) {k : Nat} (len : k ≤ ys.length) :
    xs.length = k ∧ xs <+: ys ↔ xs = ys.take k := by
  rw [List.prefix_iff_eq_take]
  constructor
  · rintro ⟨h, eq⟩
    exact h ▸ eq
  · rintro rfl
    simp [len]

variable (eq : Equality) {lib : Calls}

/-- Exact implementation of the bounded helper on all arguments. -/
def Compares (lib : Calls) :=
  ∀ xs ys n, lib .compareN (xs, ys, n, ()) = some (boundedCmp xs ys n)

theorem run_steps_cmp (cmp : Compares lib) (xs ys : List Key) :
    stepsCmp.body.run (meaning eq lib) (xs, ys, ()) = some (compare xs ys) := by
  unfold Compares at cmp
  have first : (limit (.one .len (read "a")) (.one .len (read "b")) :
      Term (pair .steps) .size).eval (meaning eq lib) (xs, ys, ()) = some (min xs.length ys.length) :=
    run_limit eq lib rfl rfl
  rw [stepsCmp, Prove.Source.Typed.Block.run, first]
  simp [Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read, resolve, Ref.get,
    meaning, Prove.Source.Typed.Actuals.eval, cmp]
  rw [← full_cmp xs ys]
  cases boundedCmp xs ys (min xs.length ys.length) <;> rfl

theorem run_prefix_eq
    (pre : ∀ xs ys, lib .starts (xs, ys, ()) = some (decide (xs <+: ys)))
    (xs ys : List Key) (n : Nat) :
    prefixEq.body.run (meaning eq lib) (xs, ys, n, ()) =
      some (decide (xs.length = n ∧ xs <+: ys)) := by
  simp [prefixEq, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read, resolve,
    Ref.get, meaning, unary, binary, Prove.Source.Typed.Actuals.eval, pre]
  split <;> simp_all

theorem run_path_eq
    (equal : ∀ xs ys, lib .stepsEq (xs, ys, ()) = some (decide (xs = ys)))
    (a b : ParamPath) :
    pathEq.body.run (meaning eq lib) (a, b, ()) = some (decide (a = b)) := by
  cases a; cases b
  simp [pathEq, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read, resolve,
    Ref.get, meaning, unary, binary, Prove.Source.Typed.Actuals.eval, equal]
  split <;> simp_all

theorem run_path_cmp
    (cmp : ∀ xs ys, lib .stepsCmp (xs, ys, ()) = some (compare xs ys))
    (a b : ParamPath) : pathCmp.body.run (meaning eq lib) (a, b, ()) = some (compare a b) := by
  simp [pathCmp, Prove.Source.Typed.Block.run, Prove.Source.Typed.Term.eval, read, resolve,
    Ref.get, meaning, unary, binary, Prove.Source.Typed.Actuals.eval, cmp, path_order]
  cases h : compare a.input b.input with
  | eq => simp [Nat.compare_eq_eq.mp h]
  | lt | gt =>
    have distinct : a.input ≠ b.input := by intro same; simp [same] at h
    simp [distinct]

end Blood.Compiler.Signature.Code
