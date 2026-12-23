import Blood.Compiler.Signature.Code.Before

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

/-- The four leaf algorithms take no other argument-path procedures. -/
structure Leaves (lib : Calls) : Prop where
  /-- Element-wise equality. -/
  eqSteps : ∀ xs ys, lib .stepsEq (xs, ys, ()) = some (decide (xs = ys))
  /-- Prefix helper in the separate ceiling file. -/
  starts : ∀ xs ys, lib .starts (xs, ys, ()) = some (decide (xs <+: ys))
  /-- Bounded lexicographic comparison. -/
  cmp : Compares lib
  /-- Whole path prefix test. -/
  covers : ∀ a b, lib .covers (a, b, ()) = some (decide (Covers a b))

/-- Full ordering and subsumption contracts for indexed search. -/
structure Comparisons (lib : Calls) : Prop extends Leaves lib where
  /-- First difference, breaking ties by length. -/
  stepsCmp : ∀ xs ys, lib .stepsCmp (xs, ys, ()) = some (compare xs ys)
  /-- Prefix with the length explicitly fixed. -/
  prefixEq : ∀ xs ys n, lib .prefixEq (xs, ys, n, ()) =
    some (decide (xs.length = n ∧ xs <+: ys))
  /-- Compare against a valid virtual key. -/
  prefixBefore : ∀ xs ys n, n ≤ ys.length → lib .prefixBefore (xs, ys, n, ()) =
    some (decide (compare xs (ys.take n) = .lt))
  /-- The order used by binary search. -/
  before : ∀ a b, lib .before (a, b, ()) = some (decide (Before a b))
  /-- Full equality. -/
  pathEq : ∀ a b, lib .pathEq (a, b, ()) = some (decide (a = b))
  /-- Switching modes keeps the correct suffix conditions. -/
  subsumes : ∀ m a b, lib .subsumes (a, b, throughFlag m, ()) =
    some (decide (Subsumes m a b))

/-- The comparator passed to the sort agrees with the strict order
used by the other entry points. -/
structure Ordered (lib : Calls) : Prop extends Comparisons lib where
  /-- Sorting compares the argument ordinal before any step. -/
  pathCmp : ∀ a b, lib .pathCmp (a, b, ()) = some (compare a b)

theorem Ordered.consistent {lib : Calls} (ok : Ordered lib) (a b : ParamPath) :
    lib .before (a, b, ()) = (lib .pathCmp (a, b, ())).map (fun x => decide (x = .lt)) ∧
    lib .pathEq (a, b, ()) = (lib .pathCmp (a, b, ())).map (fun x => decide (x = .eq)) := by
  rw [ok.before, ok.pathCmp, ok.pathEq]
  exact ⟨rfl, by simp⟩

end Blood.Compiler.Signature.Code
