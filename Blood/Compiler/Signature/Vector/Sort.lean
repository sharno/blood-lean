import Blood.Compiler.Signature.Vector.Slot

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

/-- Interface of the library sort. Comparisons can fail if the source
dependency was not linked. -/
abbrev Comparator := ParamPath → ParamPath → Option Ordering

/-- The imported vector routine may choose any unstable sorting algorithm. -/
abbrev Sorter := Comparator → List ParamPath → Option (List ParamPath)

/-- Link the actual comparator supplied by the source. -/
def comparator (lib : Calls) : Comparator :=
  fun x y => lib .pathCmp (x, y, ())

/-- Observable requirement on a successful library implementation. -/
def Sorts (sorter : Sorter) : Prop :=
  ∀ (cmp : Comparator), (∀ x y, cmp x y = some (compare x y)) →
    ∀ xs, ∃ ys, sorter cmp xs = some ys ∧ Sorted xs ys

/-- A comparison-driven implementation of the import for replay.
The client proof works for every sorting algorithm satisfying Sorts. -/
def insertBy (cmp : Comparator) (x : ParamPath) : List ParamPath → Option (List ParamPath)
  | [] => some [x]
  | y :: ys => do
    if (← cmp x y).isLE then return x :: y :: ys
    return y :: (← insertBy cmp x ys)

/-- Compute a sorted permutation with the supplied callback. -/
def sortBy (cmp : Comparator) : List ParamPath → Option (List ParamPath)
  | [] => some []
  | x :: xs => do insertBy cmp x (← sortBy cmp xs)

theorem insertBy_eq {cmp : Comparator} (ok : ∀ x y, cmp x y = some (compare x y))
    (x : ParamPath) (xs : List ParamPath) : insertBy cmp x xs = some (insert x xs) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [insertBy, ok, ih, Signature.insert, Le]
    split <;> simp_all

theorem replay_sorts : Sorts sortBy := by
  intro cmp ok xs
  refine ⟨sort xs, ?_, sorted xs⟩
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sortBy, ih]
    exact insertBy_eq ok _ _

/-- Stable and unstable implementations have the same observable
output because order equality is full path equality. -/
theorem Sorts.exact {sorter : Sorter} {lib : Calls} (sorts : Sorts sorter) (ok : Code.Ordered lib)
    (ps : List ParamPath) : sorter (comparator lib) ps = some (sort ps) := by
  obtain ⟨out, run, correct⟩ := sorts (comparator lib) ok.pathCmp ps
  rw [run, correct.unique (sorted ps)]

end Blood.Compiler.Signature.Vector
