import Blood.Compiler.Signature.Vector.Operation

namespace Blood.Compiler.Signature.Vector
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Annotation)
open Prove.Source.Typed.Control (Stmt Exit Actions Runtime Output Passing Outcome)
open Surface (Expr)
open Code (language Call Calls Scope Kind Equality read meaning)

/-- One adjacent swap of the mutable slice in std.Vec.insert.
Both reads must succeed before the two writes. -/
def swapNext {α : Type} (xs : List α) (i : Nat) : Option (List α) := do
  let a ← xs[i]?
  let b ← xs[i + 1]?
  return (xs.set i b).set (i + 1) a

/-- The loop state k descends from n - i to zero. -/
def shift {α : Type} : Nat → List α → Option (List α)
  | 0, xs => some xs
  | k + 1, xs => do shift k (← swapNext xs k)

/-- Model the push followed by the mutable slice over [i,n+1) in
std/vec.blood. Failed preconditions and size overflow are observable. -/
def insertVec {α : Type} (xs : List α) (i : Nat) (x : α) : Option (List α) := do
  if i > xs.length then none else
    if xs.length + 1 < 2^64 then
      let extended := xs ++ [x]
      let part ← shift (xs.length - i) (extended.drop i)
      return extended.take i ++ part
    else none

variable {α : Type}

theorem swap_boundary (pre tail : List α) (a b : α) :
    swapNext (pre ++ a :: b :: tail) pre.length = some (pre ++ b :: a :: tail) := by
  rw [swapNext, List.getElem?_append_right (Nat.le_refl _),
    List.getElem?_append_right (Nat.le_succ _)]
  simp only [Nat.sub_self, show pre.length.succ - pre.length = 1 by omega, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.bind_eq_bind, Option.bind_some,
    List.set_append_right _ _ (Nat.le_refl _), List.set_append_right _ _ (Nat.le_succ _),
    List.set_cons_succ, List.set_cons_zero]
  rfl

/-- The inserted value moves to the beginning of the slice. Every
other element keeps its relative order. -/
theorem shift_boundary (pre tail : List α) (x : α) :
    shift pre.length (pre ++ x :: tail) = some (x :: (pre ++ tail)) := by
  suffices aux : ∀ (ys rest : List α),
      shift ys.reverse.length (ys.reverse ++ x :: rest) =
        some (x :: (ys.reverse ++ rest)) by simpa using aux pre.reverse tail
  intro ys
  induction ys with
  | nil => intro; rfl
  | cons a ys ih =>
    intro rest
    rw [List.reverse_cons, List.length_append, List.length_singleton, List.append_assoc,
      List.singleton_append, shift, swap_boundary, List.append_assoc, List.singleton_append]
    exact ih (a :: rest)

theorem insertVec_at {xs : List α} {i : Nat} (x : α) (within : i ≤ xs.length)
    (fits : xs.length + 1 < 2^64) :
    insertVec xs i x = some (xs.take i ++ x :: xs.drop i) := by
  have extend : (xs ++ [x]).drop i = xs.drop i ++ [x] := List.drop_append_of_le_length within
  have before : (xs ++ [x]).take i = xs.take i := List.take_append_of_le_length within
  have shifted : shift (xs.length - i) (xs.drop i ++ [x]) = some (x :: xs.drop i) := by
    simpa using shift_boundary (xs.drop i) [] x
  simp [insertVec, Nat.not_lt.mpr within, fits, extend, before, shifted]

end Blood.Compiler.Signature.Vector
