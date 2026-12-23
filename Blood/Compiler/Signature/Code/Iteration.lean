import Blood.Compiler.Signature.Code.Scans

namespace Blood.Compiler.Signature.Code
open Prove.Source (Environment Ref resolve)
open Prove.Source.Typed (Language Meaning Annotation Iteration iterate)
open Overlap (Key)
open Surface (Expr)

variable {α : Type} {xs ys : List Key} {start n : Nat}

/-- Continue precisely on equality, returning the chosen value on
the first difference. -/
def onOrder (answer : Ordering → α) (o : Ordering) : Iteration α :=
  if o = .eq then .next else .leave (answer o)

/-- The iteration's visited interval corresponds to an equal-length
slice of each vector. Index calls need only be valid on the interval. -/
theorem compare_range {step : Nat → Option (Iteration α)} (answer : Ordering → α)
    (left : start + n ≤ xs.length) (right : start + n ≤ ys.length)
    (valid : ∀ i, start ≤ i → (within : i < start + n) →
      step i = some (onOrder answer
        (compare (xs[i]'(Nat.lt_of_lt_of_le within left)) (ys[i]'(Nat.lt_of_lt_of_le within right))))) :
    iterate step start n = some (onOrder answer
      (compare ((xs.drop start).take n) ((ys.drop start).take n))) := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have l : start < xs.length := by omega
    have r : start < ys.length := by omega
    rw [iterate, valid start (Nat.le_refl _) (by omega), List.drop_eq_getElem_cons l,
      List.drop_eq_getElem_cons r, List.take_succ_cons, List.take_succ_cons, List.compare_cons_cons]
    cases cmp : compare xs[start] ys[start] with
    | lt | gt => rfl
    | eq =>
      exact ih (start := start + 1) (by omega) (by omega)
        (fun i a b => valid i (by omega) (by omega))

theorem check_range {step : Nat → Option (Iteration Bool)}
    (length : xs.length ≤ ys.length)
    (valid : ∀ i (h : i < xs.length),
      step i = some (if xs[i] = ys[i]'(Nat.lt_of_lt_of_le h length) then .next else .leave false)) :
    iterate step 0 xs.length = some (if xs <+: ys then .next else .leave false) := by
  have l : 0 + xs.length ≤ xs.length := by simp
  have r : 0 + xs.length ≤ ys.length := by simpa
  rw [compare_range (xs := xs) (ys := ys) (fun _ => false) l r]
  · simp [onOrder, List.prefix_iff_eq_take]
  · intro i _ h
    simp only [valid i (by omega), onOrder, Std.LawfulEqOrd.compare_eq_iff_eq]

/-- The handle scan has a nonzero starting point. A matching step
ends it immediately, otherwise exactly the suffix is traversed. -/
theorem handle_range {step : Nat → Option (Iteration α)} (answer : α)
    (bounds : start ≤ xs.length)
    (valid : ∀ i, start ≤ i → (h : i < xs.length) →
      step i = some (if handle xs[i] then .leave answer else .next)) :
    iterate step start (xs.length - start) =
      some (if floor xs ≤ start then .next else .leave answer) := by
  suffices aux : ∀ n start, start + n = xs.length →
      (∀ i, start ≤ i → (h : i < xs.length) →
        step i = some (if handle xs[i] then .leave answer else .next)) →
      iterate step start n =
        some (if (xs.drop start).any handle then .leave answer else .next) by
    rw [aux _ start (by omega) valid]
    have eq : (xs.drop start).any handle = true ↔ ¬ floor xs ≤ start := by
      simp [floor_le]
    simp only [eq, ite_not]
  intro n
  induction n with
  | zero =>
    intro i h _
    rw [Nat.add_zero] at h
    rw [h, List.drop_length]
    rfl
  | succ n ih =>
    intro i h spec
    have within : i < xs.length := by omega
    rw [iterate, spec i (Nat.le_refl _) within, List.drop_eq_getElem_cons within, List.any_cons]
    cases handle xs[i] with
    | true => rfl
    | false => exact ih (i+1) (by omega) (fun j lo hi => spec j (by omega) hi)

end Blood.Compiler.Signature.Code
