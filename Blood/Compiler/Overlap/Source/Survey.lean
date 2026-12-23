import Blood.Compiler.Overlap.Source.Scan

namespace Blood.Compiler.Overlap.Source
open Blood.Prove.Source (Environment Ref resolve)
open Blood.Prove.Source.Typed (Language Meaning Annotation Iteration iterate)

open Prove.Source.Typed (iterate_shift iterate_ext)

variable {α β : Type} (projectKey : α → Key) (answer : Verdict → β)

/-- Decide at one range index. A failed read remains distinguishable
from either continuing or returning. -/
def inspect (xs ys : List α) (i : Nat) : Option (Iteration β) := do
  let x := projectKey (← xs[i]?)
  let y := projectKey (← ys[i]?)
  if x = y then return .next
  return .leave (answer (if disjoint x y then .disjoint else .unknown))

/-- The arithmetic and control convention of all three loops. -/
def survey (xs ys : List α) : Option β := do
  let n := min xs.length ys.length
  let action ← iterate (inspect projectKey answer xs ys) 0 n
  match action with
  | .next => return answer (if xs.length = ys.length then .equal else .proper)
  | .leave v => return v

theorem inspect_tail (x y : α) (xs ys : List α) (n : Nat) :
    iterate (inspect projectKey answer (x :: xs) (y :: ys)) 1 n =
      iterate (inspect projectKey answer xs ys) 0 n := by
  rw [iterate_shift _ 1 0]
  apply iterate_ext
  intro i _ _
  simp only [inspect, Nat.one_add, List.getElem?_cons_succ]

theorem survey_cons (x y : α) (xs ys : List α) :
    survey projectKey answer (x :: xs) (y :: ys) =
      if projectKey x = projectKey y then survey projectKey answer xs ys
      else some (answer (if disjoint (projectKey x) (projectKey y) then .disjoint else .unknown)) := by
  have next (a b : Nat) : min (a+1) (b+1) = min a b + 1 := by omega
  unfold survey
  simp only [List.length_cons, next, Nat.succ.injEq]
  rw [iterate, inspect_tail]
  by_cases same : projectKey x = projectKey y <;>
    simp [inspect, same]

/-- A scan over projected indices can never run out of elements. Its
answer is exactly the structural first-difference criterion. -/
theorem survey_correct (xs ys : List α) :
    survey projectKey answer xs ys =
      some (answer (compareSteps (xs.map projectKey) (ys.map projectKey))) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [survey, iterate, compareSteps]
  | cons x xs ih =>
    cases ys with
    | nil => simp [survey, iterate, compareSteps]
    | cons y ys =>
      rw [survey_cons, List.map_cons, List.map_cons, compareSteps]
      split
      · exact ih ys
      · rfl

/-- An answer used by the two raw scans. -/
def possible (v : Verdict) : Bool := decide (v ≠ .disjoint)

theorem survey_raw (s : Side) (xs ys : List (Chain.raw s).Step) :
    survey (project s) possible xs ys =
      some (aliases (xs.map (project s)) (ys.map (project s))) :=
  survey_correct (project s) possible xs ys

end Blood.Compiler.Overlap.Source
