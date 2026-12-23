import Blood.Prove.Stamped.Offset
import Tests.Kernel.Multiply
import Tests.Kernel.UpdateTrees

namespace Blood.Prove.Numeric.Kernel.Clamps
open Blood.Surface.Tests Stamped Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 4400000

/-- A completed evaluation or a failed primitive. -/
abbrev Answer := Option TightenResult

/-- What remains after an optional assignment of a replacement span. -/
abbrev Resume := Option Span → Answer

/-- Run the body of an if-let when the test binds a word. -/
def whenSome (v : Option Int64) (yes : Int64 → Answer) (no : Answer) : Answer :=
  match v.map (fun x => (x, ())) with
  | none => no
  | some f => yes f.1

/-- A match on an optional word. A failed body cannot try the fallback. -/
def matchWord (v : Option Int64) (yes : Int64 → Answer) (no : Answer) : Answer :=
  let left := (v.map (fun x => (x, ()))).map (fun f => yes f.1)
  let right := if form (.maybe .sint) v == .absent then some () else none
  ([left, right.map (fun _ => no)].findSome? id).join

theorem matchWord_eq (v : Option Int64) (yes : Int64 → Answer) (no : Answer) :
    matchWord v yes no = v.elim no yes := by cases v <;> rfl

/-- An offset checked in the reverse direction for the right lower bound. -/
def stepB (a b : Int64) (kind : Bound) (next : Option Int64 → Answer) :=
  matchWord (checkedSub a b) (fun d =>
    match kind with
    | .strict => next (checkedAdd d 1)
    | .inclusive => next (some d)) (next none)

theorem stepB_eq (a b : Int64) (kind : Bound) (next : Option Int64 → Answer) :
    stepB a b kind next = next (reverseWeight a b kind) := by
  rw [stepB, matchWord_eq, reverseWeight]
  cases checkedSub a b <;> cases kind <;> rfl

/-- The two unsigned operations in the final branch of a clamp. -/
def highWord (w : UInt8) (l h z : UInt64) (next : Resume) : Answer :=
  if decide (z < l) then some .conflict
  else if decide (z < h) then next (some (.unsigned w l z)) else next none

/-- The lower bound test in the final branch of a clamp. -/
def lowWord (w : UInt8) (l h z : UInt64) (next : Resume) : Answer :=
  if decide (z > h) then some .conflict
  else if decide (z > l) then next (some (.unsigned w z h)) else next none

theorem highWord_eq (w : UInt8) (l h z : UInt64) (next : Resume) :
    highWord w l h z next = (highU w l h z).next next := by
  simp only [highWord, highU, decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

theorem lowWord_eq (w : UInt8) (l h z : UInt64) (next : Resume) :
    lowWord w l h z next = (lowU w l h z).next next := by
  simp only [lowWord, lowU, gt_iff_lt, decide_eq_true_eq]
  split <;> first | rfl | split <;> rfl

/-- A checked subtraction behind a short-circuit conjunction. -/
def sumFits (x k cap : UInt64) :=
  if decide (k ≤ cap) then
    (subtract cap k).bind fun room => some (decide (x ≤ room))
  else some false

/-- A checked subtraction behind a short-circuit disjunction. -/
def sumTooBig (x k cap : UInt64) :=
  if decide (k > cap) then some true
  else (subtract cap k).bind fun room => some (decide (x > room))

theorem sumFits_eq (x k cap : UInt64) :
    sumFits x k cap = some (decide (x.toNat + k.toNat ≤ cap.toNat)) := by
  by_cases h : k ≤ cap
  · rw [sumFits, ite_eq_left (decide_eq_true h), subtract_ok h, Option.bind_some,
      Option.some.injEq, decide_eq_decide, UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ h]
    rw [UInt64.le_iff_toNat_le] at h
    omega
  · rw [sumFits, ite_eq_right (by simpa using h), Option.some.injEq]
    have := mt UInt64.le_iff_toNat_le.mpr h
    exact (decide_eq_false (by omega)).symm

theorem sumTooBig_eq (x k cap : UInt64) :
    sumTooBig x k cap = some (decide (cap.toNat < x.toNat + k.toNat)) := by
  by_cases h : k ≤ cap
  · have no : ¬ k > cap := by
      rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
      exact Nat.not_lt.mpr (UInt64.le_iff_toNat_le.mp h)
    rw [sumTooBig, ite_eq_right (by simpa using no), subtract_ok h, Option.bind_some,
      Option.some.injEq, decide_eq_decide, gt_iff_lt, UInt64.lt_iff_toNat_lt,
      UInt64.toNat_sub_of_le _ _ h]
    rw [UInt64.le_iff_toNat_le] at h
    omega
  · have yes := Nat.lt_of_not_ge (mt UInt64.le_iff_toNat_le.mpr h)
    rw [sumTooBig, ite_eq_left (decide_eq_true (UInt64.lt_iff_toNat_lt.mpr yes)),
      Option.some.injEq]
    exact (decide_eq_true (by omega)).symm

end Blood.Prove.Numeric.Kernel.Clamps
