import Tests.Kernel.ClampOps

namespace Blood.Prove.Numeric.Kernel.Clamps
open Blood.Surface.Tests Stamped Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

private abbrev Result := Option OrderedTighten

private def writeLow (b : USpan) (high : Option UInt64) (low : UInt64) : Result :=
  if decide (low > b.lo) then some (.bounds high (some low)) else some (.bounds high none)

private def negative (a b : USpan) (mag : UInt64) : Result :=
  if decide (b.hi < mag) then some .conflict else
    (subtract b.hi mag).bind fun reach =>
      if decide (reach < a.lo) then some .conflict else
        let next := fun high => (narrow (a.lo.toNat + mag.toNat)).bind (writeLow b high)
        if decide (reach < a.hi) then next (some reach) else next none

private def finishLow (a b : USpan) (k : UInt64) (high : Option UInt64) : Result :=
  if decide (a.lo > k) then (subtract a.lo k).bind (writeLow b high)
  else some (.bounds high none)

private def positive (a b : USpan) (k : UInt64) : Result :=
  let test := if decide (k < a.hi) then
    (subtract a.hi k).bind fun diff => some (decide (b.hi < diff))
    else some false
  test.bind fun need =>
    if need then (narrow (b.hi.toNat + k.toNat)).bind fun reach =>
      if decide (reach < a.lo) then some .conflict else finishLow a b k (some reach)
    else finishLow a b k none

private def orderedCode (a b : USpan) : ExactDelta → Result
  | .belowMin => some .conflict
  | .neg m => negative a b m
  | .nonNeg k => positive a b k

/-- A clamp of ordered intervals, before restoring signedness. -/
def ordered : Procedure :=
  ⟨⟨"tighten_ordered_delta", [("a", .span), ("b", .span), ("d", .delta)], .ordered⟩,
    fun f => some (orderedDelta f.1 f.2.1 f.2.2.1)⟩

private theorem parsed : Control.read Products.library ordered.header (excerpt kernel 427 455) =
    some (fun f => orderedCode f.1 f.2.1 f.2.2.1) := by
  rw [Control.read, read_update 427 455 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨a, b, d, _⟩
  cases d <;> kernel_rfl

private theorem writeLow_eq (b : USpan) (high : Option UInt64) (low : UInt64) :
    writeLow b high low = some (.bounds high (if low > b.lo then some low else none)) := by
  simp only [writeLow, decide_eq_true_eq]
  split <;> rfl

private theorem add_checked (x y : UInt64) (fits : x.toNat + y.toNat < 2^64) :
    narrow (x.toNat + y.toNat) = some (x + y) := by
  rw [narrow, ite_eq_left fits]
  rfl

private theorem negative_eq (a b : USpan) (m : UInt64) :
    negative a b m = some (orderedDelta a b (.neg m)) := by
  simp only [negative, decide_eq_true_eq, orderedDelta]
  split
  · rfl
  · rename_i ok
    rw [UInt64.lt_iff_toNat_lt] at ok
    have le := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_lt ok)
    rw [subtract_ok le, Option.bind_some]
    split
    · rfl
    · rename_i room
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le] at room
      have := b.hi.toNat_lt
      have fits := add_checked a.lo m (by omega)
      simp only [fits, Option.bind_some, writeLow_eq]
      split <;> rfl

private theorem finishLow_eq (a b : USpan) (k : UInt64) (high : Option UInt64) :
    finishLow a b k high = some (.bounds high (lowerAt a b k)) := by
  simp only [finishLow, lowerAt, decide_eq_true_eq]
  split
  · rename_i lt
    rw [gt_iff_lt, UInt64.lt_iff_toNat_lt] at lt
    rw [subtract_ok (UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt)), Option.bind_some, writeLow_eq]
  · rfl

private theorem positive_eq (a b : USpan) (k : UInt64) :
    positive a b k = some (orderedDelta a b (.nonNeg k)) := by
  simp only [positive, orderedDelta, decide_eq_true_eq, finishLow_eq]
  by_cases h : k < a.hi
  · have lt := UInt64.lt_iff_toNat_lt.mp h
    have le := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt lt)
    simp only [h, ↓reduceIte, subtract_ok le, Option.bind_some, decide_eq_true_eq, true_and]
    split
    · rename_i guard
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ le] at guard
      have := a.hi.toNat_lt
      rw [add_checked _ _ (by omega), Option.bind_some]
      split <;> rfl
    · rfl
  · simp only [h, ↓reduceIte, Option.bind_some, Bool.false_eq_true, false_and]

theorem ordered_link : Control.link Products.library (excerpt kernel 427 455) =
    some (ordered :: Products.library) := by
  apply Control.link_eq
  erw [parsed]
  apply congrArg some
  funext ⟨a, b, d, _⟩
  cases d with
  | belowMin => rfl
  | neg m => exact negative_eq a b m
  | nonNeg k => exact positive_eq a b k

end Blood.Prove.Numeric.Kernel.Clamps
