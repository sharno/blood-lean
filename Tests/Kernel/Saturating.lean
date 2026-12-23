import Tests.Kernel.Strict

namespace Blood.Prove.Numeric.Kernel.Unsigned
open Blood.Surface.Tests Interval

set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

/-- The final optional interval in each saturating arm. -/
private def checkedRange (lo hi : UInt64) : Option (Option USpan) :=
  if decide (lo ≤ hi) then some (some ⟨lo, hi⟩) else some none

private theorem checkedRange_eq (lo hi : UInt64) :
    checkedRange lo hi = some ((range lo.toNat hi.toNat).map USpan.pack) := by
  simp only [checkedRange, range, decide_eq_true_eq, UInt64.le_iff_toNat_le, gt_iff_lt]
  split
  · rename_i le
    simp [Nat.not_lt.mpr le, USpan.pack]
  · rename_i gt
    simp [Nat.lt_of_not_ge gt]

private def clampHigh (lo hr cap : UInt64) :=
  (if decide (hr > cap) then some cap else some hr).bind (checkedRange lo)

private theorem clampHigh_eq (lo hr cap : UInt64) :
    clampHigh lo hr cap =
      some ((range lo.toNat (if hr.toNat > cap.toNat then cap.toNat else hr.toNat)).map
        USpan.pack) := by
  rw [clampHigh, select, Option.bind_some, checkedRange_eq]
  simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt]
  split <;> rfl

/-- A word multiplication executes only on the safe branch. -/
private def product (x y cap : UInt64) : Option UInt64 :=
  (testProduct x y cap).bind fun ok =>
    if ok then narrow (x.toNat * y.toNat) else some cap

private theorem product_eq (x y cap : UInt64) :
    product x y cap = some (UInt64.ofNat (satMul x.toNat y.toNat cap.toNat)) := by
  rw [product, testProduct_eq, Option.bind_some, satMul]
  split
  · rename_i pass
    exact narrow_ok (Nat.le_trans (safeMul_iff.mp pass) (word_bound cap))
  · rw [UInt64.ofNat_toNat]

theorem satMul_cap (x y cap : UInt64) : satMul x.toNat y.toNat cap.toNat ≤ ceiling := by
  rw [satMul_eq]
  exact Nat.le_trans (Nat.min_le_right _ _) (word_bound cap)

/-- The lower and upper products are each clamped to the supplied
maximum. The addition arm instead saturates at u64.MAX first. -/
def saturating (a b : USpan) (cap : UInt64) : Arith → Option (Option USpan)
  | .add => clampHigh (satAddU a.lo b.lo) (satAddU a.hi b.hi) cap
  | .sub => clampHigh (satSubU a.lo b.hi) (satSubU a.hi b.lo) cap
  | .mul =>
    (product a.lo b.lo cap).bind fun lo =>
    (product a.hi b.hi cap).bind fun hi =>
    checkedRange lo hi

theorem saturating_eval {a b : USpan} (ha : a.math.lo ≤ a.math.hi) (hb : b.math.lo ≤ b.math.hi)
    (cap : UInt64) (op : Arith) :
    saturating a b cap op = some ((arith op a.math b.math cap.toNat .saturating).map
      USpan.pack) := by
  simp only [arith, Bool.or_eq_true, decide_eq_true_eq, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb,
    or_self, ↓reduceIte]
  cases op with
  | add =>
    rw [saturating, clampHigh_eq, satAddU_eq, satAddU_eq]
    rfl
  | sub =>
    rw [saturating, clampHigh_eq, satSubU_eq, satSubU_eq]
    rfl
  | mul =>
    rw [saturating, product_eq, product_eq, Option.bind_some, Option.bind_some,
      checkedRange_eq, word_exact (satMul_cap ..), word_exact (satMul_cap ..)]
    rfl

end Blood.Prove.Numeric.Kernel.Unsigned
