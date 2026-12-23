import Tests.Kernel.Arithmetic

namespace Blood.Prove.Numeric.Kernel.Unsigned
open Blood.Surface.Tests Interval

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

private def quotient (a b : USpan) : Policy → Option (Option USpan)
  | .strict =>
    if decide (b.lo > 0) then someSpan (divide a.lo b.hi) (divide a.hi b.lo)
    else some none
  | .saturating =>
    if decide (b.hi ≥ 1) then
      (if decide (b.lo = 0) then some 1 else some b.lo).bind fun lo =>
        someSpan (divide a.lo b.hi) (divide a.hi lo)
    else some none

private def remainder (a b : USpan) : Option (Option USpan) :=
  if decide (b.lo > a.hi) then some (some ⟨a.lo, a.hi⟩)
  else if decide (b.hi > 0) then
    (subtract b.hi 1).bind (down a.hi)
  else some none

private def divisionBody (op : Division) (a b : USpan) (p : Policy) :=
  (reversed a b).bind fun bad =>
    if bad then some none
    else match op with
      | .div => quotient a b p
      | .rem => remainder a b

/-- Word representation of the quotient and remainder transfer. -/
def division : Procedure :=
  ⟨⟨"uspan_div_rem", [("op", .division), ("a", .span), ("b", .span),
      ("policy", .policy)], .maybe .span⟩,
    fun f => some ((divRem f.1 f.2.1.math f.2.2.1.math f.2.2.2.1).map USpan.pack)⟩

private theorem parsed :
    read (arithmetic :: comparison :: lattice) division.header (excerpt kernel 166 186) =
    some (fun f => divisionBody f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [read, read_range 166 186 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨op, a, b, p, _⟩
  cases op <;> cases p <;> kernel_rfl

private theorem divide_ok (a b : UInt64) (positive : 0 < b.toNat) :
    divide a b = some (UInt64.ofNat (a.toNat / b.toNat)) := by
  have nz : b ≠ 0 := fun eq => (Nat.ne_of_gt positive) (congrArg UInt64.toNat eq)
  rw [divide, ite_eq_right nz, UInt64.ofNat_div a.toNat_lt b.toNat_lt,
    UInt64.ofNat_toNat, UInt64.ofNat_toNat]

private theorem quotient_eq (a b : USpan) (hb : b.lo.toNat ≤ b.hi.toNat) (p : Policy) :
    quotient a b p =
    some ((match p with
      | .strict => if b.lo.toNat > 0 then some (Span.mk (a.lo.toNat / b.hi.toNat)
          (a.hi.toNat / b.lo.toNat)) else none
      | .saturating =>
        if b.hi.toNat ≥ 1 then
          some ⟨a.lo.toNat / b.hi.toNat, a.hi.toNat / (if b.lo.toNat = 0 then 1 else b.lo.toNat)⟩
        else none).map USpan.pack) := by
  cases p with
  | strict =>
    simp only [quotient, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
    split
    · rename_i pos
      rw [divide_ok _ _ (Nat.lt_of_lt_of_le pos hb), divide_ok _ _ pos]
      rfl
    · rfl
  | saturating =>
    simp only [quotient, select, Option.bind_some]
    simp only [decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, UInt64.toNat_one]
    split
    · rename_i pos
      have top : 0 < b.hi.toNat := by omega
      rw [divide_ok _ _ top]
      by_cases zero : b.lo = 0
      · rw [ite_eq_left zero, divide_ok _ 1 (by decide), zero, UInt64.toNat_zero,
          ite_eq_left rfl]
        rfl
      · have nz : b.lo.toNat ≠ 0 := fun h => zero (UInt64.toNat_inj.mp h)
        rw [ite_eq_right zero, divide_ok _ _ (by omega), ite_eq_right nz]
        rfl
    · rfl

private theorem division_eval (op : Division) (a b : USpan) (p : Policy) :
    divisionBody op a b p = some ((divRem op a.math b.math p).map USpan.pack) := by
  unfold divisionBody
  rw [reversed_eq, Option.bind_some]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  split
  · rename_i bad
    rw [divRem_inverted bad]
    rfl
  · rename_i good
    simp only [divRem, Bool.or_eq_true, decide_eq_true_eq, good, ↓reduceIte]
    cases op with
    | div => exact quotient_eq a b (Nat.le_of_not_gt (fun h => good (.inr h))) p
    | rem =>
      simp only [remainder, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt,
        UInt64.toNat_zero, USpan.math]
      split
      · simp [USpan.pack]
      split
      · rename_i pos
        have le : (1 : UInt64) ≤ b.hi := by rw [UInt64.le_iff_toNat_le, UInt64.toNat_one]; omega
        rw [subtract_ok le, Option.bind_some, down_eq, pred_exact pos]
        rfl
      · rfl

theorem division_link : link (arithmetic :: comparison :: lattice) (excerpt kernel 166 186) =
    some (division :: arithmetic :: comparison :: lattice) := by
  apply link_eq
  erw [parsed]
  exact congrArg some (funext fun _ => division_eval ..)

end Blood.Prove.Numeric.Kernel.Unsigned
