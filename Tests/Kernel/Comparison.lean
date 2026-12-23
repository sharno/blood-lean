import Tests.Kernel.Lattice

namespace Blood.Prove.Numeric.Kernel.Unsigned
open Blood.Surface.Tests Interval

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

/-- A range constructed from two potentially trapping word expressions.
Successful construction is followed by the source's Some injection. -/
def someSpan (lo hi : Option UInt64) : Option (Option USpan) :=
  (lo.bind fun x => hi.bind fun y => some (USpan.mk x y)).bind fun s => some (some s)

/-- The interval starting at zero with a clamped upper endpoint. -/
def down (hi cap : UInt64) : Option (Option USpan) :=
  someSpan (some 0) (if decide (hi < cap) then some hi else some cap)

theorem down_eq (hi cap : UInt64) : down hi cap =
    some (some (USpan.pack ⟨0, if hi.toNat < cap.toNat then hi.toNat else cap.toNat⟩)) := by
  simp only [down, someSpan, decide_eq_true_eq, UInt64.lt_iff_toNat_lt]
  split <;> simp [USpan.pack]

private def arm (s : USpan) (cap : UInt64) : Comparison → Option (Option USpan)
  | .le => down s.hi cap
  | .lt =>
    if decide (s.hi = 0) then some none else
      (if s.hi < 1 then none else some (s.hi - 1)).bind (down · cap)
  | .ge =>
    if decide (s.lo > cap) then some none else some (some ⟨s.lo, cap⟩)
  | .gt =>
    if decide (s.lo ≥ cap) then some none else someSpan (narrow (s.lo.toNat + 1)) (some cap)
  | .eq => some ((meet s.math ⟨0, cap.toNat⟩).map USpan.pack)
  | .ne => some none

private def comparisonBody (op : Comparison) (s : USpan) (cap : UInt64) :=
  if decide (s.lo > s.hi) then some none else arm s cap op

/-- The executable result predicted by the mathematical transfer. -/
def comparison : Procedure :=
  ⟨⟨"uspan_cmp_bound", [("op", .comparison), ("other", .span), ("max", .uint)], .maybe .span⟩,
    fun f => some ((compareBound f.1 f.2.1.math f.2.2.1.toNat).map USpan.pack)⟩

private theorem parsed :
    read lattice comparison.header (excerpt kernel 120 133) =
      some (fun f => comparisonBody f.1 f.2.1 f.2.2.1) := by
  rw [read, read_range 120 133 (by decide)]
  change some _ = _
  apply congrArg some
  funext ⟨op, s, cap, _⟩
  cases op <;> rfl

private theorem comparison_eval (op : Comparison) (s : USpan) (cap : UInt64) :
    comparisonBody op s cap = some ((compareBound op s.math cap.toNat).map USpan.pack) := by
  simp only [comparisonBody, compareBound, USpan.math, decide_eq_true_eq, gt_iff_lt,
    UInt64.lt_iff_toNat_lt]
  split
  · rfl
  cases op with
  | le => exact down_eq s.hi cap
  | lt =>
    simp only [arm, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_zero,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_one]
    split
    · rename_i zero
      erw [ite_eq_left zero]
      rfl
    · rename_i nz
      rw [ite_eq_right (by omega), Option.bind_some, down_eq, pred_exact (by omega)]
      erw [ite_eq_right nz]
      rfl
  | ge =>
    simp only [arm, decide_eq_true_eq, gt_iff_lt, UInt64.lt_iff_toNat_lt]
    split <;> simp [USpan.pack]
  | gt =>
    simp only [arm, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le]
    split
    · rfl
    · rename_i room
      have fits : s.lo.toNat + 1 ≤ ceiling := Nat.le_trans (by omega) (word_bound cap)
      rw [narrow_ok fits]
      simp [someSpan, USpan.pack]
  | eq | ne => rfl

theorem comparison_link : link lattice (excerpt kernel 120 133) =
    some (comparison :: lattice) := by
  apply link_eq
  erw [parsed]
  exact congrArg some (funext fun _ => comparison_eval ..)

end Blood.Prove.Numeric.Kernel.Unsigned
