import Tests.Kernel.Comparison
import Blood.Prove.Numeric.Guard

namespace Blood.Prove.Numeric.Kernel.Unsigned
open Blood.Surface.Tests Interval

set_option maxRecDepth 65536
set_option maxHeartbeats 22000000

/-- The two endpoint calculations after a successful strict test. -/
private def calculate (a b : USpan) (op : Arith) :=
  match op with
  | .add | .mul => someSpan (calcWord a.lo b.lo op) (calcWord a.hi b.hi op)
  | .sub => someSpan (calcWord a.lo b.hi op) (calcWord a.hi b.lo op)

/-- A failure to prove the mathematical bound must return a source None,
never an arithmetic trap in either the test or the endpoint computation. -/
def strict (a b : USpan) (cap : UInt64) (op : Arith) : Option (Option USpan) :=
  (testStrict a b cap op).bind fun allowed =>
    if allowed then calculate a b op else some none

private theorem calculate_eq {a b : USpan} {cap : UInt64} {op : Arith}
    (ha : a.math.lo ≤ a.math.hi) (hb : b.math.lo ≤ b.math.hi)
    (ok : op.Total a.math b.math cap.toNat) :
    calculate a b op = some (some (USpan.pack (endpoints a.math b.math op))) := by
  have al : a.math.Holds a.lo.toNat := ⟨Nat.le_refl _, ha⟩
  have ah : a.math.Holds a.hi.toNat := ⟨ha, Nat.le_refl _⟩
  have bl : b.math.Holds b.lo.toNat := ⟨Nat.le_refl _, hb⟩
  have bh : b.math.Holds b.hi.toNat := ⟨hb, Nat.le_refl _⟩
  cases op with
  | add | mul =>
    rw [calculate, calcWord_eq (x := a.lo) (y := b.lo) (ok _ _ al bl),
      calcWord_eq (x := a.hi) (y := b.hi) (ok _ _ ah bh)]
    rfl
  | sub =>
    rw [calculate, calcWord_eq (x := a.lo) (y := b.hi) (ok _ _ al bh),
      calcWord_eq (x := a.hi) (y := b.lo) (ok _ _ ah bl)]
    rfl

theorem strict_eval {a b : USpan} (ha : a.math.lo ≤ a.math.hi) (hb : b.math.lo ≤ b.math.hi)
    (cap : UInt64) (op : Arith) :
    strict a b cap op = some ((arith op a.math b.math cap.toNat .strict).map USpan.pack) := by
  rw [strict, testStrict_eq ha hb, Option.bind_some]
  split
  · rename_i pass
    rw [calculate_eq ha hb ((allows_iff ha hb).mp pass),
      (strict_exact ha hb).mpr ⟨(allows_iff ha hb).mp pass, rfl⟩]
    rfl
  · rename_i rejected
    simp only [arith, Bool.or_eq_true, decide_eq_true_eq, Nat.not_lt.mpr ha, Nat.not_lt.mpr hb,
      or_self, ↓reduceIte, rejected]
    rfl

end Blood.Prove.Numeric.Kernel.Unsigned
