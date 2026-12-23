import Blood.Prove.Stamped.Domain

namespace Blood.Prove.Stamped
open Numeric

/-- Extract a single i64 from either integer family. -/
def point : Span → Option Int64
  | .unsigned _ lo hi =>
    if lo = hi ∧ lo ≤ Int64.maxValue.toUInt64 then some lo.toInt64 else none
  | .signed _ lo hi => if lo = hi then some lo else none
  | .float32 .. | .float64 .. => none

theorem max_as_unsigned : Int64.maxValue.toUInt64.toNat = 2^63 - 1 := by decide

theorem to_signed {u : UInt64} (h : u.toNat < 2^63) :
    u.toInt64.toInt = (u.toNat : Int) := by
  rw [← Int64.toInt_toBitVec, UInt64.toBitVec_toInt64, BitVec.toInt_eq_toNat_cond,
    UInt64.toNat_toBitVec, ite_eq_left (by omega)]

private theorem extract {lo hi : UInt64} {v : Int64} (w : UInt8) :
    point (.unsigned w lo hi) = some v ↔
      (lo.toNat : Int) = hi.toNat ∧ (lo.toNat : Int) = v.toInt := by
  simp only [point, UInt64.le_iff_toNat_le, max_as_unsigned]
  split
  · rename_i valid
    rw [Option.some.injEq, ← Int64.toInt_inj, to_signed (by omega)]
    exact ⟨fun eq => ⟨by rw [valid.1], eq⟩, And.right⟩
  · rename_i invalid
    rw [← UInt64.toNat_inj] at invalid
    have := v.toInt_lt
    simp only [reduceCtorEq, false_iff]
    omega

theorem point_exact {s : Span} {r : Range} (decoded : s.decode = some r) (v : Int64) :
    point s = some v ↔ r.lo = r.hi ∧ r.lo = v.toInt := by
  cases s <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at decoded
  · subst r
    exact extract _
  · subst r
    simp only [point, Int64.toInt_inj]
    split <;> simp_all

/-- A range with unsigned value strictly above i64.MAX cannot supply
the signed constant, even when it consists of just that value. -/
theorem point_exists {s : Span} {r : Range} (decoded : s.decode = some r) :
    (point s).isSome ↔ r.lo = r.hi ∧ Fits r.lo := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨eq, lo⟩ := (point_exact decoded v).mp hv
    exact ⟨eq, lo.symm ▸ fits_word v⟩
  · rintro ⟨eq, fits⟩
    exact ⟨Int64.ofInt r.lo, (point_exact decoded _).mpr
      ⟨eq, (Int64.toInt_ofInt_of_le fits.1 fits.2).symm⟩⟩

end Blood.Prove.Stamped
