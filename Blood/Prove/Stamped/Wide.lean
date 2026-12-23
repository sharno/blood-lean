import Blood.Prove.Stamped.Scaled
import Blood.Prove.Signed.Divide
import Blood.Prove.Signed.Multiply

namespace Blood.Prove.Stamped
open Numeric

/-- A positive signed scale does not become zero when reinterpreted. -/
theorem scale_ne_zero {k : Int64} (pos : 0 < k.toInt) : k.toUInt64 ≠ 0 := by
  rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero, positive_repr (Int.le_of_lt pos)]
  omega

theorem scaled_word {k : Int64} (pos : 0 < k.toInt) :
    (k.toUInt64.toNat : Int) = k.toInt := by
  rw [positive_repr (Int.le_of_lt pos), Int.toNat_of_nonneg (Int.le_of_lt pos)]

theorem quotient_nat {x y : UInt64} {a b : Int}
    (first : (x.toNat : Int) = a) (second : (y.toNat : Int) = b) :
    ((x / y).toNat : Int) = a / b := by
  rw [UInt64.toNat_div, Int.natCast_ediv, first, second]

theorem ceil_positive {a d : Int} (positive : 0 < d) :
    (a-1) / d + 1 = -(-a / d) := by
  let k := (a-1) / d
  have lo : k*d ≤ a-1 := Int.ediv_mul_le _ (Int.ne_of_gt positive)
  have hi : a-1 < (k+1)*d :=
    (Int.ediv_lt_iff_lt_mul positive).mp (show (a-1) / d < k + 1 by omega)
  have lower : -(k+1) ≤ -a / d := by
    rw [Int.le_ediv_iff_mul_le positive, Int.neg_mul]
    omega
  have upper : -a / d < -k := by
    rw [Int.ediv_lt_iff_lt_mul positive, Int.neg_mul]
    omega
  change k + 1 = -(-a / d)
  omega

/-- A nonnegative sum of two signed magnitudes fits in a single
unsigned machine word, even when the sum does not fit in signed i64. -/
theorem wide_sum {x y : UInt64} {a b : Int}
    (first : (x.toNat : Int) = a) (second : (y.toNat : Int) = b)
    (bound : a + b < 2^64) :
    ∃ result, narrow (x.toNat + y.toNat) = some result ∧ (result.toNat : Int) = a + b := by
  have fits : x.toNat + y.toNat ≤ Interval.ceiling := by unfold Interval.ceiling; omega
  exact ⟨_, narrow_ok fits, by rw [word_exact fits]; omega⟩

theorem word_divide {x k : UInt64} {a d : Int} (first : (x.toNat : Int) = a)
    (second : (k.toNat : Int) = d) (pos : 0 < d) :
    ∃ z, divide x k = some z ∧ (z.toNat : Int) = a / d := by
  have nz : k ≠ 0 := by rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
  exact ⟨_, ite_eq_right nz, quotient_nat first second⟩

/-- For widened nonnegative sums the quotient at a scale of at least
two is always representable as a signed word. -/
theorem half_signed {x : UInt64} {d : Int} (denom : 2 ≤ d) :
    (x.toNat : Int) / d < 2^63 := by
  have lt := word_bound x
  unfold Interval.ceiling at lt
  apply Int.ediv_lt_of_lt_mul (by omega)
  omega

end Blood.Prove.Stamped
