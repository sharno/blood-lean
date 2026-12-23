import Blood.Prove.Stamped.ReverseSigned

namespace Blood.Prove.Stamped
open Numeric

/-- The upper and lower endpoints use opposite rounding directions. -/
inductive Rounding where
  /-- Greatest integer at most the exact ratio. -/
  | down
  /-- Least integer at least the exact ratio. -/
  | up
deriving DecidableEq, Repr

/-- Exact arithmetic over unbounded integers. -/
def Rounding.quotient : Rounding → Int → Int → Int
  | .down, n, d => n / d
  | .up, n, d => -(-n / d)

/-- Dividing a sum via a pair of quotients and the sum of the remainders
preserves both possible rounding directions. -/
theorem Rounding.split_sum (r : Rounding) (x y : Nat) {d : Nat} (pos : 0 < d) :
    r.quotient (x + (y : Int)) d =
      (↑(x / d + y / d) : Int) + r.quotient (↑(x % d + y % d)) d := by
  have decompose : (x : Int) + y =
      ↑(x / d + y / d) * (d : Int) + ↑(x % d + y % d) := by
    rw [← Int.natCast_add, ← Int.natCast_mul, ← Int.natCast_add,
      Nat.mul_comm, Nat.mul_add]
    have := Nat.div_add_mod x d
    have := Nat.div_add_mod y d
    omega
  have nz : (d : Int) ≠ 0 := by omega
  rw [decompose]
  cases r with
  | down => exact Int.mul_add_ediv_right _ _ nz
  | up =>
    simp only [quotient, Int.neg_add, ← Int.neg_mul, Int.mul_add_ediv_right _ _ nz,
      Int.neg_neg]

/-- With two unsigned operands and a scale of at least two, even the
rounded-up quotient fits in a word. The sum itself may need a 65th bit. -/
theorem Rounding.bounded (r : Rounding) (x y : UInt64) {d : Nat} (large : 2 ≤ d) :
    r.quotient ((x.toNat : Int) + y.toNat) d ≤ (Interval.ceiling : Int) := by
  have a := word_bound x
  have b := word_bound y
  have pos : 0 < (d : Int) := by omega
  unfold Interval.ceiling at *
  cases r with
  | down =>
    apply Int.le_of_lt_add_one
    apply Int.ediv_lt_of_lt_mul pos
    omega
  | up =>
    rw [quotient]
    have h : -((↑(2^64-1 : Nat)) : Int) ≤ -((x.toNat : Int) + y.toNat) / (d : Int) := by
      rw [Int.le_ediv_iff_mul_le pos]
      omega
    omega

/-- The remainder primitive has the same failure condition as division. -/
def remainder (x d : UInt64) : Option UInt64 :=
  if d = 0 then none else some (x % d)

/-- Add separately reduced remainders. The divisor was originally signed,
which gives one extra bit of headroom when adding them. -/
def residualSum (x y d : UInt64) : Option UInt64 := do
  let a ← remainder x d
  let b ← remainder y d
  narrow (a.toNat + b.toNat)

/-- Add separately divided quotients. -/
def quotientSum (x y d : UInt64) : Option UInt64 := do
  let a ← divide x d
  let b ← divide y d
  narrow (a.toNat + b.toNat)

/-- The correction to the sum of quotients. -/
def Rounding.carry : Rounding → UInt64 → UInt64 → Option UInt64
  | .down, rem, d => divide rem d
  | .up, rem, d => if rem > 0 then ceilingWord rem d else some 0

/-- Compute a possibly double-width sum followed by a single division
without forming the sum. -/
def Rounding.sumDiv (r : Rounding) (x y d : UInt64) : Option UInt64 := do
  let rem ← residualSum x y d
  let base ← quotientSum x y d
  let carry ← r.carry rem d
  narrow (base.toNat + carry.toNat)

variable {d : UInt64}

theorem Rounding.carry_exact (r : Rounding) (rem : UInt64) (pos : 0 < d.toNat) :
    ∃ z, r.carry rem d = some z ∧ (z.toNat : Int) = r.quotient rem.toNat d.toNat := by
  cases r with
  | down => exact word_divide rfl rfl (by omega)
  | up =>
    simp only [carry, gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_zero]
    split
    · exact ceilingWord_exact ‹_› pos
    · refine ⟨0, rfl, ?_⟩
      simp [quotient, show rem.toNat = 0 by omega]

theorem residualSum_exact (x y : UInt64) (pos : 0 < d.toNat) (signed : d.toNat ≤ 2^63) :
    ∃ rem, residualSum x y d = some rem ∧ rem.toNat = x.toNat % d.toNat + y.toNat % d.toNat := by
  have ha := Nat.mod_lt x.toNat pos
  have hb := Nat.mod_lt y.toNat pos
  have bound : x.toNat % d.toNat + y.toNat % d.toNat ≤ Interval.ceiling := by
    unfold Interval.ceiling; omega
  have nz : d ≠ 0 := by rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
  refine ⟨_, ?_, word_exact bound⟩
  simp only [residualSum, remainder, nz, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
    UInt64.toNat_mod, narrow_ok bound]

theorem Rounding.sumDiv_exact (r : Rounding) (x y : UInt64) (large : 2 ≤ d.toNat)
    (signed : d.toNat ≤ 2^63) :
    ∃ z, r.sumDiv x y d = some z ∧
      (z.toNat : Int) = r.quotient ((x.toNat : Int) + y.toNat) d.toNat := by
  have pos : 0 < d.toNat := by omega
  obtain ⟨rem, reduced, hrem⟩ := residualSum_exact x y pos signed
  obtain ⟨carry, corrected, hc⟩ := r.carry_exact rem pos
  have bound := r.bounded x y large
  rw [r.split_sum _ _ pos, ← hrem, ← hc] at bound
  let base := x.toNat / d.toNat + y.toNat / d.toNat
  have fits : base + carry.toNat ≤ Interval.ceiling := by omega
  have small : base ≤ Interval.ceiling := by omega
  have nz : d ≠ 0 := by rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
  have div : quotientSum x y d = some (UInt64.ofNat base) := by
    simp only [quotientSum, divide, nz, ↓reduceIte, Option.bind_eq_bind, Option.bind_some,
      UInt64.toNat_div]
    exact narrow_ok small
  refine ⟨UInt64.ofNat (base + carry.toNat), ?_, ?_⟩
  · simp only [sumDiv, reduced, corrected, div, Option.bind_eq_bind, Option.bind_some,
      word_exact small, narrow_ok fits]
  · rw [word_exact fits, r.split_sum _ _ pos, ← hrem, ← hc, Int.natCast_add]

end Blood.Prove.Stamped
