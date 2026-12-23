import Blood.Prove.Stamped.Check

namespace Blood.Prove.Stamped
open Numeric

/-- The source tests the constant against the unsigned width before
subtracting either endpoint. -/
def reflectU (w : UInt8) (lo hi : UInt64) (c : Int64) : Option (Option Span) := do
  let top := c.toUInt64
  if 0 ≤ c.toInt ∧ top.toNat ≤ upperU w ∧ hi ≤ top then
    let a ← subtract top hi
    let b ← subtract top lo
    return some (.unsigned w a b)
  else return none

/-- Reflect the interval around a constant. The signed case uses two
checked differences, whereas the unsigned one checks an ordered input. -/
def reflectSpan (c : Int64) : Span → Option (Option Span)
  | .unsigned w lo hi => reflectU w lo hi c
  | .signed w lo hi => some (signedPair w (checkedSub c hi) (checkedSub c lo))
  | .float32 .. | .float64 .. => some none

/-- Unsigned reflection additionally requires the constant itself to fit.
The signed branch checks only the two results. -/
def Format.admits (fmt : Format) (c : Int) : Prop :=
  fmt.sign = .unsigned → 0 ≤ c ∧ c ≤ upperU fmt.bits

instance (f : Format) (c : Int) : Decidable (f.admits c) := by unfold Format.admits; infer_instance

private theorem reflectU_eval (w : UInt8) (lo hi : UInt64) (c : Int64) (order : lo.toNat ≤ hi.toNat) :
    reflectU w lo hi c = some
      (if 0 ≤ c.toInt ∧ c.toInt ≤ (upperU w : Int) then
        (Range.mk ⟨.unsigned, w⟩ (c.toInt - hi.toNat) (c.toInt - lo.toNat)).check
       else none) := by
  unfold reflectU
  by_cases nonneg : 0 ≤ c.toInt
  · have conv := positive_repr nonneg
    dsimp only
    split
    · rename_i valid
      have h := UInt64.le_iff_toNat_le.mp valid.2.2
      have l := UInt64.le_iff_toNat_le.mpr (Nat.le_trans order h)
      have good : (Range.mk ⟨.unsigned, w⟩ (c.toInt - hi.toNat) (c.toInt - lo.toNat)).Good := by
        simp only [Range.Good, Format.lo, Format.hi]
        omega
      rw [subtract_ok valid.2.2, subtract_ok l, ite_eq_left (by omega), Range.check,
        ite_eq_left good]
      simp only [Option.bind_eq_bind, Option.bind_some, pure, Range.encode, Option.some.injEq,
        Span.unsigned.injEq, true_and, ← UInt64.toNat_inj, UInt64.toNat_sub_of_le _ _ valid.2.2,
        UInt64.toNat_sub_of_le _ _ l, word_exact (show (c.toInt - hi.toNat).toNat ≤ Interval.ceiling
          from Nat.le_trans (by omega) (widths w).1), word_exact (show
            (c.toInt - lo.toNat).toNat ≤ Interval.ceiling from Nat.le_trans (by omega) (widths w).1)]
      omega
    · rename_i invalid
      rw [UInt64.le_iff_toNat_le] at invalid
      split
      · have bad : ¬ (Range.mk ⟨.unsigned, w⟩
            (c.toInt - hi.toNat) (c.toInt - lo.toNat)).Good := by
          simp only [Range.Good, Format.lo]
          omega
        rw [Range.check, ite_eq_right bad]
        rfl
      · rfl
  · simp [nonneg]

variable {s out : Span} {r : Range} {c : Int64}

theorem reflect_eval (decoded : s.decode = some r) (good : r.Good) :
    reflectSpan c s = some
      (if r.fmt.admits c.toInt then (r.reflect c.toInt).check else none) := by
  cases s <;> simp only [Span.decode, Option.some.injEq, reduceCtorEq] at decoded
  · subst r
    simp only [Format.admits, true_implies, reflectSpan, Range.reflect]
    exact reflectU_eval _ _ _ _ (Int.ofNat_le.mp good.2.1)
  · subst r
    simp only [Format.admits, reduceCtorEq, false_implies, ↓reduceIte, reflectSpan,
      checkedSub_exact, signedPair_exact _ (Int.sub_le_sub_left good.2.1 c.toInt)]
    rfl

theorem reflect_exact (decoded : s.decode = some r) (good : r.Good) :
    reflectSpan c s = some (some out) ↔
      r.fmt.admits c.toInt ∧ (∀ x, r.Holds x → r.fmt.Fits (c.toInt - x)) ∧
        out.decode = some (r.reflect c.toInt) := by
  rw [reflect_eval decoded good, Option.some.injEq]
  split
  · rename_i accept
    rw [check_exact, reflect_iff good, and_iff_right accept]
  · rename_i reject
    simp [reject]

end Blood.Prove.Stamped
