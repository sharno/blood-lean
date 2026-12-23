import Tests.Kernel.ScaleSteps

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

variable {k : Int64}

/-- In the forward direction the source computes the quotient before
the remainder. In a pure expression either order gives the same result. -/
private theorem down_exact (p y d : UInt64) :
    ((quotientSum p y d).bind fun x =>
      ((residualSum p y d).bind (divide · d)).bind fun z =>
        narrow (x.toNat + z.toNat)) =
      Rounding.down.sumDiv p y d := by
  unfold Rounding.sumDiv
  cases quotientSum p y d <;> cases residualSum p y d <;> rfl

theorem sum_div (r : Rounding) (p y : UInt64) (large : 2 ≤ k.toInt) :
    ∃ z, r.sumDiv p y k.toUInt64 = some z ∧
      (z.toNat : Int) = r.quotient ((p.toNat : Int) + y.toNat) k.toInt := by
  have eq := scaled_word (k := k) (by omega)
  have := fits_word k
  unfold Fits at this
  obtain ⟨z, ok, exactZ⟩ := r.sumDiv_exact p y (d := k.toUInt64) (by omega) (by omega)
  exact ⟨z, ok, by rw [eq] at exactZ; exact exactZ⟩

theorem reachUCode_eq (u : UInt8) (l h q : UInt64) (c : Int64)
    (large : 2 ≤ k.toInt) (next : Resume) :
    reachUCode u l h q k.toUInt64 c next =
      (cutHigh (boxU u l h) ((q.toNat + c.toInt) / k.toInt)).next next := by
  simp only [reachUCode, decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split
  · rename_i neg
    have eq := mag_exact neg
    have pos : 0 < k.toInt := by omega
    rw [magnitude_exact neg, Option.bind_some]
    split
    · rename_i small
      rw [UInt64.lt_iff_toNat_lt] at small
      have lt : ((q.toNat : Int) + c.toInt) / k.toInt < 0 := by
        rw [Int.ediv_lt_iff_lt_mul pos, Int.zero_mul]
        omega
      rw [high_negative u l h lt]
      rfl
    · rename_i fits
      rw [UInt64.lt_iff_toNat_lt] at fits
      have le := UInt64.le_iff_toNat_le.mpr (Nat.le_of_not_gt fits)
      rw [subtract_ok le, Option.bind_some, divide, ite_eq_right (scale_ne_zero pos),
        Option.bind_some, highWord_eq, highU_eq, UInt64.toNat_div, Int.natCast_ediv,
        UInt64.toNat_sub_of_le _ _ le, Int.natCast_sub (Nat.le_of_not_gt fits),
        eq, Int.sub_neg, scaled_word pos]
  · rename_i nonneg
    have eq := cast_positive (Int.le_of_not_gt nonneg)
    obtain ⟨z, ok, exactZ⟩ := sum_div .down q c.toUInt64 large
    rw [down_exact, ok, Option.bind_some, highWord_eq, highU_eq, exactZ, eq, Rounding.quotient]

theorem roundExtra_eq (rem d : UInt64) : roundExtra rem d = Rounding.up.carry rem d := by
  simp only [roundExtra, Rounding.carry, decide_eq_true_eq, ceilingWord, Option.bind_eq_bind,
    Option.bind_assoc]

private theorem up_exact (p y d : UInt64) (next : UInt64 → Answer) :
    ((residualSum p y d).bind fun rem =>
      ((quotientSum p y d).bind fun x =>
        (roundExtra rem d).bind fun z => narrow (x.toNat + z.toNat)).bind next) =
      (Rounding.up.sumDiv p y d).bind next := by
  simp only [roundExtra_eq, Rounding.sumDiv, Option.bind_eq_bind, Option.bind_assoc]

theorem needUCode_eq (u : UInt8) (l h p : UInt64) (c : Int64)
    (large : 2 ≤ k.toInt) (next : Resume) :
    needUCode u l h p k.toUInt64 c next =
      (cutLow (boxU u l h) (-((c.toInt - p.toNat) / k.toInt))).next next := by
  simp only [needUCode, decide_eq_true_eq, Int64.lt_iff_toInt_lt, Int64.toInt_zero]
  split
  · rename_i neg
    have eq := mag_exact neg
    obtain ⟨z, ok, exactZ⟩ := sum_div .up p (0 - c.toUInt64) large
    rw [magnitude_exact neg, Option.bind_some, up_exact, ok, Option.bind_some,
      lowWord_eq, lowU_eq, exactZ, eq, Rounding.quotient,
      show -((p.toNat : Int) + -c.toInt) = c.toInt - p.toNat by omega]
  · rename_i nonneg
    have eq := cast_positive (Int.le_of_not_gt nonneg)
    have denom := scaled_word (k := k) (by omega)
    simp only [gt_iff_lt, UInt64.lt_iff_toNat_lt]
    split
    · rename_i largeInput
      have le := Nat.le_of_lt largeInput
      have diff : ((p - c.toUInt64).toNat : Int) = (p.toNat : Int) - c.toInt := by
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le), Int.natCast_sub le, eq]
      obtain ⟨z, ok, exactZ⟩ := ceilingWord_exact (n := p - c.toUInt64) (d := k.toUInt64)
        (by omega) (by omega)
      simp only [ceilingWord, Option.bind_eq_bind] at ok
      rw [← Option.bind_assoc] at ok
      rw [subtract_ok (UInt64.le_iff_toNat_le.mpr le), Option.bind_some, ok,
        Option.bind_some, lowWord_eq, lowU_eq, exactZ, diff, denom, Int.neg_sub]
    · have le := Int.ediv_nonneg (show 0 ≤ c.toInt - p.toNat by omega)
        (show 0 ≤ k.toInt by omega)
      rw [low_negative u l h (by omega)]
      rfl

theorem frontU_eq (s : Span) (k : Int64) (t : Span) (c : Int64) :
    frontU s k t c = some (forwardU s k t c) := by
  cases s <;> cases t <;> try rfl
  rename_i u l h v p q
  simp only [frontU, forwardU, decide_eq_true_eq]
  split
  · rfl
  · rename_i active
    rw [Int64.lt_iff_toInt_lt, show (2 : Int64).toInt = 2 by decide] at active
    have pos : 0 < k.toInt := by omega
    simp only [reachUCode_eq u l h q c (k := k) (by omega), floorUCode_eq v p q l c pos,
      Cut.next_both]

theorem backU_eq (s : Span) (k : Int64) (t : Span) (c : Int64) :
    backU s k t c = some (backwardU s k t c) := by
  cases s <;> cases t <;> try rfl
  rename_i u l h v p q
  simp only [backU, more_eq, Option.bind_some, Bool.or_eq_true, decide_eq_true_eq, backwardU]
  split
  · rfl
  · rename_i active
    have eq := Classical.byContradiction (mt Or.inl active)
    subst v
    have large := mt Or.inr active
    rw [Int64.lt_iff_toInt_lt, show (2 : Int64).toInt = 2 by decide] at large
    have pos : 0 < k.toInt := by omega
    simp only [capUCode_eq u p q h c pos, needUCode_eq u l h p c (k := k) (by omega)]
    exact Cut.finishRight_some _ _

theorem unsignedForward_link : Control.link signedLib (excerpt kernel 479 518) =
    some (unsignedForward :: signedLib) := by
  apply Control.link_eq
  erw [parsed_unsigned]
  exact congrArg some (funext fun _ => frontU_eq ..)

theorem unsignedReverse_link : Control.link (unsignedForward :: signedLib) (excerpt kernel 558 599) =
    some (unsignedReverse :: unsignedForward :: signedLib) := by
  apply Control.link_eq
  erw [parsed_unsigned_reverse]
  exact congrArg some (funext fun _ => backU_eq ..)

/-- All four variants before the scale dispatcher. -/
def variants := unsignedReverse :: unsignedForward :: signedLib

/-- The selected sources for all four variants and their dependencies. -/
def variantModule :=
  (signedModule.append (excerpt kernel 479 518)).append (excerpt kernel 558 599)

theorem variants_exact : variantModule.load = some variants :=
  Control.Module.load_append
    (Control.Module.load_append signed_exact unsignedForward_link) unsignedReverse_link

theorem variants_preserve : Preserves variants := by
  apply preserves_cons.mpr
  refine ⟨?_, preserves_cons.mpr ⟨?_, signed_preserves⟩⟩
  · rintro ⟨s, k, t, c, _⟩ ok
    exact valid_solution (backwardU_sound (s := s) (t := t) ok.1 ok.2.2.1 k c)
  · rintro ⟨s, k, t, c, _⟩ ok
    exact valid_solution (forwardU_sound (s := s) (t := t) ok.1 ok.2.2.1 k c)

end Blood.Prove.Numeric.Kernel.Scales
