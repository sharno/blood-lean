import Blood.Prove.Stamped.ForwardSigned

namespace Blood.Prove.Stamped
open Numeric

/-- A ceiling of a positive numerator over a nonzero scale. The source
performs subtraction before division and the checked increment last. -/
def ceilingWord (n d : UInt64) : Option UInt64 := do
  let k ← subtract n 1
  let q ← divide k d
  narrow (q.toNat + 1)

theorem ceilingWord_exact {n d : UInt64} (pos : 0 < n.toNat) (denom : 0 < d.toNat) :
    ∃ z, ceilingWord n d = some z ∧ (z.toNat : Int) = -(-(n.toNat : Int) / d.toNat) := by
  have le : (1 : UInt64) ≤ n := UInt64.le_iff_toNat_le.mpr pos
  let q := (n-1)/d
  have eq : q.toNat = (n.toNat - 1) / d.toNat := by
    rw [UInt64.toNat_div, UInt64.toNat_sub_of_le _ _ le, UInt64.toNat_one]
  have bound : q.toNat + 1 ≤ Interval.ceiling := by
    have := Nat.div_le_self (n.toNat - 1) d.toNat
    have := word_bound n
    omega
  have nz : d ≠ 0 := by rw [ne_eq, ← UInt64.toNat_inj, UInt64.toNat_zero]; omega
  refine ⟨UInt64.ofNat (q.toNat + 1), ?_, ?_⟩
  · simp only [ceilingWord, subtract_ok le, divide, nz, ↓reduceIte, Option.bind_eq_bind,
      Option.bind_some]
    exact narrow_ok bound
  · rw [word_exact bound, eq, Int.natCast_add, Int.natCast_one, Int.natCast_ediv,
      Int.natCast_sub pos, Int.natCast_one]
    exact ceil_positive (by omega)

/-- A present ceiling cuts the lower end of the interval. -/
def whenPositive (w : UInt8) (l h : Int64) : Option Int64 → Cut
  | some z => lowI w l h z
  | none => .accept none

/-- The last narrowing is done only after comparing the unsigned
quotient with the high endpoint, as it might exceed the signed range. -/
def needWide (w : UInt8) (l h p k c : Int64) : Option Cut := do
  let mag := Witness.unsignedAbs c
  let sum ← narrow (p.toUInt64.toNat + mag.toNat)
  let z ← ceilingWord sum k.toUInt64
  if z > h.toUInt64 then return .conflict
  return lowI w l h z.toInt64

/-- A signed lower bound, with an alternative for the large positive
difference not representable as i64. -/
def needI (w : UInt8) (l h p k c : Int64) : Option Cut :=
  match checkedSub p c with
  | some d =>
    if 0 < d then some (whenPositive w l h (ceilDivPos d k)) else some (.accept none)
  | none =>
    if 0 ≤ p ∧ c < 0 then needWide w l h p k c else some (.accept none)

/-- A full product lets a negative offset bring a large intermediate
back into the interval. -/
def topI (w : UInt8) (p q h k c : Int64) : Cut :=
  applyTop (fun word => highI w p q word.toInt64)
    (scaledTop h.toUInt64 k.toUInt64 c (signedCap w))

/-- The reverse scaled constraint is applied only within a common
signed width on nonnegative intervals. -/
def backwardI (s : Span) (k : Int64) (t : Span) (c : Int64) : Option TightenResult :=
  match s, t with
  | .signed w l h, .signed v p q =>
    if w ≠ v ∨ k < 2 ∨ l < 0 ∨ p < 0 then some .same
    else (topI v p q h k c).finishRight (needI w l h p k c)
  | _, _ => some .same

variable {w : UInt8} {l h p q k c : Int64}

theorem needWide_exact (left : 0 ≤ h.toInt) (positive : 0 ≤ p.toInt) (neg : c.toInt < 0)
    (large : 2 ≤ k.toInt) :
    needWide w l h p k c = some (cutLow (boxI w l h) (-((c.toInt - p.toInt) / k.toInt))) := by
  have pa : (p.toUInt64.toNat : Int) = p.toInt := by
    rw [positive_repr positive, Int.toNat_of_nonneg positive]
  have mag := unsignedAbs_neg neg
  have fp := fits_word p
  have fc := fits_word c
  have fh := fits_word h
  unfold Fits at *
  obtain ⟨sum, add, eq⟩ := wide_sum pa mag (by omega)
  have den := scaled_word (k := k) (by omega)
  obtain ⟨z, div, exactZ⟩ := ceilingWord_exact (n := sum) (d := k.toUInt64) (by omega) (by omega)
  rw [eq, show -(p.toInt + -c.toInt) = c.toInt - p.toInt by omega, den] at exactZ
  simp only [needWide, add, div, Option.bind_eq_bind, Option.bind_some,
    gt_iff_lt, UInt64.lt_iff_toNat_lt, positive_repr left, ← exactZ]
  split
  · have lt : (boxI w l h).hi < (z.toNat : Int) := by dsimp [boxI]; omega
    rw [cutLow, ite_eq_left lt]
    rfl
  · rw [lowI_eq, to_signed (by omega)]
    rfl

theorem needI_exact (good : (boxI w l h).Good) (left : 0 ≤ l.toInt)
    (positive : 0 ≤ p.toInt) (large : 2 ≤ k.toInt) :
    needI w l h p k c = some (cutLow (boxI w l h) (-((c.toInt - p.toInt) / k.toInt))) := by
  have pos : 0 < k.toInt := by omega
  unfold needI
  cases eq : checkedSub p c with
  | some d =>
    have diff := (checkedSub_eq ..).mp eq
    dsimp only
    split
    · obtain ⟨z, result⟩ := Option.isSome_iff_exists.mp ((ceilDivPos_defined d k).mpr pos)
      have exactZ := ((ceilDivPos_eq ..).mp result).2
      rw [result, whenPositive, lowI_eq, exactZ, show -d.toInt = c.toInt - p.toInt by omega]
    · rename_i small
      rw [Int64.lt_iff_toInt_lt, Int64.toInt_zero] at small
      have nonneg := Int.ediv_nonneg (show 0 ≤ c.toInt - p.toInt by omega) (Int.le_of_lt pos)
      simp only [cutLow, boxI, Range.Good] at *
      grind
  | none =>
    rw [checkedSub_exact, represent_none] at eq
    have hp := fits_word p
    have hc := fits_word c
    have ordered : l.toInt ≤ h.toInt := good.2.1
    unfold Fits at *
    have neg : c.toInt < 0 := by omega
    simp only [Int64.le_iff_toInt_le, Int64.lt_iff_toInt_lt, Int64.toInt_zero, positive, neg,
      and_self, ↓reduceIte]
    exact needWide_exact (by omega) positive neg large

theorem topI_eq (good : (boxI w p q).Good) (lo : 0 ≤ p.toInt)
    (left : 0 ≤ h.toInt) (pos : 0 < k.toInt) (c : Int64) :
    topI w p q h k c = cutHigh (boxI w p q) (k.toInt * h.toInt + c.toInt) := by
  have hi : (boxI w p q).hi ≤ ((signedCap w).toNat : Int) := by
    rw [signedCap_eq]
    exact good.2.2
  have write (z : UInt64) (le : z ≤ signedCap w) :
      highI w p q z.toInt64 = cutHigh (boxI w p q) z.toNat := by
    rw [highI_eq, cap_signed le]
  rw [topI, applyTop_exact lo good.2.1 hi write, unsigned_nonneg left,
    scaled_word pos, Int.mul_comm]

theorem backwardI_sound {s t : Span} (left : s.Valid) (right : t.Valid) (k c : Int64) :
    Solves s t (backward k.toInt c.toInt) (backwardI s k t c) := by
  cases s <;> cases t <;> try exact Solves.unchanged ..
  rename_i u a b v p q
  have gl : (boxI u a b).Good := left _ rfl
  have gr : (boxI v p q).Good := right _ rfl
  rw [backwardI]
  split
  · exact Solves.unchanged ..
  · rename_i ok
    simp only [Int64.lt_iff_toInt_lt, Int64.toInt_zero, show (2 : Int64).toInt = 2 by decide] at ok
    have large : 2 ≤ k.toInt := by omega
    have leftPos : 0 ≤ a.toInt := by omega
    have positive : 0 ≤ p.toInt := by omega
    have ordered : a.toInt ≤ b.toInt := gl.2.1
    rw [needI_exact gl leftPos positive large, Cut.finishRight_some,
      topI_eq gr positive (by omega) (by omega)]
    refine solve (a := boxI u a b) (b := boxI v p q) rfl rfl
      (low_refines rfl gl _) (high_refines rfl gr _) ?_
    intro x y hx hy valid
    obtain ⟨lower, upper⟩ := backward_bounds (by omega) hx hy valid
    exact ⟨low_keeps gl hx lower, high_keeps gr hy upper⟩

end Blood.Prove.Stamped
