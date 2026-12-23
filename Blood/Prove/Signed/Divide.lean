import Blood.Prove.Signed.Basic

namespace Blood.Prove

/-- Blood adjusts the truncating quotient only for a negative remainder. -/
def floorDivPos (n d : Int64) : Option Int64 :=
  if d ≤ 0 then none else
    let q := n / d
    let r := n % d
    if r < 0 then checkedSub q 1 else some q

/-- Ceiling division adjusts only for a positive remainder. -/
def ceilDivPos (n d : Int64) : Option Int64 :=
  if d ≤ 0 then none else
    let q := n / d
    let r := n % d
    if r > 0 then checkedAdd q 1 else some q

/-- On a positive divisor, Euclidean division is floor division. -/
theorem floor_adjust (n : Int) {d : Int} (pos : 0 < d) :
    n / d = if n.tmod d < 0 then n.tdiv d - 1 else n.tdiv d := by
  have eq := Int.tmod_add_tdiv_mul n d
  have bound : (n.tmod d).natAbs < d.natAbs := by
    rw [Int.natAbs_tmod]
    exact Nat.mod_lt _ (by omega)
  rw [Int.ediv_eq_iff_of_pos pos]
  split
  · rw [Int.sub_mul, Int.one_mul]
    omega
  · omega

/-- The negation here is mathematical. Computing it in the source word
type would wrongly require excluding the most negative dividend. -/
theorem ceil_adjust (n : Int) {d : Int} (pos : 0 < d) :
    -(-n / d) = if n.tmod d > 0 then n.tdiv d + 1 else n.tdiv d := by
  rw [floor_adjust _ pos, Int.neg_tmod, Int.neg_tdiv]
  split <;> split <;> omega

theorem floorDivPos_eq (n d q : Int64) :
    floorDivPos n d = some q ↔ 0 < d.toInt ∧ q.toInt = n.toInt / d.toInt := by
  simp only [floorDivPos, Int64.le_iff_toInt_le, Int64.toInt_zero]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · have pos : 0 < d.toInt := by omega
    rw [floor_adjust _ pos]
    simp only [Int64.lt_iff_toInt_lt, Int64.toInt_mod, Int64.toInt_zero, pos, true_and]
    split
    · rw [checkedSub_eq, Int64.toInt_one, tdiv_eq _ _ (by omega) (by omega)]
    · rw [Option.some.injEq, ← Int64.toInt_inj, tdiv_eq _ _ (by omega) (by omega), eq_comm]

theorem ceilDivPos_eq (n d q : Int64) :
    ceilDivPos n d = some q ↔ 0 < d.toInt ∧ q.toInt = -(-n.toInt / d.toInt) := by
  simp only [ceilDivPos, Int64.le_iff_toInt_le, Int64.toInt_zero]
  split
  · simp only [reduceCtorEq, false_iff]
    omega
  · have pos : 0 < d.toInt := by omega
    rw [ceil_adjust _ pos]
    simp only [gt_iff_lt, Int64.lt_iff_toInt_lt, Int64.toInt_mod, Int64.toInt_zero, pos, true_and]
    split
    · rw [checkedAdd_eq, Int64.toInt_one, tdiv_eq _ _ (by omega) (by omega)]
    · rw [Option.some.injEq, ← Int64.toInt_inj, tdiv_eq _ _ (by omega) (by omega), eq_comm]

/-- For positive divisors neither final correction can fail. -/
theorem rounded_fit (n : Int64) {d : Int} (pos : 0 < d) :
    Fits (n.toInt / d) ∧ Fits (-(-n.toInt / d)) := by
  have bounds := fits_word n
  unfold Fits at *
  have lo : -2^63 + 1 ≤ -n.toInt / d :=
    Int.le_ediv_of_mul_le pos (by omega)
  have hi : -n.toInt / d < 2^63 + 1 :=
    Int.ediv_lt_of_lt_mul pos (by omega)
  exact ⟨⟨Int.le_ediv_of_mul_le pos (by omega), Int.ediv_lt_of_lt_mul pos (by omega)⟩,
    by omega⟩

theorem floorDivPos_defined (n d : Int64) :
    (floorDivPos n d).isSome = true ↔ 0 < d.toInt := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, eq⟩
    exact ((floorDivPos_eq n d q).mp eq).1
  · intro pos
    refine ⟨Int64.ofInt (n.toInt / d.toInt), (floorDivPos_eq ..).mpr ⟨pos, ?_⟩⟩
    exact Int64.toInt_ofInt.trans (fits_bmod (rounded_fit n pos).1)

theorem ceilDivPos_defined (n d : Int64) :
    (ceilDivPos n d).isSome = true ↔ 0 < d.toInt := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, eq⟩
    exact ((ceilDivPos_eq n d q).mp eq).1
  · intro pos
    refine ⟨Int64.ofInt (-(-n.toInt / d.toInt)), (ceilDivPos_eq ..).mpr ⟨pos, ?_⟩⟩
    exact Int64.toInt_ofInt.trans (fits_bmod (rounded_fit n pos).2)

end Blood.Prove
