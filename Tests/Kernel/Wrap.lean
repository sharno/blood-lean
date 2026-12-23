import Tests.Kernel.Disequality
import Blood.Prove.Stamped.Wrap

namespace Blood.Prove.Numeric.Kernel.Tagged
open Blood.Surface.Tests Stamped

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

/-- Each arm tests the payload widths after matching the constructors. -/
def query (w : UInt8) (signed : Bool)
    (u : UInt64 → UInt64 → UInt64 → UInt64 → Option Verdict)
    (i : Int64 → Int64 → Int64 → Int64 → Option Verdict) : Span → Span → Option Verdict
  | .unsigned a l h, .unsigned b p q =>
    if signed then some .unshown
    else guardedChoice (if decide (a = w) then some (decide (b = w)) else some false)
      (u l h p q) (some .unshown)
  | .signed a l h, .signed b p q =>
    if signed then guardedChoice (if decide (a = w) then some (decide (b = w)) else some false)
      (i l h p q) (some .unshown)
    else some .unshown
  | _, _ => some .unshown

private def sums (w : UInt8) (ll lh rl rh : UInt64) : Option Verdict :=
  let cap := UInt64.ofNat (upperU w)
  let safe := if decide (rh ≤ cap) then
      (subtract cap rh).bind fun d => some (decide (lh ≤ d))
    else some false
  safe.bind fun ok =>
    if ok then some .holds else
      let wraps := if decide (rl ≤ cap) then
          (subtract cap rl).bind fun d => some (decide (ll > d))
        else some false
      wraps.bind fun bad => if bad then some .breaks else some .unshown

private def both (w : UInt8) (lo hi : Option Int64) : Option Verdict :=
  let pair : Option (Int64 × Int64 × Unit) := do
    let left ← lo.map (fun a => (a, ()))
    let right ← hi.map (fun b => (b, ()))
    return (left.1, right)
  let first := pair.map fun p =>
    let low := decide (p.1 ≥ Int64.ofInt (lowerI w))
    let high := decide (p.2.1 ≤ Int64.ofInt (upperI w))
    (if low then some high else some false).bind fun fits =>
      if fits then some Verdict.holds else some .unshown
  ([first, some (some .unshown)].findSome? id).join

private def addBody (w : UInt8) (signed : Bool) :=
  query w signed (sums w) fun l h p q => both w (checkedAdd l p) (checkedAdd h q)

private def subBody (w : UInt8) (signed ordered : Bool) :=
  query w signed (fun _ h p _ =>
    if ordered then some .holds else if decide (p > h) then some .breaks else some .unshown)
    fun l h p q => both w (checkedSub l q) (checkedSub h p)

/-- Common arguments to the three overflow checks. -/
def wrapParams : Context :=
  [("bits", .byte), ("signed", .bool), ("la", .tagged), ("ra", .tagged)]

/-- The width-sensitive sum test. -/
def addition : Procedure :=
  ⟨⟨"check_add_nowrap", wrapParams, .verdict⟩,
    fun f => some (checkAdd f.1 f.2.1 f.2.2.1 f.2.2.2.1)⟩

/-- The difference test can additionally use a relational proof. -/
def subtraction : Procedure :=
  ⟨⟨"check_sub_nowrap", wrapParams ++ [("rhs_le_lhs", Kind.bool)], .verdict⟩,
    fun f => some (checkSub f.1 f.2.1 f.2.2.2.2.1 f.2.2.1 f.2.2.2.1)⟩

private def required := [Widths.unsigned, Widths.minimum, Widths.maximum, Signed.add, Signed.sub]

private theorem parsed_add : read required addition.header (excerpt kernel 675 699) =
    some (fun f => addBody f.1 f.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [read, read_range 675 699 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨w, sign, s, t, _⟩
  cases sign <;> cases s <;> cases t <;> kernel_rfl

private theorem parsed_sub : read required subtraction.header (excerpt kernel 701 724) =
    some (fun f => subBody f.1 f.2.1 f.2.2.2.2.1 f.2.2.1 f.2.2.2.1) := by
  rw [read, read_range 701 724 (by decide)]
  refine function_eq (by decide +kernel) ?_
  rintro ⟨w, sign, s, t, _, _⟩
  cases sign <;> cases s <;> cases t <;> kernel_rfl

theorem query_eq {w : UInt8} {signed : Bool}
    {u : UInt64 → UInt64 → UInt64 → UInt64 → Option Verdict}
    {i : Int64 → Int64 → Int64 → Int64 → Option Verdict}
    {unsigned : UInt64 → UInt64 → UInt64 → UInt64 → Verdict}
    {signedCase : Int64 → Int64 → Int64 → Int64 → Verdict}
    (s t : Span)
    (hu : ∀ l h p q, u l h p q = some (unsigned l h p q))
    (hi : ∀ l h p q, i l h p q = some (signedCase l h p q)) :
    query w signed u i s t = some (inspectPair w signed unsigned signedCase s t) := by
  cases s <;> cases t <;> cases signed <;> try rfl
  all_goals
    simp only [query, choice_eq, hu, hi, inspectPair]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
    split <;> rfl

private theorem sums_eq (w : UInt8) (ll lh rl rh : UInt64) :
    sums w ll lh rl rh = some (addU w ll lh rl rh) := by
  let cap := UInt64.ofNat (upperU w)
  have high : (if decide (rh ≤ cap) then
      (subtract cap rh).bind fun d => some (decide (lh ≤ d)) else some false) =
      some (decide (lh.toNat + rh.toNat ≤ upperU w)) := by
    by_cases ok : rh ≤ cap
    · rw [ite_eq_left (decide_eq_true ok), subtract_ok ok, Option.bind_some, Option.some.injEq, decide_eq_decide,
        UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ ok]
      have h := UInt64.le_iff_toNat_le.mp ok
      rw [show cap.toNat = upperU w from upperU_exact w] at h ⊢
      omega
    · have h := mt UInt64.le_iff_toNat_le.mpr ok
      rw [show cap.toNat = upperU w from upperU_exact w] at h
      simp [ok, show ¬lh.toNat + rh.toNat ≤ upperU w by omega]
  have low : (if decide (rl ≤ cap) then
      (subtract cap rl).bind fun d => some (decide (ll > d)) else some false) =
      some (decide (rl.toNat ≤ upperU w ∧ upperU w < ll.toNat + rl.toNat)) := by
    by_cases ok : rl ≤ cap
    · rw [ite_eq_left (decide_eq_true ok), subtract_ok ok, Option.bind_some, Option.some.injEq, decide_eq_decide,
        gt_iff_lt, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ ok]
      have h := UInt64.le_iff_toNat_le.mp ok
      rw [show cap.toNat = upperU w from upperU_exact w] at h ⊢
      omega
    · have h := mt UInt64.le_iff_toNat_le.mpr ok
      rw [show cap.toNat = upperU w from upperU_exact w] at h
      simp [h, ok]
  dsimp [cap] at high low
  simp only [sums, high, low, Option.bind_some]
  simp only [decide_eq_true_eq, addU]
  split <;> first | rfl | split <;> rfl

private theorem both_eq (w : UInt8) (x y : Int) :
    both w (represent x) (represent y) = some (inside w x y) := by
  cases a : represent x with
  | none => simp only [inside, represent_none.mp a, false_and, ↓reduceIte]; rfl
  | some l =>
    cases b : represent y with
    | none => simp only [inside, represent_none.mp b, false_and, and_false, ↓reduceIte]; rfl
    | some h =>
      have lo := represent_some.mp a
      have hi := represent_some.mp b
      subst x y
      simp only [both, Option.map_some, Option.bind_eq_bind, Option.bind_some, pure, and_then]
      simp only [inside, fits_word, true_and, ge_iff_le, Int64.le_iff_toInt_le, lowerI_exact, upperI_exact,
        Bool.and_eq_true, decide_eq_true_eq]
      split <;> rfl

theorem addition_link : link required (excerpt kernel 675 699) =
    some (addition :: required) := by
  apply link_eq
  erw [parsed_add]
  apply congrArg some
  funext ⟨w, sign, s, t, _⟩
  apply query_eq s t (sums_eq w)
  intro l h p q
  rw [checkedAdd_exact, checkedAdd_exact, both_eq]

theorem subtraction_link : link required (excerpt kernel 701 724) =
    some (subtraction :: required) := by
  apply link_eq
  erw [parsed_sub]
  apply congrArg some
  funext ⟨w, sign, s, t, ordered, _⟩
  apply query_eq s t
  · intro l h p q
    simp only [decide_eq_true_eq, gt_iff_lt]
    split <;> first | rfl | split <;> rfl
  · intro l h p q
    rw [checkedSub_exact, checkedSub_exact, both_eq]

end Blood.Prove.Numeric.Kernel.Tagged
