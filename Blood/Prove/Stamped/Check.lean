import Blood.Prove.Stamped.Domain

namespace Blood.Prove.Stamped
open Numeric

instance (r : Range) : Decidable r.Good := by unfold Range.Good; infer_instance

/-- Admit an integer hull only when both endpoints fit its width. -/
def Range.check (r : Range) : Option Span := if r.Good then some r.encode else none

theorem check_exact {r : Range} {s : Span} :
    r.check = some s ↔ r.Good ∧ s.decode = some r := by
  unfold Range.check
  split
  · rename_i good
    simp only [Option.some.injEq, good, true_and]
    exact ⟨fun h => h ▸ decode_encode good, fun h => encode_of_decode h⟩
  · rename_i bad
    simp [bad]

/-- Recheck the width after two independent checked i64 operations.
Either operation may have rejected a mathematically unrepresentable value. -/
def signedPair (w : UInt8) : Option Int64 → Option Int64 → Option Span
  | some l, some h =>
    if lowerI w ≤ l.toInt ∧ h.toInt ≤ upperI w then some (.signed w l h) else none
  | none, _ | some _, none => none

theorem signedPair_exact {x y : Int} (w : UInt8) (order : x ≤ y) :
    signedPair w (represent x) (represent y) =
      (Range.mk ⟨.signed, w⟩ x y).check := by
  have bounds := widths w
  by_cases fit : lowerI w ≤ x ∧ y ≤ upperI w
  · have lo : Fits x := by unfold Fits; omega
    have hi : Fits y := by unfold Fits; omega
    simp only [represent, lo, hi, ↓reduceIte, signedPair, Int64.toInt_ofInt_of_le lo.1 lo.2,
      Int64.toInt_ofInt_of_le hi.1 hi.2, fit, Range.check, Range.Good, Range.encode,
      Format.lo, Format.hi, order, true_and]
  · have reject : ¬(Range.mk ⟨.signed, w⟩ x y).Good := by
      simp only [Range.Good, Format.lo, Format.hi, order, true_and, fit, not_false_eq_true]
    rw [Range.check, ite_eq_right reject]
    cases hx : represent x with
    | none => rfl
    | some l =>
      cases hy : represent y with
      | none => rfl
      | some h =>
        rw [signedPair, represent_some.mp hx, represent_some.mp hy, ite_eq_right fit]

/-- When an operation has already established the upper limit, the two
checked unsigned intermediates are safe too. -/
theorem unsigned_pair {w : UInt8} {x y : Nat} (order : x ≤ y) (limit : y ≤ upperU w) :
    (do
      let lo ← narrow x
      let hi ← narrow y
      pure (some (Span.unsigned w lo hi))) = some (Range.mk ⟨.unsigned, w⟩ x y).check := by
  have hi := Nat.le_trans limit (widths w).1
  have good : (Range.mk ⟨.unsigned, w⟩ x y).Good := by
    simp only [Range.Good, Format.lo, Format.hi]
    omega
  simp [Range.check, good, Range.encode, narrow_ok hi, narrow_ok (Nat.le_trans order hi)]

end Blood.Prove.Stamped
