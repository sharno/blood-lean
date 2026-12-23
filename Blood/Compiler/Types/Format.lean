import Blood.Compiler.Types.Node

namespace Blood.Compiler.Types

/-- The sign and bit count of a primitive integer. -/
structure Format where
  /-- True for signed, false for unsigned integers. -/
  signed : Bool
  /-- Width including the sign bit, when present. -/
  bits : Nat
deriving DecidableEq

namespace Format

/-- The precise constructor accepted in the cast test. -/
def node (f : Format) : Ty := .int f.signed f.bits

/-- Magnitude of the first unrepresentable positive value. -/
def limit (f : Format) : Nat := 2 ^ (if f.signed then f.bits - 1 else f.bits)

/-- Include the extra negative value of a two's-complement word. -/
def lower (f : Format) : Int := if f.signed then -(f.limit : Int) else 0

/-- Use the exclusive upper endpoint for both signedness conventions. -/
def holds (f : Format) (v : Int) : Prop := f.lower ≤ v ∧ v < f.limit

/-- Lossless conversion preserves all values, even the endpoints. -/
def fits (a b : Format) : Prop := ∀ v, a.holds v → b.holds v

theorem inhabited (f : Format) : f.lower < (f.limit : Int) := by
  have h : 0 < f.limit := Nat.pow_pos (by decide)
  unfold lower
  split <;> omega

theorem fits_iff (a b : Format) :
    a.fits b ↔ b.lower ≤ a.lower ∧ a.limit ≤ b.limit := by
  have lo := a.inhabited
  constructor
  · intro h
    have x := (h a.lower ⟨Int.le_refl _, lo⟩).1
    have y := (h (a.limit - 1) ⟨by omega, by omega⟩).2
    omega
  · intro h v p
    unfold holds at *
    omega

/-- The executable comparison of integer formats. -/
def widening (a b : Format) : Bool :=
  match a.signed, b.signed with
  | false, false | true, true => decide (a.bits ≤ b.bits)
  | false, true => decide (a.bits < b.bits)
  | true, false => false

/-- For all nonzero widths, the three comparisons decide inclusion. -/
theorem widening_iff {a b : Format} (l : 0 < a.bits) (r : 0 < b.bits) :
    a.widening b = true ↔ a.fits b := by
  rw [fits_iff]
  have pos : 0 < a.limit := Nat.pow_pos (by decide)
  rcases a with ⟨sa, m⟩
  rcases b with ⟨sb, n⟩
  cases sa <;> cases sb <;>
    simp [widening, lower, limit, -Int.natCast_pow, Nat.pow_le_pow_iff_right (show 1 < 2 by decide)] at *
  all_goals omega

/-- Every integer conversion rejected by the predicate loses at
least one representable endpoint. -/
theorem loses_endpoint {a b : Format} (l : 0 < a.bits) (r : 0 < b.bits)
    (no : a.widening b = false) :
    ∃ v, (v = a.lower ∨ v = (a.limit : Int) - 1) ∧ a.holds v ∧ ¬b.holds v := by
  have h := (not_congr (widening_iff l r)).mp (by simp [no])
  rw [fits_iff] at h
  have bound := a.inhabited
  by_cases minimum : b.lower ≤ a.lower
  · exact ⟨(a.limit : Int) - 1, .inr rfl, ⟨by omega, by omega⟩, fun y => by have := y.2; omega⟩
  · exact ⟨a.lower, .inl rfl, ⟨Int.le_refl _, bound⟩, fun y => minimum y.1⟩

end Format
end Blood.Compiler.Types
