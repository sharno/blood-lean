import Blood.Compiler.Types.Format

/-! Integer casts interpret the low bits of a mathematical value in the
destination's two's-complement interval. The same treatment covers truncation,
zero extension, sign extension and changes of signedness. -/
namespace Blood.Compiler.Types.Format

/-- Number of distinct values in the representation. -/
def span (f : Format) : Int := f.limit - f.lower

/-- The represented value congruent to the input modulo the word size. -/
def cast (f : Format) (v : Int) : Int := (v - f.lower) % f.span + f.lower

variable {a b : Format} {v w : Int}

theorem span_pos (f : Format) : 0 < f.span := by
  have := f.inhabited
  unfold span
  omega

theorem span_eq {f : Format} (valid : 0 < f.bits) : f.span = 2 ^ f.bits := by
  obtain ⟨s, n⟩ := f
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 valid)
  | succ n =>
    cases s <;> simp [span, lower, limit, Int.pow_succ]
    omega

theorem cast_holds (f : Format) (x : Int) : f.holds (f.cast x) := by
  have pos := f.span_pos
  have lo := Int.emod_nonneg (x - f.lower) (Int.ne_of_gt pos)
  have hi := Int.emod_lt_of_pos (x - f.lower) pos
  unfold holds cast
  unfold span at *
  omega

theorem cast_eq : a.cast v = v ↔ a.holds v := by
  constructor
  · intro h
    exact h ▸ a.cast_holds v
  · intro h
    unfold holds at h
    rw [cast, Int.emod_eq_of_lt (by omega) (by unfold span; omega)]
    omega

/-- A cast preserves the exact low bits even if the integer changes sign. -/
theorem cast_bits (f : Format) (x : Int) : f.cast x % f.span = x % f.span := by
  rw [cast, Int.emod_add_emod, Int.sub_add_cancel]

/-- Equality after a cast is exactly equality of the residues, so the
mathematical semantics identifies precisely the truncation collisions. -/
theorem cast_eq_cast : a.cast v = a.cast w ↔ v % a.span = w % a.span := by
  constructor
  · intro eq
    rw [← a.cast_bits v, ← a.cast_bits w, eq]
  · intro eq
    have same : (v - a.lower) % a.span = (w - a.lower) % a.span := by
      rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, show v - a.lower - (w - a.lower) =
        v - w by omega]
      exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq
    exact congrArg (· + a.lower) same

/-- The integer width test is complete for value preservation. -/
theorem preserves_iff (left : 0 < a.bits) (right : 0 < b.bits) :
    a.widening b = true ↔ ∀ x, a.holds x → b.cast x = x := by
  simp only [widening_iff left right, fits, cast_eq]

/-- Applying one cast after another discards the inner cast whenever its
modulus is a multiple of the outer modulus. -/
theorem cast_cast (divides : a.span ∣ b.span) (x : Int) :
    a.cast (b.cast x) = a.cast x := by
  rw [cast_eq_cast, ← Int.emod_emod_of_dvd (b.cast x) divides, cast_bits,
    Int.emod_emod_of_dvd x divides]

/-- Signedness changes at constant width round-trip even when either
individual cast can change the mathematical value. -/
theorem round_trip (left : 0 < a.bits) (same : b.bits = a.bits) (inside : a.holds v) :
    a.cast (b.cast v) = v := by
  have sizes : b.span = a.span := by
    rw [span_eq (by omega : 0 < b.bits), span_eq left, same]
  rw [cast_cast (by simp [sizes]), cast_eq.mpr inside]

end Blood.Compiler.Types.Format
