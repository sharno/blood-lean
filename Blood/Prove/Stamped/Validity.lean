import Blood.Prove.Stamped.Join
import Blood.Prove.Stamped.Point
import Blood.Prove.Stamped.Scale
import Blood.Prove.Stamped.Reflect
import Blood.Prove.Stamped.Shift

namespace Blood.Prove.Stamped
open Numeric

/-- The integer invariant of a stamped span. Floating payloads remain
opaque. No assumptions about their numerical interpretation are used. -/
def Span.Valid (s : Span) : Prop := ∀ r, s.decode = some r → r.Good

/-- A successful result of a transfer, possibly rejecting its input.
A primitive failure cannot establish this predicate. -/
def Checked (result : Option (Option Span)) : Prop :=
  ∃ answer, result = some answer ∧ ∀ out, answer = some out → out.Valid

variable {s t u : Span} {r : Range} {off : Int64}

theorem valid_unsigned {w : UInt8} {lo hi : UInt64} :
    (Span.unsigned w lo hi).Valid ↔ lo.toNat ≤ hi.toNat ∧ hi.toNat ≤ upperU w := by
  simp [Span.Valid, Span.decode, Range.Good, Format.lo, Format.hi]

theorem valid_signed {w : UInt8} {lo hi : Int64} :
    (Span.signed w lo hi).Valid ↔
      lowerI w ≤ lo.toInt ∧ lo.toInt ≤ hi.toInt ∧ hi.toInt ≤ upperI w := by
  simp [Span.Valid, Span.decode, Range.Good, Format.lo, Format.hi]

theorem of_decoded (decoded : s.decode = some r) (good : r.Good) : s.Valid := by
  intro q eq
  rw [decoded] at eq
  cases eq
  exact good

theorem check_valid (r : Range) : Checked (some r.check) := by
  refine ⟨_, rfl, fun _ h => ?_⟩
  have result := check_exact.mp h
  exact of_decoded result.2 result.1

theorem rejected : Checked (some none) :=
  ⟨_, rfl, fun _ h => by contradiction⟩

theorem valid_shift (ok : s.Valid) (off : Int64) : (shiftSpan s off).Valid := by
  cases s with
  | unsigned =>
    rw [valid_unsigned] at ok
    rw [shiftSpan, valid_unsigned, shiftU_exact, shiftU_exact]
    omega
  | signed w lo hi =>
    rw [valid_signed] at ok
    have := widths w
    rw [shiftSpan, valid_signed, shiftI_exact, shiftI_exact]
    omega
  | float32 | float64 => exact ok

theorem valid_translate (ok : s.Valid) (off : Int64) : Checked (some (shiftExact s off)) := by
  refine ⟨_, rfl, ?_⟩
  unfold shiftExact
  split
  · rintro _ eq
    cases eq
    exact ok
  · split
    · intro _ eq
      contradiction
    · rintro _ eq
      cases eq
      exact valid_shift ok off

theorem valid_scale (ok : s.Valid) (factor : Int64) : Checked (scaleExact s factor) := by
  cases dec : s.decode with
  | some range =>
    rw [scale_eval dec (ok range dec)]
    split
    · exact rejected
    · exact check_valid _
  | none =>
    rw [scale_float dec]
    split
    · refine ⟨_, rfl, ?_⟩
      intro _ h
      cases h
      exact ok
    · exact rejected

theorem valid_reflect (ok : s.Valid) (c : Int64) : Checked (reflectSpan c s) := by
  cases dec : s.decode with
  | some range =>
    rw [reflect_eval dec (ok range dec)]
    split
    · exact check_valid _
    · exact rejected
  | none =>
    cases s <;> first | contradiction | exact rejected

theorem valid_join (left : s.Valid) (right : t.Valid) : Checked (some (joinSpan s t)) := by
  refine ⟨_, rfl, fun u eq q out => ?_⟩
  cases ha : s.decode with
  | none => cases s <;> cases t <;> contradiction
  | some a =>
    cases hb : t.decode with
    | none => cases s <;> cases t <;> contradiction
    | some b =>
      have lift := join_exact ha hb
      rw [eq, Option.bind_some, out] at lift
      split at lift
      · rename_i same
        cases lift
        exact hull_good same (left _ ha) (right _ hb)
      · contradiction

end Blood.Prove.Stamped
