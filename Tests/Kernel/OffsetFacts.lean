import Tests.Kernel.Offset

namespace Blood.Prove.Numeric.Kernel.Clamps
open Blood.Surface.Tests Stamped Witness

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- The 35 previous definitions followed by the offset solver. -/
def library := offsets :: Products.library

/-- The complete closed sources for the 36 procedures. -/
def module := Products.module.append (excerpt kernel 395 475)

theorem exact_library : module.load = some library :=
  Control.Module.load_append Products.complete offsets_link

/-- A strictly smaller interval is also a valid value of the corresponding type. -/
theorem valid_solution {s t : Span} {law : Int → Int → Prop} {answer : Answer}
    (ok : Solves s t law answer) :
    ∃ v, answer = some v ∧ Kind.tightening.Valid v := by
  obtain ⟨v, rfl, h⟩ := ok
  refine ⟨v, rfl, ?_⟩
  cases v with
  | same | conflict => trivial
  | narrowed => exact ⟨h.refines.1.valid, h.refines.2.1.valid⟩

theorem preserves : Preserves library := by
  apply preserves_cons.mpr
  refine ⟨?_, Products.preserves⟩
  rintro ⟨s, a, t, b, bound, _⟩ ok
  exact valid_solution (refineOffsets_sound (s := s) (t := t) ok.1 ok.2.2.1 a b bound)

theorem sound {h : Header} (known : h ∈ library.map Procedure.header)
    {args : Frame h.params} (ok : ValidFrame h.params args) :
    ∃ v, module.execute h args = some v ∧ h.result.Valid v :=
  Control.sound exact_library preserves known ok

variable {s t : Span} {l r : Range}

/-- The parsed routine always returns a sound refinement on valid spans. -/
theorem solves (left : s.Valid) (right : t.Valid) (a b : Int64) (bound : Bound) :
    Solves s t (Stamped.comparison a b bound)
      (module.execute offsets.header (s, a, t, b, bound, ())) := by
  erw [Control.execute_eq (p := offsets) exact_library rfl]
  exact refineOffsets_sound left right a b bound

/-- An exact condition, including the case when neither difference fits. -/
theorem conflict (da : s.decode = some l) (db : t.decode = some r)
    (gl : l.Good) (gr : r.Good) (family : l.fmt.sign = r.fmt.sign)
    (a b : Int64) (bound : Bound) :
    module.execute offsets.header (s, a, t, b, bound, ()) = some TightenResult.conflict ↔
      ((edgeWeight b a bound).isSome ∨ (reverseWeight a b bound).isSome) ∧
        ¬∃ x y, l.Holds x ∧ r.Holds y ∧ Stamped.comparison a b bound x y := by
  erw [Control.execute_eq (p := offsets) exact_library rfl]
  change some (refineOffsets s a t b bound) = _ ↔ _
  rw [Option.some.injEq]
  by_cases ok : (edgeWeight b a bound).isSome ∨ (reverseWeight a b bound).isSome
  · rw [conflict_iff da db gl gr family ok, and_iff_right ok]
  · have up := Option.not_isSome_iff_eq_none.mp (mt Or.inl ok)
    have down := Option.not_isSome_iff_eq_none.mp (mt Or.inr ok)
    rw [refineOffsets_eq (of_decoded da gl) (of_decoded db gr)]
    simp [tightenSpans, da, db, family, tightenPair, up, down, upperOffset, lowerOffset,
      Cut.both, changes]

private def zero := Span.signed 64 0 0

/-- Tightening the comparison loses a contradiction when both offsets
overflow during normalization. Both sides of the comparison themselves
are representable. -/
theorem lost_conflict :
    module.execute offsets.header (zero, Int64.maxValue, zero, -1, .inclusive, ()) =
      some TightenResult.conflict ∧
    module.execute offsets.header (zero, Int64.maxValue, zero, -1, .strict, ()) =
      some TightenResult.same ∧
    ¬ Stamped.comparison Int64.maxValue (-1) .strict 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Control.execute_eq (p := offsets) exact_library rfl _).trans (by
      change some (refineOffsets zero Int64.maxValue zero (-1) .inclusive) = _
      decide)
  · exact (Control.execute_eq (p := offsets) exact_library rfl _).trans (by
      change some (refineOffsets zero Int64.maxValue zero (-1) .strict) = _
      decide)
  · unfold Stamped.comparison
    decide

end Blood.Prove.Numeric.Kernel.Clamps
