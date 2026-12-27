import Tests.Kernel.ScaleDispatch

namespace Blood.Prove.Numeric.Kernel.Scales
open Blood.Surface.Tests Stamped Witness Clamps

set_option maxRecDepth 65536
set_option maxHeartbeats 5400000

/-- Every proved entry point, using the executable specification for
each procedure. The dispatcher is last in source dependency order. -/
def library := dispatcher :: variants

/-- All 46 numeric functions of kernel.blood plus the signed product and
both exact unsigned helpers from kernel/propagate.blood. -/
def module := variantModule.append (excerpt kernel 641 657)

theorem exact_library : module.load = some library :=
  Control.Module.load_append variants_exact dispatch_link

theorem preserves : Preserves library := by
  apply preserves_cons.mpr
  refine ⟨?_, variants_preserve⟩
  rintro ⟨s, a, t, b, c, _⟩ ok
  exact valid_solution (refineScaled_sound (s := s) (t := t) ok.1 ok.2.2.1 a b c)

/-- Every accepted entry completes with a well-formed result. In
particular no checked arithmetic primitive causes the program to stop. -/
theorem sound {h : Header} (known : h ∈ library.map Procedure.header)
    {args : Frame h.params} (ok : ValidFrame h.params args) :
    ∃ v, module.execute h args = some v ∧ h.result.Valid v :=
  Control.sound exact_library preserves known ok

variable {s t : Span}

/-- The exact source function returns a sound result for every scale,
including the deliberately inactive combinations. -/
theorem solves (left : s.Valid) (right : t.Valid) (a b c : Int64) :
    Solves s t (inequality a.toInt b.toInt c.toInt)
      (module.execute dispatcher.header (s, a, t, b, c, ())) := by
  erw [Control.execute_eq (p := dispatcher) exact_library rfl]
  exact refineScaled_sound left right a b c

/-- A concrete input where the intermediate multiplication uses one
extra bit but the unique feasible right endpoint is representable. -/
def middle := Span.unsigned 64 (2^63) (2^63)

/-- The entire unsigned 64-bit range. -/
def unsignedAll := Span.unsigned 64 0 0xffffffffffffffff

private def before := Span.unsigned 64 (2^63 - 1) (2^63 - 1)

theorem recovered_lower :
    module.execute dispatcher.header (middle, 2, unsignedAll, 1, 1, ()) =
        some (TightenResult.narrowed none (some (.unsigned 64 0xffffffffffffffff 0xffffffffffffffff))) ∧
    module.execute dispatcher.header (before, 2, unsignedAll, 1, -1, ()) =
        some (TightenResult.narrowed none (some (.unsigned 64 0xffffffffffffffff 0xffffffffffffffff))) ∧
    ∀ y : Int, 0 ≤ y → y < 2^64 →
      (inequality 2 1 1 (2^63) y ↔ y = 2^64 - 1) ∧
      (inequality 2 1 (-1) (2^63 - 1) y ↔ y = 2^64 - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · erw [Control.execute_eq (p := dispatcher) exact_library rfl]
    kernel_rfl
  · erw [Control.execute_eq (p := dispatcher) exact_library rfl]
    kernel_rfl
  · intro y low high
    unfold inequality
    omega

theorem recovered_upper :
    module.execute dispatcher.header (unsignedAll, 1, middle, 2, -2, ()) =
        some (TightenResult.narrowed (some (.unsigned 64 0 (0xffffffffffffffff - 1))) none) ∧
    module.execute dispatcher.header (unsignedAll, 1, before, 2, 0, ()) =
        some (TightenResult.narrowed (some (.unsigned 64 0 (0xffffffffffffffff - 1))) none) ∧
    ∀ x : Int, (inequality 1 2 (-2) x (2^63) ↔ x ≤ 2^64 - 2) ∧
      (inequality 1 2 0 x (2^63 - 1) ↔ x ≤ 2^64 - 2) := by
  refine ⟨?_, ?_, ?_⟩
  · erw [Control.execute_eq (p := dispatcher) exact_library rfl]
    kernel_rfl
  · erw [Control.execute_eq (p := dispatcher) exact_library rfl]
    kernel_rfl
  · intro x
    unfold inequality
    omega

end Blood.Prove.Numeric.Kernel.Scales
