import Tests.Kernel.All

namespace Blood.Prove.Numeric.Kernel.Widths

theorem signed_max (bits : UInt8) :
    (execute Tests.sources maximum.header (bits, ())).map Int64.toInt =
      some (upperI bits) := by
  erw [execute_eq (proc := maximum) exact_library rfl]
  exact congrArg some (upperI_exact bits)

theorem signed_min (bits : UInt8) :
    (execute Tests.sources minimum.header (bits, ())).map Int64.toInt =
      some (lowerI bits) := by
  erw [execute_eq (proc := minimum) exact_library rfl]
  exact congrArg some (lowerI_exact bits)

theorem unsigned_max (bits : UInt8) :
    (execute Tests.sources unsigned.header (bits, ())).map UInt64.toNat =
      some (upperU bits) := by
  erw [execute_eq (proc := unsigned) exact_library rfl]
  exact congrArg some (upperU_exact bits)

/-- Accepted scale factors are powers of two at least two. -/
theorem is_pow2_i64 (k : Int64) :
    execute Tests.sources power.header (k, ()) = some true ↔
      2 ≤ k.toInt ∧ k.toInt.toNat.isPowerOfTwo := by
  erw [execute_eq (proc := power) exact_library rfl, ← isPower_exact]
  exact ⟨Option.some.inj, congrArg some⟩

/-- Both directions of offset, including the smallest signed word. -/
theorem shift_u (v : UInt64) (off : Int64) (bits : UInt8) :
    (execute Tests.sources unsignedShift.header (v, off, bits, ())).map UInt64.toNat =
      some (min (upperU bits) ((v.toNat : Int) + off.toInt).toNat) := by
  erw [execute_eq (proc := unsignedShift) exact_library rfl]
  exact congrArg some (shiftU_exact v off bits)

/-- The two-stage saturation is equivalent to a single clamp on integers. -/
theorem shift_i (v off : Int64) (bits : UInt8) :
    (execute Tests.sources signedShift.header (v, off, bits, ())).map Int64.toInt =
      some (max (lowerI bits) (min (upperI bits) (v.toInt + off.toInt))) := by
  erw [execute_eq (proc := signedShift) exact_library rfl]
  exact congrArg some (shiftI_exact v off bits)

end Blood.Prove.Numeric.Kernel.Widths
