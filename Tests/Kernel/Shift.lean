import Tests.Kernel.Bounds
import Tests.Kernel.Signed
import Tests.Kernel.Unsigned

namespace Blood.Prove.Numeric.Kernel.Widths
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

/-- The guard on scale factors in the fact engine. -/
def power : Procedure :=
  ⟨⟨"is_pow2_i64", [("k", .sint)], .bool⟩, fun f => some (isPower f.1)⟩

private def checkPower (k : Int64) : Option Bool :=
  if decide (k < 2) then some false else
    let u := k.toUInt64
    ((subtract u 1).bind fun v => some (u &&& v)).bind fun masked =>
      some (decide (masked = 0))

theorem power_link : link [] (excerpt kernel 220 224) = some [power] := by
  refine install (fun f => checkPower f.1) ?_ ?_
  · rw [read, read_range 220 224 (by decide)]
    kernel_rfl
  · rintro ⟨k, _⟩
    simp only [power, checkPower, isPower, decide_eq_true_eq]
    split
    · rfl
    · rename_i ok
      have ge : (2 : Int64).toInt ≤ k.toInt := by
        rw [Int64.lt_iff_toInt_lt] at ok
        exact Int.le_of_not_gt ok
      change 2 ≤ k.toInt at ge
      have safe : (1 : UInt64) ≤ k.toUInt64 := by
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_one, positive_repr (by omega)]
        omega
      rw [subtract_ok safe]
      rfl

private def shift (name : String) (kind : Kind) : Header :=
  ⟨name, [("v", kind), ("off", .sint), ("bits", .byte)], kind⟩

/-- Width-bounded translation of an unsigned word. -/
def unsignedShift : Procedure :=
  ⟨shift "shift_u" .uint, fun f => some (shiftU f.1 f.2.1 f.2.2.1)⟩

/-- Width-bounded translation of a signed word. -/
def signedShift : Procedure :=
  ⟨shift "shift_i" .sint, fun f => some (shiftI f.1 f.2.1 f.2.2.1)⟩

private def uBody (v : UInt64) (off : Int64) (bits : UInt8) : Option UInt64 :=
  (if decide (off ≥ 0) then some (satAddU v off.toUInt64)
    else some (satSubU v (0 - off.toUInt64))).bind fun out =>
      let cap := UInt64.ofNat (upperU bits)
      if decide (out > cap) then some cap else some out

private def iBody (v off : Int64) (bits : UInt8) : Option Int64 :=
  let out := satAddI v off
  let hi := Int64.ofInt (upperI bits)
  let lo := Int64.ofInt (lowerI bits)
  if decide (out > hi) then some hi
  else if decide (out < lo) then some lo else some out

theorem unsignedShift_link : link [Unsigned.satSub, Unsigned.satAdd, unsigned]
    (excerpt kernel 234 238) = some [unsignedShift, Unsigned.satSub, Unsigned.satAdd, unsigned] := by
  refine install (fun f => uBody f.1 f.2.1 f.2.2.1) ?_ ?_
  · rw [read, read_range 234 238 (by decide)]
    kernel_rfl
  · rintro ⟨v, off, bits, _⟩
    simp only [unsignedShift, uBody, shiftU, decide_eq_true_eq]
    split <;> simp only [Option.bind_some] <;> split <;> rfl

theorem signedShift_link : link [Signed.sat, minimum, maximum] (excerpt kernel 240 243) =
    some [signedShift, Signed.sat, minimum, maximum] := by
  refine install (fun f => iBody f.1 f.2.1 f.2.2.1) ?_ ?_
  · rw [read, read_range 240 243 (by decide)]
    kernel_rfl
  · rintro ⟨v, off, bits, _⟩
    simp only [signedShift, iBody, shiftI, decide_eq_true_eq]
    split <;> first | rfl | split <;> rfl

end Blood.Prove.Numeric.Kernel.Widths
