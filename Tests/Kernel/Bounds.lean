import Blood.Prove.Numeric.Widths
import Tests.Kernel.Install

namespace Blood.Prove.Numeric.Kernel.Widths
open Blood.Surface.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

private def input : Context := [("bits", .byte)]

/-- The signed maximum using mathematical exponentiation. -/
def maximum : Procedure :=
  ⟨⟨"signed_max", input, .sint⟩, fun f => some (Int64.ofInt (upperI f.1))⟩

/-- The signed minimum. -/
def minimum : Procedure :=
  ⟨⟨"signed_min", input, .sint⟩, fun f => some (Int64.ofInt (lowerI f.1))⟩

/-- The unsigned maximum. -/
def unsigned : Procedure :=
  ⟨⟨"unsigned_max", input, .uint⟩, fun f => some (UInt64.ofNat (upperU f.1))⟩

-- Each of the 256 width codes is tested against the actual parsed
-- expression. The result rules out failure of any intermediate primitive.
private theorem on_widths {α : Type} {f : Option (UInt8 × Unit → α)} {g : UInt8 × Unit → α}
    (ok : f.isSome) (eq : ∀ i : Fin 256, f.get ok (UInt8.ofFin i, ()) = g (UInt8.ofFin i, ())) :
    f = some g := by
  refine function_eq ok ?_
  rintro ⟨bits, _⟩
  simpa only [UInt8.ofFin_toFin] using eq bits.toFin

theorem maximum_link : link [] (excerpt kernel 84 84) = some [maximum] := by
  apply link_eq
  rw [read, read_range 84 84 (by decide)]
  exact on_widths (by decide +kernel) (by decide +kernel)

theorem minimum_link : link [maximum] (excerpt kernel 85 85) = some [minimum, maximum] := by
  apply link_eq
  rw [read, read_range 85 85 (by decide)]
  exact on_widths (by decide +kernel) (by decide +kernel)

theorem unsigned_link : link [minimum, maximum] (excerpt kernel 86 86) =
    some [unsigned, minimum, maximum] := by
  apply link_eq
  rw [read, read_range 86 86 (by decide)]
  exact on_widths (by decide +kernel) (by decide +kernel)

end Blood.Prove.Numeric.Kernel.Widths
