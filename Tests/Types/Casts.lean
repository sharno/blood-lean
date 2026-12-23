import Tests.Types.Source
import Blood.Compiler.Types.Program.Cast
import Blood.Prove.Numeric.Widths

namespace Blood.Compiler.Types.Tests
open Surface.Tests
open Prove.Source.Typed (Function)
open Prove.Numeric (width upperU upperI lowerI)

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem cast_source :
    Surface.parse (excerpt rawchildren 4 13) = some Program.cast.erase := by
  decide +kernel

/-- Evaluate the cast guard before using a range fact across types. -/
def lossless (table : List Ty) (x y : Nat) : Option Bool :=
  Program.cast.checked (excerpt rawchildren 4 13)
    (Program.meaning Program.empty) (table, x, y, ())

theorem lossless_exact (table : List Ty) (x y : Nat) :
    lossless table x y = some (Program.widening table[x]? table[y]?) := by
  rw [lossless, Function.checked_eq (fn := Program.cast) cast_source]
  exact Program.cast_exact ..

variable {table : List Ty} {x y : Nat} {a b : Format}

/-- A widening accepted by the checked declaration is precisely an
inclusion of the two value sets. -/
theorem lossless_iff (src : table[x]? = some a.node) (dst : table[y]? = some b.node)
    (left : 0 < a.bits) (right : 0 < b.bits) :
    lossless table x y = some true ↔ ∀ v, a.holds v → b.holds v := by
  rw [lossless_exact, src, dst, Option.some.injEq]
  exact Format.widening_iff left right

/-- Either endpoint suffices as a witness to rejection. -/
theorem rejected_endpoint (src : table[x]? = some a.node) (dst : table[y]? = some b.node)
    (left : 0 < a.bits) (right : 0 < b.bits) (h : lossless table x y = some false) :
    ∃ v, (v = a.lower ∨ v = (a.limit : Int) - 1) ∧ a.holds v ∧ ¬b.holds v := by
  rw [lossless_exact, src, dst, Option.some.injEq] at h
  exact Format.loses_endpoint left right h

/-- The inclusive verifier endpoints and the half-open integer model
describe the same unsigned values, including the maximum. -/
theorem unsigned_bounds (w : UInt8) (v : Int) :
    (Format.mk false (width w)).holds v ↔ 0 ≤ v ∧ v ≤ (upperU w : Int) := by
  have h := Nat.pow_pos (n := width w) (show 0 < 2 by decide)
  simp [Format.holds, Format.lower, Format.limit, upperU, -Int.natCast_pow]
  omega

/-- The verifier treats width zero as a separate domain. -/
theorem signed_bounds (w : UInt8) (valid : 0 < width w) (v : Int) :
    (Format.mk true (width w)).holds v ↔ lowerI w ≤ v ∧ v ≤ upperI w := by
  simp [Format.holds, Format.lower, Format.limit, lowerI, upperI, Nat.ne_of_gt valid]
  omega

end Blood.Compiler.Types.Tests
