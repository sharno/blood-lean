import Blood.Prove.Numeric.Execute
import Tests.Kernel.Edge

namespace Blood.Prove.Numeric.Kernel.Signed
open Witness

/-- Every input pair to the parsed source yields the mathematical sum
when representable and a normal source rejection otherwise. -/
theorem addition (a b : Int64) :
    execute declarations add.header (a, b, ()) = some (represent (a.toInt + b.toInt)) := by
  erw [execute_eq (proc := add) exact_library rfl, ← checkedAdd_exact]
  rfl

theorem subtraction (a b : Int64) :
    execute declarations sub.header (a, b, ()) = some (represent (a.toInt - b.toInt)) := by
  erw [execute_eq (proc := sub) exact_library rfl, ← checkedSub_exact]
  rfl

theorem multiplication (a b : Int64) :
    execute declarations mul.header (a, b, ()) = some (represent (a.toInt * b.toInt)) := by
  erw [execute_eq (proc := mul) exact_library rfl, ← checkedMul_exact]
  rfl

theorem saturated (a b : Int64) :
    (execute declarations sat.header (a, b, ())).map Int64.toInt =
    some (max (-(2^63)) (min (2^63 - 1) (a.toInt + b.toInt))) := by
  erw [execute_eq (proc := sat) exact_library rfl, ← satAddI_eq]
  rfl

theorem floor_result (n d q : Int64) :
    execute declarations floor.header (n, d, ()) = some (some q) ↔
      0 < d.toInt ∧ q.toInt = n.toInt / d.toInt := by
  erw [execute_eq (proc := floor) exact_library rfl, ← floorDivPos_eq]
  exact ⟨Option.some.inj, congrArg some⟩

theorem ceiling_result (n d q : Int64) :
    execute declarations ceil.header (n, d, ()) = some (some q) ↔
      0 < d.toInt ∧ q.toInt = -(-n.toInt / d.toInt) := by
  erw [execute_eq (proc := ceil) exact_library rfl, ← ceilDivPos_eq]
  exact ⟨Option.some.inj, congrArg some⟩

theorem weight (b a w : Int64) (k : Bound) :
    execute declarations edge.header (b, a, k, ()) = some (some w) ↔
      Fits (b.toInt - a.toInt) ∧
      w.toInt = b.toInt - a.toInt - (if k = .strict then 1 else 0) := by
  erw [execute_eq (proc := edge) exact_library rfl, ← edgeWeight_exact]
  exact ⟨Option.some.inj, congrArg some⟩

end Blood.Prove.Numeric.Kernel.Signed
