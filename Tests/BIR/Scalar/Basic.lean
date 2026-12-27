import Blood.Scalar.BIR.Validate
import Tests.BIR.Wire.Fixtures

namespace Blood.Scalar.BIR.Tests
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000
open Compiler Compiler.BIR

/-- Locate an actual named binary, including its internal export name. -/
def named (name : String) : Option Program := do
  let rows ← Wire.artifacts Wire.Tests.input
  let a ← rows.find? (·.name == name)
  let p ← read a.bytes
  guard (p.name = name)
  return p

private def fixed : Program :=
  ⟨"constant", .checked, [.unit, .int false 64], [], [⟨1⟩], ⟨1⟩,
   [⟨[⟨.pure 0 (.bits 42) [] .checked, .runtime⟩], .ret 0⟩]⟩

/-- The nullary smoke test ignores all initial memory. -/
theorem constant :
    ∃ p, named "constant" = some p ∧
      ∀ (m : Memory) (extra : Nat), p.eval m (1 + extra) = some (.value 42) := by
  refine ⟨fixed, by decide +kernel, ?_⟩
  intro m extra
  rw [Nat.add_comm]
  cases extra <;> rfl

/-- The checked addition used for the second probe. -/
def addition : Definition :=
  ⟨"sum", .binary, .checked, .binary .add (.var .left) (.var .right)⟩

/-- Exact value or overflow for all pairs of u64s. -/
theorem sum :
    ∃ p, named "sum" = some p ∧ ∀ (x y : U64) (extra : Nat),
      p.eval (pair x.val y.val) (1 + extra) =
        some (answer (Operator.eval .checked x y .add)) := by
  have ok : (named "sum").any (fun p => p.checkSource addition 1) = true := by decide +kernel
  rw [Option.any_eq_true] at ok
  obtain ⟨p, got, checked⟩ := ok
  exact ⟨p, got, fun x y extra =>
    Program.source_correct (d := addition) checked (x, y) 0 extra⟩

end Blood.Scalar.BIR.Tests
