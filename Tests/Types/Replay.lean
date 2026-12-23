import Tests.Types.Fixtures
import Tests.Signature

namespace Blood.Compiler.Types.Tests
open Blood.Compiler.Types.Fixtures Signature.Tests

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

/-- Check every real graph's complete table, including literal bodies. -/
theorem corpus :
    (graphs.map (·.types.length)).sum = 503 ∧
    (graphs.map fun b => (b.types.flatMap Ty.children).length).sum = 126 ∧
    graphs.all (fun b => closed b.types) = true := by decide +kernel

theorem table_closed {b : Body} (mem : b ∈ graphs) : Closed b.types :=
  (closed_iff _).mp (List.all_eq_true.mp corpus.2.2 b mem)

theorem table_small {b : Body} (member : b ∈ graphs) : b.types.length ≤ 2^32 := by
  have small : graphs.all (fun g => decide (g.types.length ≤ 2^32)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp small _ member)

/-- 43 × 46 × 3 includes one invalid row and column. -/
theorem replay : matrices.length = 1 ∧ comparison.left.length = 42 ∧
    comparison.right.length = 45 ∧ comparison.matchesCompiler = true := by decide +kernel

example : step [.infer 0] 0 [.infer 0] 0 .exact = .differ := by decide
example : step [.view 1] 0 [.text] 0 .collapse = .kid 1 0 .collapse := by decide
example : step [.array 2 1] 0 [.array 2 7] 0 .collapse = .kid 1 7 .exact := by decide
example : Ty.withChildren (.fn [(.view, 2)] 2) [0, 1] = some (.fn [(.view, 0)] 1) := by decide
example : Ty.withChildren (.closure [] 4 true) [] = none := by decide
example : closed [.view 0] = true := by decide
example : closed [.view 1] = false := by decide
example : closed [.infer 0] = false := by decide

end Blood.Compiler.Types.Tests
