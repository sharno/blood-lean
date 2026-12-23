import Tests.Types.Replay
import Blood.Compiler.Types.Inline

namespace Blood.Compiler.Types.Tests
open Walk Blood.Compiler.Types.Fixtures

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

-- Match the alias policy in compiler/check/check_tests.blood. The second
-- copy has its own IDs. Inference variable 40 is compared across those copies.
private def doubled : Arena Unit :=
  let xs := comparison.left
  ⟨xs ++ xs.map (Ty.remap (· + xs.length)), fun _ => ()⟩

private def expected (i j : Nat) : Bool :=
  i != 40 && j != 40 && (i == j || (i == 25 && j == 26) || (i == 26 && j == 25))

private def cross (o : Order) : Bool :=
  (List.range 42).all fun i => (List.range 42).all fun j =>
    physical doubled o i (42 + j) == some (expected i j)

theorem checker_matrix : cross .stack = true := by decide +kernel
theorem emitter_matrix : cross .queue = true := by decide +kernel

/-- Cyclic tuples, one-argument nominals and slices of different periods
from the checker test suite. -/
def cycles : Arena Path :=
  ⟨[.int true 64, .bool, .tuple [2, 0], .tuple [3, 0], .tuple [4, 1],
    .named [0] false [5], .named [0] false [6], .slice 8, .slice 7, .slice 9, .slice 0], id⟩

theorem cyclic_comparisons :
    [(2, 3, true), (2, 4, false), (5, 6, true), (7, 8, true), (7, 9, true), (7, 10, false)].all
      (fun (x, y, answer) => [Order.stack, .queue].all fun o =>
        physical cycles o x y == some answer && physical cycles o y x == some answer) = true := by
  decide +kernel

/-- Bisimilar cycles can have different lengths. -/
theorem periods : cycles.Same 7 cycles 9 :=
  (physical_exact (a := cycles) (x := 7) (y := 9) ((closed_iff _).mp (by decide))
    (by decide) (by decide) (by decide) .stack).1.mp (by decide +kernel)

/-- The first children feed the cycle. Its second children still have to agree. -/
theorem cyclic_difference : ¬ cycles.Same 2 cycles 4 := by
  intro same
  have ne : cycles.observe 2 [1] ≠ cycles.observe 4 [1] := by decide
  exact ne (same [1])

-- A single cache entry must distinguish the changed leaf after a back edge.
private def ring (r : Ty) (links : Nat) : Arena Unit :=
  let base := 2 + 2 * links
  ⟨[.bool, r, .tuple [base, 0], .tuple [base + 1, 1]] ++
    (List.range (2 * links)).map (fun i => .view (2 + i)), fun _ => ()⟩

example : physical (ring .bool 17) .stack 36 37 = some true := by decide +kernel
example : physical (ring .text 17) .stack 36 37 = some false := by decide +kernel
example : physical (ring .bool 17) .queue 36 37 = some true := by decide +kernel
example : physical (ring .text 17) .queue 36 37 = some false := by decide +kernel

/-- Semantic result for every pair of valid roots in all 129 exported
graphs, under each choice of a common nominal resolver. -/
theorem exported {δ : Type} [DecidableEq δ] {b : Body} (member : b ∈ Signature.Tests.graphs)
    (resolve : Path → δ) {x y : Nat} (hx : x < b.types.length) (hy : y < b.types.length) :
    let a := (⟨b.types, resolve⟩ : Arena δ)
    physical a .stack x y = physical a .queue x y ∧
    (physical a .stack x y = some true ↔ a.Same x a y) := by
  have small : Signature.Tests.graphs.all (fun g => decide (g.types.length ≤ 2^32)) = true := by
    decide +kernel
  have bound : b.types.length ≤ 2^32 :=
    of_decide_eq_true (List.all_eq_true.mp small _ member)
  exact ⟨checker_emitter (a := ⟨b.types, resolve⟩) (table_closed member) bound hx hy,
    (physical_exact (a := ⟨b.types, resolve⟩) (table_closed member) bound hx hy .stack).1⟩

end Blood.Compiler.Types.Tests
