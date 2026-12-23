import Tests.SurfaceGraph
import Blood.Prove.Blocks.Unique
import Blood.Prove.Blocks.Checked

namespace Blood.Prove.Blocks.Tests
open Blood.Surface.Tests Blood.Surface

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- Match the owner, trait, method signatures and full method bodies. -/
theorem methods :
    parseImpl (excerpt kernel 39 42) = some Order.implementation := by decide +kernel

/-- Match the whole public function including its explicit vector annotation. -/
theorem sort_source :
    parse (excerpt kernel 45 53) = some (Order.program.declaration "sort_rpo") := by
  decide +kernel

theorem ranked_block : excerpt kernel 36 37 =
    "@derive(Copy)\npub struct RankedBlock { rank: u32, block: u64 }\n" := by decide +kernel

/-- The exact ordering implementation and the checked function parse
and satisfy the contract for every input covered by the rank table. -/
theorem sorted (ops : Ops) (std : Order.LibrarySort ops.sort)
    {xs : List Nat} {rank : List UInt32} (ok : Order.Covered rank xs) :
    parseImpl (excerpt kernel 39 42) = some Order.implementation ∧
    ∃ ys, Order.program.checked "sort_rpo" (excerpt kernel 45 53) ops 0 (xs, rank, ()) =
      some (ys, xs, rank, ()) ∧ Order.Stable (Order.InOrder rank) xs ys ∧
      ∀ r, ys.filter (fun i => rank[i]? == some r) = xs.filter (fun i => rank[i]? == some r) := by
  rw [Body.checked_eq sort_source]
  exact ⟨methods, Order.sort_rpo ops std ok⟩

private def sample := [2, 4, 1, 0, 2, 3, 1, 4]
private def ordered := [1, 3, 1, 2, 0, 2, 4, 4]
private def table : List UInt32 := [7, 2, 7, 2, 0xffffffff]

example (ops : Ops) (std : Order.LibrarySort ops.sort) :
    Order.arrange ops sample table = some ordered := by
  apply Order.result_eq ops std
  · unfold Order.Covered
    decide +kernel
  · decide +kernel
  · simp [Order.InOrder, ordered, table]
  · decide +kernel

example (ops : Ops) : Order.arrange ops [2, 0] table = some [2, 0] := by rfl
example (ops : Ops) : Order.arrange ops [2, 1] table = some [1, 2] := by rfl
example (ops : Ops) : Order.arrange ops [9] [] = some [9] := by rfl
example (ops : Ops) : Order.arrange ops [0, 9] table = none := by rfl
example (ops : Ops) : Order.arrange ops [0, 9, 1] table = none := by rfl

/-- Removing the closing brace is not a valid certificate. -/
example (ops : Ops) :
    Order.program.checked "sort_rpo" (excerpt kernel 45 52) ops 0 (sample, table, ()) = none := by
  have invalid : parse (excerpt kernel 45 52) = none := by decide +kernel
  simp [Body.checked, invalid]

end Blood.Prove.Blocks.Tests
