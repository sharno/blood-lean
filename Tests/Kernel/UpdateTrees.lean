import Tests.Kernel.Trees

namespace Blood.Surface.Tests

open Lean Elab Term in
/-- Propose the trees for functions containing local updates. -/
elab "updateTrees%" : term => do
  let rows ← imperativeSites.mapM fun s => do
    let some tree := readSite s | throwError "parse failed for {s.name}"
    return ((s.first, s.last), tree)
  return toExpr rows

private def proposedUpdates : List ((Nat × Nat) × Function) := updateTrees%

/-- Look up a candidate syntax tree in the table. -/
def updateTree (first last : Nat) := proposedUpdates.lookup (first, last)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private def keyList := imperativeSites.map (fun s => (s.first, s.last))

private def validUpdate (key : Nat × Nat) : Bool :=
  let entry := updateTree key.1 key.2
  entry.isSome && decide (parse (excerpt kernel key.1 key.2) = entry)

theorem updates_read : keyList.all validUpdate = true := by decide +kernel

theorem read_update (first last : Nat) (known : (first, last) ∈ keyList) :
    parse (excerpt kernel first last) = updateTree first last :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp updates_read _ known)).2

end Blood.Surface.Tests
