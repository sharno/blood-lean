import Lean.Elab.Tactic.Basic
import Lean.Meta.Closure
import Lean.Elab.Deriving.ToExpr
import Tests.Surface

/-! This module keeps the elaborator from copying the parser's intermediate
terms into every equality. The two accelerations produce ordinary proofs
checked by the kernel. No compiled code is an oracle for equality. -/
namespace Blood.Surface.Tests

deriving instance Lean.ToExpr for Op
deriving instance Lean.ToExpr for PrefixOp
deriving instance Lean.ToExpr for Ty
deriving instance Lean.ToExpr for Visibility
deriving instance Lean.ToExpr for Expr, Args, Fields, Arms
deriving instance Lean.ToExpr for Function

private abbrev Key := Nat × Nat

private def ranges (rows : List Site) := rows.map (fun s => (s.first, s.last))

private def keys := ranges sites ++ ranges payloadSites

open Lean Elab Term in
/-- Quote a candidate table as constructor syntax. The table is accepted
only by the separate proof below, which runs the full reader again. -/
elab "numericTrees%" : term => do
  let rows ← (sites ++ payloadSites).mapM fun s => do
    let some tree := readSite s | throwError "parse failed for {s.name}"
    return ((s.first, s.last), tree)
  return toExpr rows

private def proposed : List (Key × Function) := numericTrees%

/-- The proposed tree for a line range. -/
def cached (first last : Nat) := proposed.lookup (first, last)

private def valid (key : Key) : Bool :=
  let entry := cached key.1 key.2
  entry.isSome && decide (parse (excerpt kernel key.1 key.2) = entry)

set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Each quoted tree agrees with the independent evaluation of the
parser on the complete range in the original file. -/
theorem all_read : keys.all valid = true := by
  rw [keys, List.all_append, Bool.and_eq_true_iff]
  constructor <;> decide +kernel

/-- Reuse a checked tree without unfolding the file in later proofs. -/
theorem read_range (first last : Nat) (known : (first, last) ∈ keys) :
    parse (excerpt kernel first last) = cached first last :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp all_read _ known)).2

end Blood.Surface.Tests

open Lean Elab Tactic Meta in
/-- Ask the kernel to verify a reflexivity proof directly. In large
closed computations the elaborator's conversion check can expand many
copies of the same dependent term. As with decide +kernel, mkAuxTheorem
checks the proof before installing the lemma. -/
elab "kernel_rfl" : tactic => withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let some (_, _, rhs) := target.eq? | throwError "expected equality"
  let proof ← mkEqRefl rhs
  let lemma ← withOptions (Elab.async.set · false) do
    mkAuxTheorem target proof
  closeMainGoal `kernel_rfl lemma

namespace Blood.Prove.Numeric.Kernel

/-- Preserve the closed elaboration as a single term while specializing
its body to one case of a finite input type. -/
theorem function_eq {α β : Type} {f : Option (α → β)} {g : α → β} (ok : f.isSome)
    (eq : ∀ args, f.get ok args = g args) : f = some g := by
  rw [← funext eq]
  exact (Option.some_get ok).symm

end Blood.Prove.Numeric.Kernel
