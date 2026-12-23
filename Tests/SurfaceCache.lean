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

/-- A parser result indexed by the exact first and last source lines. -/
abbrev Parsed := List ((Nat × Nat) × Function)

open Lean Elab Term in
/-- Propose the parsed values. This elaboration has no authority to
certify its own output, which must pass parses below. -/
def quoteTrees (reader : Site → Option Surface.Function) (input : List Site) :
    TermElabM Lean.Expr := do
  let rows ← input.mapM fun site => do
    let some tree := reader site | throwError "parse failed for {site.name}"
    return ((site.first, site.last), tree)
  return toExpr rows

/-- Each requested range must both exist and parse to the proposed tree. -/
def parses (file : String) (table : Parsed) (key : Nat × Nat) : Bool :=
  let entry := table.lookup key
  entry.isSome && decide (parse (excerpt file key.1 key.2) = entry)

theorem parsed_at {file : String} {table : Parsed} {ranges : List (Nat × Nat)}
    (valid : ranges.all (parses file table) = true) {first last : Nat}
    (known : (first, last) ∈ ranges) :
    parse (excerpt file first last) = table.lookup (first, last) :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (List.all_eq_true.mp valid _ known)).2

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
