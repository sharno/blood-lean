import Blood.Compiler.Infer.Intern.Checker.Code

namespace Blood.Compiler.Infer.Tests.Signature
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Checker
open Fresh.Source (Unsupported Interner)
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 65536
set_option maxHeartbeats 9000000

/-- Pinned diagnostic. -/
def gapText := include_str "../../../bridge/upstream/sig_type_gap.blood"

/-- Pinned count check. -/
def rowsText := include_str "../../../bridge/upstream/sig_type_rows_fit.blood"

/-- Full source, including the aggregate path outside this proof. -/
def sizeText := include_str "../../../bridge/upstream/sig_type_size_ok_with.blood"

/-- Pinned fallible signature routine. -/
def internText := include_str "../../../bridge/upstream/sig_type_intern_with.blood"

/-- The classifier has its own source and result type. -/
def compoundText := include_str "../../../bridge/upstream/sig_type_has_compound_size.blood"

theorem compound_syntax : compound.reader compoundText = some compound.erase := by decide +kernel

theorem gap_syntax : gap.reader gapText = some gap.erase := by decide +kernel

theorem rows_syntax : Surface.parse rowsText =
    some (rows.declare .priv "sig_type_rows_fit" (fun _ => .value)) := by decide +kernel

theorem size_syntax :
    ((tailOf sizeText).map fun tail => (size tail).declare .priv "sig_type_size_ok_with" sizeModes)
      = Surface.parse sizeText ∧ (tailOf sizeText).isSome = true := by decide +kernel

theorem intern_syntax : Surface.parse internText =
    some (intern.declare .pub "sig_type_intern_with" modes) := by decide +kernel

end Blood.Compiler.Infer.Tests.Signature
