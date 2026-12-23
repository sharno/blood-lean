import Blood.Scalar.Batch
import Tests.Translation

namespace Blood.Scalar.Batch.Tests
open Sample
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

private def files : Files :=
  ⟨Read.render [checkedAdd], program [checkedAdd], manifest [checkedAdd], probes [checkedAdd],
    LLVM.Sample.checkedAdd.render, [("checkedAdd", Compiler.Fixtures.checkedAdd)],
    [LLVM.Sample.checkedAdd]⟩

theorem complete : ∃ ts, Certified standard files ts := verified (by decide +kernel)

-- The original function could still match after ignoring extra rows.
-- All duplicates and unmatched rows have to reject the whole file.
example : verify standard { files with graphs := files.graphs ++ files.graphs } = false := by
  decide +kernel
example : verify standard { files with graphs := [] } = false := by decide +kernel
example : verify standard { files with
    functions := files.functions ++ files.functions
    ir := files.ir ++ files.ir } = false := by decide +kernel
example : verify standard { files with functions := [LLVM.Sample.wrapped] } = false := by
  decide +kernel
example : verify standard { files with compiled := program [wrapped] } = false := by decide +kernel
example : verify standard { files with packageText := manifest [] } = false := by decide +kernel
example : verify standard { files with probed := probes [wrapped] } = false := by decide +kernel
example : verify standard { files with ir := files.ir ++ "\n" } = false := by decide +kernel

private def invalid : List String :=
  [Read.render [], Read.render [wrapped, wrapped], Read.render [wrapped] ++ "trailing\n",
   Read.render [{ checkedAdd with name := "main" }],
   "namespace probe;\n@export(\"other\") pub fn f(x: u64) -> u64 { x }\n",
   "namespace probe;\n@export(\"f\") pub fn f(x: u64) -> u64 { y }\n",
   "namespace probe;\n@export(\"f\") pub fn f(x: u64) -> u64 { 18446744073709551616u64 }\n",
   "namespace probe;\n@export(\"f\") pub fn f(x: u64) -> u64 { x + x + x }\n"]

example : invalid.all (fun s => (Read.parse s).isNone) = true := by decide +kernel

example : Read.parse (Read.render definitions) = some definitions := by decide +kernel
example : (Read.expression .binary "18446744073709551615u64").isSome = true := by decide +kernel

end Blood.Scalar.Batch.Tests
