import Tests.Ownership.Batch

namespace Blood.Compiler.Ownership.Tests.Batch
open Blood.Compiler.Ownership.Fixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Exact name and declaration order of the native probe. -/
def original : Rows :=
  [("finish", finish), ("report", report), ("fallible", fallible), ("relay", relay),
   ("bundle", bundle), ("choose", choose), ("drain", drain), ("swap", swap),
   ("deliver", deliver), ("direct", direct)]

/-- The fixture retains the compiler's exact access kinds, including
read-only results borrowed from exclusive inputs. -/
theorem exact_snapshot : original.map Prod.snd = program ∧
    original.all (fun row => row.2.decl.body.origins.all
      (fun origins => origins.all (fun r => r.kind == .view))) = true ∧
    Certified original := by
  exact ⟨rfl, by decide +kernel, certified (by decide +kernel)⟩

/-- An empty or partial transcript, an extra row, a repeated declaration
or relabeling the destructor as a caller must not prove the batch. -/
theorem completeness :
    [[], original.tail, original.dropLast, original ++ [("direct", direct)],
      original.set 2 ("report", report), original.set 0 ("direct", direct)].all
      (fun rows => !validate rows) = true := by decide +kernel

end Blood.Compiler.Ownership.Tests.Batch
