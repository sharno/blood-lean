import Tests.Ownership.Batch

namespace Blood.Compiler.Ownership.Tests.Batch
open Blood.Compiler.Ownership.Fixtures
set_option maxRecDepth 65536
set_option maxHeartbeats 16000000

/-- Exact name and declaration order of the original native probe. -/
def original : Rows :=
  [("finish", finish), ("report", report), ("fallible", fallible), ("relay", relay),
   ("bundle", bundle), ("choose", choose), ("drain", drain), ("swap", swap),
   ("deliver", deliver), ("direct", direct)]

private def sharedResult (p : ResourceProc) : ResourceProc :=
  let origins := p.decl.body.origins.map fun row => row.map fun r => { r with kind := .view }
  { p with decl.body.origins := origins }

/-- The other observed convention reports a read-only result even
when its lender came from an exclusive input. No lender is removed. -/
def shared : Rows := original.map fun (name, p) => (name, sharedResult p)

theorem changed :
    original.map Prod.snd = program ∧
      (original.filter (fun row => row.2 != sharedResult row.2)).map Prod.fst =
        ["report", "fallible", "drain", "swap"] := by decide +kernel

/-- The same contract holds under either observed convention. -/
theorem both_kinds : Certified original ∧ Certified shared :=
  ⟨certified (by decide +kernel), certified (by decide +kernel)⟩

/-- An empty or partial transcript, an extra row, a repeated declaration
or relabeling the destructor as a caller must not prove the batch. -/
theorem completeness :
    [[], original.tail, original.dropLast, original ++ [("direct", direct)],
      original.set 2 ("report", report), original.set 0 ("direct", direct)].all
      (fun rows => !validate rows) = true := by decide +kernel

end Blood.Compiler.Ownership.Tests.Batch
