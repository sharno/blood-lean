import Tests.Vacancies.Fixtures
import Blood.Compiler.Own.Vacancies.Witness

namespace Blood.Compiler.Own.Vacancies.Tests
open Fixtures

set_option maxRecDepth 65536
set_option maxHeartbeats 6000000

/-- Independently check the path table, every incoming edge and all stores. -/
theorem snapshots : graphs.all Snapshot.audit = true := by decide +kernel

theorem checked {t : Snapshot} (mem : t ∈ graphs) : ∃ cert, t.Exact cert :=
  Snapshot.audit_sound (List.all_eq_true.mp snapshots t mem)

end Blood.Compiler.Own.Vacancies.Tests
