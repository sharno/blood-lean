import Blood.Compiler.Types.Program.Helpers

namespace Blood.Compiler.Types.Program
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem absent_exact (lib : Imports) : absent.body.run (meaning lib) () = some Ty.absent := by
  change (if 2^32 - 1 < (2^32 : Nat) then some (2^32 - 1) else none) = some Ty.absent
  exact ite_eq_left (by decide)

theorem rel_exact (b : Binder) (lib : Imports) :
    fromBinder.body.run (meaning lib) (b, ()) = some (Rel.ofBinder b) := by cases b <;> rfl

theorem rule_exact (r : Rel) (lib : Imports) :
    viewRule.body.run (meaning lib) (r, ()) = some r.rule := by cases r <;> rfl

/-- The convention and relation agree about which parameters are writable. -/
theorem convention_exact (b : Binder) (lib : Imports) :
    convention.body.run (meaning lib) (b, ()) =
      some (match b with
        | .view => Convention.read
        | .mut => .inout
        | .move => .move) := by cases b <;> rfl

end Blood.Compiler.Types.Program
