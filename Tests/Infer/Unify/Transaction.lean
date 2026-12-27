import Tests.Infer.Unify.Probe

namespace Blood.Compiler.Infer.Tests.Checked
open Unify
open Occurs (State)

/-- Run the checked wrapper and the checked recursion with the parsed
primitive operations, concrete cases, vectors and read diagnostic. -/
def execute (depth : Nat) (s : State) (g : Goal) :=
  unify (recurse (Primitives.library Read.same) depth) s g

variable {g : Goal} {s : State} {depth : Nat} {out : Response}

/-- A caller can choose any interpreter depth. An exhausted run agrees
with the model too. -/
theorem execute_eq (ok : Sound g.nodes s) (limits : Limits g.nodes s.arena)
    (clean : s.arena.table.Clean) (mark : s.arena.table.marks.length + 1 < 2^64) (depth : Nat) :
    execute depth s g = Unify.transaction (solve depth) s g :=
  Primitives.transaction_eq Read.satisfies ok limits clean mark depth

/-- A completed run justifies the equation after commit or restores
the arena exactly on any of the three diagnostic paths. -/
theorem outcome (ok : Sound g.nodes s) (limits : Limits g.nodes s.arena)
    (clean : s.arena.table.Clean) (mark : s.arena.table.marks.length + 1 < 2^64)
    (ran : execute depth s g = some out) : Outcome s g out :=
  Primitives.outcome Read.satisfies ok limits clean mark ran

/-- No assumptions about the implementations of the comparison's
recursive imports remain. Signatures are supplied here as a lookup. -/
theorem total (ok : Sound g.nodes s) (limits : Limits g.nodes s.arena)
    (clean : s.arena.table.Clean) (mark : s.arena.table.marks.length + 1 < 2^64)
    (enough : budget g.nodes ≤ depth) :
    ∃ out, execute depth s g = some out ∧ Outcome s g out :=
  Primitives.total Read.satisfies ok limits clean mark enough

/-- The parsed signature lookup can be supplied from the raw rows
and skip counts. The meaning of names uses the proved table lookup. -/
theorem with_signatures (table : Nominal.Table) (ok : Sound g.nodes s)
    (limits : Limits g.nodes s.arena) (clean : s.arena.table.Clean)
    (mark : s.arena.table.marks.length + 1 < 2^64) :
    ∃ out, execute (budget g.nodes) s { g with sigs := Signatures.checked table } =
      some out ∧ Outcome s { g with sigs := table.lookup } out := by
  rw [Signatures.checked_eq]
  exact total ok limits clean mark (Nat.le_refl _)

/-- Verified agreement with the native results, including the
diagnostic payload and every captured state component. -/
theorem native {x : Unify.Sample} (member : x ∈ Fixtures.equations) :
    execute 16 x.before x.goal = some x.expected ∧ Outcome x.before x.goal x.expected :=
  Primitives.native Read.satisfies member

end Blood.Compiler.Infer.Tests.Checked
