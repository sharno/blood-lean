import Tests.Infer.Fresh.Lookup
import Blood.Compiler.Infer.Fresh.Source.Execute

namespace Blood.Compiler.Infer.Tests.Allocation
open Fresh.Source
open Occurs (State)
open Prove.Source.Typed (Function)
open Prove.Source.Typed.Control (Fallible)

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

variable {ι : Type} {s : State} {nodes : List Ty} {ix jx : ι} {o : Origin} {k : Constraint}
  {lib : Interner ι}

/-- The parsed allocator returns two IDs and all three mutable arguments. -/
def execute (lib : Interner ι) (tag : Fresh.Site.Tag) (s : State)
    (nodes : List Ty) (ix : ι) (o : Origin) (k : Constraint) :
    Option (Except Unsupported (Var × TypeId) × State × List Ty × ι) := do
  let (answer, after, ns, index, _, _, _) ← code.checkedValue .pub "InferTable.fresh"
    passing fresh (runtime (site tag) lib) 0 (env s nodes ix o k)
  return (answer, after, ns, index)

theorem execute_eq (tag : Fresh.Site.Tag) (fits : (Fresh.variableId s.arena).index < 2^32)
    {ns : List Ty} {answer : Except Unsupported TypeId}
    (called : lib nodes ix (Fresh.node s.arena) = some (answer, ns, jx)) :
    execute lib tag s nodes ix o k =
      some ((finish s o k (Fresh.variableId s.arena) answer).1,
        (finish s o k (Fresh.variableId s.arena) answer).2, ns, jx) := by
  rw [execute, Fallible.checkedValue, ite_eq_left fresh_source,
    run_exact fits (site_eq tag o) called]
  rfl

/-- A failed request propagates its error and its two mutable parameters.
No type, rank, origin or slot has been published. -/
theorem failed (tag : Fresh.Site.Tag) (fits : (Fresh.variableId s.arena).index < 2^32)
    {ns : List Ty} {e : Unsupported}
    (called : lib nodes ix (Fresh.node s.arena) = some (.error e, ns, jx)) :
    execute lib tag s nodes ix o k = some (.error e, s, ns, jx) :=
  execute_eq tag fits called

/-- The remaining import contract is just an append at the first
unused ID. The caller can use any physical representation of the index. -/
theorem allocated (tag : Fresh.Site.Tag) (valid : Fresh.Valid nodes s)
    (space : nodes.length < 2^32) (extra : Unify.trailBound s.arena + 2 < 2^64)
    (called : lib nodes ix (Fresh.node s.arena) =
      some (.ok (Fresh.typeId nodes), nodes ++ [Fresh.node s.arena], jx)) :
    let v := Fresh.variableId s.arena
    let id := Fresh.typeId nodes
    let post := Fresh.allocate nodes s o k
    let after := nodes ++ [Fresh.node s.arena]
    execute lib tag s nodes ix o k = some (.ok (v, id), post, after, jx) ∧
      Fresh.Created nodes s o k after post v id ∧
      originalType post v = some id ∧ originalOrigin post v = some o := by
  have fits := (Fresh.ordinals valid.ready space).1
  have done := Fresh.created (o := o) (k := k) valid space extra
  exact ⟨execute_eq tag fits called, done,
    (type_eq _ fits).trans done.name, (origin_eq _ fits).trans done.source⟩

/-- Exercise the failure branch with an import that changes both
mutable parameters. A rollback of either update would invalidate this test. -/
theorem changed_on_error :
    execute (fun _ (_ : List Ty) row => some (.error .malformed, [row], [row])) .result
      Fresh.initial [] [] ⟨17, 5⟩ .general =
      some (.error .malformed, Fresh.initial, [.infer 0], [.infer 0]) :=
  failed .result (by decide) rfl

end Blood.Compiler.Infer.Tests.Allocation
