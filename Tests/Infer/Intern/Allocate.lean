import Blood.Compiler.Infer.Intern.Variable
import Tests.Infer.Fresh.Execute

namespace Blood.Compiler.Infer.Tests.Allocation
open Occurs (State)
open Intern (Storage Attached variableRow)

variable {hash : Intern.Hash} {s : State} {nodes : List Ty} {ix : Storage}

/-- The parsed allocation body with the linear and hashed interning
model. This statement no longer assumes the requested row is appended. -/
theorem model (tag : Fresh.Site.Tag) (valid : Fresh.Valid nodes s)
    (space : nodes.length < 2^32) (extra : Unify.trailBound s.arena + 2 < 2^64)
    (attached : Attached hash nodes ix) (o : Origin) (k : Constraint) :
    let v := Fresh.variableId s.arena
    let id := Fresh.typeId nodes
    let post := Fresh.allocate nodes s o k
    let after := nodes ++ [Fresh.node s.arena]
    ∃ jx, execute (variableRow hash) tag s nodes ix o k = some (.ok (v, id), post, after, jx) ∧
      Fresh.Created nodes s o k after post v id ∧ Attached hash after jx ∧
      originalType post v = some id ∧ originalOrigin post v = some o := by
  obtain ⟨jx, called, ready⟩ := Intern.append valid.ready space attached
  obtain ⟨ran, created, names⟩ := allocated (o := o) (k := k) tag valid space extra called
  exact ⟨jx, ran, created, ready, names⟩

/-- The variable ordinal is constructed first. When it is representable
but the type table is full the guard rejects before either index changes. -/
theorem no_space (hash : Intern.Hash) (tag : Fresh.Site.Tag) (ix : Storage)
    (fits : s.arena.table.rows.slots.length < 2^32) (full : 2^32 ≤ nodes.length)
    (o : Origin) (k : Constraint) :
    execute (variableRow hash) tag s nodes ix o k =
      some (.error .malformed, s, nodes, ix) :=
  failed tag fits (Intern.full hash s.arena ix full)

/-- The first ordinary allocation after the compiler's initial Unit.
The hash is arbitrary because the linear path never consults it. -/
theorem first (hash : Intern.Hash) (tag : Fresh.Site.Tag) (o : Origin) (k : Constraint) :
    execute (variableRow hash) tag Fresh.initial [.unit] Intern.empty o k =
      some (.ok (⟨0⟩, ⟨1⟩), Fresh.allocate [.unit] Fresh.initial o k, [.unit, .infer 0], Intern.empty) :=
  execute_eq (lib := variableRow hash) (s := Fresh.initial) (nodes := [.unit]) (ix := Intern.empty)
    (o := o) (k := k) (ns := [.unit, .infer 0]) (jx := Intern.empty) (answer := .ok ⟨1⟩)
    tag (by decide) rfl

end Blood.Compiler.Infer.Tests.Allocation
