import Tests.Infer.Intern.Wrapper
import Tests.Infer.Fresh.Execute

namespace Blood.Compiler.Infer.Tests.Signature
open Blood.Compiler.Infer.Intern
open Blood.Compiler.Infer.Intern.Checker (Cache aggregate)
open Occurs (State)

variable {σ : Type} {ns : List Ty} {ix : Cache σ} {hash : Hash} {s : State} {row : Ty}

/-- The signature method implements first use on every non-aggregate
row. Size checking for aggregate requests lies outside this theorem. -/
theorem correct (space : ns.length < 2^32) (ok : Attached hash ns ix.inner)
    (plain : aggregate row = false) :
    ∃ out : Result, execute hash ns ix row =
      some (.ok out.id, out.nodes, ⟨out.index, ix.rest⟩) ∧ Correct hash ns row out := by
  obtain ⟨out, call, good⟩ := Intern.correct space ok row
  exact ⟨out, success space plain call, good⟩

/-- The requested variable ID is absent independently of the state of
the physical cache and of the choice of hash function. -/
theorem append (ready : Ready ns s.arena) (space : ns.length < 2^32)
    (ok : Attached hash ns ix.inner) :
    ∃ jx, execute hash ns ix (Fresh.node s.arena) =
      some (.ok (Fresh.typeId ns), ns ++ [Fresh.node s.arena], ⟨jx, ix.rest⟩) ∧
      Attached hash (ns ++ [Fresh.node s.arena]) jx := by
  obtain ⟨⟨id, after, jx⟩, ran, good⟩ := correct (row := Fresh.node s.arena) space ok rfl
  have answer := good.result
  rw [expected, linear_none.mpr (Fresh.absent ready)] at answer
  cases answer
  exact ⟨jx, ran, good.ready⟩

/-- From the public allocation body through both guards, the borrowed
method and all its helper declarations. The hash and other checker
fields are arbitrary and no interning implementation is assumed. -/
theorem fresh (tag : Fresh.Site.Tag) (valid : Fresh.Valid ns s) (space : ns.length < 2^32)
    (extra : Unify.trailBound s.arena + 2 < 2^64)
    (ok : Attached hash ns ix.inner) (o : Origin) (k : Constraint) :
    let v := Fresh.variableId s.arena
    let id := Fresh.typeId ns
    let post := Fresh.allocate ns s o k
    let after := ns ++ [Fresh.node s.arena]
    ∃ jx, Allocation.execute (execute hash) tag s ns ix o k =
        some (.ok (v, id), post, after, ⟨jx, ix.rest⟩) ∧
      Fresh.Created ns s o k after post v id ∧ Attached hash after jx ∧
      Allocation.originalType post v = some id ∧ Allocation.originalOrigin post v = some o := by
  obtain ⟨jx, called, ready⟩ := append (s := s) valid.ready space ok
  obtain ⟨ran, created, names⟩ := Allocation.allocated (o := o) (k := k) tag valid space extra called
  exact ⟨jx, ran, created, ready, names⟩

/-- The variable ordinal precedes this call in InferTable.fresh.
If representable, a full type table gives the parsed diagnostic and
preserves all inference, type and cache fields. -/
theorem no_space (hash : Hash) (tag : Fresh.Site.Tag) (ix : Cache σ)
    (fits : s.arena.table.rows.slots.length < 2^32) (limit : 2^32 ≤ ns.length)
    (o : Origin) (k : Constraint) :
    Allocation.execute (execute hash) tag s ns ix o k =
      some (.error .malformed, s, ns, ix) :=
  Allocation.failed tag fits (full hash ix (Fresh.node s.arena) limit)

/-- On a checker table containing Unit, the failure theorem no longer
requires an independent assumption about the next variable ordinal. -/
theorem exhausted (tag : Fresh.Site.Tag) (hash : Hash) (ix : Cache σ)
    (ready : Ready ns s.arena) (unit : Ty.unit ∈ ns) (limit : ns.length = 2^32)
    (o : Origin) (k : Constraint) :
    Allocation.execute (execute hash) tag s ns ix o k =
      some (.error .malformed, s, ns, ix) := by
  have fits := Fresh.count_strict ready unit rfl
  rw [limit] at fits
  exact no_space hash tag ix fits (Nat.le_of_eq limit.symm) o k

/-- The parsed path is total in an ordinary checker state, including
the first call for which the type table cannot accept another row. -/
theorem total (tag : Fresh.Site.Tag) (valid : Fresh.Valid ns s)
    (unit : Ty.unit ∈ ns) (size : ns.length ≤ 2^32) (closed : s.arena.table.marks = [])
    (ok : Attached hash ns ix.inner) (o : Origin) (k : Constraint) :
    let call := Allocation.execute (execute hash) tag s ns ix o k
    if ns.length < 2^32 then
      ∃ v id post after jx, call = some (.ok (v, id), post, after, ⟨jx, ix.rest⟩) ∧
        Fresh.Created ns s o k after post v id ∧ Attached hash after jx
    else call = some (.error .malformed, s, ns, ix) := by
  dsimp only
  split
  · rename_i space
    obtain ⟨jx, ran, created, ready, _⟩ := fresh tag valid space
      (Fresh.closed_room valid space closed) ok o k
    exact ⟨_, _, _, _, jx, ran, created, ready⟩
  · exact exhausted tag hash ix valid.ready unit (by omega) o k

end Blood.Compiler.Infer.Tests.Signature
