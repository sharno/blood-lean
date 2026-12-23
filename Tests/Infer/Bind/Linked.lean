import Tests.Infer.Bind.Source
import Tests.Infer.Union.Linked
import Tests.Infer.Occurs.Linked
import Blood.Compiler.Infer.Bind.Source.Execute

namespace Blood.Compiler.Infer.Tests
open Prove.Source.Typed.Control (Fallible)
open Occurs (State)
open Solver (Valid)

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

/-- Each import checks and executes its own declaration. In particular
the union can fail and the occurs call can mutate scratch and links. -/
abbrev bindLibrary : Solver.Library := ⟨find, resolve, unionVars, occurs, setSlot⟩

theorem bind_implements : Solver.Implements bindLibrary :=
  ⟨find_eq, resolve_eq, union_eq, occurs_eq, set_eq⟩

/-- Execute bind_var with all five parsed callees. -/
def bindVar (s : State) (nodes : List Ty) (v : Var) (t : TypeId) : Option Response :=
  (Solver.bindCode.checked .pub "InferTable.bind_var" Solver.passing bindText
    (Solver.runtime bindLibrary) 0 (s, nodes, v, t, ())).map fun (result, post, _) => (result, post)

variable {nodes : List Ty} {s post : State} {v r : Var} {k : Constraint} {t target : TypeId}
  {answer : Except UnifyErr Unit}

theorem bind_eq (ok : Valid nodes s) (inside : v.index < s.arena.table.rows.slots.length)
    (t : TypeId) : bindVar s nodes v t = s.bindVar nodes v t := by
  unfold bindVar Fallible.checked
  rw [ite_eq_left bind_source, Solver.execute bind_implements ok inside]
  cases s.bindVar nodes v t <;> rfl

/-- The complete declaration solves an equation or emits a classified
error. In both cases the number of new undo entries is at most two. -/
theorem bind_correct (ok : Valid nodes s) (free : Free s.arena v r k) (t : TypeId) :
    ∃ out, bindVar s nodes v t = some out ∧ BindSpec nodes s r k t out ∧
      Ready nodes out.2.arena ∧ Ranked out.2.arena ∧
      (Acyclic nodes s.arena → Acyclic nodes out.2.arena) := by
  obtain ⟨out, run, spec⟩ := State.bind_correct ok.ready ok.ranked ok.stamps free t
  exact ⟨out, (bind_eq ok free.inside t).trans run, spec,
    spec.binding.invariant ok.ready ok.ranked free.root⟩

theorem bind_spec (ok : Valid nodes s) (free : Free s.arena v r k)
    (ran : bindVar s nodes v t = some (answer, post)) : BindSpec nodes s r k t (answer, post) := by
  obtain ⟨out, run, spec, _⟩ := bind_correct ok free t
  exact Option.some.inj (run.symm.trans ran) ▸ spec

/-- An assignment rejected as cyclic would create an actual cycle.
Conversely every such cycle is rejected with the resolved diagnostic IDs. -/
theorem bind_cycle_iff (ok : Valid nodes s) (free : Free s.arena v r k) (wf : Acyclic nodes s.arena)
    (head : Resolves nodes s.arena t target) (concrete : Concrete nodes target)
    (ran : bindVar s nodes v t = some (answer, post)) :
    answer = .error (.cycle r target) ↔ ¬ Acyclic nodes (s.arena.install r target) :=
  (bind_spec ok free ran).binding.cycle_iff ok.ready ok.ranked free.root wf head concrete

/-- A union and a concrete assignment solve the same equation. -/
theorem bind_solved (ok : Valid nodes s) (free : Free s.arena v r k)
    (ran : bindVar s nodes v t = some (.ok (), post)) :
    ∃ out, Resolves nodes post.arena t out ∧ ∀ {x : Var} {id : TypeId}, Free s.arena x r k →
      nodes[id.index]? = some (.infer x.index) → Resolves nodes post.arena id out :=
  (bind_spec ok free ran).binding.solved free.root

/-- Both parsed rollback and commit are available after the call.
Fresh stamps can survive rollback because only the arena was journaled. -/
theorem bind_rollback {before : Table} {m : Mark} (clean : before.Clean)
    (room : before.marks.length + 1 < 2^64) (opened : mark before = some (m, s.arena.table))
    (ok : Valid nodes s) (free : Free s.arena v r k)
    (ran : bindVar s nodes v t = some (answer, post)) :
    rollback post.arena.table m (post.arena.table.undo.length - m.trail) = some before ∧
    post.arena.tys = s.arena.tys ∧ post.arena.origins = s.arena.origins ∧ post.scratch.Valid ∧
    ∃ committed, close post.arena.table = some committed ∧ Table.Changes before committed ∧
      committed.rows = post.arena.table.rows := by
  have spec := bind_spec ok free ran
  obtain ⟨undo, commit⟩ := transaction clean room opened spec.edits.changes
  exact ⟨undo, spec.edits.tys, spec.edits.origins, spec.stamps, commit⟩

end Blood.Compiler.Infer.Tests
