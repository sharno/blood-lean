import Blood.Compiler.Infer.Fresh.Dependency
import Blood.Compiler.Infer.Fresh.Growth

namespace Blood.Compiler.Infer.Fresh
open Occurs (State)

variable {nodes : List Ty} {a : Arena} {s : State} {v r : Var} {xs : List Var}
  {t : TypeId} {o : Origin} {k : Constraint}
open Unify (Growth trailBound unassigned)

/-- The cost of one additional unbound representative is exactly two
potential journal entries, independently of open marks. -/
theorem trail (a : Arena) (o : Origin) (k : Constraint) (t : TypeId) :
    trailBound (publish a o k t) = trailBound a + 2 := by
  simp [trailBound, publish, List.countP_append, unassigned, Nat.mul_add, Nat.add_assoc]

theorem edges (nodes : List Ty) (a : Arena) : Occurs.edges (nodes ++ [node a]) = Occurs.edges nodes := by
  simp [Occurs.edges, node, Ty.children, Ty.layer, Types.Layer.children]

/-- An open mark might already retain entries from other operations.
With no caller mark, the row limit alone supplies the journal space. -/
theorem closed_room (old : Valid nodes s) (space : nodes.length < 2^32)
    (closed : s.arena.table.marks = []) : trailBound s.arena + 2 < 2^64 := by
  have size := count old.ready
  have bound := Unify.trailBound_le s.arena
  rw [old.clean closed, List.length_nil] at bound
  omega

/-- All caller invariants after publishing one new variable. -/
theorem valid (old : Valid nodes s) (space : nodes.length < 2^32)
    (extra : trailBound s.arena + 2 < 2^64) :
    Valid (nodes ++ [node s.arena]) (allocate nodes s o k) := by
  have size := count old.ready
  have small : s.arena.table.rows.slots.length + 1 < 2^64 := by omega
  refine ⟨⟨⟨ready old.ready old.aligned, ranked old.ready.forest old.ranked small, old.stamps,
    acyclic old.ready old.acyclic⟩, ⟨⟨?_, ?_⟩, ?_⟩, old.clean, old.mark⟩, aligned old.aligned⟩
  · simp only [allocate, publish, List.length_append, List.length_singleton]
    omega
  · rw [edges]
    exact old.limits.room.queue
  · simp only [allocate, trail]
    exact extra

/-- A newly allocated variable has its own type ID and immutable
diagnostic origin. Existing equations remain solved and the resulting
state supports another comparison or allocation. -/
structure Created (nodes : List Ty) (s : State) (o : Origin) (k : Constraint)
    (after : List Ty) (post : State) (v : Var) (id : TypeId) : Prop where
  /-- New variable index. -/
  nextVar : v = variableId s.arena
  /-- First occurrence in the type table. -/
  nextId : id = typeId nodes
  /-- ID names this new variable. -/
  row : after[id.index]? = some (.infer v.index)
  /-- Inverse lookup in the names column. -/
  name : post.arena.tys[v.index]? = some id
  /-- The stored provenance is exactly the caller's. -/
  source : post.arena.origins[v.index]? = some o
  /-- Representative is a singleton and has the requested literal constraint. -/
  slot : post.arena.table.rows.slots[v.index]? = some (.unbound o k)
  /-- Both size and validity conditions for following calls. -/
  next : Valid after post
  /-- Agreement of previous solutions. -/
  growth : Growth nodes after s.arena post.arena
  /-- Journal capacity consumed by the additional free root. -/
  budget : trailBound post.arena = trailBound s.arena + 2

theorem created (old : Valid nodes s) (space : nodes.length < 2^32)
    (extra : trailBound s.arena + 2 < 2^64) :
    Created nodes s o k (nodes ++ [node s.arena]) (allocate nodes s o k)
      (variableId s.arena) (typeId nodes) :=
  ⟨rfl, rfl, List.getElem?_concat_length, canonical old.aligned, origin old.aligned,
    List.getElem?_concat_length, valid old space extra, growth old.ready old.aligned, trail ..⟩

end Blood.Compiler.Infer.Fresh
