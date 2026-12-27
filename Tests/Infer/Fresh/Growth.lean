import Blood.Compiler.Infer.Fresh.Concrete
import Tests.Infer.Fresh.Initial

namespace Blood.Compiler.Infer.Tests.Checked
open Occurs (State)
open Unify
open Fresh (allocate initial)

/-- Run the checked comparisons immediately after publishing the new
row. Both previous solutions and the new immutable columns survive. -/
theorem publish_and_solve {nodes : List Ty} {s : State} (input : Fresh.Valid nodes s)
    (space : nodes.length < 2^32) (closed : s.arena.table.marks = [])
    (o : Origin) (k : Constraint) (sigs : Signatures) (es : List Equation) :
    let after := nodes ++ [Fresh.node s.arena]
    let published := allocate nodes s o k
    let i := (Fresh.variableId s.arena).index
    ∃ reports post, Unify.sequence call after sigs es published = some (reports, post) ∧
      Results after sigs published es reports post ∧ Fresh.Valid after post ∧
      post.arena.table.marks = [] ∧ post.arena.tys[i]? = some (Fresh.typeId nodes) ∧
      post.arena.origins[i]? = some o ∧
      ∀ e : Equation, (e.goal nodes sigs).holds s.arena → (e.goal after sigs).holds post.arena := by
  have mint := Fresh.created (o := o) (k := k) input space (Fresh.closed_room input space closed)
  obtain ⟨reports, post, ran, ok⟩ := available.sequence_total mint.next.toInput sigs es
  refine ⟨reports, post, ran, ok, mint.next.after_many ok, ok.edits.changes.marks.trans closed,
    ?_, ?_, ?_⟩
  · rw [ok.edits.tys]
    exact mint.name
  · rw [ok.edits.origins]
    exact mint.source
  · intro e prior
    exact Fits.later (mint.growth.fits prior) ok.extendsArena mint.next.ready ok.input.ready

/-- Reconstruct the native general-variable fixture starting with Unit. -/
theorem two_general :
    let s := allocate [.unit] initial ⟨0, 0⟩ .general
    allocate [.unit, .infer 0] s ⟨1, 1⟩ .general = Fixtures.direct.before ∧
      [.unit, Fresh.node initial.arena, Fresh.node s.arena] = Fixtures.direct.nodes :=
  ⟨rfl, rfl⟩

/-- The native failing bind starts with two distinct literal families
and a mark. The payloads and immutable columns must agree too. -/
theorem two_literals :
    let s := allocate [.unit] initial ⟨1, 1⟩ (.intLit 0 31)
    let t := allocate [.unit, .infer 0] s ⟨2, 2⟩ (.floatLit 4616189618054758400)
    enter t = Fixtures.bindMismatch.before ∧
      [.unit, Fresh.node initial.arena, Fresh.node s.arena] = Fixtures.bindMismatch.nodes :=
  ⟨rfl, rfl⟩

/-- Unlike a new free variable, a structural row can close a cycle if
old rows have dangling children. This one points back to its parent. -/
theorem dangling_cycle : ¬ Acyclic [.slice 1, .slice 0] initial.arena := by
  intro wf
  have left : Dependency [.slice 1, .slice 0] initial.arena ⟨1⟩ ⟨0⟩ :=
    .child (row := .slice 1) rfl (by decide)
  have right : Dependency [.slice 1, .slice 0] initial.arena ⟨0⟩ ⟨1⟩ :=
    .child (row := .slice 0) rfl (by decide)
  have no := WellFounded.transGen wf
  have impossible (x : TypeId) :
      ¬ Relation.TransGen (Dependency [.slice 1, .slice 0] initial.arena) x x :=
    no.induction (C := fun t => ¬ Relation.TransGen
      (Dependency [.slice 1, .slice 0] initial.arena) t t) x fun u ih self => ih u self self
  exact impossible _ (.tail (.single left) right)

end Blood.Compiler.Infer.Tests.Checked
