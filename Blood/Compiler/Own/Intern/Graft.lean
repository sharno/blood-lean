import Blood.Compiler.Own.Intern.Append

namespace Blood.Compiler.Own
open Overlap (Key aliases)

namespace Forest

variable {f : Forest} {d e : Table} {p : Option Address} {parent next : Node}

/-- Local updates to a parent and a new leaf preserve the global
forest. The new id may be anywhere in preorder but occurs exactly once.
Nothing in this proof assumes that earlier siblings are leaves. -/
theorem Graft.attach (writes : Graft d e parent next)
    (layout : f.embeds d = true) (links : f.Linked p)
    (unique : f.ids.Nodup) (hit : parent ∈ f.nodes) :
    ∃ g : Forest, g.embeds e = true ∧ g.Linked p ∧ g.roots = f.roots ∧ g.nodes.Perm (next :: f.nodes) := by
  induction f generalizing p with
  | nil => cases hit
  | cons m sub rest ih il =>
    obtain ⟨read, inner, later⟩ := embeds_cons.mp layout
    obtain ⟨edge, down, side⟩ := links
    rw [ids_cons, List.cons_append, List.nodup_cons, List.nodup_append,
      List.mem_append, not_or] at unique
    obtain ⟨⟨noSub, noRest⟩, subIds, restIds, apart⟩ := unique
    simp only [nodes, List.mem_cons, List.mem_append] at hit
    rcases hit with eq | child | sibling
    · subst m
      have changed := writes.extendsParent _ read
      have add := embeds_snoc (writes.keep inner noSub) writes.fresh
      refine ⟨.cons parent (sub.snoc next) rest, embeds_cons.mpr ⟨?_, add,
        writes.keep later noRest⟩, ⟨edge, down.snoc writes.child, side⟩, rfl, ?_⟩
      · rw [roots_snoc]
        exact changed
      · simp only [nodes, nodes_snoc, List.append_assoc, List.singleton_append]
        exact (List.perm_middle.cons parent).trans (.swap next parent _)
    · have part : parent.id ∈ sub.ids := List.mem_map_of_mem child
      have absent : parent.id ∉ rest.ids := fun h => apart _ part _ h rfl
      have different : m.id ≠ parent.id := fun eq => noSub (eq.symm ▸ part)
      have first := writes.unchanged m.id (List.getElem?_eq_some_iff.mp read).choose different
      obtain ⟨g, table, ok, order, perm⟩ := ih inner down subIds child
      refine ⟨.cons m g rest, embeds_cons.mpr ⟨?_, table, writes.keep later absent⟩,
        ⟨edge, ok, side⟩, rfl, ?_⟩
      · rw [order]
        exact first.trans read
      · exact ((perm.append_right rest.nodes).cons m).trans (.swap next m _)
    · have part : parent.id ∈ rest.ids := List.mem_map_of_mem sibling
      have absent : parent.id ∉ sub.ids := fun h => apart _ h _ part rfl
      have different : m.id ≠ parent.id := fun eq => noRest (eq.symm ▸ part)
      have first := writes.unchanged m.id (List.getElem?_eq_some_iff.mp read).choose different
      obtain ⟨g, table, ok, order, perm⟩ := il later side restIds sibling
      refine ⟨.cons m sub g, embeds_cons.mpr ⟨first.trans read, writes.keep inner absent, table⟩,
        ⟨edge, down, ok⟩, ?_, ?_⟩
      · simp [roots, order]
      · have moved := (perm.append_left sub.nodes).trans List.perm_middle
        exact (moved.cons m).trans (.swap next m _)

end Forest

end Blood.Compiler.Own
