import Blood.Compiler.Own.Intern.Graft

namespace Blood.Compiler.Own
open Overlap (Key aliases)
namespace Intern

/-- Representation invariant before numbering. It contains no clocks,
prefix comparison results or cached node indices. -/
structure Realizes (d : Table) (roots : List Id) (f : Forest) : Prop where
  /-- The same top-level order. -/
  order : f.roots = roots
  /-- Every address and adjacency vector agrees. -/
  stored : f.embeds d = true
  /-- Each path is formed by successive single projections. -/
  linked : f.Linked none
  /-- Exactly one occurrence of each address. -/
  unique : f.addresses.Nodup
  /-- Exactly one occurrence of every vector index. -/
  dense : (f.ids.map Id.index).Perm (List.range d.length)

/-- An existential logical forest, independent of the executable state. -/
def Layout (d : Table) (roots : List Id) := ∃ f, Realizes d roots f

namespace Layout

variable {d e : Table} {roots : List Id} {a : Address} {id : Id} {p : Cell}

theorem empty : Layout [] [] := ⟨.nil, rfl, rfl, trivial, List.nodup_nil, .nil⟩

theorem valid (layout : Layout d roots) (room : 1 + 2 * d.length < 2^32) :
    ∃ f : Forest, f.roots = roots ∧ Valid d f := by
  obtain ⟨f, ok⟩ := layout
  exact ⟨f, ok.order, ok.stored, ok.linked.shaped ok.unique, ok.dense, room⟩

/-- No logical parent is missing when a physical row was found. -/
theorem present {f : Forest} (ok : Realizes d roots f) (read : d[id.index]? = some p) :
    (⟨id, p.addr⟩ : Node) ∈ f.nodes := by
  have within := (List.getElem?_eq_some_iff.mp read).choose
  have occurs := ok.dense.mem_iff.mpr (List.mem_range.mpr within)
  obtain ⟨i, member, eq⟩ := List.mem_map.mp occurs
  have same : i = id := congrArg Id.mk eq
  subst i
  obtain ⟨n, hit, rfl⟩ := List.mem_map.mp member
  obtain ⟨children, place⟩ := Valid.stored ok.stored hit
  rw [read] at place
  cases place
  exact hit

theorem fresh {f : Forest} (ok : Realizes d roots f) (new : ∀ c ∈ d, c.addr ≠ a) :
    a ∉ f.addresses := by
  intro h
  obtain ⟨n, hit, rfl⟩ := List.mem_map.mp h
  obtain ⟨children, place⟩ := Valid.stored ok.stored hit
  exact new _ (List.mem_iff_getElem?.mpr ⟨_, place⟩) rfl

/-- A fresh append keeps the addresses unique and the index space dense
regardless of where the new vertex occurs in the traversal. -/
theorem extend {f g : Forest} {rs : List Id}
    (ok : Realizes d roots f) (new : ∀ c ∈ d, c.addr ≠ a) (length : e.length = d.length + 1)
    (order : g.roots = rs) (stored : g.embeds e = true) (linked : g.Linked none)
    (perm : g.nodes.Perm (⟨⟨d.length⟩, a⟩ :: f.nodes)) : Layout e rs := by
  have addrs := perm.map Node.addr
  have nums := (perm.map Node.id).map Id.index
  refine ⟨g, order, stored, linked, addrs.nodup_iff.mpr
    (List.nodup_cons.mpr ⟨fresh ok new, ok.unique⟩), ?_⟩
  rw [length, List.range_succ]
  exact nums.trans ((ok.dense.cons d.length).trans (List.perm_append_comm (l₁ := [d.length])))

theorem root (layout : Layout d roots) (new : ∀ c ∈ d, c.addr ≠ a) (emptyPath : a.steps = []) :
    Layout (d ++ [⟨a, []⟩]) (roots ++ [⟨d.length⟩]) := by
  obtain ⟨f, ok⟩ := layout
  let n : Node := ⟨⟨d.length⟩, a⟩
  have same : f.embeds (d ++ [⟨a, []⟩]) = true :=
    Forest.embeds_transfer ok.stored (fun _ member =>
      List.getElem?_append_left (Forest.allocated ok.stored member))
  apply extend (g := f.snoc n) ok new (by simp) (by rw [Forest.roots_snoc, ok.order])
    (Forest.embeds_snoc same List.getElem?_concat_length) (ok.linked.snoc emptyPath)
  rw [Forest.nodes_snoc]
  exact List.perm_append_comm

theorem child (layout : Layout d roots) (read : d[id.index]? = some p)
    (writes : Forest.Graft d e ⟨id, p.addr⟩ ⟨⟨d.length⟩, a⟩)
    (length : e.length = d.length + 1) (new : ∀ c ∈ d, c.addr ≠ a) :
    Layout e roots := by
  obtain ⟨f, ok⟩ := layout
  have unique : f.ids.Nodup :=
    List.Pairwise.of_map Id.index (fun _ _ ne eq => ne (congrArg Id.index eq))
      (ok.dense.nodup_iff.mpr List.nodup_range)
  obtain ⟨g, table, links, order, perm⟩ :=
    writes.attach ok.stored ok.linked unique (present ok read)
  exact extend ok new length (order.trans ok.order) table links perm

end Layout
end Intern
end Blood.Compiler.Own
