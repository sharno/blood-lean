import Blood.Compiler.Own.Intern.Edges

namespace Blood.Compiler.Own
open Overlap (Key aliases)

namespace Forest

/-- Add a last child or a last top-level root, preserving sibling order. -/
def snoc (next : Node) : Forest → Forest
  | .nil => .cons next .nil .nil
  | .cons n sub rest => .cons n sub (rest.snoc next)

variable {f : Forest} {n : Node} {p : Option Address} {d e : Table}

theorem roots_snoc (f : Forest) (n : Node) : (f.snoc n).roots = f.roots ++ [n.id] := by
  induction f with
  | nil => rfl
  | cons _ _ _ _ il => simp [snoc, roots, il]

theorem nodes_snoc (f : Forest) (n : Node) : (f.snoc n).nodes = f.nodes ++ [n] := by
  induction f with
  | nil => rfl
  | cons _ _ _ _ il => simp [snoc, nodes, il]

theorem Linked.snoc (ok : f.Linked p) (edge : Edge p n.addr) : (f.snoc n).Linked p := by
  induction f with
  | nil => exact ⟨edge, trivial, trivial⟩
  | cons _ _ _ _ il => exact ⟨ok.1, ok.2.1, il ok.2.2⟩

theorem embeds_snoc (ok : f.embeds d = true) (new : d[n.id.index]? = some ⟨n.addr, []⟩) :
    (f.snoc n).embeds d = true := by
  induction f with
  | nil => exact embeds_cons.mpr ⟨new, rfl, rfl⟩
  | cons m sub rest _ il =>
    obtain ⟨read, inner, later⟩ := embeds_cons.mp ok
    exact embeds_cons.mpr ⟨read, inner, il later⟩

/-- Changing rows outside the forest does not invalidate its witnesses. -/
theorem embeds_transfer (ok : f.embeds d = true)
    (same : ∀ i ∈ f.ids, e[i.index]? = d[i.index]?) :
    f.embeds e = true := by
  induction f with
  | nil => rfl
  | cons m sub rest ih il =>
    obtain ⟨read, inner, later⟩ := embeds_cons.mp ok
    simp only [ids_cons, List.cons_append, List.mem_cons, List.mem_append] at same
    exact embeds_cons.mpr ⟨(same _ (.inl rfl)).trans read,
      ih inner (fun _ h => same _ (.inr (.inl h))),
      il later (fun _ h => same _ (.inr (.inr h)))⟩

/-- Every embedded index lies within the current physical vector. -/
theorem allocated (layout : f.embeds d = true) {i : Id} (mem : i ∈ f.ids) :
    i.index < d.length := by
  obtain ⟨node, belongs, rfl⟩ := List.mem_map.mp mem
  obtain ⟨_, read⟩ := Valid.stored layout belongs
  exact (List.getElem?_eq_some_iff.mp read).choose

/-- The only prior row changed by a child insertion is the parent. -/
structure Graft (d e : Table) (parent next : Node) : Prop where
  /-- Exact order of the new child vector. -/
  extendsParent : ∀ children, d[parent.id.index]? = some ⟨parent.addr, children⟩ →
    e[parent.id.index]? = some ⟨parent.addr, children ++ [next.id]⟩
  /-- The new vertex starts as a leaf. -/
  fresh : e[next.id.index]? = some ⟨next.addr, []⟩
  /-- Other prior rows stay in place. -/
  unchanged : ∀ i : Id, i.index < d.length → i ≠ parent.id → e[i.index]? = d[i.index]?
  /-- A single projection was appended. -/
  child : Edge (some parent.addr) next.addr

variable {parent next : Node}

theorem Graft.keep (writes : Graft d e parent next)
    (layout : f.embeds d = true) (absent : parent.id ∉ f.ids) : f.embeds e = true := by
  apply embeds_transfer layout
  intro i h
  exact writes.unchanged i (allocated layout h) (fun eq => absent (eq ▸ h))

end Forest

end Blood.Compiler.Own
