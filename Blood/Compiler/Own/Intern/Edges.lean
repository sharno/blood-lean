import Blood.Compiler.Own.Table

/-! The intern table grows at the end of the path vector. Roots are
empty chains. Child insertion always appends one step, so all direct
siblings have exactly the same depth. -/
namespace Blood.Compiler.Own
open Overlap (Key aliases)

/-- The path constructed by own_path_child. -/
def Address.project (p : Address) (x : Key) : Address := ⟨p.root, p.steps ++ [x]⟩

theorem Address.above_project (p : Address) (x : Key) : p.Above (p.project x) := by
  refine ⟨⟨rfl, ⟨[x], rfl⟩⟩, ?_⟩
  intro h
  have := h.2.length_le
  simp [project] at this
  omega

/-- Immediate edges of the trie, including the root level. -/
def Edge : Option Address → Address → Prop
  | none, a => a.steps = []
  | some p, a => ∃ x, a = p.project x

/-- All sibling chains have the same length, including distinct roots. -/
theorem Edge.depth {p : Option Address} {a : Address} (ok : Edge p a) :
    a.steps.length = (p.map fun x => x.steps.length + 1).getD 0 := by
  cases p with
  | none => simp [show a.steps = [] from ok]
  | some b =>
    obtain ⟨s, rfl⟩ := ok
    simp [Address.project]

theorem Edge.incomparable {p : Option Address} {a b : Address} (left : Edge p a)
    (right : Edge p b) (ne : a ≠ b) : a.Incomparable b := by
  have len := left.depth.trans right.depth.symm
  constructor
  · intro h
    exact ne (h.antisymm ⟨h.1.symm, by rw [h.2.eq_of_length len]; exact List.prefix_refl _⟩)
  · intro h
    apply ne
    apply Address.Covers.antisymm _ h
    exact ⟨h.1.symm, by rw [h.2.eq_of_length len.symm]; exact List.prefix_refl _⟩

namespace Forest

/-- All immediate edges of this forest are one-step projections, or
an empty chain at the top level. -/
def Linked (parent : Option Address) : Forest → Prop
  | .nil => True
  | .cons n sub rest =>
    Edge parent n.addr ∧ sub.Linked (some n.addr) ∧ rest.Linked parent

/-- The addresses listed by the logical forest in preorder. -/
def addresses (f : Forest) := f.nodes.map Node.addr

@[simp] theorem addresses_cons (m : Node) (sub rest : Forest) :
    (cons m sub rest).addresses = m.addr :: (sub.addresses ++ rest.addresses) := by
  simp [addresses, nodes]

variable {p : Option Address} {f : Forest} {a : Address} {n : Node}

theorem Linked.below (links : f.Linked (some a)) (mem : n ∈ f.nodes) :
    a.Above n.addr := by
  induction f generalizing a with
  | nil => cases mem
  | cons m sub rest ih il =>
    obtain ⟨⟨step, eq⟩, inner, later⟩ := links
    have direct : a.Above m.addr := eq.symm ▸ a.above_project step
    simp only [nodes, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | child | other
    · exact direct
    · have down := ih inner child
      exact ⟨direct.1.trans down.1, fun h => direct.2 (down.1.trans h)⟩
    · exact il later other

/-- A fresh sibling is incomparable to every node in the other trees. -/
theorem Linked.apart (links : f.Linked p) (edge : Edge p a) (fresh : a ∉ f.addresses)
    (mem : n ∈ f.nodes) : a.Incomparable n.addr := by
  induction f with
  | nil => cases mem
  | cons m sub rest _ il =>
    obtain ⟨root, inner, later⟩ := links
    simp only [addresses_cons, List.mem_cons, List.mem_append, not_or] at fresh
    have direct := edge.incomparable root fresh.1
    simp only [nodes, List.mem_cons, List.mem_append] at mem
    rcases mem with rfl | child | other
    · exact direct
    · exact (direct.symm.descend (inner.below child).1).symm
    · exact il later fresh.2.2 other

/-- Local edges and global key uniqueness imply the global prefix
hypothesis required by the Euler proof. -/
theorem Linked.shaped (links : f.Linked p) (unique : f.addresses.Nodup) :
    f.shaped = true := by
  induction f generalizing p with
  | nil => rfl
  | cons m sub rest ih il =>
    obtain ⟨root, inner, later⟩ := links
    rw [addresses_cons, List.nodup_cons, List.nodup_append, List.mem_append, not_or] at unique
    exact shaped_cons.mpr ⟨ih inner unique.2.1, il later unique.2.2.1,
      fun _ => inner.below, fun _ => later.apart root unique.1.2⟩

end Forest

end Blood.Compiler.Own
