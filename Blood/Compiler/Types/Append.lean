import Blood.Compiler.Types.Copy

namespace Blood.Compiler.Types.Arena

variable {δ : Type} {a : Arena δ}

/-- Append a complete table behind a preexisting prefix, preserving
the slot environment. Every old row moves by exactly the prefix length. -/
def relocate (a : Arena δ) (before : List Ty) : Arena δ :=
  ⟨before ++ a.nodes.map (Ty.remap (before.length + ·)), a.name⟩

theorem relocate_copy (valid : Closed a.nodes) (before : List Ty) :
    Copy a (a.relocate before) (fun i => i < a.nodes.length) (before.length + ·) := by
  constructor
  · intro i lt
    refine ⟨a.nodes[i], List.getElem?_eq_getElem lt, ?_⟩
    simp [relocate, lt]
  · exact fun _ _ _ src => (valid _ (List.mem_of_getElem? src)).2
  · exact fun _ _ _ _ => rfl

theorem relocate_closed (valid : Closed a.nodes) {before : List Ty} (initial : Closed before) :
    Closed (a.relocate before).nodes := by
  intro n mem
  simp only [relocate, List.mem_append, List.mem_map, List.length_append,
    List.length_map] at mem ⊢
  rcases mem with prev | ⟨p, here, rfl⟩
  · obtain ⟨done, kids⟩ := initial n prev
    exact ⟨done, fun i child => Nat.lt_of_lt_of_le (kids i child) (Nat.le_add_right ..)⟩
  · obtain ⟨done, kids⟩ := valid p here
    constructor
    · cases p <;> exact done
    · rw [Ty.remap_children]
      intro i child
      obtain ⟨j, present, rfl⟩ := List.mem_map.mp child
      exact Nat.add_lt_add_left (kids j present) _

end Blood.Compiler.Types.Arena
