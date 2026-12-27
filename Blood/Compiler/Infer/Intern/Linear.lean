import Blood.Compiler.Infer.Intern.Model

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

theorem linear_none : linear nodes row = none ↔ row ∉ nodes := by
  simp [linear, List.findIdx?_eq_none_iff]
  exact ⟨fun h mem => h _ mem rfl, fun absent _ mem eq => absent (eq ▸ mem)⟩

/-- Independent characterization of first use. -/
theorem linear_some : linear nodes row = some id ↔
    nodes[id.index]? = some row ∧ ∀ j < id.index, nodes[j]? ≠ some row := by
  cases id with
  | mk i =>
    unfold linear
    rw [Option.map_eq_some_iff]
    constructor
    · rintro ⟨j, found, eq⟩
      cases eq
      obtain ⟨hit, yes, before⟩ := List.findIdx?_eq_some_iff_getElem.mp found
      refine ⟨(List.getElem?_eq_getElem hit).trans (congrArg some (of_decide_eq_true yes)), ?_⟩
      intro k lt
      rw [List.getElem?_eq_getElem (Nat.lt_trans lt hit)]
      exact fun eq => before k lt (decide_eq_true (Option.some.inj eq))
    · rintro ⟨hit, earlier⟩
      obtain ⟨inside, atId⟩ := List.getElem?_eq_some_iff.mp hit
      refine ⟨i, List.findIdx?_eq_some_iff_getElem.mpr ⟨inside, decide_eq_true atId, ?_⟩, rfl⟩
      intro k lt yes
      exact earlier k lt ((List.getElem?_eq_getElem (Nat.lt_trans lt inside)).trans
        (congrArg some (of_decide_eq_true yes)))

theorem linear_hit (found : linear nodes row = some id) :
    nodes[id.index]? = some row := (linear_some.mp found).1

theorem linear_append (found : linear nodes row = some id) :
    linear (nodes ++ more) row = some id := by
  obtain ⟨hit, earlier⟩ := linear_some.mp found
  have inside := (List.getElem?_eq_some_iff.mp hit).choose
  refine linear_some.mpr ⟨(List.getElem?_append_left inside).trans hit, ?_⟩
  intro j lt
  rw [List.getElem?_append_left (Nat.lt_trans lt inside)]
  exact earlier j lt

theorem linear_fresh (absent : row ∉ nodes) :
    linear (nodes ++ [row]) row = some ⟨nodes.length⟩ := by
  refine linear_some.mpr ⟨List.getElem?_concat_length, ?_⟩
  intro j lt
  rw [List.getElem?_append_left lt]
  exact fun h => absent (List.mem_of_getElem? h)

end Blood.Compiler.Infer.Intern
