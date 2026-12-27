import Blood.Compiler.Infer.Intern.Index

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

namespace Index

/-- An externally appended duplicate is processed and hashed, while
the bucket table and every first-use ID remain unchanged. -/
theorem duplicate (ok : Index hash nodes bs) (existsRow : row ∈ nodes) :
    Index hash (nodes ++ [row]) bs := by
  refine ⟨ok.capacity, Nat.le_trans ok.occupancy (by simp), ?_, ?_⟩
  · intro i id hit
    exact Nat.lt_of_lt_of_le (ok.range hit) (by simp)
  · intro x id wanted
    have mem := List.mem_of_getElem? (linear_hit wanted)
    have old : x ∈ nodes := by
      rcases List.mem_append.mp mem with old | last
      · exact old
      · rwa [List.mem_singleton.mp last]
    exact ok.carry (ok.keeps rfl (fun h => h)) old wanted

/-- When filling the first hole, the prior probes and all their
collisions remain valid. The new row is now discoverable via the
very path that found this vacancy. -/
theorem insert (ok : Index hash nodes bs)
    (ran : (table hash nodes bs).probe (key hash row) = some (.gap i)) :
    Index hash (nodes ++ [row]) (bs.set i (some ⟨nodes.length⟩)) := by
  have empty : bs[i]? = some none := terminal ran
  have inside := (List.getElem?_eq_some_iff.mp empty).choose
  have fresh := linear_none.mp (ok.correct ran)
  let id := TypeId.mk nodes.length
  let after := bs.set i (some id)
  have kept : Keeps (table hash nodes bs) (table hash (nodes ++ [row]) after) := by
    refine ok.keeps List.length_set ?_
    intro k old hit
    have ne : i ≠ k := by
      rintro rfl
      rw [hit] at empty
      cases empty
    exact (List.getElem?_set_ne ne).trans hit
  refine ⟨by simpa using ok.capacity, ?_, ?_, ?_⟩
  · rw [used_set empty, List.length_append, List.length_singleton]
    exact Nat.add_le_add_right ok.occupancy _
  · intro k cand hit
    by_cases eq : i = k
    · subst k
      rw [List.getElem?_set_self inside] at hit
      cases hit
      simp
    · rw [List.getElem?_set_ne eq] at hit
      exact Nat.lt_of_lt_of_le (ok.range hit) (by simp)
  · intro x name wanted
    have mem := List.mem_of_getElem? (linear_hit wanted)
    rcases List.mem_append.mp mem with old | last
    · exact ok.carry kept old wanted
    · have eq := List.mem_singleton.mp last
      subst x
      have first := Option.some.inj (wanted.symm.trans (linear_fresh fresh))
      subst name
      refine ⟨i, kept.fill ran (List.getElem?_set_self inside) ?_ List.getElem?_concat_length⟩
      simp [table, key]

/-- Shared step of promotion, external backfill, growth and insertion. -/
theorem place (ok : Index hash nodes bs)
    (ran : (table hash nodes bs).probe (key hash row) = some answer) :
    Index hash (nodes ++ [row]) (Intern.place bs ⟨nodes.length⟩ answer) := by
  cases answer with
  | gap => exact ok.insert ran
  | found _ _ =>
    have hit := ok.correct ran
    exact ok.duplicate (List.mem_of_getElem? (linear_hit hit))

end Index
end Blood.Compiler.Infer.Intern
