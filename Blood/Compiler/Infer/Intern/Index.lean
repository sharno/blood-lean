import Blood.Compiler.Infer.Intern.Linear
import Blood.Compiler.Infer.Intern.Replay

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

/-- A bucket table for the indexed prefix. Duplicate rows in the
prefix have one shared first-use ID. There may be unrelated extra rows
in the caller's physical vector, which backfill will handle in order. -/
structure Index (hash : Hash) (rows : List Ty) (bs : Buckets) : Prop where
  /-- Bucket arithmetic and wraparound. -/
  capacity : Capacity bs.length
  /-- At most one slot consumed per processed node. -/
  occupancy : used bs ≤ rows.length
  /-- Every candidate has already been processed. -/
  range : ∀ {i : Nat} {id : TypeId}, bs[i]? = some (some id) → id.index < rows.length
  /-- Every existing key stops at the first physical occurrence. -/
  find : ∀ {row : Ty} {id : TypeId}, linear rows row = some id →
    ∃ i, (table hash rows bs).probe (key hash row) = some (.found i id)

/-- No probes can encounter a candidate before the first insertion. -/
theorem Index.empty (hash : Hash) (capacity : Capacity n) :
    Index hash [] (List.replicate n none) := by
  refine ⟨by simpa, by simp [used], ?_, ?_⟩
  · intro i id hit
    simp [List.getElem?_replicate] at hit
  · intro row id hit
    contradiction

theorem Index.readable (ok : Index hash nodes bs) : Readable (table hash nodes bs) := by
  intro i id cand
  have bound := ok.range cand
  exact ⟨bound, by simpa [table]⟩

/-- On a hit the reported key comes from the exact candidate row.
Together with completeness this forces the first-use result. -/
theorem Index.correct (ok : Index hash nodes bs)
    (ran : (table hash nodes bs).probe (key hash row) = some answer) :
    linear nodes row = answer.id := by
  cases expected : linear nodes row with
  | some id =>
    obtain ⟨_, hit⟩ := ok.find expected
    cases hit.symm.trans ran
    rfl
  | none =>
    cases answer with
    | gap => rfl
    | found i id =>
      have hit : nodes[id.index]? = some row := (terminal ran).2.2
      exact False.elim (linear_none.mp expected (List.mem_of_getElem? hit))

/-- A successful probe with no present key stops at an actual hole.
A failed physical read would not be such an answer. -/
theorem Index.search (ok : Index hash nodes bs) (room : nodes.length < bs.length) (row : Ty) :
    ∃ answer, (table hash nodes bs).probe (key hash row) = some answer ∧
      linear nodes row = answer.id := by
  obtain ⟨a, ran⟩ := total ok.capacity ok.readable (Nat.lt_of_le_of_lt ok.occupancy room)
    (key hash row)
  exact ⟨a, ran, ok.correct ran⟩

/-- A parallel extension can append hashes or nodes independently.
Each previously occupied slot still sees the same two entries. -/
theorem Index.keeps (ok : Index hash nodes bs) {after : Buckets}
    (length : after.length = bs.length)
    (same : ∀ {i : Nat} {id : TypeId}, bs[i]? = some (some id) → after[i]? = some (some id)) :
    Keeps (table hash nodes bs) (table hash (nodes ++ more) after) := by
  refine ⟨length, ?_⟩
  intro i id hit
  have bound := ok.range hit
  refine ⟨same hit, ?_, List.getElem?_append_left bound⟩
  simp only [table, List.map_append]
  exact List.getElem?_append_left (by simpa)

theorem Index.carry (ok : Index hash nodes bs) {after : Buckets}
    (kept : Keeps (table hash nodes bs) (table hash (nodes ++ more) after))
    (old : row ∈ nodes) (wanted : linear (nodes ++ more) row = some id) :
    ∃ i, (table hash (nodes ++ more) after).probe (key hash row) = some (.found i id) := by
  cases h : linear nodes row with
  | none => exact False.elim (linear_none.mp h old)
  | some prior =>
    have eq := Option.some.inj ((linear_append (more := more) h).symm.trans wanted)
    subst id
    obtain ⟨i, hit⟩ := ok.find h
    exact ⟨i, kept.found hit⟩

end Blood.Compiler.Infer.Intern
