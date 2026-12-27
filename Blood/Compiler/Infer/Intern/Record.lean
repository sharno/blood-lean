import Blood.Compiler.Infer.Intern.Sync

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}
variable {ix : Storage}

/-- Indexed and unindexed rows may be followed by arbitrary external
appends without changing the lookup precondition. -/
theorem Prepared.attached (ok : Prepared hash nodes bs) :
    Attached hash nodes (storage hash nodes bs) := by
  simpa using Attached.cached ok []

/-- Record a hashed miss. If it crosses the load threshold, the
fresh hash is already in the vector when the rebuild loop begins. -/
def record (ns : List Ty) (ix : Storage) (h : UInt64) (slot idx : Nat) : Option Storage :=
  let added : Storage := ⟨ix.hashes ++ [h], ix.buckets, idx + 1⟩
  if (idx + 1) * 10 > ix.buckets.length * 7 then grow ns added (idx + 1)
  else some { added with buckets := ix.buckets.set slot (some ⟨idx⟩) }

/-- The index after a miss is ready again, including when the new
row forced growth. -/
theorem record_correct (space : nodes.length < 2^32) (ok : Prepared hash nodes bs)
    (ran : (table hash nodes bs).probe (key hash row) = some (.gap i)) :
    ∃ buckets, record (nodes ++ [row]) (storage hash nodes bs) (hash row) i nodes.length =
        some (storage hash (nodes ++ [row]) buckets) ∧ Prepared hash (nodes ++ [row]) buckets := by
  by_cases full : (nodes.length + 1) * 10 > bs.length * 7
  · have size : (nodes ++ [row]).length ≤ 2^32 := by
      rw [List.length_append, List.length_singleton]
      exact space
    obtain ⟨after, grow, chosen, good⟩ :=
      grow_correct size (Nat.le_refl _) hash [] bs (nodes ++ [row]).length
    refine ⟨after, ?_, ⟨good, chosen.fits, chosen.bounded⟩⟩
    simpa [record, storage, full] using grow
  · refine ⟨bs.set i (some ⟨nodes.length⟩), ?_, ⟨ok.insert ran, ?_, ?_⟩⟩
    · simp [record, storage, full]
    · simpa [Fits] using Nat.le_of_not_lt full
    · simpa using ok.bounded

/-- The physically observable result together with its updated index. -/
structure Result where
  /-- First-use type ID. -/
  id : TypeId
  /-- Old rows, optionally followed by the requested row. -/
  nodes : List Ty
  /-- May have been synchronized even on a hit. -/
  index : Storage

/-- The specification for structural interning. It refers only to
the first occurrence in the caller's original vector. -/
def expected (nodes : List Ty) (row : Ty) : TypeId × List Ty :=
  match linear nodes row with
  | some id => (id, nodes)
  | none => (⟨nodes.length⟩, nodes ++ [row])

/-- The caller can immediately reuse both the physical ID and the
same updated storage for another operation. -/
structure Correct (hash : Hash) (nodes : List Ty) (row : Ty) (out : Result) : Prop where
  /-- First occurrence or one append. -/
  result : (out.id, out.nodes) = expected nodes row
  /-- Index consistent with the returned table. -/
  ready : Attached hash out.nodes out.index

theorem Correct.first {out : Result} (ok : Correct hash nodes row out) :
    linear out.nodes row = some out.id := by
  obtain ⟨id, after, ix⟩ := out
  have eq := ok.result
  unfold expected at eq
  cases hit : linear nodes row with
  | none =>
    rw [hit] at eq
    cases eq
    exact linear_fresh (linear_none.mp hit)
  | some u =>
    rw [hit] at eq
    cases eq
    exact hit

end Blood.Compiler.Infer.Intern
