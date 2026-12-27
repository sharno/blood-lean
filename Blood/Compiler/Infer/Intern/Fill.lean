import Blood.Compiler.Infer.Intern.Place

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

/-- A grow reuses the hashes in the old table. A sync computes a
missing hash immediately before placing the corresponding row. -/
inductive Pass where
  /-- Reinsert the full hashed prefix. -/
  | rebuild
  /-- Index an externally appended suffix. -/
  | backfill (hash : Hash)

/-- The only distinction between the two placement ranges. -/
def Pass.prepare (f : Frame) (i : Nat) : Pass → Option Frame
  | .rebuild => some f
  | .backfill hash => do
    let row ← f.nodes[i]?
    return { f with hashes := f.hashes ++ [hash row] }

/-- Place the next count rows after an already indexed prefix. -/
def fill (pass : Pass) : Nat → Nat → Frame → Option Frame
  | _, 0, f => some f
  | i, n+1, f => do
    let current ← pass.prepare f i
    let bs ← current.placeAt ⟨i⟩
    fill pass (i+1) n { current with buckets := bs }

/-- The required cached suffix before the next placement. -/
def Pass.cached (hash : Hash) (todo : List Ty) : Pass → List UInt64
  | .rebuild => todo.map hash
  | .backfill _ => []

/-- Initial frame of either range. The caller may already have
additional rows beyond the end of this range. -/
def Pass.input (pass : Pass) (hash : Hash) (before todo more : List Ty) (bs : Buckets) : Frame :=
  ⟨before ++ (todo ++ more), before.map hash ++ pass.cached hash todo, bs⟩

/-- During a backfill the source must compute the same node hashes
as those already cached. -/
def Pass.Uses (hash : Hash) : Pass → Prop
  | .rebuild => True
  | .backfill h => h = hash

variable {pass : Pass} {todo : List Ty}

theorem Pass.prepare_eq (same : pass.Uses hash) (nodes todo more : List Ty) (row : Ty) (bs : Buckets) :
    pass.prepare (pass.input hash nodes (row :: todo) more bs) nodes.length =
      some ⟨nodes ++ row :: (todo ++ more),
        nodes.map hash ++ hash row :: pass.cached hash todo, bs⟩ := by
  cases pass with
  | rebuild => rfl
  | backfill h =>
    change h = hash at same
    subst h
    simp [prepare, input, cached]

/-- Retain unprocessed rows following the hashed prefix. -/
def Frame.withTail (f : Frame) (more : List Ty) : Frame :=
  { f with nodes := f.nodes ++ more }

/-- For either range, all old probes reach the same first occurrence
and all newly indexed keys now do too. -/
theorem Index.fill (ok : Index hash nodes bs) (same : pass.Uses hash)
    (room : (nodes ++ todo).length < bs.length) (more : List Ty) :
    ∃ after, Intern.fill pass nodes.length todo.length (pass.input hash nodes todo more bs) =
        some (table hash (nodes ++ todo) after |>.withTail more) ∧
      after.length = bs.length ∧ Index hash (nodes ++ todo) after := by
  induction todo generalizing nodes bs with
  | nil =>
    refine ⟨bs, ?_, rfl, by simpa⟩
    cases pass <;> simp [Intern.fill, Pass.input, Pass.cached, table, Frame.withTail]
  | cons row todo ih =>
    have small : nodes.length < bs.length := by simp at room; omega
    obtain ⟨mid, put, size, grown⟩ :=
      ok.placeAt small row (todo ++ more) (pass.cached hash todo)
    have nextRoom : (nodes ++ [row] ++ todo).length < mid.length := by simpa [size] using room
    obtain ⟨after, rest, len, good⟩ := ih grown nextRoom
    refine ⟨after, ?_, len.trans size, by simpa using good⟩
    rw [List.length_cons, Intern.fill, Pass.prepare_eq same]
    simp only [Option.bind_eq_bind, Option.bind_some, put]
    simpa [Pass.input, table, Frame.withTail, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using rest

end Blood.Compiler.Infer.Intern
