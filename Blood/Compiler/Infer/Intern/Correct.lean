import Blood.Compiler.Infer.Intern.Record

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}
variable {ix : Storage} {out : Result}

/-- A hit returns the cached ID. Only a miss reaches the physical
push and the corresponding index update. -/
def hashed (hash : Hash) (nodes : List Ty) (ix : Storage) (row : Ty) : Option Result := do
  let q := key hash row
  let answer ← (Frame.mk nodes ix.hashes ix.buckets).probe q
  match answer with
  | .found _ id => return ⟨id, nodes, ix⟩
  | .gap slot =>
    let after := nodes ++ [row]
    let added ← record after ix q.hash slot nodes.length
    return ⟨⟨nodes.length⟩, after, added⟩

/-- The borrowed entry point preserves first-use numbering in both
modes. The owner of the type table checks space before calling it. -/
def borrow (hash : Hash) (nodes : List Ty) (ix : Storage) (row : Ty) : Option Result := do
  let (mode, current) ← sync hash nodes ix
  match mode with
  | .scan =>
    match linear nodes row with
    | some id => return ⟨id, nodes, current⟩
    | none => return ⟨⟨nodes.length⟩, nodes ++ [row], current⟩
  | .hashed => hashed hash nodes current row

theorem hashed_correct (space : nodes.length < 2^32) (ok : Prepared hash nodes bs) (row : Ty) :
    ∃ out, hashed hash nodes (storage hash nodes bs) row = some out ∧
      Correct hash nodes row out := by
  obtain ⟨answer, ran, exactId⟩ := ok.search ok.room row
  have probe : (Frame.mk nodes (storage hash nodes bs).hashes
      (storage hash nodes bs).buckets).probe (key hash row) = some answer := ran
  cases answer with
  | gap i =>
    obtain ⟨after, put, next⟩ := record_correct space ok ran
    refine ⟨⟨⟨nodes.length⟩, nodes ++ [row], storage hash (nodes ++ [row]) after⟩, ?_,
      ⟨?_, next.attached⟩⟩
    · simp only [hashed, probe, Option.bind_eq_bind, Option.bind_some]
      rw [show (key hash row).hash = hash row from rfl, put]
      rfl
    · rw [expected, exactId]; rfl
  | found i id =>
    refine ⟨⟨id, nodes, storage hash nodes bs⟩, ?_, ⟨?_, ok.attached⟩⟩
    · simp [hashed, probe]
    · rw [expected, exactId]; rfl

/-- A fully synchronized index is obtained internally, never assumed
of the caller. The general theorem even allows external duplicate rows. -/
theorem borrow_correct (space : nodes.length < 2^32) (ok : Attached hash nodes ix) (row : Ty) :
    ∃ out, borrow hash nodes ix row = some out ∧ Correct hash nodes row out := by
  obtain ⟨_, ran, synced⟩ := sync_correct (Nat.le_of_lt space) ok
  cases synced with
  | scan small =>
    cases hit : linear nodes row with
    | none =>
      refine ⟨⟨⟨nodes.length⟩, nodes ++ [row], empty⟩, ?_, ⟨?_, .empty _⟩⟩
      · simp [borrow, ran, hit]
      · simp [expected, hit]
    | some id =>
      refine ⟨⟨id, nodes, empty⟩, ?_, ⟨?_, .empty _⟩⟩
      · simp [borrow, ran, hit]
      · simp [expected, hit]
  | hashed ready =>
    obtain ⟨result, done, good⟩ := hashed_correct space ready row
    exact ⟨result, by simp [borrow, ran, done], good⟩

theorem Correct.representable (ok : Correct hash nodes row out) (space : nodes.length < 2^32) :
    out.id.index < 2^32 ∧ out.nodes.length ≤ 2^32 := by
  obtain ⟨t, next, jx⟩ := out
  have eq := ok.result
  unfold expected at eq
  cases hit : linear nodes row with
  | none =>
    rw [hit] at eq
    cases eq
    exact ⟨space, by simp; omega⟩
  | some u =>
    rw [hit] at eq
    cases eq
    exact ⟨Nat.lt_trans (List.getElem?_eq_some_iff.mp (linear_hit hit)).choose space, Nat.le_of_lt space⟩

/-- A hit can update the cache. Interning the same row again still
returns the identical physical ID and leaves the nodes alone. -/
theorem Correct.again (ok : Correct hash nodes row out) (space : out.nodes.length < 2^32) :
    ∃ jx, borrow hash out.nodes out.index row = some ⟨out.id, out.nodes, jx⟩ ∧
      Attached hash out.nodes jx := by
  obtain ⟨⟨id, ns, jx⟩, ran, next⟩ := borrow_correct space ok.ready row
  have eq := next.result
  rw [expected, ok.first] at eq
  cases eq
  exact ⟨_, ran, next.ready⟩

end Blood.Compiler.Infer.Intern
