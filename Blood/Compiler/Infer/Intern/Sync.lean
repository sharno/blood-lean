import Blood.Compiler.Infer.Intern.Grow

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

/-- A bucket table returned by the compiler and ready for lookups. -/
structure Prepared (hash : Hash) (nodes : List Ty) (bs : Buckets) : Prop
    extends Index hash nodes bs where
  /-- Load factor at most seventy percent. -/
  fits : Fits nodes.length bs.length
  /-- Largest possible allocation for the type ordinal domain. -/
  bounded : bs.length ≤ 2^33

theorem Prepared.room (ok : Prepared hash nodes bs) : nodes.length < bs.length :=
  ok.fits.space ok.capacity.pos

/-- A legal caller can supply an unallocated index, append rows to
an indexed prefix or shrink the table below the processed count. For
a same-length replacement it must first truncate or reset the index. -/
inductive Attached (hash : Hash) : List Ty → Storage → Prop where
  /-- Initial or still scanning. -/
  | empty (nodes : List Ty) : Attached hash nodes Intern.empty
  /-- Cached prefix agrees with the body. -/
  | cached {nodes : List Ty} {bs : Buckets} (ok : Prepared hash nodes bs) (more : List Ty) :
      Attached hash (nodes ++ more) (storage hash nodes bs)
  /-- Old data is discarded before it can be accessed. -/
  | shrunk {nodes : List Ty} {ix : Storage} (shorter : nodes.length < ix.indexed) :
      Attached hash nodes ix

/-- The caller must select the corresponding lookup operation. -/
inductive Mode where
  /-- Unallocated index. -/
  | scan
  /-- Use physical buckets. -/
  | hashed
deriving DecidableEq, Repr

/-- The public limit in ir/ty.blood. -/
def linearLimit : Nat := 32

/-- Complete ty_ix_sync, including automatic reset on external shrink. -/
def sync (hash : Hash) (nodes : List Ty) (old : Storage) : Option (Mode × Storage) := do
  let n := nodes.length
  let ix := if old.indexed > n then empty else old
  if ix.buckets.length = 0 ∧ n < linearLimit then return (.scan, ix)
  if ix.indexed = n then return (.hashed, ix)
  let base ← if ix.buckets.length = 0 ∨ n * 10 > ix.buckets.length * 7 then
      grow nodes ix n else some ix
  return (.hashed, ← backfill hash nodes base)

/-- Exact representation after synchronization. -/
inductive Synced (hash : Hash) (nodes : List Ty) : Mode × Storage → Prop where
  /-- Only small tables can still be linear. -/
  | scan (small : nodes.length < linearLimit) : Synced hash nodes (.scan, empty)
  /-- Every node, including duplicates, has its cached hash. -/
  | hashed {bs : Buckets} (ok : Prepared hash nodes bs) :
      Synced hash nodes (.hashed, storage hash nodes bs)

/-- Backfill finishes the work after an optional grow. -/
def promote (hash : Hash) (ns : List Ty) (ix : Storage) : Option (Mode × Storage) := do
  let base ← grow ns ix ns.length
  return (.hashed, ← backfill hash ns base)

theorem promote_correct (size : (nodes ++ more).length ≤ 2^32) (hash : Hash) (bs : Buckets) :
    ∃ out, promote hash (nodes ++ more) (storage hash nodes bs) = some out ∧
      Synced hash (nodes ++ more) out := by
  have count : nodes.length ≤ (nodes ++ more).length := by simp
  obtain ⟨base, alloc, chosen, index⟩ := grow_correct size count hash more bs nodes.length
  obtain ⟨after, fill, len, ok⟩ := backfill_correct index (chosen.fits.space chosen.pos)
  have valid : Prepared hash (nodes ++ more) after :=
    ⟨ok, by rw [len]; exact chosen.fits, by rw [len]; exact chosen.bounded⟩
  refine ⟨_, ?_, Synced.hashed valid⟩
  unfold storage at fill ⊢
  simp only [promote, alloc, fill, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

theorem sync_empty (size : nodes.length ≤ 2^32) (hash : Hash) :
    ∃ out, sync hash nodes empty = some out ∧ Synced hash nodes out := by
  by_cases small : nodes.length < linearLimit
  · exact ⟨_, by simp [sync, empty, small], .scan small⟩
  · have pos : nodes.length ≠ 0 := by unfold linearLimit at small; omega
    have grown := promote_correct (nodes := []) (more := nodes) (by simpa) hash []
    simpa [sync, empty, storage, promote, small, Ne.symm pos] using grown

theorem sync_prefix (size : (nodes ++ more).length ≤ 2^32) (ready : Prepared hash nodes bs) :
    ∃ out, sync hash (nodes ++ more) (storage hash nodes bs) = some out ∧
      Synced hash (nodes ++ more) out := by
  have no : ¬ nodes.length > (nodes ++ more).length := by simp
  have nonzero : bs.length ≠ 0 := Nat.ne_of_gt ready.capacity.pos
  unfold sync
  simp only [storage, no, nonzero, false_and, false_or, ite_false]
  split
  · rename_i eq
    have nil : more = [] := by simpa using eq.symm
    subst more
    rw [List.append_nil]
    exact ⟨_, rfl, .hashed ready⟩
  · by_cases overloaded : (nodes ++ more).length * 10 > bs.length * 7
    · rw [ite_eq_left overloaded]
      exact promote_correct size hash bs
    · rw [ite_eq_right overloaded]
      have fits : Fits (nodes ++ more).length bs.length := Nat.le_of_not_lt overloaded
      obtain ⟨after, fill, len, ok⟩ := backfill_correct ready.toIndex (fits.space ready.capacity.pos)
      have valid : Prepared hash (nodes ++ more) after :=
        ⟨ok, by rw [len]; exact fits, by rw [len]; exact ready.bounded⟩
      refine ⟨_, ?_, Synced.hashed valid⟩
      unfold storage at fill ⊢
      simp only [Option.bind_eq_bind, Option.bind_some, fill, Option.pure_def]

theorem sync_correct {ix : Storage} (size : nodes.length ≤ 2^32) (ok : Attached hash nodes ix) :
    ∃ out, sync hash nodes ix = some out ∧ Synced hash nodes out := by
  cases ok with
  | empty => exact sync_empty size hash
  | cached ready _ => exact sync_prefix size ready
  | shrunk shorter =>
    have reset : sync hash nodes ix = sync hash nodes empty := by
      simp [sync, shorter, empty]
    rw [reset]
    exact sync_empty size hash

end Blood.Compiler.Infer.Intern
