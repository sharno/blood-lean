import Blood.Compiler.Infer.Intern.Capacity
import Blood.Compiler.Infer.Intern.Fill

namespace Blood.Compiler.Infer.Intern

variable {hash : Hash} {nodes more : List Ty} {bs : Buckets} {row other : Ty}
  {id : TypeId} {f g : Frame} {q : Key} {i j n : Nat} {answer : Answer}

/-- Physical storage at a public boundary. During a range loop,
Frame records temporary departures from this counter alignment. -/
structure Storage where
  /-- Hashes, in physical type order. -/
  hashes : List UInt64
  /-- An empty vector denotes linear mode. -/
  buckets : Buckets
  /-- Length of the processed prefix. -/
  indexed : Nat
deriving DecidableEq, Repr

/-- Default constructor. -/
def empty : Storage := ⟨[], [], 0⟩

/-- Restore all three physical columns of a synchronized index. -/
def storage (hash : Hash) (nodes : List Ty) (bs : Buckets) : Storage :=
  ⟨nodes.map hash, bs, nodes.length⟩

/-- A grow disregards old bucket positions and places every cached
row in ordinal order. The count can lag the hash vector during a call. -/
def grow (nodes : List Ty) (ix : Storage) (count : Nat) : Option Storage := do
  let cap ← choose count 29 16
  let after ← fill .rebuild 0 ix.hashes.length ⟨nodes, ix.hashes, List.replicate cap none⟩
  return { ix with buckets := after.buckets }

/-- Unprocessed physical rows can follow the prefix. Rebuilding only
consumes the hashes already present and reserves room for count entries. -/
theorem grow_correct (fits : n ≤ 2^32) (count : nodes.length ≤ n) (hash : Hash)
    (more : List Ty) (bs : Buckets) (indexed : Nat) :
    ∃ after, grow (nodes ++ more) ⟨nodes.map hash, bs, indexed⟩ n =
        some ⟨nodes.map hash, after, indexed⟩ ∧
      Chosen n after.length ∧ Index hash nodes after := by
  obtain ⟨cap, chosen, proof⟩ := capacity fits
  have start := Index.empty hash proof.toCapacity
  have room : ([] ++ nodes).length < (List.replicate cap (none : Option TypeId)).length := by
    simpa using Nat.lt_of_le_of_lt count (proof.fits.space proof.pos)
  obtain ⟨after, ran, len, ok⟩ := start.fill (pass := .rebuild) trivial room more
  refine ⟨after, ?_, by rw [len, List.length_replicate]; exact proof, by simpa⟩
  simp only [Pass.input, Pass.cached, List.nil_append, List.map_nil, List.length_nil] at ran
  simp [grow, chosen, ran, Frame.withTail, table]

/-- Fill the remaining positions in an existing sufficiently large
table, appending one hash before each placement. -/
def backfill (hash : Hash) (ns : List Ty) (ix : Storage) : Option Storage := do
  let f ← fill (.backfill hash) ix.indexed (ns.length - ix.indexed) ⟨ns, ix.hashes, ix.buckets⟩
  return ⟨f.hashes, f.buckets, ns.length⟩

theorem backfill_correct (ok : Index hash nodes bs) (room : (nodes ++ more).length < bs.length) :
    ∃ after, backfill hash (nodes ++ more) (storage hash nodes bs) =
        some (storage hash (nodes ++ more) after) ∧
      after.length = bs.length ∧ Index hash (nodes ++ more) after := by
  obtain ⟨after, ran, len, good⟩ := ok.fill (pass := .backfill hash) rfl room []
  refine ⟨after, ?_, len, good⟩
  simp only [Pass.input, Pass.cached, List.append_nil] at ran
  simp only [backfill, storage, List.length_append, Nat.add_sub_cancel_left, ran, Frame.withTail,
    table, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

end Blood.Compiler.Infer.Intern
