import Blood.Compiler.Infer.Table

/-! Physical linear probing in ir/ty.blood. An empty bucket
is a valid result. Invalid reads or exhausted fuel fail execution.
The placement proof will hold for every choice of the node hash. -/
namespace Blood.Compiler.Infer.Intern

/-- The hash need only be stable on structurally equal rows. -/
abbrev Hash := Ty → UInt64

/-- Empty bucket or an index into both the nodes and hashes vectors. -/
abbrev Buckets := List (Option TypeId)

/-- The inputs to one search. The hashes can form a strict prefix of
the nodes while an external append is being indexed. -/
structure Frame where
  /-- Caller-owned nodes. -/
  nodes : List Ty
  /-- Hashes already computed. -/
  hashes : List UInt64
  /-- Optional candidate IDs. -/
  buckets : Buckets

/-- A search checks both the cached hash and the structural key. -/
structure Key where
  /-- Complete type row. -/
  node : Ty
  /-- Hash as passed to ty_ix_probe. -/
  hash : UInt64
deriving DecidableEq

/-- Hash this node exactly once. -/
def key (hash : Hash) (row : Ty) : Key := ⟨row, hash row⟩

/-- Construct the full table view when the hashes are synchronized. -/
def table (hash : Hash) (nodes : List Ty) (buckets : Buckets) : Frame :=
  ⟨nodes, nodes.map hash, buckets⟩

/-- The two normal exits of a search. Both retain the bucket offset. -/
inductive Answer where
  /-- The first available bucket. -/
  | gap (slot : Nat)
  /-- First-use type ID and the bucket where it was stored. -/
  | found (slot : Nat) (id : TypeId)
deriving DecidableEq, Repr

/-- The physical index of the terminal bucket. -/
def Answer.slot : Answer → Nat
  | .gap i | .found i _ => i

/-- Result projected into the option returned by Blood. -/
def Answer.id : Answer → Option TypeId
  | .gap _ => none
  | .found _ id => some id

/-- A single iteration stops or advances. -/
inductive Decision where
  /-- A result was reached. -/
  | stop (answer : Answer)
  /-- Continue after a collision. -/
  | next
deriving DecidableEq, Repr

/-- Low bits of the hash, or of the incremented slot. -/
def mask (capacity n : Nat) : Nat := n &&& (capacity - 1)

/-- Read the candidate row only after the hash equality succeeds. -/
def Frame.read (f : Frame) (q : Key) (i : Nat) : Option Decision := do
  match ← f.buckets[i]? with
  | none => return .stop (.gap i)
  | some id =>
    let h ← f.hashes[id.index]?
    if h = q.hash then
      let row ← f.nodes[id.index]?
      if row = q.node then return .stop (.found i id)
    return .next

/-- One unit of fuel per physical bucket examined. -/
def Frame.walk (f : Frame) (q : Key) : Nat → Nat → Option Answer
  | 0, _ => none
  | fuel + 1, i => do
    match ← f.read q i with
    | .stop answer => return answer
    | .next => f.walk q fuel (mask f.buckets.length (i + 1))

/-- A single revolution suffices under the occupancy invariant. -/
def Frame.probe (f : Frame) (q : Key) : Option Answer :=
  f.walk q f.buckets.length (mask f.buckets.length q.hash.toNat)

/-- A duplicate preserves the old position and its original ordinal. -/
def place (bs : Buckets) (id : TypeId) : Answer → Buckets
  | .gap i => bs.set i (some id)
  | .found .. => bs

/-- Linear search also returns the first structurally equal row. -/
def linear (nodes : List Ty) (row : Ty) : Option TypeId :=
  (nodes.findIdx? (fun r => decide (r = row))).map TypeId.mk

end Blood.Compiler.Infer.Intern
