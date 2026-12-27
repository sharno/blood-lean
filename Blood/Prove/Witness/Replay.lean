import Blood.Prove.Checked

/-! Executable replay of difference constraints from compiler/prove/witness_tests.blood.
Node and edge ordinals are u32. Lengths and indices use the natural values
of the u64 vector interface. Sums are actual signed machine words. -/
namespace Blood.Prove.Witness

/-- The constraint `value a - value b ≤ c`. -/
structure Edge where
  /-- Left variable. -/
  a : UInt32
  /-- Right variable. -/
  b : UInt32
  /-- Inclusive upper bound. -/
  c : Int64
deriving DecidableEq, Repr

/-- Only the active prefix participates in the current proof. -/
structure Graph where
  /-- The caller's storage, possibly shared by several queries. -/
  edges : List Edge
  /-- Number of available edges. -/
  active : Nat
  /-- Exclusive endpoint bound. -/
  limit : Nat
deriving Repr

/-- The proof goal is an inequality over two vertices. -/
structure Query where
  /-- Left vertex. -/
  src : UInt32
  /-- Right vertex. -/
  dst : UInt32
  /-- Requested bound. -/
  bound : Int64
deriving Repr

/-- Diagnostics are kept in the same order as WitnessErr. -/
inductive Error where
  /-- Inactive or missing edge. -/
  | edgeOutOfRange
  /-- Endpoint outside the scoped vertex set. -/
  | nodeOutOfRange
  /-- The next constraint has the wrong left vertex. -/
  | brokenChain
  /-- The running sum cannot be represented. -/
  | weightOverflow
  /-- The last vertex differs from the requested destination. -/
  | wrongDest
  /-- The nonempty path is too expensive. -/
  | boundExceeded
  /-- Zero exceeds the requested bound. -/
  | emptyBoundExceeded
  /-- A proposed cycle costs at least zero. -/
  | cycleNotNegative
  /-- A contradiction requires an edge. -/
  | cycleEmpty
  /-- The proposed cycle did not return to its start. -/
  | cycleNotClosed
deriving DecidableEq, Repr

/-- Replay reports either the exact sum and length or the first failed check. -/
inductive Verdict where
  /-- Certificate accepted. -/
  | valid (sum : Int64) (steps : Nat)
  /-- Rejected at a zero-based offset, which may equal the length. -/
  | reject (err : Error) (offset : Nat)
deriving DecidableEq, Repr

/-- State of the two mutable locals in the replay loop. -/
structure Cursor where
  /-- Last endpoint. -/
  current : UInt32
  /-- Checked prefix sum. -/
  sum : Int64
deriving DecidableEq, Repr

/-- One loop iteration. The array check is redundant when `active` was
checked up front. It keeps the operation total on arbitrary graphs. -/
def advance (g : Graph) (s : Cursor) (index : UInt32) : Except Error Cursor :=
  if index.toNat ≥ g.active then .error .edgeOutOfRange
  else match g.edges[index.toNat]? with
    | none => .error .edgeOutOfRange
    | some e =>
      if e.a.toNat ≥ g.limit || e.b.toNat ≥ g.limit then .error .nodeOutOfRange
      else if e.a != s.current then .error .brokenChain
      else match checkedAdd s.sum e.c with
        | none => .error .weightOverflow
        | some total => .ok ⟨e.b, total⟩

/-- Follow the remaining witness, then perform the final two checks. -/
def walk (g : Graph) (q : Query) (i : Nat) (s : Cursor) : List UInt32 → Verdict
  | [] =>
    if s.current != q.dst then .reject .wrongDest i
    else if s.sum > q.bound then .reject .boundExceeded i
    else .valid s.sum i
  | index :: rest =>
    match advance g s index with
    | .error err => .reject err i
    | .ok next => walk g q (i + 1) next rest

/-- Replay a scoped difference witness. Reflexivity does not consult
the vertex bound. It still requires a valid edge prefix. -/
def replay (g : Graph) (q : Query) (indices : List UInt32) : Verdict :=
  if g.active > g.edges.length then .reject .edgeOutOfRange 0
  else if indices.isEmpty then
    if q.src != q.dst then .reject .wrongDest 0
    else if 0 > q.bound then .reject .emptyBoundExceeded 0
    else .valid 0 0
  else if q.src.toNat ≥ g.limit || q.dst.toNat ≥ g.limit then .reject .nodeOutOfRange 0
  else walk g q 0 ⟨q.src, 0⟩ indices

/-- Check with the maximal u64 limit and discard error details. -/
def check (edges : List Edge) (active : Nat) (q : Query) (indices : List UInt32) : Bool :=
  match replay ⟨edges, active, 2^64 - 1⟩ q indices with
  | .valid .. => true
  | .reject .. => false

/-- Remap only the path diagnostics specific to negative cycles. -/
def cycleResult : Verdict → Verdict
  | .reject .wrongDest i => .reject .cycleNotClosed i
  | .reject .boundExceeded i => .reject .cycleNotNegative i
  | other => other

/-- Use the first active edge to choose a starting vertex and require
a return to that same vertex at cost at most minus one. -/
def cycle (g : Graph) (indices : List UInt32) : Verdict :=
  if g.active > g.edges.length then .reject .edgeOutOfRange 0
  else match indices with
    | [] => .reject .cycleEmpty 0
    | i :: rest =>
      if i.toNat ≥ g.active then .reject .edgeOutOfRange 0
      else match g.edges[i.toNat]? with
        | none => .reject .edgeOutOfRange 0
        | some e => cycleResult (replay g ⟨e.a, e.a, -1⟩ (i :: rest))

end Blood.Prove.Witness
