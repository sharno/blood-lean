import Blood.Compiler.Infer.Intern.Structural
import Blood.Compiler.Infer.Intern.Correct

namespace Blood.Compiler.Infer.Intern

/-- Compiler observations covering the complete constructor vocabulary. -/
structure HashVector where
  /-- Exact rows supplied to ty_node_hash. -/
  nodes : List Ty
  /-- Numeric words obtained in the same order. -/
  hashes : List UInt64

/-- One physical method call. The previous sample supplies the input
cache. The caller can change the node vector between calls. -/
structure Sample where
  /-- Variable IDs in the input rows. -/
  before : List Nat
  /-- The ID in the row being interned. -/
  query : Nat
  /-- Actual ordinal returned by Blood. -/
  id : TypeId
  /-- Variable IDs after interning. -/
  after : List Nat
  /-- All hashes, buckets and the current prefix length. -/
  cache : Storage

/-- Both vectors use only the variable constructor. -/
def Sample.nodes (x : Sample) : List Ty := x.before.map Ty.infer

/-- Project the captured result for comparison. -/
def Sample.result (x : Sample) : Result := ⟨x.id, x.after.map Ty.infer, x.cache⟩

/-- The concrete model includes the actual word hash and checked
arithmetic, with full structural equality on hits. -/
def Sample.agrees (x : Sample) (ix : Storage) : Bool :=
  match borrow Structural.hash x.nodes ix (.infer x.query) with
  | none => false
  | some out => decide (out.id = x.id ∧ out.nodes = x.after.map Ty.infer ∧ out.index = x.cache)

theorem Sample.agrees_iff (x : Sample) (ix : Storage) :
    x.agrees ix = true ↔ borrow Structural.hash x.nodes ix (.infer x.query) = some x.result := by
  unfold agrees result
  cases borrow Structural.hash x.nodes ix (.infer x.query) with
  | none => simp
  | some out => cases out; simp

/-- Transfer the previous cache invariant across an external append or
a shrink below the indexed prefix. -/
theorem carry {hash : Hash} {ns more : List Ty} {ix : Storage}
    (ok : Attached hash ns ix) (small : ix.indexed ≤ ns.length) :
    Attached hash (ns ++ more) ix := by
  cases ok with
  | empty => exact .empty _
  | cached valid extra =>
    rw [List.append_assoc]
    exact .cached valid (extra ++ more)
  | shrunk shorter => exact False.elim (Nat.not_le_of_gt shorter small)

/-- A native test uses exactly one cache for its entire transcript. -/
def Sample.replay : List Ty → Storage → List Sample → Bool
  | _, _, [] => true
  | previous, ix, x :: xs =>
    decide ((previous <+: x.nodes ∧ ix.indexed ≤ previous.length) ∨ x.nodes.length < ix.indexed) &&
    decide (x.nodes.length < 2^32) && x.agrees ix && Sample.replay x.result.nodes x.cache xs

end Blood.Compiler.Infer.Intern
