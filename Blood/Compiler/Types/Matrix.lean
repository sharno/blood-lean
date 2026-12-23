import Blood.Compiler.Types.Compare

/-! Test interface for the upstream type matrix. Sparse rows still certify
all columns since `hits` compares every column, including one past the end. -/
namespace Blood.Compiler.Types

/-- Observations of one node in the left table. -/
structure Edges where
  /-- All type children in declaration order. -/
  direct : List Nat
  /-- Only the immediate stored components. -/
  stored : List Nat
  /-- Comparison accessor including a sentinel after the last child. -/
  indexed : List Nat
  /-- Node after replacing each child ID by its position. -/
  rebuilt : Ty
deriving DecidableEq

/-- Successful steps with their column numbers in order. -/
abbrev Hits := List (Nat × Answer)

/-- One row against the entire other table. -/
structure Responses where
  /-- As written. -/
  exact : Hits
  /-- Write contexts. -/
  distinct : Hits
  /-- Read contexts. -/
  collapse : Hits
deriving DecidableEq

/-- Exported data for a pair of arenas. -/
structure Matrix where
  /-- Left arena. -/
  left : List Ty
  /-- Right arena. -/
  right : List Ty
  /-- One observation for each present left node. -/
  edges : List Edges
  /-- All steps, including an absent parent at the end. -/
  rows : List Responses

namespace Matrix

/-- Check rebuilding by supplying a fresh vector even when two children share an ID. -/
def observe (a : List Ty) (x : Nat) : Option Edges := do
  let t ← a[x]?
  let xs := t.children
  let rebuilt ← t.withChildren (List.range xs.length)
  return ⟨xs, t.stored, (List.range (xs.length + 1)).map (Ty.kid a x), rebuilt⟩

/-- Encode all outcomes. A missing column means precisely `Differ`. -/
def hits (a b : List Ty) (i : Nat) (r : Rule) : Hits :=
  (List.range (b.length + 1)).filterMap fun j =>
    let answer := step a i b j r
    if answer = .differ then none else some (j, answer)

theorem hit_iff {a b : List Ty} {i j : Nat} {r : Rule} {s : Answer} :
    (j, s) ∈ hits a b i r ↔ j ≤ b.length ∧ step a i b j r = s ∧ s ≠ .differ := by
  simp only [hits, List.mem_filterMap, List.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, valid, h⟩
    split at h
    · contradiction
    · cases h
      exact ⟨valid, rfl, by assumption⟩
  · rintro ⟨valid, eq, ne⟩
    exact ⟨j, valid, by simp [eq, ne]⟩

/-- Check both overhangs and every pairing, under all three view rules. -/
def responses (a b : List Ty) (i : Nat) : Responses :=
  ⟨hits a b i .exact, hits a b i .distinct, hits a b i .collapse⟩

/-- Exact equality to the compiler's adjacency data and comparison trace. -/
def matchesCompiler (m : Matrix) : Bool :=
  decide ((List.range m.left.length).mapM (observe m.left) = some m.edges) &&
    decide ((List.range (m.left.length + 1)).map (responses m.left m.right) = m.rows)

end Matrix
end Blood.Compiler.Types
