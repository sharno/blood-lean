import Blood.Prove.Blocks.Data

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

/-- Immutable arguments to dom_between_with. The entries of a row are
predecessors, so following one proceeds against the direction of the edge. -/
structure Query where
  /-- Number of vertices in the graph. -/
  count : Nat
  /-- Boundaries of contiguous rows. -/
  offsets : List UInt32
  /-- One source vertex per edge. -/
  sources : List UInt32
  /-- A boundary to exclude from the traversal. -/
  stop : Option Nat
  /-- The vertex at which to start. -/
  target : Nat
deriving Repr, DecidableEq

namespace Query

/-- A row can be empty. Sharing and unused buffer capacity are legal. -/
structure Valid (g : Query) : Prop where
  /-- Sufficient for the checked increment of any vertex. -/
  fits : g.count < 2^64
  /-- The two boundaries for every allocated vertex are ordered and present. -/
  rows : ∀ v, v < g.count → ∃ a b : UInt32, g.offsets[v]? = some a ∧
    g.offsets[v+1]? = some b ∧ a.toNat ≤ b.toNat ∧ b.toNat ≤ g.sources.length
  /-- All stored block identifiers are in range. -/
  vertices : ∀ p : UInt32, p ∈ g.sources → p.toNat < g.count

/-- The input graph contains the edge p → v at some physical position.
This definition does not run the scan. -/
def Edge (g : Query) (p v : Nat) : Prop :=
  v < g.count ∧ ∃ (a b : UInt32) (i : Nat) (source : UInt32),
    g.offsets[v]? = some a ∧ g.offsets[v+1]? = some b ∧
    a.toNat ≤ i ∧ i < b.toNat ∧ g.sources[i]? = some source ∧ source.toNat = p

/-- Nonempty paths to the target that do not pass through the stop
vertex on the way. In a cycle the target itself can be visited. -/
inductive Between (g : Query) : Nat → Prop where
  /-- A direct predecessor. -/
  | direct {p} (edge : g.Edge p g.target) (keep : g.stop ≠ some p) : Between g p
  /-- One more backward step. -/
  | step {p v} (prior : Between g v) (edge : g.Edge p v) (keep : g.stop ≠ some p) :
      Between g p

/-- Range boundaries computed by the checked source expressions. -/
def indices (g : Query) (v : Nat) : Option (List Nat) := do
  let low ← g.offsets[v]?
  guard (v + 1 < 2^64)
  let high ← g.offsets[v+1]?
  return List.range' low.toNat (high.toNat - low.toNat)

/-- Read one predecessor and widen it exactly. -/
def predAt (g : Query) (i : Nat) : Option Nat := g.sources[i]?.map UInt32.toNat

/-- A successful scan inspects exactly the physical entries for the
mathematical predecessors of the vertex. -/
structure Row (g : Query) (v : Nat) (is : List Nat) : Prop where
  /-- Physical interval read from both offsets. -/
  bounds : g.indices v = some is
  /-- No out-of-bounds edge or block identifier. -/
  valid : ∀ i ∈ is, ∃ p, g.predAt i = some p ∧ p < g.count
  /-- Equality of the two edge descriptions in both directions. -/
  edges : ∀ p, g.Edge p v ↔ ∃ i ∈ is, g.predAt i = some p

variable {g : Query} {v p : Nat}

theorem Valid.row (ok : g.Valid) (block : v < g.count) : ∃ is, g.Row v is := by
  obtain ⟨a, b, lo, hi, sorted, upper⟩ := ok.rows v block
  have fits := ok.fits
  let is := List.range' a.toNat (b.toNat - a.toNat)
  have entry (i : Nat) : i ∈ is ↔ a.toNat ≤ i ∧ i < b.toNat := by
    rw [List.mem_range'_1, Nat.add_sub_of_le sorted]
  refine ⟨is, ?_, ?_, ?_⟩
  · simp [indices, guard, lo, hi, show v + 1 < 2^64 by omega, is]
  · intro i member
    have h := (entry i).mp member
    have inside := Nat.lt_of_lt_of_le h.2 upper
    exact ⟨g.sources[i].toNat, by simp [predAt, List.getElem?_eq_getElem inside],
      ok.vertices _ (List.getElem_mem inside)⟩
  · intro x
    constructor
    · rintro ⟨_, a', b', i, src, la, hb, lower, higher, read, rfl⟩
      rw [lo] at la
      rw [hi] at hb
      cases la
      cases hb
      exact ⟨i, (entry i).mpr ⟨lower, higher⟩, by simp [predAt, read]⟩
    · rintro ⟨i, mem, read⟩
      obtain ⟨lower, higher⟩ := (entry i).mp mem
      obtain ⟨src, hit, eq⟩ := Option.map_eq_some_iff.mp read
      exact ⟨block, a, b, i, src, lo, hi, lower, higher, hit, eq⟩

theorem Edge.source (ok : g.Valid) (e : g.Edge p v) : p < g.count := by
  obtain ⟨_, _, _, _, src, _, _, _, _, read, rfl⟩ := e
  exact ok.vertices src (List.mem_of_getElem? read)

theorem Between.bound (ok : g.Valid) (h : g.Between p) : p < g.count := by
  cases h with
  | direct e _ | step _ e _ => exact e.source ok

theorem Between.not_stop (h : g.Between p) : g.stop ≠ some p := by
  cases h with
  | direct _ kept | step _ _ kept => exact kept

theorem Between.target_in_range (h : g.Between p) : g.target < g.count := by
  induction h with
  | direct edge _ => exact edge.1
  | step _ _ _ ih => exact ih

end Query

end Blood.Prove.Blocks
