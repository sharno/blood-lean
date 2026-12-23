import Blood.Prove.Blocks.Data

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Stamps

/-- A step of the power-of-two growth loop. We stop before an
unrepresentable doubling. The remaining distance proves termination. -/
def grow (need cap : Nat) (pos : 0 < cap) : Nat :=
  if cap < need then
    if cap > (2^64 - 1) / 2 then need else grow need (cap * 2) (by omega)
  else cap
termination_by need - cap
decreasing_by omega

theorem grow_bound {need cap : Nat} (pos : 0 < cap) (req : need < 2^64) (cur : cap < 2^64) :
    need ≤ grow need cap pos ∧ grow need cap pos < 2^64 := by
  rw [grow]
  split
  · split
    · omega
    · exact grow_bound (by omega) req (by omega)
  · omega
termination_by need - cap
decreasing_by omega

/-- Capacity calculation used by StampBuf.alloc. A cap hint never
shortens the result below the number of requested cells. -/
def capacity (current need hint : Nat) : Nat :=
  let start := if current < 16 then 16 else current
  let cap := grow need start (by unfold start; split <;> omega)
  if hint > 0 ∧ need ≤ hint ∧ cap > hint then hint else cap

theorem capacity_bound {current need : Nat} (cur : current < 2^64) (req : need < 2^64)
    (hint : Nat) : need ≤ capacity current need hint ∧ capacity current need hint < 2^64 := by
  let start := if current < 16 then 16 else current
  have bounds : 0 < start ∧ start < 2^64 := by unfold start; split <;> omega
  have control := grow_bound bounds.1 req bounds.2
  let cap := grow need start bounds.1
  let actual := if hint > 0 ∧ need ≤ hint ∧ cap > hint then hint else cap
  change need ≤ actual ∧ actual < 2^64
  change need ≤ cap ∧ cap < 2^64 at control
  unfold actual
  split <;> omega

/-- Within the dense-solver threshold, growth respects the hint. -/
theorem capacity_hint {current need hint : Nat} (positive : 0 < hint) (within : need ≤ hint) :
    capacity current need hint ≤ hint := by
  let start := if current < 16 then 16 else current
  let cap := grow need start (by unfold start; split <;> omega)
  change (if hint > 0 ∧ need ≤ hint ∧ cap > hint then hint else cap) ≤ hint
  split <;> omega

/-- The monotone bound for cells outside the currently traversed graph
is part of the invariant since a later traversal may use them. -/
structure Ready (s : Stamps) : Prop where
  /-- The buffer's length fits the source length type. -/
  length : s.cells.length < 2^64
  /-- The zero cell value is never the current epoch. -/
  positive : 0 < s.epoch.toNat
  /-- No existing value reaches the epoch. -/
  earlier : ∀ tag : UInt32, tag ∈ s.cells → tag.toNat < s.epoch.toNat

/-- Constructor from compiler/bir/scratch.blood. -/
def empty : Stamps := ⟨[], 1⟩

theorem empty_ready : empty.Ready := ⟨by decide, by decide, by simp [empty]⟩

/-- A one-step reservation that can safely serve an entire traversal. -/
structure Issued (n : Nat) (tag : UInt32) (s : Stamps) : Prop extends s.Ready where
  /-- Every block has an addressable cell. -/
  room : n ≤ s.cells.length
  /-- A stamped cell stays below the next epoch. -/
  next : tag.toNat < s.epoch.toNat
  /-- A known stamp is fresh across the entire physical allocation. -/
  unused : ∀ i : Nat, s.cells[i]? ≠ some tag

end Stamps

end Blood.Prove.Blocks
