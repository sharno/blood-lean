import Blood.Prove.Blocks.Capacity
import Blood.Prove.Blocks.Effect

namespace Blood.Prove.Blocks
open Source (Environment Ref resolve)

namespace Stamps

/-- The capacity hint from compiler/prove/kernel/sssp.blood. -/
def denseLimit : Nat := 4096

/-- Growing or recycling the buffer resets every mark to zero, including
cells beyond the current active range. -/
def cleared (len : Nat) : Stamps := ⟨List.replicate len 0, 1⟩

/-- Preparation for a one-mark reservation. Growth takes priority over
a pending epoch reset. -/
def prepare (s : Stamps) (n : Nat) : Stamps :=
  if s.cells.length < n then cleared (capacity s.cells.length n denseLimit)
  else if 1 ≥ (2^32 - 1) - s.epoch.toNat then cleared s.cells.length
  else s

/-- For a one-mark reservation the new base is strictly below the
saturation threshold, even on epoch rollover. -/
def reserve (s : Stamps) (n : Nat) : UInt32 × Stamps :=
  let base := s.prepare n
  (base.epoch, { base with epoch := base.epoch + 1 })

theorem cleared_ready {len : Nat} (small : len < 2^64) : (cleared len).Ready := by
  refine ⟨by simpa [cleared] using small, by simp [cleared], ?_⟩
  intro tag member
  have : tag = 0 := (List.mem_replicate.mp member).2
  simp [this, cleared]

variable {s s' : Stamps} {n : Nat}

theorem prepare_ready (ready : s.Ready) (fits : n < 2^64) :
    (s.prepare n).Ready ∧ n ≤ (s.prepare n).cells.length ∧
      1 < (2^32 - 1) - (s.prepare n).epoch.toNat := by
  rw [prepare]
  split
  · obtain ⟨enough, cap⟩ := capacity_bound ready.length fits denseLimit
    exact ⟨cleared_ready cap, by simpa [cleared] using enough, by simp [cleared]⟩
  · rename_i enough
    split
    · exact ⟨cleared_ready ready.length, by simp [cleared]; omega, by simp [cleared]⟩
    · exact ⟨ready, by omega, by omega⟩

/-- Freshness covers the whole physical buffer, including stale cells
from a larger graph. Neither growth nor epoch rollover revives them. -/
theorem issued (ready : s.Ready) (fits : n < 2^64) :
    Issued n (s.reserve n).1 (s.reserve n).2 := by
  obtain ⟨ok, enough, room⟩ := prepare_ready ready fits
  let base := s.prepare n
  change 1 < (2^32 - 1) - base.epoch.toNat at room
  have eq : (base.epoch + 1).toNat = base.epoch.toNat + 1 := by
    rw [UInt32.toNat_add, UInt32.toNat_one, Nat.mod_eq_of_lt (by omega)]
  have strict : base.epoch.toNat < (base.epoch + 1).toNat := by omega
  refine ⟨⟨ok.length, Nat.lt_of_le_of_lt (Nat.zero_le _) strict,
      fun v hv => Nat.lt_trans (ok.earlier v hv) strict⟩, enough, strict, ?_⟩
  intro i matchMark
  have earlier := ok.earlier base.epoch (List.mem_of_getElem? matchMark)
  exact Nat.lt_irrefl _ earlier

theorem Ready.after_set {i : Nat} {tag : UInt32} (ready : s.Ready)
    (next : tag.toNat < s.epoch.toNat) (changed : s.set i tag = some s') : s'.Ready := by
  rw [set] at changed
  split at changed
  · cases changed
    refine ⟨by simpa using ready.length, ready.positive, ?_⟩
    intro x member
    obtain ⟨j, hit⟩ := List.mem_iff_getElem?.mp member
    change (s.cells.set i tag)[j]? = some x at hit
    rw [List.getElem?_set] at hit
    split at hit
    · cases hit
      exact next
    · exact ready.earlier _ (List.mem_of_getElem? hit)
  · contradiction

/-- Any step-one allocator providing fresh marks and sufficient capacity
can be substituted for the concrete stamp table implementation. -/
def Allocates (alloc : Stamps → Nat → UInt32 × Stamps) : Prop :=
  ∀ s n, s.Ready → n < 2^64 → Issued n (alloc s n).1 (alloc s n).2

theorem reserve_fresh : Allocates reserve :=
  fun _ _ ready fits => issued ready fits

end Stamps

end Blood.Prove.Blocks
