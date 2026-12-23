import Blood.Compiler.Signature.Search.Window

namespace Blood.Compiler.Signature.Search
open Overlap (Key)

/-- Midpoint in the same subtraction-first form used for u64. -/
def midpoint (lo hi : Nat) : Nat := lo + (hi - lo) / 2

/-- Both branches of the actual binary-search loop. A failing table
read, helper call or exhausted budget is observable. -/
def seek (ps : List ParamPath) (before : ParamPath → Option Bool) :
    Nat → Nat → Nat → Option Nat
  | fuel, lo, hi =>
    if lo < hi then
      match fuel with
      | 0 => none
      | n + 1 => do
        let mid := midpoint lo hi
        let path ← ps[mid]?
        if ← before path then seek ps before n (mid + 1) hi else seek ps before n lo mid
    else some lo

/-- Complete specification of the values used as array indices and
bounds on a non-final iteration. -/
structure Inside (lo hi : Nat) : Prop where
  /-- Midpoint is in the searched interval. -/
  lower : lo ≤ midpoint lo hi
  /-- The upper bound is exclusive. -/
  upper : midpoint lo hi < hi
  /-- Both midpoint and next lower bound are representable. -/
  fits : midpoint lo hi + 1 < 2^64
  /-- Excluding the right half. -/
  left : midpoint lo hi - lo ≤ (hi - lo) / 2
  /-- Excluding the left half. -/
  right : hi - (midpoint lo hi + 1) ≤ (hi - lo) / 2

variable {ps : List ParamPath} {p : ParamPath} {lo hi fuel : Nat}

theorem inside (test : lo < hi) (cap : hi < 2^64) : Inside lo hi := by
  constructor <;> unfold midpoint <;> omega

/-- The routine is usable for a prefix key as well as a whole path.
Only comparisons within a sorted vector have to be supplied. -/
theorem seek_exact (ordered : ps.Pairwise Le) {before : ParamPath → Option Bool}
    (spec : ∀ q ∈ ps, before q = some (decide (Before q p)))
    (width : ps.length < 2^64) (w : Window ps p lo hi)
    (enough : hi - lo < 2^fuel) :
    ∃ pos, seek ps before fuel lo hi = some pos ∧ Cut ps p pos := by
  induction fuel generalizing lo hi with
  | zero =>
    have eq : hi = lo := by have := w.order; simp at enough; omega
    subst hi
    exact ⟨lo, by simp [seek], w⟩
  | succ n ih =>
    rw [seek]
    split
    next h =>
      have valid := inside h (Nat.lt_of_le_of_lt w.within width)
      have bound := Nat.lt_of_lt_of_le valid.upper w.within
      have read := List.getElem?_eq_getElem bound
      simp only [read, Option.bind_eq_bind, Option.bind_some, spec _ (List.mem_of_getElem? read)]
      rw [Nat.pow_succ] at enough
      by_cases lt : Before ps[midpoint lo hi] p
      · rw [ite_eq_left (decide_eq_true lt)]
        exact ih (w.raise ordered read valid.upper lt) (by have := valid.right; omega)
      · rw [ite_eq_right (by simp [lt])]
        exact ih (w.lower ordered read valid.lower (.of_not_before lt)) (by have := valid.left; omega)
    next h =>
      have eq : hi = lo := Nat.le_antisymm (Nat.le_of_not_lt h) w.order
      subst hi
      exact ⟨lo, rfl, w⟩

/-- Binary search on the first hi slots, bounded by u64 width. -/
def restricted (ps : List ParamPath) (p : ParamPath) (hi : Nat) : Option Nat :=
  seek ps (fun q => some (decide (Before q p))) 64 0 hi

theorem restricted_exact (ordered : ps.Pairwise Le)
    (width : ps.length < 2^64) (window : Window ps p 0 hi) :
    ∃ pos, restricted ps p hi = some pos ∧ Cut ps p pos :=
  seek_exact ordered (fun _ _ => rfl) width window (by have := window.within; omega)

/-- Standard insertion position on the complete vector. -/
def lower (ps : List ParamPath) (p : ParamPath) := restricted ps p ps.length

theorem lower_exact (ordered : ps.Pairwise Le) (width : ps.length < 2^64)
    (p : ParamPath) : ∃ pos, lower ps p = some pos ∧ Cut ps p pos :=
  restricted_exact ordered width (full _ _)

/-- sg_path_contains with short-circuiting at the right end. -/
def contains (ps : List ParamPath) (p : ParamPath) : Option Bool := do
  let pos ← lower ps p
  if pos < ps.length then return decide ((← ps[pos]?) = p)
  return false

theorem contains_exact (ordered : ps.Pairwise Le) (width : ps.length < 2^64) (p : ParamPath) :
    contains ps p = some (decide (p ∈ ps)) := by
  obtain ⟨pos, run, cut⟩ := lower_exact ordered width p
  rw [contains, run]
  simp only [Option.bind_eq_bind, Option.bind_some, ← cut.member ordered]
  by_cases h : pos < ps.length <;> simp [h]

end Blood.Compiler.Signature.Search
