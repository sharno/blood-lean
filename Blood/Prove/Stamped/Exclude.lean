import Blood.Prove.Stamped.Validity

namespace Blood.Prove.Stamped
open Numeric

/-- A disequality can delete an endpoint but cannot represent a hole
in the middle of an interval. -/
inductive Change where
  /-- Keep both endpoints. -/
  | same
  /-- The sole value is excluded. -/
  | empty
  /-- Delete the lower endpoint. -/
  | raiseLow
  /-- Delete the upper endpoint. -/
  | lowerHigh
deriving DecidableEq, Repr

/-- Select the precise edit for a forbidden integer. -/
def exclude (r : Range) (k : Int) : Change :=
  if r.lo = k ∧ r.hi = k then .empty
  else if r.lo = k then .raiseLow
  else if r.hi = k then .lowerHigh
  else .same

/-- Apply the edit using unbounded arithmetic. -/
def Change.interval (r : Range) : Change → Option Range
  | .empty => none
  | .raiseLow => some { r with lo := r.lo + 1 }
  | .lowerHigh => some { r with hi := r.hi - 1 }
  | .same => some r

/-- Record whether a solver needs to revisit the span. -/
def Change.answer (r : Range) : Change → NeResult
  | .empty => .conflict
  | .raiseLow => .narrowed (Range.encode { r with lo := r.lo + 1 })
  | .lowerHigh => .narrowed (Range.encode { r with hi := r.hi - 1 })
  | .same => .same

/-- Recover the resulting set of values, given the original range. -/
def NeResult.apply (original : Range) : NeResult → Option Range
  | .conflict => none
  | .narrowed span => span.decode
  | .same => some original

variable {r q c : Range} {k v : Int}

theorem exclude_bounds (good : r.Good)
    (eq : (exclude r k).interval r = some q) :
    q.Good ∧ q.fmt = r.fmt ∧
    (r.Holds q.lo ∧ q.lo ≠ k) ∧ (r.Holds q.hi ∧ q.hi ≠ k) := by
  simp only [exclude, Range.Good, Range.Holds] at *
  split at eq
  · contradiction
  split at eq
  · cases eq
    exact ⟨by dsimp; omega, rfl, by dsimp; omega⟩
  split at eq
  · cases eq
    exact ⟨by dsimp; omega, rfl, by dsimp; omega⟩
  cases eq
  exact ⟨good, rfl, by omega⟩

theorem exclude_keeps (member : r.Holds v) (ne : v ≠ k) :
    ∃ q, (exclude r k).interval r = some q ∧ q.Holds v := by
  simp only [exclude, Range.Holds] at *
  split
  · omega
  split
  · exact ⟨_, rfl, by dsimp; omega⟩
  split
  · exact ⟨_, rfl, by dsimp; omega⟩
  exact ⟨_, rfl, member⟩

theorem exclude_empty (good : r.Good) :
    (exclude r k).interval r = none ↔ ¬∃ x, r.Holds x ∧ x ≠ k := by
  constructor
  · rintro no ⟨x, member, ne⟩
    obtain ⟨q, h, _⟩ := exclude_keeps member ne
    rw [no] at h
    contradiction
  · intro no
    cases eq : (exclude r k).interval r with
    | none => rfl
    | some q => exact False.elim (no ⟨q.lo, (exclude_bounds good eq).2.2.1⟩)

/-- Both endpoints of the surviving hull occur in the actual set difference.
Thus no smaller interval can cover all the surviving values. -/
theorem exclude_least (good : r.Good) (eq : (exclude r k).interval r = some q)
    (covers : ∀ x, r.Holds x → x ≠ k → c.Holds x) (member : q.Holds v) : c.Holds v := by
  obtain ⟨_, _, ⟨lo, nl⟩, ⟨hi, nh⟩⟩ := exclude_bounds good eq
  exact ⟨Int.le_trans (covers _ lo nl).1 member.1, Int.le_trans member.2 (covers _ hi nh).2⟩

theorem exclude_answer (good : r.Good) (k : Int) :
    ((exclude r k).answer r).apply r = (exclude r k).interval r := by
  cases h : exclude r k with
  | same | empty => rfl
  | raiseLow =>
    exact decode_encode (r := { r with lo := r.lo + 1 })
      (exclude_bounds good (k := k) (by rw [h]; rfl)).1
  | lowerHigh =>
    exact decode_encode (r := { r with hi := r.hi - 1 })
      (exclude_bounds good (k := k) (by rw [h]; rfl)).1

end Blood.Prove.Stamped
