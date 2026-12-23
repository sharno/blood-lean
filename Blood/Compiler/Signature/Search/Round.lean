import Blood.Compiler.Signature.Search.Prior

namespace Blood.Compiler.Signature.Search
open Overlap (Key)

instance (m : Mode) (ps : List ParamPath) (p : ParamPath) : Decidable (Includes m ps p) :=
  decidable_of_iff ((ps.any fun q => decide (Subsumes m q p)) = true)
    (by simp [Includes])

/-- Scan the suffix for a handle, as in the source's loop with a break
value. -/
def crosses (prev : ParamPath) (j : Nat) := (prev.steps.drop j).any handle

theorem crosses_iff (prev : ParamPath) (j : Nat) :
    crosses prev j = true ↔ j < floor prev.steps := by
  rw [← Nat.not_le, floor_le]
  simp [crosses]

/-- Each round either returns or resumes with a new statically
bounded prefix and a new search position. -/
inductive Next where
  /-- The search completed. -/
  | done (answer : Bool)
  /-- Continue searching on a shorter key. -/
  | retry (length position : Nat)
deriving DecidableEq

/-- Second binary search after the suffix scan. -/
def jump (ps : List ParamPath) (p : ParamPath) (hi j : Nat) : Option Next := do
  let pos ← restricted ps (key p j) (hi - 1)
  if ps[pos]? = some (key p j) then return .done true
  if j = floor p.steps then return .done false
  return .retry j pos

/-- One iteration of the through-mode search, including the
predecessor access, common-prefix scan and early returns. -/
def round (ps : List ParamPath) (p : ParamPath) (k hi : Nat) : Option Next := do
  if hi = 0 then return .done false
  let prev ← ps[hi - 1]?
  if prev.input ≠ p.input then return .done false
  let j := shared prev p k
  if j < floor p.steps then return .done false
  if prev.steps.length = j then return .done true
  if !(crosses prev j) then return .done false
  if j ≥ k then return .done false
  jump ps p hi j

/-- A retry preserves all answers while strictly shortening the key. -/
def Correct (ps : List ParamPath) (p : ParamPath) (k : Nat) : Next → Prop
  | .done answer => answer = decide (Includes .through ps (key p k))
  | .retry n pos => n < k ∧ Cursor ps p n pos ∧
      (Includes .through ps (key p k) ↔ Includes .through ps (key p n))

variable {ps : List ParamPath} {p prev : ParamPath} {k hi : Nat}

theorem Prior.jump_ok (w : Prior ps p k hi prev) (can : Canonical .through ps)
    (width : ps.length < 2^64) (same : prev.input = p.input)
    (low : floor p.steps ≤ shared prev p k) :
    ∃ next, jump ps p hi (shared prev p k) = some next ∧ Correct ps p k next := by
  have reduced := w.reduce can low
  have lt := shorter w.lt same w.high
  have len := Nat.le_trans (shared_le prev w.high) w.high
  obtain ⟨pos, run, cut⟩ := restricted_exact can.sorted width (w.restrict can.sorted same)
  rw [jump, run]
  simp only [Option.bind_eq_bind, Option.bind_some]
  by_cases hit : key p (shared prev p k) ∈ ps
  · rw [ite_eq_left ((cut.member can.sorted).mpr hit)]
    exact ⟨_, rfl, (decide_eq_true (reduced.mpr ⟨_, hit, .refl _ _⟩)).symm⟩
  · rw [ite_eq_right (mt (cut.member can.sorted).mp hit)]
    split
    next eq =>
      rw [eq] at reduced hit
      rw [at_cutoff] at reduced
      exact ⟨_, rfl, (decide_eq_false (mt reduced.mp hit)).symm⟩
    next =>
      exact ⟨_, rfl, lt, ⟨low, len, cut, hit⟩, reduced⟩

theorem Cursor.round_ok (c : Cursor ps p k hi) (can : Canonical .through ps)
    (width : ps.length < 2^64) :
    ∃ next, round ps p k hi = some next ∧ Correct ps p k next := by
  rw [round]
  split
  next zero =>
    subst hi
    exact ⟨_, rfl, (decide_eq_false (c.cut.first (m := .through) c.missing)).symm⟩
  next nonzero =>
    have positive := Nat.pos_of_ne_zero nonzero
    obtain ⟨prev, read, before⟩ := c.cut.read positive
    have w : Prior ps p k hi prev := ⟨c, positive, read⟩
    simp only [read, Option.bind_eq_bind, Option.bind_some]
    split
    next other =>
      refine ⟨_, rfl, (decide_eq_false (p := Includes .through ps (key p k)) ?_).symm⟩
      rintro ⟨q, mem, hit⟩
      exact other (w.agree can mem hit).1
    next same =>
      have eq := Decidable.of_not_not same
      split
      next short =>
        refine ⟨_, rfl, (decide_eq_false (p := Includes .through ps (key p k)) ?_).symm⟩
        rintro ⟨q, mem, hit⟩
        exact Nat.not_lt_of_le (w.agree can mem hit).2.1 short
      next far =>
        have low := Nat.le_of_not_gt far
        split
        next full =>
          have eqPrev := equal_prev eq c.high full
          have mem := w.member
          rw [← eqPrev] at mem
          exact ⟨_, rfl, (decide_eq_true ((w.reduce can low).mpr ⟨_, mem, .refl _ _⟩)).symm⟩
        next diff =>
          split
          next no =>
            refine ⟨_, rfl, (decide_eq_false (p := Includes .through ps (key p k)) ?_).symm⟩
            intro hit
            rw [(crosses_iff _ _).mpr (w.must_cross can hit diff)] at no
            contradiction
          next =>
            rw [ite_eq_right (Nat.not_le_of_gt (shorter before eq c.high))]
            exact w.jump_ok can width eq low

end Blood.Compiler.Signature.Search
