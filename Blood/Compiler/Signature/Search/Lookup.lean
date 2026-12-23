import Blood.Compiler.Signature.Search.Round

namespace Blood.Compiler.Signature.Search
open Overlap (Key)

/-- Fuel counts calls to the round, including the terminal one.
A successful lookup can retry at most p.steps.length times. -/
def loop (ps : List ParamPath) (p : ParamPath) : Nat → Nat → Nat → Option Bool
  | 0, _, _ => none
  | fuel + 1, k, hi => do
    match ← round ps p k hi with
    | .done answer => return answer
    | .retry j next => loop ps p fuel j next

/-- Core of sg_path_subsumed_at for both modes. -/
def atPosition (m : Mode) (ps : List ParamPath) (p : ParamPath) (pos : Nat) : Option Bool := do
  if ps[pos]? = some p then return true
  if pos = 0 then return false
  match m with
  | .plain => return decide (Covers (← ps[pos - 1]?) p)
  | .through => loop ps p (p.steps.length + 1) p.steps.length pos

/-- Search the actual canonical set, without enumerating its prefixes. -/
def subsumed (m : Mode) (ps : List ParamPath) (p : ParamPath) : Option Bool := do
  let pos ← lower ps p
  atPosition m ps p pos

variable {ps : List ParamPath} {p : ParamPath} {k pos fuel : Nat} {m : Mode}

/-- Termination and correctness of the repeated prefix searches. -/
theorem loop_exact (can : Canonical .through ps) (width : ps.length < 2^64)
    (cursor : Cursor ps p k pos) (enough : k < fuel) :
    loop ps p fuel k pos = some (decide (Includes .through ps (key p k))) := by
  induction fuel generalizing k pos with
  | zero => omega
  | succ n ih =>
    obtain ⟨next, ran, correct⟩ := cursor.round_ok can width
    rw [loop, ran]
    cases next with
    | done answer => exact congrArg some correct
    | retry j next =>
      obtain ⟨smaller, active, reduced⟩ := correct
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ih active (by omega)]
      simp only [reduced]

theorem atPosition_exact (can : Canonical m ps) (width : ps.length < 2^64)
    (cut : Cut ps p pos) :
    atPosition m ps p pos = some (decide (Includes m ps p)) := by
  unfold atPosition
  by_cases mem : p ∈ ps
  · rw [ite_eq_left ((cut.member can.sorted).mpr mem),
      decide_eq_true (show Includes m ps p from ⟨_, mem, .refl _ _⟩)]
    rfl
  · rw [ite_eq_right (mt (cut.member can.sorted).mp mem)]
    split
    next h =>
      subst pos
      rw [decide_eq_false (cut.first mem)]
      rfl
    next h =>
      cases m with
      | plain =>
        obtain ⟨prev, read, _⟩ := cut.read (Nat.pos_of_ne_zero h)
        simp only [read, Option.bind_eq_bind, Option.bind_some,
          cut.plain_iff can mem read (Nat.pos_of_ne_zero h)]
        rfl
      | through =>
        have cursor : Cursor ps p p.steps.length pos :=
          ⟨floor_length _, Nat.le_refl _, by rw [key_full]; exact cut, by rw [key_full]; exact mem⟩
        simpa only [key_full] using loop_exact can width cursor (Nat.lt_succ_self _)

/-- The optimized membership test is equivalent to existential search
over every path, with a different subsumption relation in each mode. -/
theorem exact_search (can : Canonical m ps) (width : ps.length < 2^64) (p : ParamPath) :
    subsumed m ps p = some (decide (Includes m ps p)) := by
  obtain ⟨pos, run, cut⟩ := lower_exact can.sorted width p
  rw [subsumed, run]
  exact atPosition_exact can width cut

end Blood.Compiler.Signature.Search
