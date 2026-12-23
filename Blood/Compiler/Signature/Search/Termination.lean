import Blood.Compiler.Signature.Search.Lookup
import Blood.Compiler.Signature.Search.Total

namespace Blood.Compiler.Signature.Search

variable {ps : List ParamPath} {p : ParamPath} {hi k j n : Nat}

/-- Termination uses no ordering or canonicality. Each retry is a
strict decrease both in the prefix length and in the search window. -/
def Shrinks (k hi : Nat) : Next → Prop
  | .done _ => True
  | .retry j pos => j < k ∧ pos < hi

theorem jump_shrinks (cap : ps.length < 2^64) (within : hi ≤ ps.length)
    (positive : 0 < hi) (smaller : j < k) (p : ParamPath) :
    ∃ next, jump ps p hi j = some next ∧ Shrinks k hi next := by
  obtain ⟨i, run, bound⟩ := restricted_total (key p j) cap (show hi-1 ≤ ps.length by omega)
  rw [jump, run]
  simp only [Option.bind_eq_bind, Option.bind_some]
  split
  · exact ⟨.done true, rfl, trivial⟩
  split
  · exact ⟨.done false, rfl, trivial⟩
  · exact ⟨.retry j i, rfl, smaller, by omega⟩

theorem round_shrinks (cap : ps.length < 2^64) (within : hi ≤ ps.length)
    (p : ParamPath) (k : Nat) :
    ∃ next, round ps p k hi = some next ∧ Shrinks k hi next := by
  rw [round]
  split
  · exact ⟨.done false, rfl, trivial⟩
  next nonzero =>
    have read := List.getElem?_eq_getElem (show hi-1 < ps.length by omega)
    simp only [read, Option.bind_eq_bind, Option.bind_some]
    split
    · exact ⟨.done false, rfl, trivial⟩
    split
    · exact ⟨.done false, rfl, trivial⟩
    split
    · exact ⟨.done true, rfl, trivial⟩
    split
    · exact ⟨.done false, rfl, trivial⟩
    split
    · exact ⟨.done false, rfl, trivial⟩
    · exact jump_shrinks cap within (Nat.pos_of_ne_zero nonzero) (by omega) _

/-- Either of two independent measures bounds the total number of
attempts, including the final return. -/
theorem loop_total (cap : ps.length < 2^64) (within : hi ≤ ps.length)
    (enough : min k hi < n) (p : ParamPath) :
    ∃ answer, loop ps p n k hi = some answer := by
  induction n generalizing k hi with
  | zero => omega
  | succ n ih =>
    obtain ⟨next, run, shrinks⟩ := round_shrinks cap within p k
    rw [loop, run]
    cases next with
    | done answer => exact ⟨answer, rfl⟩
    | retry j pos =>
      obtain ⟨key, index⟩ := shrinks
      exact ih (k := j) (hi := pos) (by omega) (by omega)

end Blood.Compiler.Signature.Search
