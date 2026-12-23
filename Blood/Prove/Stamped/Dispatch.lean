import Blood.Prove.Stamped.ScaleUnsigned

namespace Blood.Prove.Stamped
open Numeric

/-- The signed arm is selected for two signed spans. All other pairs
go to the unsigned solver, which returns unchanged for mixed inputs. -/
def forward (s : Span) (k : Int64) (t : Span) (c : Int64) : Option TightenResult :=
  match s, t with
  | .signed .., .signed .. => forwardI s k t c
  | _, _ => some (forwardU s k t c)

/-- The reverse call still takes the scaled operand first. -/
def reverse (s : Span) (k : Int64) (t : Span) (c : Int64) : Option TightenResult :=
  match s, t with
  | .signed .., .signed .. => backwardI s k t c
  | _, _ => some (backwardU s k t c)

/-- Apply the solver for exactly one nontrivial scale, always reporting
optional changes in the caller's operand order. -/
def refineScaled (s : Span) (a : Int64) (t : Span) (b c : Int64) : Option TightenResult :=
  if 2 ≤ a ∧ b = 1 then forward s a t c
  else if a = 1 ∧ 2 ≤ b then (reverse t b s c).map TightenResult.swap
  else some .same

variable {s t : Span}

theorem forward_sound (left : s.Valid) (right : t.Valid) (k c : Int64) :
    Solves s t (inequality k.toInt 1 c.toInt) (forward s k t c) := by
  unfold forward
  split
  · exact forwardI_sound left right k c
  · exact forwardU_sound left right k c

theorem reverse_sound (left : s.Valid) (right : t.Valid) (k c : Int64) :
    Solves s t (backward k.toInt c.toInt) (reverse s k t c) := by
  unfold reverse
  split
  · exact backwardI_sound left right k c
  · exact backwardU_sound left right k c

theorem refineScaled_sound (left : s.Valid) (right : t.Valid) (a b c : Int64) :
    Solves s t (inequality a.toInt b.toInt c.toInt) (refineScaled s a t b c) := by
  unfold refineScaled
  split
  · rename_i valid
    rw [valid.2, Int64.toInt_one]
    exact forward_sound left right a c
  split
  · rename_i valid
    rw [valid.1, Int64.toInt_one]
    apply (reverse_sound right left b c).swap.weaken
    intro x y le
    rwa [inequality, Int.one_mul] at le
  · exact Solves.unchanged ..

end Blood.Prove.Stamped
