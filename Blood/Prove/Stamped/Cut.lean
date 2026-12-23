import Blood.Prove.Stamped.Validity

namespace Blood.Prove.Stamped
open Numeric

/-- A changed side of an interval constraint must be strictly smaller,
stay in the same format and be nonempty. -/
def Range.Shrinks (before after : Range) : Prop :=
  after.Good ∧ after.fmt = before.fmt ∧ before.lo ≤ after.lo ∧ after.hi ≤ before.hi ∧
    (before.lo < after.lo ∨ after.hi < before.hi)

/-- One-sided change, where none leaves the original value intact. -/
def Restricts (original : Span) : Option Span → Prop
  | none => True
  | some next => ∃ a b, original.decode = some a ∧ next.decode = some b ∧ a.Shrinks b

/-- An actual value survives an optional change on one side. -/
def Survives (x : Int) : Option Span → Prop
  | none => True
  | some out => ∃ b, out.decode = some b ∧ b.Holds x

/-- Tightening must preserve initialized, correctly stamped ranges and
report a real change whenever it says it has one. -/
def TightenResult.Refines (s t : Span) : TightenResult → Prop
  | .conflict | .same => True
  | .narrowed a b => Restricts s a ∧ Restricts t b ∧ (a ≠ none ∨ b ≠ none)

/-- Conflict eliminates all pairs. A partial update constrains only
those sides which have changed. -/
def TightenResult.Keeps (x y : Int) : TightenResult → Prop
  | .conflict => False
  | .same => True
  | .narrowed a b => Survives x a ∧ Survives y b

/-- Soundness over actual satisfying pairs and strict refinement even
if the inputs are inconsistent. -/
structure TightenResult.Sound (s t : Span) (law : Int → Int → Prop)
    (result : TightenResult) : Prop where
  /-- Every proposed replacement is well formed and strictly tighter. -/
  refines : result.Refines s t
  /-- The input intervals can be arbitrary widths. -/
  keeps : ∀ a b x y, s.decode = some a → t.decode = some b →
    a.Holds x → b.Holds y → law x y → result.Keeps x y

/-- Either the body executes with a sound answer or this property fails.
In particular, an invalid primitive never counts as a contradiction. -/
def Solves (s t : Span) (law : Int → Int → Prop) (value : Option TightenResult) : Prop :=
  ∃ out, value = some out ∧ out.Sound s t law

/-- A single update before the routine decides whether to change both
sides. The conflict case takes priority over all local assignments. -/
inductive Cut where
  /-- No candidate satisfies this side. -/
  | conflict
  /-- A still-possible range, optionally smaller. -/
  | accept (replacement : Option Span)
deriving DecidableEq, Repr

/-- Package the two optional writes once both sides have succeeded. -/
def changes : Option Span → Option Span → TightenResult
  | none, none => .same
  | some x, y => .narrowed (some x) y
  | none, some y => .narrowed none (some y)

/-- A contradiction on either side discards the other write. -/
def Cut.both : Cut → Cut → TightenResult
  | .conflict, _ | .accept _, .conflict => .conflict
  | .accept a, .accept b => changes a b

/-- Resume normal evaluation only for a successful local change. -/
def Cut.next (cont : Option Span → Option TightenResult) : Cut → Option TightenResult
  | .conflict => some .conflict
  | .accept a => cont a

/-- All replacements on this side are genuine refinements. -/
def Cut.Refines (s : Span) : Cut → Prop
  | .conflict => True
  | .accept a => Restricts s a

/-- A value is not lost when this change takes effect. -/
def Cut.Keeps (x : Int) : Cut → Prop
  | .conflict => False
  | .accept a => Survives x a

/-- Intersect with an inclusive upper bound. -/
def cutHigh (a : Range) (z : Int) : Cut :=
  if z < a.lo then .conflict
  else if z < a.hi then .accept (some (Range.encode { a with hi := z }))
  else .accept none

/-- Intersect with an inclusive lower bound. -/
def cutLow (a : Range) (z : Int) : Cut :=
  if a.hi < z then .conflict
  else if a.lo < z then .accept (some (Range.encode { a with lo := z }))
  else .accept none

variable {s t : Span} {a b : Range} {law : Int → Int → Prop} {x y : Int}

theorem Restricts.valid {a : Option Span} (h : Restricts s a) :
    ∀ v, a = some v → v.Valid := by
  rintro v rfl
  obtain ⟨_, _, _, right, good, _⟩ := h
  exact of_decoded right good

theorem Solves.unchanged (s t : Span) (law : Int → Int → Prop) :
    Solves s t law (some .same) :=
  ⟨_, rfl, True.intro, fun _ _ _ _ _ _ _ _ _ => True.intro⟩

theorem Cut.next_both (l h : Cut) :
    l.next (fun a => h.next (fun b => some (changes a b))) = some (l.both h) := by
  cases l <;> cases h <;> rfl

theorem Cut.combine {l h : Cut} (left : l.Refines s) (right : h.Refines t) :
    (l.both h).Refines s t := by
  cases l <;> cases h <;> try trivial
  rename_i a b
  cases a <;> cases b <;> first | trivial | exact ⟨left, right, by simp⟩

theorem Cut.pair {l h : Cut} (left : l.Keeps x) (right : h.Keeps y) :
    (l.both h).Keeps x y := by
  cases l <;> cases h <;> try contradiction
  rename_i a b
  cases a <;> cases b <;> trivial

theorem solve {l h : Cut} (da : s.decode = some a) (db : t.decode = some b)
    (left : l.Refines s) (right : h.Refines t)
    (preserve : ∀ x y, a.Holds x → b.Holds y → law x y → l.Keeps x ∧ h.Keeps y) :
    Solves s t law (some (l.both h)) := by
  refine ⟨_, rfl, Cut.combine left right, ?_⟩
  intro a' b' x y ha hb hx hy valid
  rw [da] at ha
  rw [db] at hb
  cases ha
  cases hb
  exact Cut.pair (preserve x y hx hy valid).1 (preserve x y hx hy valid).2

theorem high_refines (da : s.decode = some a) (good : a.Good) (z : Int) :
    (cutHigh a z).Refines s := by
  unfold cutHigh
  split
  · trivial
  split
  · have ok : Range.Good { a with hi := z } := by simp only [Range.Good] at *; omega
    exact ⟨a, _, da, decode_encode ok, ok, rfl, Int.le_refl _, by dsimp; omega⟩
  · trivial

theorem low_refines (da : s.decode = some a) (good : a.Good) (z : Int) :
    (cutLow a z).Refines s := by
  unfold cutLow
  split
  · trivial
  split
  · have ok : Range.Good { a with lo := z } := by simp only [Range.Good] at *; omega
    exact ⟨a, _, da, decode_encode ok, ok, rfl, by dsimp; omega⟩
  · trivial

theorem high_keeps (good : a.Good) (hx : a.Holds x) {z : Int} (le : x ≤ z) :
    (cutHigh a z).Keeps x := by
  unfold cutHigh
  split
  · exact False.elim (Int.not_lt.mpr (Int.le_trans hx.1 le) ‹_›)
  split
  · have ok : Range.Good { a with hi := z } := by simp only [Range.Good] at *; omega
    exact ⟨_, decode_encode ok, hx.1, le⟩
  · trivial

theorem low_keeps (good : a.Good) (hx : a.Holds x) {z : Int} (le : z ≤ x) :
    (cutLow a z).Keeps x := by
  unfold cutLow
  split
  · exact False.elim (Int.not_lt.mpr (Int.le_trans le hx.2) ‹_›)
  split
  · have ok : Range.Good { a with lo := z } := by simp only [Range.Good] at *; omega
    exact ⟨_, decode_encode ok, le, hx.2⟩
  · trivial

end Blood.Prove.Stamped
