import Blood.Prove.Stamped.Validity

namespace Blood.Prove.Stamped
open Numeric

/-- The concrete guarantee required of a verdict at an executed operation.
An unknown answer permits either outcome. -/
def Verdict.Sound (fits : Prop) : Verdict → Prop
  | .holds => fits
  | .breaks => ¬fits
  | .unshown => True

/-- The arithmetic instruction carries its own sign and width. -/
def format (w : UInt8) (signed : Bool) : Format :=
  ⟨if signed then .signed else .unsigned, w⟩

/-- The two input tags must agree with the instruction, including widths.
An argument of the wrong width or signedness never authorizes guard removal. -/
def inspectPair (w : UInt8) (signed : Bool)
    (u : UInt64 → UInt64 → UInt64 → UInt64 → Verdict)
    (i : Int64 → Int64 → Int64 → Int64 → Verdict) : Span → Span → Verdict
  | .unsigned a l h, .unsigned b p q =>
    if signed then .unshown else if a = w ∧ b = w then u l h p q else .unshown
  | .signed a l h, .signed b p q =>
    if signed then if a = w ∧ b = w then i l h p q else .unshown else .unshown
  | _, _ => .unshown

/-- Signed endpoints must fit the machine word and the instruction width. -/
def inside (w : UInt8) (lo hi : Int) : Verdict :=
  if Fits lo ∧ Fits hi ∧ lowerI w ≤ lo ∧ hi ≤ upperI w then .holds else .unshown

/-- Sum comparisons in unbounded arithmetic. The low endpoint on the right
must fit the stamp for the second subtraction test to run. -/
def addU (w : UInt8) (ll lh rl rh : UInt64) : Verdict :=
  if lh.toNat + rh.toNat ≤ upperU w then .holds
  else if rl.toNat ≤ upperU w ∧ upperU w < ll.toNat + rl.toNat then .breaks
  else .unshown

/-- Addition classification, including mixed or missing information. -/
def checkAdd (w : UInt8) (signed : Bool) : Span → Span → Verdict :=
  inspectPair w signed (addU w) fun l h p q =>
    inside w (l.toInt + p.toInt) (h.toInt + q.toInt)

/-- The separate order argument comes from relational reasoning and
can prove a subtraction even when the intervals overlap. -/
def checkSub (w : UInt8) (signed : Bool) (ordered : Bool) : Span → Span → Verdict :=
  inspectPair w signed
    (fun _ h p _ => if ordered then .holds else if h < p then .breaks else .unshown)
    fun l h p q => inside w (l.toInt - q.toInt) (h.toInt - p.toInt)

variable {s t : Span} {r q : Range} {x y : Int} {w : UInt8} {signed ordered : Bool}

theorem inside_sound {lo hi z : Int} (bounds : lo ≤ z ∧ z ≤ hi) :
    (inside w lo hi).Sound (Format.Fits ⟨.signed, w⟩ z) := by
  unfold inside
  split
  · change lowerI w ≤ z ∧ z ≤ upperI w
    omega
  · trivial

theorem inside_holds {lo hi : Int} (order : lo ≤ hi) :
    inside w lo hi = .holds ↔ lowerI w ≤ lo ∧ hi ≤ upperI w := by
  have := widths w
  unfold inside
  split
  · exact ⟨fun _ => by omega, fun _ => rfl⟩
  · rename_i bad
    simp only [reduceCtorEq, false_iff]
    unfold Fits at bad
    omega

theorem add_sound (a : s.decode = some r) (b : t.decode = some q)
    (hx : r.Holds x) (hy : q.Holds y) :
    (checkAdd w signed s t).Sound ((format w signed).Fits (x + y)) := by
  cases s <;> cases t <;> cases signed <;> try trivial
  · simp only [Span.decode, Option.some.injEq] at a b
    subst r q
    simp only [Range.Holds] at hx hy
    simp only [checkAdd, inspectPair, Bool.false_eq_true, ↓reduceIte, addU]
    split
    · split
      · change 0 ≤ x + y ∧ x + y ≤ (upperU w : Int)
        omega
      split
      · change ¬ (0 ≤ x + y ∧ x + y ≤ (upperU w : Int))
        omega
      · trivial
    · trivial
  · simp only [Span.decode, Option.some.injEq] at a b
    subst r q
    simp only [Range.Holds] at hx hy
    simp only [checkAdd, inspectPair, ↓reduceIte]
    split
    · apply inside_sound
      omega
    · trivial

theorem sub_sound (a : s.decode = some r) (b : t.decode = some q)
    (good : r.Good) (hx : r.Holds x) (hy : q.Holds y)
    (relation : ordered = true → y ≤ x) :
    (checkSub w signed ordered s t).Sound ((format w signed).Fits (x - y)) := by
  cases s <;> cases t <;> cases signed <;> try trivial
  · simp only [Span.decode, Option.some.injEq] at a b
    subst r q
    simp only [Range.Holds, Range.Good, Format.hi, Format.lo] at hx hy good
    simp only [checkSub, inspectPair, Bool.false_eq_true, ↓reduceIte, UInt64.lt_iff_toNat_lt]
    split
    · rename_i h
      rw [h.1] at good
      split
      · change 0 ≤ x - y ∧ x - y ≤ (upperU w : Int)
        have := relation ‹_›
        omega
      split
      · change ¬ (0 ≤ x - y ∧ x - y ≤ (upperU w : Int))
        omega
      · trivial
    · trivial
  · simp only [Span.decode, Option.some.injEq] at a b
    subst r q
    simp only [Range.Holds] at hx hy
    simp only [checkSub, inspectPair, ↓reduceIte]
    split
    · apply inside_sound
      omega
    · trivial

end Blood.Prove.Stamped
