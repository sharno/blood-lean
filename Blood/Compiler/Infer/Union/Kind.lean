import Blood.Compiler.Infer.Table

namespace Blood.Compiler.Infer.Constraint

/-- Literal-family compatibility precedes checking individual values
against the chosen integer or floating-point width. -/
inductive Family where
  /-- Integral candidates. -/
  | integer
  /-- Floating-point candidates. -/
  | floating
  /-- All other candidates can solve only a general variable. -/
  | other
deriving DecidableEq, Repr

/-- A family allowed by this constraint, before range checking. -/
def allows : Constraint → Family → Prop
  | .general, _ => True
  | .intLit .., f => f = .integer
  | .floatLit _, f => f = .floating

/-- The surviving representative supplies the value on a family tie. -/
def join : Constraint → Constraint → Option Constraint
  | .general, k => some k
  | k, .general => some k
  | .intLit h l, .intLit .. => some (.intLit h l)
  | .floatLit b, .floatLit _ => some (.floatLit b)
  | .intLit .., .floatLit _ | .floatLit _, .intLit .. => none

variable {p c k : Constraint}

/-- Neither order loses or invents a candidate family. -/
theorem intersection (joined : join p c = some k) (f : Family) :
    k.allows f ↔ p.allows f ∧ c.allows f := by
  cases p <;> cases c <;> simp [join] at joined <;> subst k <;> simp [allows]

/-- A kind exists precisely when both restrictions allow a common family. -/
theorem compatible (p c : Constraint) :
    (∃ k, join p c = some k) ↔ ∃ f, p.allows f ∧ c.allows f := by
  cases p <;> cases c <;> simp [join, allows]
  exact ⟨.other, trivial⟩

/-- Numeric payloads and their entire bit patterns survive a successful
join, with the parent's value preferred. -/
theorem payload (joined : join p c = some k) : k = if p = .general then c else p := by
  cases p <;> cases c <;> simp [join] at joined <;> subst k <;> simp

theorem reorder (joined : join p c = some k) :
    ∃ k', join c p = some k' ∧ ∀ f, k'.allows f ↔ k.allows f := by
  obtain ⟨f, left, right⟩ := (compatible p c).mp ⟨k, joined⟩
  obtain ⟨k', rev⟩ := (compatible c p).mpr ⟨f, right, left⟩
  exact ⟨k', rev, fun x => by rw [intersection rev, intersection joined, and_comm]⟩

end Blood.Compiler.Infer.Constraint
