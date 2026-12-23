/-! Integer interval operations used by compiler/prove/kernel.blood.
Natural endpoints are the mathematical values of the unsigned words.
A reversed interval denotes the empty set. The API keeps such inputs
so that rejection of malformed ranges is itself a theorem. -/
namespace Blood.Prove.Interval

/-- Two inclusive unsigned endpoints. -/
structure Span where
  /-- Minimum possible value. -/
  lo : Nat
  /-- Maximum possible value. -/
  hi : Nat
deriving DecidableEq, Repr

/-- Extensional interpretation of the two endpoints. -/
def Span.Holds (a : Span) (x : Nat) : Prop := a.lo ≤ x ∧ x ≤ a.hi

/-- Invariant of a nonempty interval for a type with maximum `cap`. -/
def Span.Good (a : Span) (cap : Nat) : Prop := a.lo ≤ a.hi ∧ a.hi ≤ cap

/-- Set inclusion between intervals. -/
def Span.Inside (a b : Span) : Prop := ∀ x, a.Holds x → b.Holds x

/-- A possibly empty range denotes no elements when absent. -/
def Contains (a : Option Span) (x : Nat) : Prop := ∃ r, a = some r ∧ r.Holds x

/-- Construct a nonempty interval, rejecting reversed endpoints. -/
def range (lo hi : Nat) : Option Span :=
  if lo > hi then none else some ⟨lo, hi⟩

/-- Closed intersection. -/
def meet (a b : Span) : Option Span :=
  let lo := if a.lo > b.lo then a.lo else b.lo
  let hi := if a.hi < b.hi then a.hi else b.hi
  range lo hi

/-- Convex hull of two nonempty intervals. -/
def join (a b : Span) : Span :=
  ⟨if a.lo < b.lo then a.lo else b.lo, if a.hi > b.hi then a.hi else b.hi⟩

/-- A guard can compare two integer values in six ways. -/
inductive Comparison where
  /-- Strictly less. -/
  | lt
  /-- At most. -/
  | le
  /-- Strictly greater. -/
  | gt
  /-- At least. -/
  | ge
  /-- Equal. -/
  | eq
  /-- Unequal. -/
  | ne
deriving DecidableEq, Repr

/-- Predicate represented by a BIR comparison. -/
def Comparison.test (x y : Nat) : Comparison → Prop
  | .lt => x < y
  | .le => x ≤ y
  | .gt => x > y
  | .ge => x ≥ y
  | .eq => x = y
  | .ne => x ≠ y

/-- Translate the condition for the false successor. -/
def Comparison.flip : Comparison → Comparison
  | .lt => .ge
  | .le => .gt
  | .gt => .le
  | .ge => .lt
  | .eq => .ne
  | .ne => .eq

/-- Constraint on the left operand derived from a right operand interval.
Ne has no general single-interval refinement. Its none means unsupported. -/
def compareBound (op : Comparison) (other : Span) (cap : Nat) : Option Span :=
  if other.lo > other.hi then none else
  match op with
  | .le => some ⟨0, if other.hi < cap then other.hi else cap⟩
  | .lt =>
    if other.hi = 0 then none else
    let hi := other.hi - 1
    some ⟨0, if hi < cap then hi else cap⟩
  | .ge => if other.lo > cap then none else some ⟨other.lo, cap⟩
  | .gt => if other.lo ≥ cap then none else some ⟨other.lo+1, cap⟩
  | .eq => meet other ⟨0, cap⟩
  | .ne => none

variable {a b c : Span} {x y cap : Nat} {op : Comparison}

@[simp] theorem contains_some : Contains (some a) x ↔ a.Holds x := by simp [Contains]
@[simp] theorem empty : ¬Contains none x := by simp [Contains]

@[simp] theorem range_exact {lo hi : Nat} :
    Contains (range lo hi) x ↔ lo ≤ x ∧ x ≤ hi := by
  unfold range
  split
  · simp; omega
  · simp [Span.Holds]

/-- No element is lost or invented by intersection. -/
@[simp] theorem meet_exact : Contains (meet a b) x ↔ a.Holds x ∧ b.Holds x := by
  simp only [meet, range_exact, Span.Holds]
  grind

/-- Join covers both inputs, including gaps between them. -/
theorem join_covers (a b : Span) : a.Inside (join a b) ∧ b.Inside (join a b) := by
  simp only [join, Span.Inside, Span.Holds]
  grind

/-- Any interval that already covers both nonempty inputs covers the
join. Thus widening across a gap cannot be improved by another interval. -/
theorem join_least (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) (left : a.Inside c)
    (right : b.Inside c) : (join a b).Inside c := by
  have al := left a.lo ⟨Nat.le_refl _, ha⟩
  have ah := left a.hi ⟨ha, Nat.le_refl _⟩
  have bl := right b.lo ⟨Nat.le_refl _, hb⟩
  have bh := right b.hi ⟨hb, Nat.le_refl _⟩
  intro n inside
  simp only [join, Span.Holds] at al ah bl bh inside ⊢
  grind

@[simp] theorem flip_exact : op.flip.test x y ↔ ¬ op.test x y := by
  cases op <;> simp [Comparison.flip, Comparison.test]

/-- A refinement is exact for every supported comparison. The right
interval is allowed to extend beyond the left operand's type. -/
theorem compare_exact (supported : op ≠ .ne) :
    Contains (compareBound op b cap) x ↔
      x ≤ cap ∧ ∃ y, b.Holds y ∧ op.test x y := by
  by_cases inverted : b.lo > b.hi
  · simp [compareBound, inverted, Span.Holds]
    intros
    omega
  cases op with
  | ne => contradiction
  | eq =>
    simp only [compareBound, inverted, ↓reduceIte, meet_exact, Comparison.test, Span.Holds]
    constructor
    · rintro ⟨held, _, le⟩
      exact ⟨le, x, held, rfl⟩
    · rintro ⟨le, z, held, rfl⟩
      exact ⟨held, Nat.zero_le _, le⟩
  | lt | le =>
    simp only [compareBound, inverted, ↓reduceIte, Comparison.test, Contains, Span.Holds]
    constructor
    · rintro ⟨r, eq, mem⟩
      exact ⟨by grind, b.hi, by grind, by grind⟩
    · rintro ⟨within, z, mem, cmp⟩
      simp
      grind
  | gt | ge =>
    simp only [compareBound, inverted, ↓reduceIte, Comparison.test, Contains, Span.Holds]
    constructor
    · rintro ⟨r, eq, mem⟩
      exact ⟨by grind, b.lo, by grind, by grind⟩
    · rintro ⟨within, z, mem, cmp⟩
      split <;> simp <;> grind

theorem join_good (left : a.Good cap) (right : b.Good cap) :
    (join a b).Good cap := by
  simp only [join, Span.Good] at *
  grind

theorem meet_good (bounded : a.hi ≤ cap) (picked : meet a b = some c) :
    c.Good cap := by
  simp only [meet, range, Span.Good] at *
  grind

theorem compare_good (picked : compareBound op b cap = some c) : c.Good cap := by
  unfold compareBound at picked
  split at picked <;> try contradiction
  cases op <;> simp only [meet, range, Span.Good] at * <;> grind

/-- Dropping the unsupported disequality refinement must not prune the
branch. Every other empty result rules out a satisfying pair. -/
theorem unreachable (supported : op ≠ .ne) (absent : compareBound op b cap = none)
    (lx : x ≤ cap) (ry : b.Holds y) : ¬ op.test x y := by
  intro holds
  have inside := (compare_exact supported).mpr (And.intro lx ⟨y, ry, holds⟩)
  exact empty (absent ▸ inside)

end Blood.Prove.Interval
