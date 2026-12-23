import Blood.Prove.Interval.Arithmetic

namespace Blood.Prove.Interval

/-- Both division operations require a nonzero divisor at runtime. -/
inductive Division where
  /-- Unsigned quotient. -/
  | div
  /-- Unsigned remainder. -/
  | rem
deriving DecidableEq, Repr

/-- Concrete operation after the zero-divisor check. -/
def Division.value (x y : Nat) : Division → Nat
  | .div => x / y
  | .rem => x % y

/-- The rem arm deliberately ignores the policy. A resulting interval
for rem therefore does not certify a positive divisor. -/
def divRem (op : Division) (a b : Span) (policy : Policy) : Option Span :=
  if a.lo > a.hi || b.lo > b.hi then none else
  match op with
  | .div =>
    match policy with
    | .strict =>
      if b.lo > 0 then some ⟨a.lo / b.hi, a.hi / b.lo⟩ else none
    | .saturating =>
      if b.hi ≥ 1 then
        let dlo := if b.lo = 0 then 1 else b.lo
        some ⟨a.lo / b.hi, a.hi / dlo⟩
      else none
  | .rem =>
    if b.lo > a.hi then some ⟨a.lo, a.hi⟩
    else if b.hi > 0 then
      let top := b.hi - 1
      some ⟨0, if a.hi < top then a.hi else top⟩
    else none

variable {a b out : Span} {x y cap : Nat} {op : Division} {policy : Policy}

/-- Every inverted interval is rejected before any division. -/
theorem divRem_inverted (bad : a.lo > a.hi ∨ b.lo > b.hi) :
    divRem op a b policy = none := by
  simp [divRem, bad]

/-- A quotient with strict policy discharges the zero-divisor guard.
All other modes require at least one nonzero divisor in the range. -/
def eligible (b : Span) : Division → Policy → Prop
  | .div, .strict => 0 < b.lo
  | .div, .saturating | .rem, _ => 0 < b.hi

theorem divRem_some (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    (divRem op a b policy).isSome = true ↔ eligible b op policy := by
  cases op <;> cases policy <;>
    simp only [divRem, eligible, Bool.or_eq_true, decide_eq_true_eq,
      Nat.not_lt.mpr ha, Nat.not_lt.mpr hb, or_self, ↓reduceIte] <;> grind

/-- Describe the exact quotient hull using the least admissible divisor. -/
theorem quotient_eq (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi)
    (ok : divRem .div a b policy = some out) :
    out = ⟨a.lo / b.hi, a.hi / max 1 b.lo⟩ := by
  cases policy <;> simp only [divRem, Bool.or_eq_true, decide_eq_true_eq,
    Nat.not_lt.mpr ha, Nat.not_lt.mpr hb, or_self, ↓reduceIte] at ok
  · split at ok <;> try contradiction
    rw [Nat.max_eq_right (by omega)]
    exact (Option.some.inj ok).symm
  · split at ok <;> try contradiction
    have dlo : (if b.lo = 0 then 1 else b.lo) = max 1 b.lo := by split <;> omega
    rw [dlo] at ok
    exact (Option.some.inj ok).symm

/-- Every returning quotient is between the two opposite corners. -/
theorem quotient_bounds (left : a.Holds x) (right : b.Holds y) (pos : 0 < y) :
    a.lo / b.hi ≤ x / y ∧ x / y ≤ a.hi / max 1 b.lo := by
  have lower : max 1 b.lo ≤ y := Nat.max_le.mpr ⟨pos, right.1⟩
  exact ⟨Nat.le_trans (Nat.div_le_div_left right.2 pos) (Nat.div_le_div_right left.1),
    Nat.le_trans (Nat.div_le_div_right left.2) (Nat.div_le_div_left lower (by omega))⟩

/-- Every result of an actual nonzero-divisor execution is covered. -/
theorem divRem_holds (left : a.Holds x) (right : b.Holds y) (pos : 0 < y)
    (ok : divRem op a b policy = some out) : out.Holds (op.value x y) := by
  have ha := Nat.le_trans left.1 left.2
  have hb := Nat.le_trans right.1 right.2
  cases op with
  | div =>
    rw [quotient_eq ha hb ok]
    exact quotient_bounds left right pos
  | rem =>
    have top := Nat.mod_lt x pos
    have dividend := Nat.mod_le x y
    have same : a.hi < b.lo → x % y = x :=
      fun above => Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt left.2 (Nat.lt_of_lt_of_le above right.1))
    simp only [divRem, Bool.or_eq_true, decide_eq_true_eq, Nat.not_lt.mpr ha,
      Nat.not_lt.mpr hb, or_self, ↓reduceIte] at ok
    simp only [Span.Holds, Division.value] at *
    grind

/-- A returned range is nonempty and cannot exceed the dividend's
type. This includes the policy-independent remainder branch. -/
theorem divRem_good (ha : a.Good cap) (hb : b.lo ≤ b.hi)
    (ok : divRem op a b policy = some out) : out.Good cap := by
  have valid := ha.1
  have available := (divRem_some (op := op) (policy := policy) valid hb).mp
    (Option.isSome_iff_exists.mpr ⟨out, ok⟩)
  have pos : 0 < b.hi := by
    cases op <;> cases policy <;> simp only [eligible] at available <;> omega
  have witness := divRem_holds (x := a.lo) ⟨Nat.le_refl _, valid⟩ ⟨hb, Nat.le_refl _⟩ pos ok
  refine ⟨Nat.le_trans witness.1 witness.2, ?_⟩
  cases op with
  | div =>
    rw [quotient_eq valid hb ok]
    exact Nat.le_trans (Nat.div_le_self ..) ha.2
  | rem =>
    have limit := ha.2
    simp only [divRem, Bool.or_eq_true, decide_eq_true_eq, Nat.not_lt.mpr valid,
      Nat.not_lt.mpr hb, or_self, ↓reduceIte] at ok
    grind

/-- On a nonzero input the surviving-path mode cannot return none. -/
theorem divRem_surviving (left : a.Holds x) (right : b.Holds y) (pos : 0 < y) :
    Contains (divRem op a b .saturating) (op.value x y) := by
  have avail : eligible b op .saturating := by
    cases op <;> exact Nat.lt_of_lt_of_le pos right.2
  have ok := (divRem_some (Nat.le_trans left.1 left.2) (Nat.le_trans right.1 right.2)).mpr avail
  obtain ⟨out, eq⟩ := Option.isSome_iff_exists.mp ok
  exact ⟨out, eq, divRem_holds left right pos eq⟩

end Blood.Prove.Interval
