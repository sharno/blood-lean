import Blood.Prove.Interval.Lattice

namespace Blood.Prove.Interval

/-- Largest unsigned machine word. The type-specific maximum may be smaller. -/
abbrev ceiling : Nat := 2^64-1

/-- Whether all input pairs must be safe or only returning executions
need to be covered. The latter does not discharge the runtime guard. -/
inductive Policy where
  /-- Require safety of all pairs for addition, subtraction, multiplication and division. -/
  | strict
  /-- Approximate paths that do not trap. -/
  | saturating
deriving DecidableEq, Repr

/-- Operations with potentially overflowing unsigned results. -/
inductive Arith where
  /-- Unsigned sum. -/
  | add
  /-- Unsigned difference. -/
  | sub
  /-- Unsigned product. -/
  | mul
deriving DecidableEq, Repr

/-- Result when the corresponding range test passes. -/
def Arith.value (x y : Nat) : Arith → Nat
  | .add => x + y
  | .sub => x - y
  | .mul => x * y

/-- The mathematical result lies in the type. Subtraction additionally
requires a nonnegative difference before natural subtraction. -/
def Arith.Fits (cap x y : Nat) (op : Arith) : Prop :=
  (op = .sub → y ≤ x) ∧ op.value x y ≤ cap

/-- A checked operation is safe for every pair of concrete operands. -/
def Arith.Total (a b : Span) (cap : Nat) (op : Arith) : Prop :=
  ∀ x y, a.Holds x → b.Holds y → op.Fits cap x y

/-- Machine-width saturating addition via the wrapped sum and a carry check. -/
def satAdd (a b : Nat) : Nat :=
  let s := (a + b) % 2^64
  if s < a then ceiling else s

/-- Machine-width saturating subtraction avoids evaluating an underflow. -/
def satSub (a b : Nat) : Nat := if a < b then 0 else a - b

/-- The zero shortcut keeps the divisor positive on the right side. -/
def safeMul (a b cap : Nat) : Bool := a == 0 || decide (b ≤ cap / a)

/-- Saturating product without computing a potentially oversized word. -/
def satMul (a b cap : Nat) := if safeMul a b cap then a * b else cap

/-- Endpoint tests in the strict arms of uspan_arith. -/
def allows (a b : Span) (cap : Nat) : Arith → Bool
  | .add => decide (a.hi ≤ cap) && decide (b.hi ≤ cap - a.hi)
  | .sub => decide (a.lo ≥ b.hi) && decide (a.hi - b.lo ≤ cap)
  | .mul => safeMul a.hi b.hi cap

/-- Exact mathematical endpoint images on nontrapping intervals. -/
def endpoints (a b : Span) : Arith → Span
  | .add => ⟨a.lo + b.lo, a.hi + b.hi⟩
  | .sub => ⟨a.lo - b.hi, a.hi - b.lo⟩
  | .mul => ⟨a.lo * b.lo, a.hi * b.hi⟩

/-- Transfer in the presence of a separate runtime guard. -/
def saturated (a b : Span) (cap : Nat) : Arith → Option Span
  | .add =>
    let lo := satAdd a.lo b.lo
    let hr := satAdd a.hi b.hi
    range lo (if hr > cap then cap else hr)
  | .sub =>
    let lo := satSub a.lo b.hi
    let hr := satSub a.hi b.lo
    range lo (if hr > cap then cap else hr)
  | .mul => range (satMul a.lo b.lo cap) (satMul a.hi b.hi cap)

/-- Executable unsigned arithmetic transfer, retaining the inversion
check even for clients outside the dataflow invariant. -/
def arith (op : Arith) (a b : Span) (cap : Nat) (policy : Policy) : Option Span :=
  if a.lo > a.hi || b.lo > b.hi then none else
  match policy with
  | .strict => if allows a b cap op then some (endpoints a b op) else none
  | .saturating => saturated a b cap op

variable {a b out : Span} {x y cap : Nat} {op : Arith} {policy : Policy}

/-- The carry branch exactly implements clamping to the largest word. -/
theorem satAdd_eq (left : x ≤ ceiling) (right : y ≤ ceiling) :
    satAdd x y = min (x + y) ceiling := by
  dsimp only [satAdd, ceiling] at *
  by_cases fits : x + y < 2^64
  · rw [Nat.mod_eq_of_lt fits]
    split <;> omega
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt fits), Nat.mod_eq_of_lt (by omega)]
    split <;> omega

@[simp] theorem satSub_eq (x y : Nat) : satSub x y = x - y := by
  unfold satSub
  split <;> omega

/-- The division guard tests the mathematical product, including zero. -/
@[simp] theorem safeMul_iff : safeMul x y cap = true ↔ x * y ≤ cap := by
  by_cases zero : x = 0
  · simp [safeMul, zero]
  · simp [safeMul, zero, Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero zero), Nat.mul_comm y x]

@[simp] theorem satMul_eq (x y cap : Nat) : satMul x y cap = min (x*y) cap := by
  simp [satMul, Nat.min_def]

/-- Coverage does not need the no-underflow assumption: natural subtraction
is monotone in the first argument and antitone in the second. -/
theorem endpoint_bounds (left : a.Holds x) (right : b.Holds y) :
    (endpoints a b op).Holds (op.value x y) := by
  cases op with
  | add => exact ⟨Nat.add_le_add left.1 right.1, Nat.add_le_add left.2 right.2⟩
  | sub =>
    simp only [Span.Holds, endpoints, Arith.value] at *
    omega
  | mul => exact ⟨Nat.mul_le_mul left.1 right.1, Nat.mul_le_mul left.2 right.2⟩

/-- Both extreme results are attainable. This includes the reversed
choice of the right endpoint for subtraction. -/
theorem attain (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) (op : Arith) :
    (∃ x y, a.Holds x ∧ b.Holds y ∧ op.value x y = (endpoints a b op).lo) ∧
    (∃ x y, a.Holds x ∧ b.Holds y ∧ op.value x y = (endpoints a b op).hi) := by
  have al : a.Holds a.lo := ⟨Nat.le_refl _, ha⟩
  have ah : a.Holds a.hi := ⟨ha, Nat.le_refl _⟩
  have bl : b.Holds b.lo := ⟨Nat.le_refl _, hb⟩
  have bh : b.Holds b.hi := ⟨hb, Nat.le_refl _⟩
  cases op with
  | add | mul => exact ⟨⟨_, _, al, bl, rfl⟩, ⟨_, _, ah, bh, rfl⟩⟩
  | sub => exact ⟨⟨_, _, al, bh, rfl⟩, ⟨_, _, ah, bl, rfl⟩⟩

/-- The strict test is necessary and sufficient for all operand pairs. -/
theorem allows_iff (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    allows a b cap op = true ↔ op.Total a b cap := by
  have conditions : allows a b cap op = true ↔
      (op = .sub → b.hi ≤ a.lo) ∧ (endpoints a b op).hi ≤ cap := by
    cases op <;> simp [allows, endpoints]
    omega
  rw [conditions]
  constructor
  · rintro ⟨nonneg, upper⟩ x y left right
    exact ⟨fun eq => Nat.le_trans right.2 (Nat.le_trans (nonneg eq) left.1),
      Nat.le_trans (endpoint_bounds left right).2 upper⟩
  · intro all
    obtain ⟨x, y, left, right, eq⟩ := (attain ha hb op).2
    rw [← eq]
    exact ⟨(all _ _ ⟨Nat.le_refl _, ha⟩ ⟨hb, Nat.le_refl _⟩).1, (all x y left right).2⟩

end Blood.Prove.Interval
