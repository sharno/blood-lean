import Blood.Prove.Interval.Guards
import Blood.LLVM.Residual
import Blood.Scalar.Translation

/-! Evidence for lowering a typed source expression to a residual LLVM
program. Facts mention immutable symbolic terms. They remain true as later
operations introduce new terms, including in nested continuations. -/
namespace Blood.Scalar.Emit
open Blood.Prove.Interval Blood.LLVM.Residual

/-- Local facts learned along one evaluation path. -/
inductive Fact where
  /-- The left word is bounded by the right word. -/
  | le (left right : Num)
  /-- The indicated word is nonzero. -/
  | positive (word : Num)
  /-- An inclusive interval for a computed operand. -/
  | within (word : Num) (bounds : Span)
deriving DecidableEq

/-- Every recorded upper bound is a valid word. -/
def Fact.Holds (args : Args) : Fact → Prop
  | .le lhs rhs => lhs.eval args ≤ rhs.eval args ∧ rhs.eval args ≤ ceiling
  | .positive lhs => 0 < lhs.eval args
  | .within lhs b => b.Holds (lhs.eval args) ∧ b.hi ≤ ceiling

/-- The true and false successors receive different lists. -/
abbrev Facts := List Fact

/-- All hypotheses hold in the actual specialization environment. -/
def Holds (args : Args) (fs : Facts) : Prop := ∀ f ∈ fs, f.Holds args

/-- The full u64 domain. -/
def full : Span := ⟨0, ceiling⟩

/-- Read the newest available refinement. A literal has an exact value
and is always used with a proof of its word bound. -/
def bounds (n : Num) : Facts → Span
  | [] => match n with
    | .lit k => ⟨k, k⟩
    | .x | .y | .length | .binary .. | .low .. | .offset .. | .load .. => full
  | .within word b :: rest => if n = word then b else bounds n rest
  | .le .. :: rest | .positive .. :: rest => bounds n rest

/-- Add information only when the transfer supplies an interval. -/
def record (fs : Facts) (n : Num) : Option Span → Facts
  | none => fs
  | some r => .within n r :: fs

/-- Keep an existing fact as well as the new comparison bound. -/
def narrow (fs : Facts) (n : Num) : Option Span → Facts
  | none => fs
  | some r => record fs n (meet (bounds n fs) r)

/-- Facts when the comparison `left > right` succeeds. -/
def greater (fs : Facts) (left right : Num) : Facts :=
  let a := narrow fs left (compareBound .gt (bounds right fs) ceiling)
  let b := narrow a right (compareBound .lt (bounds left fs) ceiling)
  .le right left :: .positive left :: b

/-- Facts on the false successor, including equality. -/
def smaller (fs : Facts) (left right : Num) : Facts :=
  let a := narrow fs left (compareBound .le (bounds right fs) ceiling)
  let b := narrow a right (compareBound .ge (bounds left fs) ceiling)
  .le left right :: b

variable {args : Args} {fs : Facts} {f : Fact} {lhs rhs : Num} {span : Option Span}

theorem Holds.cons (valid : Holds args fs) (fact : f.Holds args) :
    Holds args (f :: fs) := by
  intro current mem
  rcases List.mem_cons.mp mem with rfl | old
  · exact fact
  · exact valid _ old

theorem Holds.bounds (valid : Holds args fs) (word : lhs.eval args ≤ ceiling) :
    (Emit.bounds lhs fs).Holds (lhs.eval args) ∧ (Emit.bounds lhs fs).hi ≤ ceiling := by
  induction fs with
  | nil =>
    cases lhs <;> simp [Emit.bounds, Num.eval, Span.Holds, full] at * <;> assumption
  | cons head tail ih =>
    have old := ih fun _ mem => valid _ (List.mem_cons_of_mem _ mem)
    have added := valid head List.mem_cons_self
    cases head with
    | positive | le => exact old
    | within n b =>
      rw [Emit.bounds]
      split
      · subst n; exact added
      · exact old

theorem Holds.good (valid : Holds args fs) (word : lhs.eval args ≤ ceiling) :
    (Emit.bounds lhs fs).Good ceiling := by
  obtain ⟨⟨lo, hi⟩, cap⟩ := valid.bounds word
  exact ⟨Nat.le_trans lo hi, cap⟩

theorem Holds.record (valid : Holds args fs) (fact :
    ∀ b, span = some b → b.Holds (lhs.eval args) ∧ b.hi ≤ ceiling) :
    Holds args (Emit.record fs lhs span) := by
  cases span with
  | none => exact valid
  | some b => exact valid.cons (fact b rfl)

theorem Holds.narrow (valid : Holds args fs) (word : lhs.eval args ≤ ceiling)
    (held : Contains span (lhs.eval args)) : Holds args (Emit.narrow fs lhs span) := by
  obtain ⟨b, rfl, mem⟩ := held
  rw [Emit.narrow]
  apply valid.record
  intro r eq
  have current := valid.bounds word
  have both := meet_exact (a := Emit.bounds lhs fs) (b := b) |>.mpr (And.intro current.1 mem)
  rw [eq, contains_some] at both
  exact ⟨both, (meet_good current.2 eq).2⟩

theorem Holds.greater (valid : Holds args fs) (wx : lhs.eval args ≤ ceiling)
    (wy : rhs.eval args ≤ ceiling) (yes : lhs.eval args > rhs.eval args) :
    Holds args (Emit.greater fs lhs rhs) := by
  have left := valid.narrow wx ((compare_exact (op := .gt) (by decide)).mpr
    ⟨wx, _, (valid.bounds wy).1, yes⟩)
  have right := left.narrow wy ((compare_exact (op := .lt) (by decide)).mpr
    ⟨wy, _, (valid.bounds wx).1, yes⟩)
  exact (right.cons (f := .positive lhs) (Nat.zero_lt_of_lt yes)).cons
    (f := .le rhs lhs) ⟨Nat.le_of_lt yes, wx⟩

theorem Holds.smaller (valid : Holds args fs) (wx : lhs.eval args ≤ ceiling)
    (wy : rhs.eval args ≤ ceiling) (no : ¬lhs.eval args > rhs.eval args) :
    Holds args (Emit.smaller fs lhs rhs) := by
  have le := Nat.le_of_not_gt no
  have left := valid.narrow wx ((compare_exact (op := .le) (by decide)).mpr
    ⟨wx, _, (valid.bounds wy).1, le⟩)
  have right := left.narrow wy ((compare_exact (op := .ge) (by decide)).mpr
    ⟨wy, _, (valid.bounds wx).1, le⟩)
  exact right.cons (f := .le lhs rhs) ⟨le, wy⟩

end Blood.Scalar.Emit
