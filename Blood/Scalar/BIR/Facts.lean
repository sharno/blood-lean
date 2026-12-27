import Blood.Scalar.BIR.Program
import Blood.Scalar.Replay

namespace Blood.Scalar.BIR
open Compiler Compiler.BIR

/-- Immutable expressions remain meaningful after registers are reused.
Facts come only from successful evaluations or the selected branch. -/
inductive Fact (k : ABI) where
  /-- This exact evaluation has already completed normally. -/
  | done (e : Expr k)
  /-- True arm of an unsigned comparison. -/
  | greater (a b : Expr k)
  /-- False arm of the same comparison. -/
  | atMost (a b : Expr k)
deriving DecidableEq

/-- No facts from siblings are contributed at a join. -/
abbrev History (k : ABI) := List (Fact k)

variable {k : ABI}

/-- Definedness for the given immutable arguments. -/
def Defined (c : Recover.Call k) (e : Expr k) : Prop :=
  ∃ x, e.eval c.mode c.args = .ok x

/-- The exact path condition for an executed branch. -/
def Fact.holds (c : Recover.Call k) : Fact k → Prop
  | .done e => Defined c e
  | .greater l r => ∃ x y, l.eval c.mode c.args = .ok x ∧
      r.eval c.mode c.args = .ok y ∧ x.val > y.val
  | .atMost l r => ∃ x y, l.eval c.mode c.args = .ok x ∧
      r.eval c.mode c.args = .ok y ∧ x.val ≤ y.val

/-- Every remembered fact holds under the current interpretation. -/
def Known (c : Recover.Call k) (path : History k) : Prop :=
  ∀ fact ∈ path, fact.holds c

variable {c : Recover.Call k} {path : History k} {a b : Expr k} {x y : U64}

theorem Known.add {f : Fact k} (known : Known c path) (yes : f.holds c) :
    Known c (f :: path) := by
  intro fact hit
  rcases List.mem_cons.mp hit with rfl | old
  · exact yes
  · exact known _ old

theorem Known.greater (known : Known c path) (hit : Fact.greater a b ∈ path)
    (ha : a.eval c.mode c.args = .ok x) (hb : b.eval c.mode c.args = .ok y) : y.val < x.val := by
  obtain ⟨l, r, eq, eq', gt⟩ := known _ hit
  cases ha.symm.trans eq
  cases hb.symm.trans eq'
  exact gt

theorem Known.atMost (known : Known c path) (hit : Fact.atMost a b ∈ path)
    (ha : a.eval c.mode c.args = .ok x) (hb : b.eval c.mode c.args = .ok y) : x.val ≤ y.val := by
  obtain ⟨l, r, eq, eq', le⟩ := known _ hit
  cases ha.symm.trans eq
  cases hb.symm.trans eq'
  exact le

/-- Constants and parameters are available by construction, other
expressions require a previous normal result. -/
def availableValue (path : History k) (a : Expr k) : Bool :=
  (a matches .lit .. | .var ..) || path.contains (.done a)

theorem Known.value (known : Known c path) (hit : availableValue path a = true) : Defined c a := by
  simp only [availableValue, Bool.or_eq_true, List.contains_iff_mem] at hit
  rcases hit with direct | seen
  · cases a <;> first | exact ⟨_, rfl⟩ | contradiction
  · exact known _ seen

/-- A completed checked subtraction leaves room to add its second
operand back. This argument fails for a wrapping subtraction. -/
def restores (a b : Expr k) : Bool :=
  match a with
  | .binary .sub _ r => r == b
  | _ => false

theorem restores_lt (ha : a.eval c.mode c.args = .ok x) (hb : b.eval c.mode c.args = .ok y)
    (checked : c.mode = .checked) (ok : restores a b = true) : x.val + y.val < 2^64 := by
  unfold restores at ok
  split at ok <;> try contradiction
  rename_i l r
  have eq : r = b := eq_of_beq ok
  subst r
  rw [Expr.eval] at ha
  cases hl : l.eval c.mode c.args with
  | error => rw [hl] at ha; contradiction
  | ok n =>
    simp only [hl, hb, ok_bind] at ha
    simp only [checked, Operator.eval] at ha
    split at ha <;> try contradiction
    cases ha
    change n.val - y.val + y.val < 2^64
    have := n.isLt
    omega

/-- The largest possible product under a strict literal bound. -/
def scaleBound (a : Expr k) (factor : U64) : Fact k → Bool
  | .greater (.lit n) e => e == a && (n.val - 1) * factor.val < 2^64
  | _ => false

theorem Known.product (known : Known c path) (ha : a.eval c.mode c.args = .ok x)
    (bound : path.any (scaleBound a y) = true) : x.val * y.val < 2^64 := by
  obtain ⟨fact, hit, passed⟩ := List.any_eq_true.mp bound
  unfold scaleBound at passed
  split at passed <;> try contradiction
  rename_i n e
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at passed
  obtain ⟨rfl, limit⟩ := passed
  have lt := known.greater hit rfl ha
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) limit

/-- Reaching the normal continuation of either operation establishes
nonzero for this exact divisor expression. The dividend can change. -/
def usedDivisor (b : Expr k) : Fact k → Bool
  | .done (.binary .div _ r) | .done (.binary .rem _ r) => r == b
  | _ => false

theorem Known.nonzero (known : Known c path) (hb : b.eval c.mode c.args = .ok y)
    (prior : path.any (usedDivisor b) = true) : y.val ≠ 0 := by
  obtain ⟨fact, hit, used⟩ := List.any_eq_true.mp prior
  unfold usedDivisor at used
  split at used <;> try contradiction
  all_goals
    rename_i l r
    have same : r = b := eq_of_beq used
    subst r
    obtain ⟨_, ok⟩ := known _ hit
    intro zero
    rw [Expr.eval] at ok
    cases left : l.eval c.mode c.args with
    | error => rw [left] at ok; contradiction
    | ok =>
      simp only [left, hb, ok_bind, Operator.eval] at ok
      split at ok <;> contradiction

end Blood.Scalar.BIR
