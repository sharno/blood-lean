import Blood.Prove.Numeric.Execute
import Tests.Kernel.Division

namespace Blood.Prove.Numeric.Kernel.Unsigned
open Blood.Surface.Tests Interval

/-- The unsigned interval library, including the scalar helpers it calls. -/
def declarations :=
  [excerpt kernel 72 78, excerpt kernel 87 87, excerpt kernel 88 88,
   excerpt kernel 107 111, excerpt kernel 114 116, excerpt kernel 120 133,
   excerpt kernel 138 161, excerpt kernel 166 186]

/-- Each source function elaborates to the given mathematical procedure.
In particular the guard checks themselves cannot fail. -/
theorem exact_library : build declarations =
    some (division :: arithmetic :: comparison :: lattice) := by
  simp only [build, declarations, List.foldlM_cons, List.foldlM_nil, flip_link, satAdd_link,
    satSub_link, Option.bind_eq_bind, Option.bind_some]
  change (link scalar (excerpt kernel 107 111)).bind _ = _
  simp only [intersection_link, hull_link, Option.bind_some]
  change (link lattice (excerpt kernel 120 133)).bind _ = _
  simp only [comparison_link, arithmetic_link, Option.bind_some]
  rw [division_link]
  rfl

theorem complement (op : Comparison) :
    execute declarations flip.header (op, ()) = some op.flip := by
  erw [execute_eq (proc := flip) exact_library rfl]
  rfl

theorem addition (a b : UInt64) :
    (execute declarations satAdd.header (a, b, ())).map UInt64.toNat =
      some (Interval.satAdd a.toNat b.toNat) := by
  erw [execute_eq (proc := satAdd) exact_library rfl, ← satAddU_eq]
  rfl

theorem subtraction (a b : UInt64) :
    (execute declarations satSub.header (a, b, ())).map UInt64.toNat =
      some (Interval.satSub a.toNat b.toNat) := by
  erw [execute_eq (proc := satSub) exact_library rfl, ← satSubU_eq]
  rfl

theorem intersect (a b : USpan) :
    (execute declarations intersection.header (a, b, ())).map (Option.map USpan.math) =
      some (meet a.math b.math) := by
  erw [execute_eq (proc := intersection) exact_library rfl]
  exact congrArg some (output_exact fun _ ok => meet_good (word_bound a.hi) ok)

theorem enclose (a b : USpan) :
    (execute declarations hull.header (a, b, ())).map USpan.math =
      some (join a.math b.math) := by
  erw [execute_eq (proc := hull) exact_library rfl]
  apply congrArg some
  have either (p : Prop) [Decidable p] (x y : UInt64) :
      (if p then x.toNat else y.toNat) ≤ ceiling := by
    split <;> exact word_bound _
  exact USpan.math_pack (s := join a.math b.math)
    (either _ a.lo b.lo) (either _ a.hi b.hi)

theorem compare (op : Comparison) (s : USpan) (cap : UInt64) :
    (execute declarations comparison.header (op, s, cap, ())).map (Option.map USpan.math) =
      some (compareBound op s.math cap.toNat) := by
  erw [execute_eq (proc := comparison) exact_library rfl]
  exact congrArg some (output_exact fun _ ok => cap_good (compare_good ok))

private theorem ordered {a b : USpan} {out : Option Span} {r : Span}
    (reject : a.math.lo > a.math.hi ∨ b.math.lo > b.math.hi → out = none)
    (ok : out = some r) : a.math.Good ceiling ∧ b.math.Good ceiling := by
  have valid : ¬ (a.math.lo > a.math.hi ∨ b.math.lo > b.math.hi) := by
    intro bad
    rw [reject bad] at ok
    contradiction
  exact ⟨⟨Nat.le_of_not_gt fun h => valid (.inl h), word_bound _⟩,
         ⟨Nat.le_of_not_gt fun h => valid (.inr h), word_bound _⟩⟩

/-- All input spans, even inverted ones, and every 64-bit cap. The outer
option represents the evaluator, the inner option the source result. -/
theorem transfer (op : Arith) (a b : USpan) (cap : UInt64) (p : Policy) :
    (execute declarations arithmetic.header (op, a, b, cap, p, ())).map (Option.map USpan.math) =
      some (arith op a.math b.math cap.toNat p) := by
  erw [execute_eq (proc := arithmetic) exact_library rfl]
  refine congrArg some (output_exact ?_)
  intro r ok
  obtain ⟨ha, hb⟩ := ordered (a := a) (b := b) inverted ok
  exact cap_good (arith_good ha hb (word_bound cap) ok)

theorem quotient_or_remainder (op : Division) (a b : USpan) (p : Policy) :
    (execute declarations division.header (op, a, b, p, ())).map (Option.map USpan.math) =
      some (divRem op a.math b.math p) := by
  erw [execute_eq (proc := division) exact_library rfl]
  refine congrArg some (output_exact ?_)
  intro r ok
  obtain ⟨ha, hb⟩ := ordered (a := a) (b := b) divRem_inverted ok
  exact divRem_good ha hb.1 ok

variable {op : Arith} {a b out : USpan} {cap : UInt64} {p : Policy} {x y : Nat}

/-- The strict source check is necessary and sufficient for all pairs to fit.
The result is the tight range, including the subtraction cross endpoints. -/
theorem strict_transfer (ha : a.lo ≤ a.hi) (hb : b.lo ≤ b.hi) :
    execute declarations arithmetic.header (op, a, b, cap, .strict, ()) = some (some out) ↔
      op.Total a.math b.math cap.toNat ∧ out.math = endpoints a.math b.math op := by
  rw [← strict_exact (USpan.good ha).1 (USpan.good hb).1]
  constructor
  · intro h
    have eq := transfer op a b cap .strict
    rw [h] at eq
    exact (Option.some.inj eq).symm
  · intro h
    erw [execute_eq (proc := arithmetic) exact_library rfl]
    change some ((arith ..).map USpan.pack) = _
    rw [h, Option.map_some, USpan.pack_math]

theorem transfer_holds
    (ok : execute declarations arithmetic.header (op, a, b, cap, p, ()) = some (some out))
    (left : a.math.Holds x) (right : b.math.Holds y) (fits : op.Fits cap.toNat x y) :
    out.math.Holds (op.value x y) := by
  have eq := transfer op a b cap p
  rw [ok] at eq
  exact arith_holds ⟨Nat.le_trans left.1 left.2, word_bound a.hi⟩
    ⟨Nat.le_trans right.1 right.2, word_bound b.hi⟩ (word_bound cap)
    (Option.some.inj eq.symm) left right fits

/-- A nonzero concrete divisor is a separate premise. In particular the
remainder transfer can return a span when the input includes zero. -/
theorem division_holds {d : Division}
    (ok : execute declarations division.header (d, a, b, p, ()) = some (some out))
    (left : a.math.Holds x) (right : b.math.Holds y) (nz : 0 < y) :
    out.math.Holds (d.value x y) := by
  have eq := quotient_or_remainder d a b p
  rw [ok] at eq
  exact divRem_holds left right nz (Option.some.inj eq.symm)

end Blood.Prove.Numeric.Kernel.Unsigned
