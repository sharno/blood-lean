import Blood.Scalar.Emit.Facts

namespace Blood.Scalar.Emit
open Blood.Prove.Interval Blood.LLVM.Residual

/-- A difference produced by a checked subtract or by a proved
nonwrapping instruction. Its endpoints still require order evidence. -/
def difference : Num → Option (Num × Num)
  | .low .sub a b | .binary (.arith .sub .nuw) a b => some (a, b)
  | .lit _ | .x | .y | .length | .binary .. | .low .. | .offset .. | .load .. => none

/-- If a ≤ b ≤ c then a + (c - b) ≤ c. This handles a common loss of
precision when the two addends are correlated. -/
def room (fs : Facts) (a diff : Num) : Bool :=
  (difference diff).any fun (c, b) =>
    decide (a = b ∨ .le a b ∈ fs) && decide (.le b c ∈ fs)

/-- Select an arithmetic optimization by an interval or by a relation
proved on the current control-flow path. -/
def noWrap (fs : Facts) (a b : Num) (op : Arith) : Bool :=
  (arith op (bounds a fs) (bounds b fs) ceiling .strict).isSome ||
  match op with
  | .sub => decide (.le b a ∈ fs)
  | .add => room fs a b || room fs b a
  | .mul => false

/-- A known lower bound or a previous nonzero test suffices. -/
def positive (fs : Facts) (n : Num) : Bool :=
  decide (.positive n ∈ fs) || decide (0 < (bounds n fs).lo)

/-- A successful nonwrapping operation can narrow a later guard. -/
def afterArith (fs : Facts) (op : Arith) (a b result : Num) : Facts :=
  let updated := record fs result (arith op (bounds a fs) (bounds b fs) ceiling .saturating)
  match op with
  | .sub => .le b a :: updated
  | .add | .mul => updated

/-- A quotient or remainder is at most its dividend, and getting past
the operation establishes the nonzero fact for future uses. -/
def afterDivision (fs : Facts) (d : Division) (a b result : Num) : Facts :=
  let updated := record fs result (divRem d (bounds a fs) (bounds b fs) .saturating)
  .le result a :: .positive b :: updated

variable {args : Args} {a b result : Num} {fs : Facts} {op : Arith} {d : Division}

private theorem difference_eval {v : Num} (found : difference v = some (a, b))
    (order : b.eval args ≤ a.eval args) (word : a.eval args ≤ ceiling) :
    v.eval args = a.eval args - b.eval args := by
  have safe : Arith.sub.Fits ceiling (a.eval args) (b.eval args) :=
    ⟨fun _ => order, Nat.le_trans (Nat.sub_le ..) word⟩
  have bits := (nowrap safe).2.1
  simp [Arith.target, LLVM.Bin.eval, LLVM.Bin.valid, LLVM.Arith.overflow, order,
    LLVM.Bin.value, Arith.value] at bits
  unfold difference at found
  split at found <;> try contradiction
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl, rfl⟩ := found
    exact bits

private theorem room_bound (valid : Holds args fs) (known : room fs a b = true) :
    a.eval args + b.eval args ≤ ceiling := by
  simp only [room, Option.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at known
  obtain ⟨⟨c, base⟩, eq, low, high⟩ := known
  have h : a.eval args ≤ base.eval args := by
    rcases low with rfl | known
    · exact Nat.le_refl _
    · exact (valid _ known).1
  have upper : base.eval args ≤ c.eval args ∧ c.eval args ≤ ceiling := valid _ high
  rw [difference_eval eq upper.1 upper.2]
  omega

/-- A skipped guard can never produce an overflowing expression. -/
theorem noWrap_safe (valid : Holds args fs) (wa : a.eval args ≤ ceiling)
    (wb : b.eval args ≤ ceiling) (elided : noWrap fs a b op = true) :
    op.Fits ceiling (a.eval args) (b.eval args) := by
  rw [noWrap.eq_def, Bool.or_eq_true] at elided
  rcases elided with interval | relation
  · obtain ⟨_, ok⟩ := Option.isSome_iff_exists.mp interval
    have safe := ((strict_exact (valid.good wa).1 (valid.good wb).1).mp ok).1
    exact safe _ _ (valid.bounds wa).1 (valid.bounds wb).1
  · cases op with
    | mul => contradiction
    | sub =>
      have order : Fact.Holds args (.le b a) := valid _ (of_decide_eq_true relation)
      exact ⟨fun _ => order.1, Nat.le_trans (Nat.sub_le ..) wa⟩
    | add =>
      refine ⟨by simp, ?_⟩
      rcases Bool.or_eq_true_iff.mp relation with l | r
      · exact room_bound valid l
      · simpa only [Arith.value, Nat.add_comm] using room_bound valid r

theorem positive_safe (valid : Holds args fs) (word : b.eval args ≤ ceiling)
    (known : positive fs b = true) : 0 < b.eval args := by
  simp only [positive, Bool.or_eq_true, decide_eq_true_eq] at known
  rcases known with direct | lower
  · exact valid _ direct
  · exact Nat.lt_of_lt_of_le lower (valid.bounds word).1.1

theorem Holds.afterArith (valid : Holds args fs) (wa : a.eval args ≤ ceiling)
    (wb : b.eval args ≤ ceiling) (safe : op.Fits ceiling (a.eval args) (b.eval args))
    (eq : result.eval args = op.value (a.eval args) (b.eval args)) :
    Holds args (Emit.afterArith fs op a b result) := by
  have ha := valid.good wa
  have hb := valid.good wb
  have kept : Holds args (Emit.record fs result
      (arith op (Emit.bounds a fs) (Emit.bounds b fs) ceiling .saturating)) := by
    apply valid.record
    intro r ok
    rw [eq]
    exact ⟨arith_holds ha hb (Nat.le_refl _) ok (valid.bounds wa).1 (valid.bounds wb).1 safe,
      (arith_good ha hb (Nat.le_refl _) ok).2⟩
  cases op with
  | add | mul => exact kept
  | sub => exact kept.cons (f := .le b a) ⟨safe.1 rfl, wa⟩

theorem Holds.afterDivision (valid : Holds args fs) (wa : a.eval args ≤ ceiling)
    (wb : b.eval args ≤ ceiling) (pos : 0 < b.eval args)
    (eq : result.eval args = d.value (a.eval args) (b.eval args)) :
    Holds args (Emit.afterDivision fs d a b result) := by
  have le : result.eval args ≤ a.eval args := by
    rw [eq]
    cases d with
    | div => exact Nat.div_le_self ..
    | rem => exact Nat.mod_le ..
  apply Holds.cons _ (show Fact.Holds args (.le result a) from ⟨le, wa⟩)
  apply Holds.cons _ (show Fact.Holds args (.positive b) from pos)
  apply valid.record
  intro r ok
  rw [eq]
  exact ⟨divRem_holds (valid.bounds wa).1 (valid.bounds wb).1 pos ok,
    (divRem_good (valid.good wa) (valid.good wb).1 ok).2⟩

end Blood.Scalar.Emit
