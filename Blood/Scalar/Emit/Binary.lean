import Blood.Scalar.Emit.Arithmetic

namespace Blood.Scalar.Emit
open Blood.Prove.Interval Blood.LLVM.Residual
open Blood.Compiler (Binary)

variable {args : Args} {fs : Facts} {next : Next} {observe : Observe} {a b : Num}
  {d : Division} {dir : Direction}

/-- A dynamic zero-divisor trap remains observable even for wrapping
functions. A guard can be dropped after a prior nonzero check. -/
theorem divide_eval (valid : Holds args fs) (wa : a.eval args ≤ ceiling)
    (wb : b.eval args ≤ ceiling) (agree : Agrees args next observe) (mode : Mode) :
    (divide fs d a b next).eval args =
      finishOp observe (d.cfg.eval mode.code (a.eval args) (b.eval args)) := by
  by_cases zero : b.eval args = 0
  · have needed : positive fs b = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have pos := positive_safe valid wb yes
      omega
    cases d <;> simp [divide, needed, Plan.eval, Test.eval, Num.eval, LLVM.Pred.eval,
      zero, Division.cfg, Binary.eval, finishOp]
  have pos := Nat.pos_of_ne_zero zero
  have defined : d.target.eval (a.eval args) (b.eval args) =
      some (d.value (a.eval args) (b.eval args)) := by
    cases d <;> simp [Division.target, Division.value, LLVM.Bin.eval, LLVM.Bin.valid,
      LLVM.Bin.value, zero]
  have source : d.cfg.eval mode.code (a.eval args) (b.eval args) =
      .ok (d.value (a.eval args) (b.eval args)) := by
    cases d <;> simp [Division.cfg, Binary.eval, Division.value, zero]
  have below : d.value (a.eval args) (b.eval args) ≤ a.eval args := by
    cases d with
    | div => exact Nat.div_le_self ..
    | rem => exact Nat.mod_le ..
  have small := Nat.lt_succ_of_le (Nat.le_trans below wa)
  dsimp only [divide]
  rw [source, finishOp]
  have guarded : (Test.cmp .eq b (.lit 0)).eval args = false := by
    simp [Test.eval, LLVM.Pred.eval, Num.eval, zero]
  have success := instruction_eval (a := a) (b := b)
    (k := fun v => next (afterDivision fs d a b v) v) defined
  split
  · rw [success.1]
    exact agree.word (valid.afterDivision wa wb pos success.2) small success.2
  · rw [Plan.eval, ite_eq_right (by simp [guarded]), success.1]
    exact agree.word (valid.afterDivision wa wb pos success.2) small success.2

private theorem in_range {count : Num} (valid : Holds args fs) (wa : a.eval args ≤ ceiling)
    (small : count.eval args < 64) (agree : Agrees args next observe) :
    (instruction dir.target a count (next fs)).eval args =
      finishOp observe (dir.cfg.eval .checked (a.eval args) (count.eval args)) := by
  have facts := eliminate_shift (x := a.eval args) (y := count.eval args)
    (b := ⟨0, count.eval args⟩) (Nat.lt_succ_of_le wa) ⟨Nat.zero_le _, Nat.le_refl _⟩ small .checked
  obtain ⟨left, goodLeft, right, goodRight⟩ := facts
  cases dir with
  | left =>
    rw [Direction.target, Direction.cfg, (instruction_eval goodLeft).1, left, finishOp]
    exact agree.word valid (Nat.mod_lt _ (by decide)) rfl
  | right =>
    rw [Direction.target, Direction.cfg, (instruction_eval goodRight).1, right, finishOp]
    exact agree.word valid (Nat.lt_of_le_of_lt (Nat.shiftRight_le ..) (Nat.lt_succ_of_le wa)) rfl

private theorem masked_eq (dir : Direction) (lhs rhs : Nat) :
    dir.cfg.eval .wrap lhs rhs = dir.cfg.eval .checked lhs (rhs &&& 63) := by
  have mask : rhs &&& 63 = rhs % 64 := Nat.and_two_pow_sub_one_eq_mod rhs 6
  cases dir <;> simp [Direction.cfg, Binary.eval, Compiler.shift, mask,
    Nat.mod_lt rhs (by decide : 0 < 64)]

/-- Masking and checking are distinct operations, since a checked shift
by the word width must trap. -/
theorem shift_eval (valid : Holds args fs) (wa : a.eval args ≤ ceiling)
    (wb : b.eval args ≤ ceiling) (agree : Agrees args next observe) (mode : Mode) :
    (shift fs mode dir a b next).eval args =
      finishOp observe (dir.cfg.eval mode.code (a.eval args) (b.eval args)) := by
  cases mode with
  | wrap =>
    rw [shift, Mode.code, masked_eq]
    have mask : b.eval args &&& 63 = b.eval args % 64 := Nat.and_two_pow_sub_one_eq_mod _ 6
    have small : (Num.binary .bitAnd b (.lit 63)).eval args < 64 := by
      change b.eval args &&& 63 < 64
      rw [mask]
      exact Nat.mod_lt _ (by decide)
    exact in_range valid wa small agree
  | checked =>
    rw [shift, Mode.code]
    by_cases small : b.eval args < 64
    · have flag : (Test.cmp .uge b (.lit 64)).eval args = false := by
        simp [Test.eval, LLVM.Pred.eval, Num.eval, small]
      split
      · exact in_range valid wa small agree
      · rw [Plan.eval, ite_eq_right (by simp [flag])]
        exact in_range valid wa small agree
    · have big := Nat.le_of_not_gt small
      have over := Nat.le_trans big (valid.bounds wb).1.2
      cases dir <;> simp [Nat.not_lt.mpr over, Plan.eval, Test.eval, LLVM.Pred.eval, Num.eval,
        Direction.cfg, Binary.eval, Compiler.shift, finishOp, small, big]

/-- All ten binary forms simulate source evaluation, including when
the selected operation terminates the program at a handler. -/
theorem binary_eval (valid : Holds args fs) (agree : Agrees args next observe)
    {u v : U64} (lhs : a.eval args = u.val) (rhs : b.eval args = v.val)
    (mode : Mode) (op : Operator) :
    (binary fs mode a b next op).eval args = finish observe (op.eval mode u v) := by
  have wa : a.eval args ≤ ceiling := lhs.symm ▸ Nat.le_of_lt_succ u.isLt
  have wb : b.eval args ≤ ceiling := rhs.symm ▸ Nat.le_of_lt_succ v.isLt
  have align {i : Binary} {o : Operator} (h : decodeOperator i = some o) :
      finishOp observe (i.eval mode.code (a.eval args) (b.eval args)) =
        finish observe (o.eval mode u v) := by
    rw [lhs, rhs]
    exact finish_operator mode u v h
  cases op <;> rw [binary]
  case add | sub | mul => exact (arithmetic_eval valid wa wb agree mode).trans (align rfl)
  case div | rem => exact (divide_eval valid wa wb agree mode).trans (align rfl)
  case shl | shr => exact (shift_eval valid wa wb agree mode).trans (align rfl)
  case bitAnd =>
    exact agree.word (n := u.val &&& v.val) (result := .binary .bitAnd a b)
      valid (Nat.and_lt_two_pow u.val v.isLt) (by simp [Num.eval, LLVM.Bin.value, lhs, rhs])
  case bitOr =>
    exact agree.word (n := u.val ||| v.val) (result := .binary .bitOr a b)
      valid (Nat.or_lt_two_pow u.isLt v.isLt) (by simp [Num.eval, LLVM.Bin.value, lhs, rhs])
  case bitXor =>
    exact agree (n := .binary .xor a b) (v := ⟨_, Nat.xor_lt_two_pow u.isLt v.isLt⟩)
      valid (by simp [Num.eval, LLVM.Bin.value, lhs, rhs])

end Blood.Scalar.Emit
