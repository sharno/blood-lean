import Blood.Scalar.Emit.Binary

/-! Continuation-based source lowering. The two sides of a conditional
compile in separate fact environments. A failed operand never enters
the continuation that would evaluate the next operand. -/
namespace Blood.Scalar.Emit
open Blood.Prove.Interval Blood.LLVM.Residual

/-- Which symbolic ABI operand denotes a word parameter. -/
def parameter : {abi : ABI} → Var abi → Num
  | _, .only | _, .left => .x
  | _, .right | _, .index => .y

/-- The pointer addition may reach one-past, but the load may not.
A bounds trap must be an actual branch before both operations. -/
def access (fs : Facts) (index : Num) (next : Next) : Plan :=
  let ptr := Num.offset (.lit 0) index
  .branch (.cmp .uge index .length) (.stop .bounds)
    (.require (.within ptr) (.require (.readable ptr) (next fs (.load ptr))))

/-- Lower any expression of the scalar source language. Intermediate
expressions can introduce both guard branches and source conditionals. -/
def lower (mode : Mode) : {abi : ABI} → Expr abi → Facts → Next → Plan
  | _, .lit n, fs, next => next fs (.lit n.val)
  | _, .var v, fs, next => next fs (parameter v)
  | _, .binary op left right, fs, next =>
    lower mode left fs fun afterLeft a =>
      lower mode right afterLeft fun afterRight b => binary afterRight mode a b next op
  | _, .ifGt left right yes no, fs, next =>
    lower mode left fs fun afterLeft a =>
      lower mode right afterLeft fun afterRight b =>
        .branch (.cmp .ugt a b)
          (lower mode yes (greater afterRight a b) next)
          (lower mode no (smaller afterRight a b) next)
  | _, .read i, fs, next =>
    lower mode i fs fun updated idx => access updated idx next

/-- Entry assumption emitted for slice arguments. -/
def entryGuard (abi : ABI) (body : Plan) : Plan :=
  match abi with
  | .slice => .require (.cmp .ule .length (.lit (2^63-1))) body
  | .unary | .binary => body

/-- A complete reference lowering, including the ABI and return. -/
def emit (d : Definition) : Plan :=
  entryGuard d.abi (lower d.mode d.body [] (fun _ n => .ret n))

private theorem sequence (first : Result) (second : U64 → Result) (observe : Observe) :
    finish observe (first >>= second) = finish (fun w => finish observe (second w)) first := by
  cases first with
  | ok => rfl
  | error f => cases f <;> rfl

private theorem parameter_eval {abi : ABI} (v : Var abi) (a : Inputs abi) :
    (parameter v).eval (inputs abi a) = (v.get a).val := by
  cases v <;> rfl

private theorem access_eval {xs : Slice} {i index : U64} {n : Num}
    {fs : Facts} {next : Next} {observe : Observe}
    (valid : Holds (inputs .slice (xs, i)) fs)
    (given : n.eval (inputs .slice (xs, i)) = index.val)
    (agree : Agrees (inputs .slice (xs, i)) next observe) :
    (access fs n next).eval (inputs .slice (xs, i)) = finish observe (xs.get index) := by
  generalize env : inputs .slice (xs, i) = args at *
  have slice : args.data = some xs := by rw [← env]; rfl
  simp only [access, Plan.eval, Test.eval, Num.eval, given, slice, LLVM.Pred.eval,
    Option.map_some, Option.getD_some, Option.any_some, decide_eq_true_eq, Nat.zero_add]
  by_cases ok : index.val < xs.size
  · have got : args.read index.val = some (xs.read ⟨index.val, ok⟩).val := by
      simp [Args.read, slice, ok]
    rw [ite_eq_right (Nat.not_le.mpr ok), ite_eq_left (Nat.le_of_lt ok), got]
    simp only [Option.isSome_some, ↓reduceIte, Slice.get, dite_eq_left ok, finish]
    apply agree valid
    simp [Num.eval, given, got]
  · simp [Nat.le_of_not_gt ok, Slice.get, ok, finish]

/-- The lowering preserves every value and every fault for arbitrary
valid facts and any continuation respecting the representation relation. -/
theorem lower_eval (mode : Mode) {abi : ABI} (e : Expr abi) (args : Inputs abi)
    {fs : Facts} {next : Next} {observe : Observe}
    (valid : Holds (inputs abi args) fs) (agree : Agrees (inputs abi args) next observe) :
    (lower mode e fs next).eval (inputs abi args) = finish observe (e.eval mode args) := by
  induction e generalizing fs next observe with
  | lit n => exact agree (n := .lit n.val) (v := n) valid rfl
  | var v => exact agree valid (parameter_eval v args)
  | binary op left right il ir =>
    rw [lower, Expr.eval, sequence]
    apply il _ valid
    intro afterLeft a u first lhs
    dsimp only
    rw [sequence]
    apply ir _ first
    intro afterRight b v second rhs
    dsimp only
    exact binary_eval second agree lhs rhs mode op
  | ifGt left right yes no il ir iy ineg =>
    rw [lower, Expr.eval, sequence]
    apply il _ valid
    intro afterLeft a u first lhs
    dsimp only
    rw [sequence]
    apply ir _ first
    intro afterRight b v second rhs
    dsimp only
    have wa : a.eval _ ≤ ceiling := lhs.symm ▸ Nat.le_of_lt_succ u.isLt
    have wb : b.eval _ ≤ ceiling := rhs.symm ▸ Nat.le_of_lt_succ v.isLt
    rw [Plan.eval]
    split
    · rename_i flag
      simp only [Test.eval, LLVM.Pred.eval, decide_eq_true_eq] at flag
      rw [ite_eq_left (show u.val > v.val by rwa [← lhs, ← rhs])]
      exact iy _ (second.greater wa wb flag) agree
    · rename_i flag
      simp only [Test.eval, LLVM.Pred.eval, decide_eq_true_eq] at flag
      rw [ite_eq_right (show ¬u.val > v.val by rwa [← lhs, ← rhs])]
      exact ineg _ (second.smaller wa wb flag) agree
  | read index ih =>
    rw [lower, Expr.eval, sequence]
    apply ih _ valid
    intro updated idx n held eq
    exact access_eval held eq agree

/-- Every typed expression evaluates to a defined residual answer, and
that answer is exactly the return or first trap in source order. -/
theorem correct (d : Definition) (args : Inputs d.abi) :
    (emit d).eval (inputs d.abi args) = some (answer (d.call args)) := by
  have core := lower_eval d.mode d.body args (fs := []) (next := fun _ n => .ret n)
    (observe := fun v => some (.value v.val))
    (by simp [Holds]) (by intro fs n v _ eq; simp [Plan.eval, eq])
  have guard (abi : ABI) (a : Inputs abi) (p : Plan) :
      (entryGuard abi p).eval (inputs abi a) = p.eval (inputs abi a) := by
    cases abi with
    | unary | binary => rfl
    | slice =>
      obtain ⟨xs, i⟩ := a
      have size : xs.size ≤ 2^63-1 := by have := xs.extent; omega
      simp [entryGuard, Plan.eval, Test.eval, LLVM.Pred.eval, Num.eval, inputs, size]
  rw [emit, guard, core, Definition.call]
  cases d.body.eval d.mode args with
  | ok => rfl
  | error f => cases f <;> rfl

end Blood.Scalar.Emit
