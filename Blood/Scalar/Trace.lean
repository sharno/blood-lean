import Blood.Scalar.Source

/-! A common language for translation validation. Merely comparing the
expression reaching a return loses dead but trapping evaluations. The
trace records the evaluation order of all arithmetic and subscript
operations and distinguishes the two paths of each conditional. -/
namespace Blood.Scalar

/-- A path-sensitive record of computation, independent of temporary names. -/
inductive Trace (k : ABI) where
  /-- Produce the final word. -/
  | ret (value : Expr k)
  /-- Evaluate an operation before proceeding, even if its result is dead. -/
  | visit (value : Expr k) (next : Trace k)
  /-- Only the selected path runs. -/
  | branch (left right : Expr k) (yes no : Trace k)
deriving DecidableEq

variable {k : ABI}

theorem ok_bind {α β : Type} (x : α) (f : α → Except Fault β) :
    (Except.ok x >>= f) = f x := rfl

/-- Source semantics of the recorded operations. -/
def Trace.eval (mode : Mode) (args : Inputs k) : Trace k → Result
  | .ret e => e.eval mode args
  | .visit e next => do
    let _ ← e.eval mode args
    next.eval mode args
  | .branch l r yes no => do
    let x ← l.eval mode args
    let y ← r.eval mode args
    if x.val > y.val then yes.eval mode args else no.eval mode args

/-- Lower expressions in continuation-passing style. The continuation
receives the residual expression along a particular path. This also
handles conditionals inside operands and subscripts. -/
def Expr.lower : {k : ABI} → Expr k → (Expr k → Trace k) → Trace k
  | _, .lit n, done => done (.lit n)
  | _, .var v, done => done (.var v)
  | _, .binary op l r, done =>
    l.lower fun a => r.lower fun b =>
      .visit (.binary op a b) (done (.binary op a b))
  | _, .ifGt l r yes no, done =>
    l.lower fun a => r.lower fun b => .branch a b (yes.lower done) (no.lower done)
  | _, .read index, done =>
    index.lower fun i => .visit (.read i) (done (.read i))

/-- Every continuation that respects the computed value can be lowered.
The proof includes the first-fault case on every edge. -/
theorem Expr.lower_correct (mode : Mode) (e : Expr k) (args : Inputs k)
    (done : Expr k → Trace k) (f : U64 → Result)
    (cont : ∀ v x, v.eval mode args = .ok x → (done v).eval mode args = f x) :
    (e.lower done).eval mode args = (e.eval mode args >>= f) := by
  induction e generalizing f with
  | lit n => exact cont (.lit n) n rfl
  | var v => exact cont (.var v) (v.get args) rfl
  | binary op l r ihl ihr =>
    rw [lower]
    simp only [eval, bind_assoc]
    apply ihl
    intro a x ha
    apply ihr
    intro b y hb
    simp only [Trace.eval]
    have normal : (Expr.binary op a b).eval mode args = op.eval mode x y := by
      simp only [eval, ha, hb, ok_bind]
    rw [normal]
    cases h : op.eval mode x y with
    | error => rfl
    | ok n => exact cont _ n (normal.trans h)
  | ifGt l r yes no ihl ihr ihy ihn =>
    rw [lower]
    simp only [eval, bind_assoc]
    apply ihl
    intro a x ha
    apply ihr
    intro b y hb
    simp only [Trace.eval, ha, hb, ok_bind]
    split
    · exact ihy args done f cont
    · exact ihn args done f cont
  | read index ih =>
    rw [lower]
    simp only [eval, bind_assoc]
    apply ih
    intro a i ha
    simp only [Trace.eval]
    have normal : (Expr.read a).eval mode args = args.1.get i := by
      simp only [eval, ha, ok_bind]
    rw [normal]
    cases h : args.1.get i with
    | error => rfl
    | ok n => exact cont _ n (normal.trans h)

/-- The normalization used by the validator. -/
def Expr.trace (e : Expr k) : Trace k := e.lower .ret

theorem Expr.trace_correct (e : Expr k) (mode : Mode) (args : Inputs k) :
    e.trace.eval mode args = e.eval mode args := by
  have h := lower_correct mode e args .ret .ok (fun _ _ ok => ok)
  cases eq : e.eval mode args <;> rw [eq] at h <;> exact h

end Blood.Scalar
