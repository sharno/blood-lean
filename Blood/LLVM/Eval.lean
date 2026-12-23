import Blood.LLVM.Syntax

/-! A partial semantics of the emitted LLVM subset. An undefined load,
a missing label, a failed assumption, division by zero or an excessive
shift count yields no answer. The only way to observe a Blood trap is
to execute the corresponding runtime call. -/
namespace Blood.LLVM
open Blood.Scalar

/-- A value or an actual runtime trap. Undefined behavior and fuel exhaustion
have no answer and therefore cannot satisfy a value or trap theorem. -/
inductive Answer where
  /-- Returned i64 bits as a natural number. -/
  | value (n : Nat)
  /-- Runtime overflow handler. -/
  | overflow
  /-- Runtime division handler. -/
  | division
  /-- Runtime shift handler. -/
  | shift
  /-- Runtime slice bounds handler. -/
  | bounds
deriving DecidableEq, Repr

/-- LLVM register values in the target projection. -/
inductive Value where
  /-- An i64. -/
  | word (n : Nat)
  /-- An i1. -/
  | flag (b : Bool)
  /-- Low bits and overflow indication of a checked operation. -/
  | pair (sum : Nat) (carry : Bool)
  /-- A pointer into one distinct local allocation. -/
  | stack (name : Reg)
  /-- An aligned pointer into the read-only argument. -/
  | index (position : Nat)
deriving DecidableEq

/-- The register file and memory of an isolated activation. An uninitialized
local has an address but no entry in the table of stored words. -/
structure Frame where
  /-- Local SSA definitions, including formal arguments. -/
  regs : List (Reg × Value)
  /-- Latest writes to stack words, newest first. -/
  slots : List (Reg × Nat)
  /-- The one external allocation, if this signature takes a slice. -/
  data : Option Slice

/-- Create precisely the formal argument names emitted by the ABI. -/
def initial : (kind : ABI) → Inputs kind → Frame
  | .unary, x => ⟨[("arg_0", .word x.val)], [], none⟩
  | .binary, (x, y) => ⟨[("arg_0", .word x.val), ("arg_1", .word y.val)], [], none⟩
  | .slice, (xs, i) =>
    ⟨[("arg_0_ptr", .index 0), ("arg_0_len", .word xs.size), ("arg_1", .word i.val)], [], some xs⟩

/-- Uses must supply the required LLVM type. Oversized constants are outside
this canonical syntax. -/
def Frame.word (s : Frame) : Word → Option Nat
  | .lit n => if n < 2^64 then some n else none
  | .reg name => do
    let .word n ← s.regs.lookup name | none
    return n

/-- An i1 use cannot read a word or a pointer. -/
def Frame.flag (s : Frame) (r : Reg) : Option Bool := do
  let .flag b ← s.regs.lookup r | none
  return b

/-- These definitions are acyclic. Reusing a name is rejected. -/
def Frame.define (s : Frame) (r : Reg) (v : Value) : Option Frame :=
  if (s.regs.lookup r).isSome then none else some { s with regs := (r, v) :: s.regs }

/-- An external read must stay strictly inside the allocation. -/
def Frame.load (s : Frame) (ptr : Reg) : Option Nat := do
  match ← s.regs.lookup ptr with
  | .stack name => s.slots.lookup name
  | .index i =>
    let xs ← s.data
    if h : i < xs.size then return (xs.read ⟨i, h⟩).val else none
  | .word _ | .flag _ | .pair .. => none

/-- Low word returned by the arithmetic instruction or intrinsic. -/
def Arith.low (x y : Nat) : Arith → Nat
  | .add => (x + y) % 2^64
  | .sub => (x + 2^64 - y) % 2^64
  | .mul => (x * y) % 2^64

/-- Exact status bit of the unsigned overflow intrinsic. -/
def Arith.overflow (x y : Nat) : Arith → Bool
  | .add => decide (2^64 ≤ x + y)
  | .sub => decide (x < y)
  | .mul => decide (2^64 ≤ x * y)

/-- Obligations for a defined i64 result. We reject even unused poison. -/
def Bin.valid (x y : Nat) : Bin → Bool
  | .arith op .nuw => !op.overflow x y
  | .udiv | .urem => decide (y ≠ 0)
  | .shl | .lshr => decide (y < 64)
  | .arith _ .modular | .bitAnd | .bitOr | .xor => true

/-- Bits used only under the corresponding validity condition. -/
def Bin.value (x y : Nat) : Bin → Nat
  | .arith op _ => op.low x y
  | .udiv => x / y
  | .urem => x % y
  | .shl => (x <<< y) % 2^64
  | .lshr => x >>> y
  | .bitAnd => x &&& y
  | .bitOr => x ||| y
  | .xor => x ^^^ y

/-- A violated precondition cannot produce a Blood trap by itself. -/
def Bin.eval (x y : Nat) (op : Bin) : Option Nat :=
  if op.valid x y then some (op.value x y) else none

/-- The four unsigned comparisons. -/
def Pred.eval (x y : Nat) : Pred → Bool
  | .eq => decide (x = y)
  | .ugt => decide (x > y)
  | .uge => decide (x ≥ y)
  | .ule => decide (x ≤ y)

/-- Evaluate a single LLVM instruction, with explicit register and memory
lookups. An inbounds address may point one past the end but a load may not. -/
def exec (s : Frame) : Inst → Option Frame
  | .alloca dst => s.define dst (.stack dst)
  | .store x ptr => do
    let .stack name ← s.regs.lookup ptr | none
    return { s with slots := (name, ← s.word x) :: s.slots }
  | .load dst ptr => do s.define dst (.word (← s.load ptr))
  | .binary dst op x y => do s.define dst (.word (← op.eval (← s.word x) (← s.word y)))
  | .compare dst op x y => do s.define dst (.flag (op.eval (← s.word x) (← s.word y)))
  | .checked dst op x y => do
    let a ← s.word x
    let b ← s.word y
    s.define dst (.pair (op.low a b) (op.overflow a b))
  | .extract dst pair part => do
    let .pair sum carry ← s.regs.lookup pair | none
    s.define dst (match part with | .sum => .word sum | .carry => .flag carry)
  | .assume cond => do if ← s.flag cond then some s else none
  | .element dst base idx => do
    let .index start ← s.regs.lookup base | none
    let xs ← s.data
    let offset ← s.word idx
    if start + offset ≤ xs.size then s.define dst (.index (start + offset)) else none

/-- Runtime calls require their diagnostic operands to exist. -/
def Runtime.invoke (s : Frame) : Runtime → Option Answer
  | .overflow => some .overflow
  | .division => some .division
  | .shift => some .shift
  | .bounds index size => do
    let _ ← s.word index
    let _ ← s.word size
    return .bounds

/-- One block execution dispatches to another block or produces an answer. -/
def run (blocks : List Block) : Nat → Label → Frame → Option Answer
  | 0, _, _ => none
  | fuel + 1, label, s => do
    let b ← blocks.find? (·.label == label)
    let out ← b.code.foldlM exec s
    match b.term with
    | .jump dest => run blocks fuel dest out
    | .branch cond left right _ =>
      run blocks fuel (if ← out.flag cond then left else right) out
    | .ret x => return .value (← out.word x)
    | .trap kind _ => kind.invoke out

/-- Start at the first block of the emitted definition. -/
def Function.eval (f : Function) (fuel : Nat) (args : Inputs f.abi) : Option Answer := do
  let first ← f.blocks.head?
  run f.blocks fuel first.label (initial f.abi args)

/-- Once a run reaches a return or trap, increasing the budget preserves
that result. There is no timing assumption in a finite certificate. -/
theorem run_more {bs : List Block} {n : Nat} {pc : Label} {s : Frame} {a : Answer}
    (done : run bs n pc s = some a) (extra : Nat) : run bs (n + extra) pc s = some a := by
  induction n generalizing pc s with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.succ_add, run]
    rw [run] at done
    obtain ⟨b, found, next⟩ := Option.bind_eq_some_iff.mp done
    obtain ⟨out, ok, term⟩ := Option.bind_eq_some_iff.mp next
    refine Option.bind_eq_some_iff.mpr ⟨b, found, ?_⟩
    refine Option.bind_eq_some_iff.mpr ⟨out, ok, ?_⟩
    cases e : b.term <;> simp only [e] at term
    case ret | trap => exact term
    case jump => exact ih term
    case branch =>
      obtain ⟨bit, valid, endRun⟩ := Option.bind_eq_some_iff.mp term
      exact Option.bind_eq_some_iff.mpr ⟨bit, valid, ih endRun⟩

theorem Function.eval_more {f : Function} {n : Nat} {args : Inputs f.abi} {a : Answer}
    (done : f.eval n args = some a) (extra : Nat) : f.eval (n + extra) args = some a := by
  obtain ⟨b, found, ok⟩ := Option.bind_eq_some_iff.mp done
  exact Option.bind_eq_some_iff.mpr ⟨b, found, run_more ok extra⟩

end Blood.LLVM
