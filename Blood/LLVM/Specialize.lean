import Blood.LLVM.Residual

/-! Specialize the LLVM interpreter to a known body, while keeping all
argument values, lengths and elements symbolic. Failure of specialization
is not a runtime trap and cannot certify an input. -/
namespace Blood.LLVM.Residual
open Blood.Scalar

/-- A statically known LLVM type with symbolic contents. -/
inductive Symbol where
  /-- Numeric register. -/
  | word (e : Num)
  /-- Boolean register. -/
  | flag (test : Test)
  /-- Result of a checked intrinsic, before extraction. -/
  | pair (op : Arith) (a b : Num)
  /-- A statically resolved local address. -/
  | stack (r : Reg)
  /-- An offset within the one external allocation. -/
  | index (i : Num)

/-- Concrete register contents at one invocation. -/
def Symbol.realize (args : Args) : Symbol → Value
  | .word e => .word (e.eval args)
  | .flag test => .flag (test.eval args)
  | .pair op a b => .pair (op.low (a.eval args) (b.eval args))
      (op.overflow (a.eval args) (b.eval args))
  | .stack r => .stack r
  | .index i => .index (i.eval args)

/-- Symbolic names have the same scope and shadowing as the interpreter. -/
structure Shadow where
  /-- SSA definitions. -/
  regs : List (Reg × Symbol)
  /-- Initialized stack words. -/
  slots : List (Reg × Num)

/-- Substitute actual values in every symbolic binding. -/
def Shadow.realize (args : Args) (s : Shadow) : Frame :=
  ⟨s.regs.map (fun (r, v) => (r, v.realize args)),
   s.slots.map (fun (r, v) => (r, v.eval args)), args.data⟩

/-- The symbolic argument registers. -/
def entry : ABI → Shadow
  | .unary => ⟨[("arg_0", .word .x)], []⟩
  | .binary => ⟨[("arg_0", .word .x), ("arg_1", .word .y)], []⟩
  | .slice => ⟨[("arg_0_ptr", .index (.lit 0)), ("arg_0_len", .word .length),
    ("arg_1", .word .y)], []⟩

theorem initial_eq (abi : ABI) (a : Inputs abi) :
    initial abi a = (entry abi).realize (inputs abi a) := by cases abi <;> rfl

/-- Resolve a static word use. -/
def Shadow.word (s : Shadow) : Word → Option Num
  | .lit n => if n < 2^64 then some (.lit n) else none
  | .reg r => do
    let .word v ← s.regs.lookup r | none
    return v

/-- Resolve a static Boolean use. -/
def Shadow.flag (s : Shadow) (r : Reg) : Option Test := do
  let .flag test ← s.regs.lookup r | none
  return test

/-- A state transition carries exactly the guard needed to justify it. -/
structure Effect where
  /-- Obligation on the dynamic inputs. -/
  test : Test
  /-- State conditional on success. -/
  out : Shadow

/-- A redefinition would violate the straight-line SSA discipline. -/
def Shadow.define (s : Shadow) (r : Reg) (v : Symbol) (test : Test := .always) :
    Option Effect :=
  if (s.regs.lookup r).isSome then none else
    some ⟨test, {s with regs := (r, v) :: s.regs}⟩

/-- Specialize one instruction. Only arithmetic and external memory
requirements remain at runtime. -/
def specialize (s : Shadow) : Inst → Option Effect
  | .alloca dst => s.define dst (.stack dst)
  | .store x ptr => do
    let .stack name ← s.regs.lookup ptr | none
    return ⟨.always, {s with slots := (name, ← s.word x) :: s.slots}⟩
  | .load dst ptr => do
    match ← s.regs.lookup ptr with
    | .stack name => s.define dst (.word (← s.slots.lookup name))
    | .index i => s.define dst (.word (.load i)) (.readable i)
    | .word _ | .flag _ | .pair .. => none
  | .binary dst op x y => do
    let a ← s.word x
    let b ← s.word y
    s.define dst (.word (.binary op a b)) (.valid op a b)
  | .compare dst op x y => do
    s.define dst (.flag (.cmp op (← s.word x) (← s.word y)))
  | .checked dst op x y => do
    s.define dst (.pair op (← s.word x) (← s.word y))
  | .extract dst pair part => do
    let .pair op a b ← s.regs.lookup pair | none
    let v := match part with
      | .sum => Symbol.word (.low op a b)
      | .carry => Symbol.flag (.overflow op a b)
    s.define dst v
  | .assume cond => do return ⟨← s.flag cond, s⟩
  | .element dst base idx => do
    let .index start ← s.regs.lookup base | none
    let offset := Num.offset start (← s.word idx)
    s.define dst (.index offset) (.within offset)

/-- Transfer a sequence, retaining all obligations in program order. -/
def sequence (post : Shadow → Option Plan) : List Inst → Shadow → Option Plan
  | [], s => post s
  | i :: rest, s => do
    let step ← specialize s i
    let tail ← sequence post rest step.out
    return tail.prepend step.test

/-- A bounds handler still needs both its diagnostic operands. -/
def handler (s : Shadow) : Runtime → Option Answer
  | .overflow => some .overflow
  | .division => some .division
  | .shift => some .shift
  | .bounds index len => do
    let _ ← s.word index
    let _ ← s.word len
    return .bounds

/-- Preserve both successors of a conditional. -/
def transfer (next : Label → Shadow → Option Plan) (term : Term) (s : Shadow) :
    Option Plan :=
  match term with
  | .ret value => do return .ret (← s.word value)
  | .trap kind _ => do return .stop (← handler s kind)
  | .jump dest => next dest s
  | .branch cond yes no _ => do return .branch (← s.flag cond) (← next yes s) (← next no s)

/-- Recover a path tree from a known block table. -/
def walk (bs : List Block) : Nat → Label → Shadow → Option Plan
  | 0, _, _ => none
  | n + 1, pc, s => do
    let b ← bs.find? (·.label == pc)
    sequence (transfer (walk bs n) b.term) b.code s

/-- The only input-dependent work left is the residual program. -/
def compile (f : Function) (budget : Nat) : Option Plan := do
  let b ← f.blocks.head?
  walk f.blocks budget b.label (entry f.abi)

end Blood.LLVM.Residual
