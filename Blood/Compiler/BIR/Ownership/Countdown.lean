import Blood.Compiler.BIR.Arithmetic
import Blood.Compiler.BIR.Wire.Sound

namespace Blood.Compiler.BIR.Ownership.Countdown
open Wire (Id Instruction Operation)

/-- A function-local physical register. -/
abbrev Reg := Id .reg

/-- The predecessor ends by asking whether this exact place exceeds
zero. A subsequent reload sees the same address even if these three
instructions overwrite unrelated registers. -/
def tests (p : Wire.Place) (flag : Reg) : List Operation → Bool
  | [.const zero (.scalar .u64 z), .load x q, .binary dst _ .gt a b] =>
    z.val == 0 && q == p && dst == flag && a == x && b == zero && x != zero
  | _ => false

/-- The last three operations in execution order. -/
def tail (b : Wire.Block) := (b.insts.reverse.take 3).reverse.map Wire.Instruction.op

/-- Both labels of the branch are checked so that the false arm cannot
also reach the unchecked subtraction. -/
def guards (target : Id .block) (p : Wire.Place) (prev : Wire.Block) : Bool :=
  match prev.term with
  | .branch flag yes no _ => yes == target && no != target && tests p flag (tail prev)
  | .jump _ | .ret .. | .trap .. | .switch .. | .interrupt .. => false

/-- The first two operations are a constant one and a fresh load from
the tested place. The subtraction must use their actual results. -/
def operands (x one : Reg) : List Operation → Option Wire.Place
  | [.const c (.scalar .u64 value), .load a p] =>
    if value.val == 1 && c == one && a == x && x != one && p.steps.all Wire.Projection.structural
    then some p else none
  | _ => none

/-- All possible incoming edges establish the same fact. The entry
block can also be reached directly, so this rule never applies there. -/
def decrement (blocks : List Wire.Block) (b : Wire.Block) (i : Nat) (x one : Reg) : Bool :=
  i == 2 && b.id.index != 0 &&
    (operands x one ((b.insts.take 2).map Wire.Instruction.op)).any fun p =>
      blocks.all fun prev => !prev.term.targets.contains b.id || guards b.id p prev

/-- All other proof-specialized arithmetic is outside the ownership
fragment. The file's default arithmetic policy does not change whether
a particular opcode needs a proof. -/
def accepts (blocks : List Wire.Block) (b : Wire.Block) (i : Nat) (ins : Instruction) : Bool :=
  match ins.op with
  | .binary _ _ .subNoWrap x y => decrement blocks b i x y
  | .binary _ _ op .. => (wordOp .checked op).any (·.guard == .runtime)
  | .const .. | .copy .. | .load .. | .take .. | .store .. | .drop .. | .contractEnd |
    .unwindBegin .. | .unwindEnd .. | .make .. | .checkBounds .. | .strConst .. |
    .strLen .. | .strSlice .. | .sliceLen .. | .call .. => true

/-- Check every physical ordinal. -/
def valid (blocks : List Wire.Block) : Bool :=
  blocks.all fun b => Wire.Layout.numbered (accepts blocks b) b.insts

/-- A removed arithmetic guard is always the specific checked case,
regardless of the function's ambient mode. -/
theorem guarded {bs : List Wire.Block} {b : Wire.Block} {i : Nat} {ins : Instruction}
    {r x y : Reg} {ty : Wire.Id .type} {op : Wire.Binary} {mode : Overflow} {a : Arithmetic}
    (ok : valid bs = true) (mem : b ∈ bs) (index : b.insts[i]? = some ins)
    (inst : ins.op = .binary r ty op x y) (lift : wordOp mode op = some a)
    (need : a.guard = .required) : op = .subNoWrap ∧ decrement bs b i x y = true := by
  have each := Wire.Layout.numbered_get (List.all_eq_true.mp ok _ mem) index
  simp only [accepts, inst] at each
  cases op <;> cases lift <;> first | contradiction | exact ⟨rfl, each⟩

end Blood.Compiler.BIR.Ownership.Countdown
