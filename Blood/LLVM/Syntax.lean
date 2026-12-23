import Blood.Scalar

/-! Syntax of the instructions used by the first six emitted LLVM
definitions. Target operations are independent of the checked Blood graph.
The printer retains register names, labels, control flow and alignment. -/
namespace Blood.LLVM
open Blood.Scalar

/-- A local SSA name, with the percent sign supplied by the printer. -/
structure Reg where
  /-- Text after the sigil. -/
  name : String
deriving DecidableEq

/-- A branch destination. -/
structure Label where
  /-- Text of the block header. -/
  name : String
deriving DecidableEq

instance : Coe String Reg := ⟨Reg.mk⟩
instance : Coe String Label := ⟨Label.mk⟩

/-- An operand expected to denote an i64. -/
inductive Word where
  /-- A local use. -/
  | reg (src : Reg)
  /-- Nonnegative decimal literal. -/
  | lit (value : Nat)
deriving DecidableEq

/-- Integer operations with both a wrapping form and a checked intrinsic. -/
inductive Arith where
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
deriving DecidableEq, Repr

/-- An arithmetic no-wrap assertion is a semantic obligation. -/
inductive Wrap where
  /-- No flags. -/
  | modular
  /-- No unsigned overflow is permitted. -/
  | nuw
deriving DecidableEq, Repr

/-- LLVM integer binary operations in this projection. -/
inductive Bin where
  /-- Arithmetic with its actual flags. -/
  | arith (op : Arith) (flag : Wrap)
  /-- Unsigned quotient. -/
  | udiv
  /-- Unsigned remainder. -/
  | urem
  /-- Shift left with no no-wrap flags. -/
  | shl
  /-- Logical right shift. -/
  | lshr
  /-- Bitwise conjunction. -/
  | bitAnd
  /-- Bitwise disjunction. -/
  | bitOr
  /-- Bitwise exclusive disjunction. -/
  | xor
deriving DecidableEq, Repr

/-- Integer comparisons. -/
inductive Pred where
  /-- Equality. -/
  | eq
  /-- Unsigned greater than. -/
  | ugt
  /-- Unsigned greater than or equal. -/
  | uge
  /-- Unsigned less than or equal. -/
  | ule
deriving DecidableEq, Repr

/-- The two components of an unsigned overflow intrinsic. -/
inductive Part where
  /-- Low 64 bits. -/
  | sum
  /-- Overflow bit. -/
  | carry
deriving DecidableEq

/-- Ordinary instructions, with fixed i64 access size and alignment 8. -/
inductive Inst where
  /-- Allocate one local word. -/
  | alloca (dst : Reg)
  /-- Store a word into a local slot. -/
  | store (src : Word) (ptr : Reg)
  /-- Read one word. -/
  | load (dst ptr : Reg)
  /-- Integer operation. -/
  | binary (dst : Reg) (op : Bin) (x y : Word)
  /-- Integer comparison. -/
  | compare (dst : Reg) (op : Pred) (x y : Word)
  /-- Unsigned arithmetic with overflow indication. -/
  | checked (dst : Reg) (op : Arith) (x y : Word)
  /-- Extract one component of an aggregate. -/
  | extract (dst pair : Reg) (part : Part)
  /-- LLVM assumption. Failure is undefined. -/
  | assume (cond : Reg)
  /-- Inbounds word offset from a slice base. -/
  | element (dst base : Reg) (index : Word)
deriving DecidableEq

/-- Branch weight metadata. -/
inductive Weight where
  /-- No metadata. -/
  | plain
  /-- Unlikely true edge. -/
  | cold
deriving DecidableEq

/-- Blood's terminating runtime calls in these functions. -/
inductive Runtime where
  /-- Checked arithmetic failed. -/
  | overflow
  /-- Divide by zero. -/
  | division
  /-- Excessive shift count. -/
  | shift
  /-- Slice bounds failure, with both diagnostic operands. -/
  | bounds (index size : Word)
deriving DecidableEq

/-- The end of a basic block. -/
inductive Term where
  /-- Unconditional edge. -/
  | jump (label : Label)
  /-- Test an i1 and transfer. -/
  | branch (cond : Reg) (left right : Label) (weight : Weight)
  /-- Return one word. -/
  | ret (value : Word)
  /-- A nonreturning call followed by unreachable. -/
  | trap (kind : Runtime) (site : Nat)
deriving DecidableEq

/-- A labelled LLVM block. -/
structure Block where
  /-- Label defined by the block. -/
  label : Label
  /-- Instructions before the terminator. -/
  code : List Inst
  /-- Control transfer. -/
  term : Term
deriving DecidableEq

/-- Additional function attributes present in the emitted examples. -/
inductive Attrs where
  /-- No additional attributes. -/
  | plain
  /-- Alignment 64. -/
  | aligned
  /-- The attribute set of the wrapping addition. -/
  | pure
deriving DecidableEq

/-- An internal function with a name, emitted symbol suffix and body. -/
structure Function where
  /-- Source identifier. -/
  name : String
  /-- Unique suffix as spelled by the compiler. -/
  suffix : String
  /-- Formal parameters. -/
  abi : ABI
  /-- Additional attributes. -/
  attrs : Attrs
  /-- Blocks in textual order, entry first. -/
  blocks : List Block
deriving DecidableEq

private def localName (r : Reg) : String := "%" ++ r.name

private def operand : Word → String
  | .reg r => localName r
  | .lit n => toString n

private def arithName : Arith → String
  | .add => "add"
  | .sub => "sub"
  | .mul => "mul"

private def binName : Bin → String
  | .arith op .modular => arithName op
  | .arith op .nuw => arithName op ++ " nuw"
  | .udiv => "udiv"
  | .urem => "urem"
  | .shl => "shl"
  | .lshr => "lshr"
  | .bitAnd => "and"
  | .bitOr => "or"
  | .xor => "xor"

private def predName : Pred → String
  | .eq => "eq"
  | .ugt => "ugt"
  | .uge => "uge"
  | .ule => "ule"

private def instruction : Inst → String
  | .alloca dst => s!"{localName dst} = alloca i64, align 8"
  | .store x ptr => s!"store i64 {operand x}, ptr {localName ptr}, align 8"
  | .load dst ptr => s!"{localName dst} = load i64, ptr {localName ptr}, align 8"
  | .binary dst op x y => s!"{localName dst} = {binName op} i64 {operand x}, {operand y}"
  | .compare dst op x y => s!"{localName dst} = icmp {predName op} i64 {operand x}, {operand y}"
  | .checked dst op x y =>
    localName dst ++ " = call { i64, i1 } @llvm.u" ++ arithName op ++
      ".with.overflow.i64(i64 " ++ operand x ++ ", i64 " ++ operand y ++ ")"
  | .extract dst pair part =>
    let idx := match part with | .sum => "0" | .carry => "1"
    localName dst ++ " = extractvalue { i64, i1 } " ++ localName pair ++ ", " ++ idx
  | .assume cond => s!"call void @llvm.assume(i1 {localName cond})"
  | .element dst base idx =>
    s!"{localName dst} = getelementptr inbounds i64, ptr {localName base}, i64 {operand idx}"

private def trapCall (suffix : String) (site : Nat) (kind : Runtime) : String :=
  let loc := s!"ptr @.site_.fn_{suffix}_{site}"
  let (key, args) := match kind with
    | .overflow => ("integer_overflow", loc)
    | .division => ("division_by_zero", loc)
    | .shift => ("shift_out_of_bounds", loc)
    | .bounds x n => ("bounds", s!"{loc}, i64 {operand x}, i64 {operand n}")
  s!"call void @__blood_trap_{key}({args}) #1\n  unreachable"

private def terminator (suffix : String) : Term → String
  | .jump dest => "br label %" ++ dest.name
  | .branch c a b weight =>
    let extra := match weight with | .cold => ", !prof !0" | .plain => ""
    s!"br i1 {localName c}, label %{a.name}, label %{b.name}{extra}"
  | .ret x => "ret i64 " ++ operand x
  | .trap kind n => trapCall suffix n kind

private def params : ABI → String
  | .unary => "i64 noundef %arg_0"
  | .binary => "i64 noundef %arg_0, i64 noundef %arg_1"
  | .slice => "ptr noalias readonly nocapture align 8 %arg_0_ptr, i64 noundef %arg_0_len, i64 noundef %arg_1"

private def attributes : Attrs → String
  | .plain => ""
  | .aligned => " align 64"
  | .pure => " nofree nosync memory(argmem: read) willreturn mustprogress"

private def blockText (suffix : String) (b : Block) : String :=
  b.label.name ++ ":\n" ++ String.join (b.code.map fun i => "  " ++ instruction i ++ "\n") ++
    "  " ++ terminator suffix b.term ++ "\n"

/-- Exact target syntax for the emitted projection, including all labels,
attributes, SSA operands, branch weights and trap sites. -/
def Function.render (f : Function) : String :=
  "define internal fastcc noundef i64 @blood$probe_probe." ++ f.name ++ "$" ++ f.suffix ++
    "(" ++ params f.abi ++ ") inlinehint" ++ attributes f.attrs ++ " #0 {\n" ++
    String.join (f.blocks.map (blockText f.suffix)) ++ "}\n"

end Blood.LLVM
