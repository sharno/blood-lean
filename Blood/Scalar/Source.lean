import Blood.Scalar

/-! An intrinsically typed source language of Blood u64 expressions.
Variables are indexed by the signature that binds them. The evaluator has
no register file, program counter or fallback for missing operands. -/
namespace Blood.Scalar

/-- The arithmetic policy selected by the enclosing Blood function. -/
inductive Mode where
  /-- Default checked arithmetic. -/
  | checked
  /-- Explicit wrapping arithmetic. -/
  | wrap
deriving DecidableEq

/-- Runtime events observable in this fragment. -/
inductive Fault where
  /-- The mathematical result is outside the u64 interval. -/
  | overflow
  /-- An invalid divisor. -/
  | division
  /-- An invalid shift count. -/
  | shift
  /-- An invalid subscript. -/
  | bounds
deriving DecidableEq

/-- A source result is always a word or a specified trap. -/
abbrev Result := Except Fault U64

/-- References to word parameters. The slice itself is available only
through an indexed access. -/
inductive Var : ABI → Type where
  /-- The sole word. -/
  | only : Var .unary
  /-- The left parameter. -/
  | left : Var .binary
  /-- The right parameter. -/
  | right : Var .binary
  /-- The word passed alongside a slice. -/
  | index : Var .slice
deriving DecidableEq

/-- Variable lookup cannot fail. -/
def Var.get : {k : ABI} → Var k → Inputs k → U64
  | _, .only, x => x
  | _, .left, p => p.1
  | _, .right, p => p.2
  | _, .index, p => p.2

/-- Operators whose arguments and result have type u64. -/
inductive Operator where
  /-- Addition. -/
  | add
  /-- Subtraction. -/
  | sub
  /-- Multiplication. -/
  | mul
  /-- Unsigned quotient. -/
  | div
  /-- Remainder. -/
  | rem
  /-- Logical left shift. -/
  | shl
  /-- Logical right shift. -/
  | shr
  /-- Bitwise conjunction. -/
  | bitAnd
  /-- Bitwise disjunction. -/
  | bitOr
  /-- Bitwise exclusive disjunction. -/
  | bitXor
deriving DecidableEq

/-- Truncation is explicit in the source semantics. -/
def low (n : Nat) : U64 := ⟨n % 2^64, Nat.mod_lt n (by decide)⟩

/-- Convert a mathematical nonnegative result under the source policy. -/
def arithmetic (mode : Mode) (n : Nat) : Result :=
  match mode with
  | .wrap => .ok (low n)
  | .checked => if h : n < 2^64 then .ok ⟨n, h⟩ else .error .overflow

/-- Apply the function's overflow policy to a logical shift. -/
def shift (mode : Mode) (count : U64) (op : Nat → Nat) : Result :=
  match mode with
  | .checked => if count.val < 64 then .ok (low (op count.val)) else .error .shift
  | .wrap => .ok (low (op (count.val % 64)))

/-- Source computation, prior to introducing any imperative temporaries. -/
def Operator.eval (mode : Mode) (x y : U64) : Operator → Result
  | .add => arithmetic mode (x.val + y.val)
  | .sub => match mode with
    | .checked => if y.val ≤ x.val then
        .ok ⟨x.val - y.val, Nat.lt_of_le_of_lt (Nat.sub_le ..) x.isLt⟩
      else .error .overflow
    | .wrap => .ok (x - y)
  | .mul => arithmetic mode (x.val * y.val)
  | .div => if y.val = 0 then .error .division else
      .ok ⟨x.val / y.val, Nat.lt_of_le_of_lt (Nat.div_le_self ..) x.isLt⟩
  | .rem => if h : y.val = 0 then .error .division else
      .ok ⟨x.val % y.val, Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero h)) y.isLt⟩
  | .shl => shift mode y (x.val <<< ·)
  | .shr => shift mode y (x.val >>> ·)
  | .bitAnd => .ok (low (x.val &&& y.val))
  | .bitOr => .ok (low (x.val ||| y.val))
  | .bitXor => .ok ⟨x.val ^^^ y.val, Nat.xor_lt_two_pow x.isLt y.isLt⟩

/-- A u64 expression in the indicated context. -/
inductive Expr : ABI → Type where
  /-- Word literal. -/
  | lit {k} (value : U64) : Expr k
  /-- Bound variable. -/
  | var {k} (name : Var k) : Expr k
  /-- Evaluate both operands from left to right. -/
  | binary {k} (op : Operator) (left right : Expr k) : Expr k
  /-- Evaluate only the selected branch. -/
  | ifGt {k} (x y yes no : Expr k) : Expr k
  /-- Load an element of the live slice. -/
  | read (index : Expr .slice) : Expr .slice
deriving DecidableEq

/-- Reading a source slice requires an actual in-bounds witness. -/
def Slice.get (xs : Slice) (i : U64) : Result :=
  if h : i.val < xs.size then .ok (xs.read ⟨i.val, h⟩) else .error .bounds

/-- Source evaluation respects branch selection and propagates the first
fault in evaluation order. -/
def Expr.eval (mode : Mode) : {k : ABI} → Expr k → Inputs k → Result
  | _, .lit n, _ => .ok n
  | _, .var v, args => .ok (v.get args)
  | _, .binary op a b, args => do
    let x ← a.eval mode args
    let y ← b.eval mode args
    op.eval mode x y
  | _, .ifGt a b yes no, args => do
    let x ← a.eval mode args
    let y ← b.eval mode args
    if x.val > y.val then yes.eval mode args else no.eval mode args
  | _, .read idx, args => do args.1.get (← idx.eval mode args)

/-- A single exported definition. -/
structure Definition where
  /-- Unqualified source identifier. -/
  name : String
  /-- Source signature and argument convention. -/
  abi : ABI
  /-- Arithmetic policy. -/
  mode : Mode
  /-- Body scoped by the formal parameters. -/
  body : Expr abi
deriving DecidableEq

/-- Invoke a well-scoped source function. -/
def Definition.call (f : Definition) (args : Inputs f.abi) : Result := f.body.eval f.mode args

private def spelling : Operator → String
  | .add => "+"
  | .sub => "-"
  | .mul => "*"
  | .div => "/"
  | .rem => "%"
  | .shl => "<<"
  | .shr => ">>"
  | .bitAnd => "&"
  | .bitOr => "|"
  | .bitXor => "^"

private def varName : {k : ABI} → Var k → String
  | _, .only => "x"
  | _, .left => "x"
  | _, .right => "y"
  | _, .index => "i"

private def group (nested : Bool) (s : String) : String :=
  if nested then "(" ++ s ++ ")" else s

private def showExpr : {k : ABI} → Expr k → Bool → String
  | _, .lit n, _ => toString n.val ++ "u64"
  | _, .var v, _ => varName v
  | _, .binary op x y, nested =>
    group nested (showExpr x true ++ " " ++ spelling op ++ " " ++ showExpr y true)
  | _, .ifGt x y a b, nested =>
    group nested ("if " ++ showExpr x true ++ " > " ++ showExpr y true ++ " { " ++
      showExpr a false ++ " } else { " ++ showExpr b false ++ " }")
  | _, .read idx, _ => "xs[" ++ showExpr idx false ++ "]"

private def signature : ABI → String
  | .unary => "x: u64"
  | .binary => "x: u64, y: u64"
  | .slice => "xs: [u64], i: u64"

private def annotation : Mode → String
  | .checked => ""
  | .wrap => "@overflow(wrap)\n"

private def declaration (f : Definition) : String :=
  "fn " ++ f.name ++ "(" ++ signature f.abi ++ ") -> u64 { " ++ showExpr f.body false ++ " }"

/-- Standalone spelling of a definition used by the compiler test harness. -/
def Definition.probe (f : Definition) : String := annotation f.mode ++ declaration f

/-- Blood spelling of the public definition, including its export annotation. -/
def Definition.render (f : Definition) : String :=
  annotation f.mode ++ "@export(\"" ++ f.name ++ "\") pub " ++ declaration f ++ "\n"

end Blood.Scalar
